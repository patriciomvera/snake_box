import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s21031 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8265060171711282511912) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 675614719150833672) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368581) (lf 7969849215037097885734) (lf 14564368581) (lf 14564368581)) (lf 3309867)) (node (node (lf 7526974222789667537028) (lf 1116987273641754668) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12282405043) (lf 7453250292487068925960) (lf 12282405043) (lf 12282405043)) (node (lf 123710025162959) (lf 972886377069412422) (lf 123710025162959) (lf 123710025162959)) (lf 3506553)) (node (node (lf 1269787) (lf 105565330604086) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 7453340366678639755276) (lf 1581121) (lf 1581121)) (lf 8121032745) (lf 1116992772206690358)) (node (node (lf 99517413531813) (lf 126456722931776) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047094281) (lf 7453340374375221149722) (lf 7047094281) (lf 7047094281)) (lf 2007219) (lf 7896017197248293535772))) (node (node (node (lf 1597603) (lf 123156577386536) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 6124949611188743929864) (lf 7449485359) (lf 7449485359)) (node (lf 999917878962176198) (lf 8191210146121038413866) (lf 999917878962176198) (lf 999917878962176198)) (lf 3211583)) (node (node (lf 5435957261) (lf 864790090541957172) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 8560145008904202862600) (lf 105015642841239) (lf 105015642841239)) (lf 6913040483) (lf 810740301231980584)) (node (node (lf 990879889489084556) (lf 12214632502) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235326147) (lf 7969714098252183502870) (lf 15235326147) (lf 15235326147)) (lf 16040681643) (lf 1008922874092453972)) (node (node (lf 127005338443943) (lf 1117004865827799116) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495239061920104516) (lf 7969786161343779700768) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7986667575) (lf 918820092602056732))) (node (node (node (lf 1122439) (lf 8486313016404165951532) (lf 1122439) (lf 1122439)) (node (lf 26941055115281) (lf 7969669054559328321544) (lf 26941055115281) (lf 26941055115281)) (node (lf 6510288981) (lf 8560145030894435418160) (lf 6510288981) (lf 6510288981)) (lf 3359063)) (node (node (lf 10403111059) (lf 8855392017465150701620) (lf 10403111059) (lf 10403111059)) (node (lf 434217) (lf 972852292208951304) (lf 434217) (lf 434217)) (lf 61029808136231) (lf 819749699509993516)) (node (node (lf 106113677893777) (lf 1117009263874179130) (lf 106113677893777) (lf 106113677893777)) (node (lf 116561454579844) (lf 7010555464011580047382) (lf 116561454579844) (lf 116561454579844)) (lf 16175194319) (lf 123154362826848)) (node (node (lf 26940786647049) (lf 9150621005030519259220) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972619) (lf 7969903254934091546656) (lf 14966972619) (lf 14966972619)) (lf 3482023) (lf 774711501595705384))) (node (node (node (lf 352267) (lf 7822284272944942678060) (lf 352267) (lf 352267)) (node (lf 106114751766673) (lf 6272631650169745866760) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 8560172060188781084734) (lf 136354476007636) (lf 136354476007636)) (lf 3506533)) (node (node (lf 5838659603) (lf 1116991671688265780) (lf 5838659603) (lf 5838659603)) (node (lf 4362575925) (lf 7010456379322219577356) (lf 4362575925) (lf 4362575925)) (lf 1071983720075411622) (lf 12080701492)) (node (node (lf 11476983971) (lf 954868680830386240) (lf 11476983971) (lf 11476983971)) (node (lf 7047012421) (lf 8191246163922941165590) (lf 7047012421) (lf 7047012421)) (lf 132507124990184) (lf 6715371533333206204444)) (node (node (lf 128104984289417) (lf 16643981402) (lf 128104984289417) (lf 128104984289417)) (node (lf 6107603027) (lf 7969786163542802956324) (lf 6107603027) (lf 6107603027)) (lf 3490077) (lf 7527091329569755938856)))) (node (node (node (node (lf 1138821) (lf 8265096200508301541416) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 82471224475670) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 7453376409769309945894) (lf 48934106488855) (lf 48934106488855)) (lf 3244337)) (node (node (lf 1187979) (lf 100067638165556) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 7231916385199915925512) (lf 12282388627) (lf 12282388627)) (node (lf 123160269340878) (lf 999917870841004112) (lf 123160269340878) (lf 123160269340878)) (lf 3391869)) (node (node (lf 10470252682) (lf 7896161326730020814902) (lf 10470252682) (lf 10470252682)) (node (lf 4362477601) (lf 909804095912099852) (lf 4362477601) (lf 4362477601)) (lf 136905372803241) (lf 136348770959418)) (node (node (lf 810742502202319010) (lf 7896161338824648720460) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12101532535098593296392) (lf 7969903251635556663322) (lf 12101532535098593296392) (lf 12101532535098593296392)) (lf 134155586912434) (lf 9150404801462079504412))) (node (node (node (lf 2483134469) (lf 11275108392) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 7231754255613330292744) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 882798990822244394) (lf 1777753) (lf 1777753)) (lf 3350935)) (node (node (lf 5436219409) (lf 8855301945472603127860) (lf 5436219409) (lf 5436219409)) (node (lf 100617260679318) (lf 7969876220142187741192) (lf 100617260679318) (lf 100617260679318)) (lf 1859779) (lf 1008898684568207400)) (node (node (lf 2080595991) (lf 131953610063926) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 6493992586751244533782) (lf 14161633475) (lf 14161633475)) (lf 129757540335786) (lf 1117009265149542484)) (node (node (lf 6715398561535624495238) (lf 9150666036628746534988) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 990904631520952460) (lf 7453340377673756033056) (lf 990904631520952460) (lf 990904631520952460)) (lf 16712106200) (lf 1008892085149630492))) (node (node (node (lf 1122313) (lf 9150404810258172526636) (lf 1122313) (lf 1122313)) (node (lf 62125695639569) (lf 7453178234893030866952) (lf 62125695639569) (lf 62125695639569)) (node (lf 8120967257) (lf 891809488611885104) (lf 8120967257) (lf 8120967257)) (lf 3391835)) (node (node (lf 12147990675) (lf 963869283015376948) (lf 12147990675) (lf 12147990675)) (node (lf 991297) (lf 8191327221019652587528) (lf 991297) (lf 991297)) (lf 128108608643271) (lf 954857688331354156)) (node (node (lf 105563922071696) (lf 136347495645242) (lf 105563922071696) (lf 105563922071696)) (node (lf 6912925767) (lf 7453340372176197894166) (lf 6912925767) (lf 6912925767)) (lf 1080995317645164718) (lf 15033524320)) (node (node (lf 7046832169) (lf 1117010363385938006) (lf 7046832169) (lf 7046832169)) (node (lf 16040845519) (lf 8781695102167609573408) (lf 16040845519) (lf 16040845519)) (lf 3293453) (lf 810740295796162600))) (node (node (node (lf 1400971) (lf 105564659515436) (lf 1400971) (lf 1400971)) (node (lf 132504104607913) (lf 738665111048454152) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101305045) (lf 909831583702794302) (lf 15101305045) (lf 15101305045)) (lf 3342703)) (node (node (lf 100065692762246) (lf 9150666023434607001652) (lf 100065692762246) (lf 100065692762246)) (node (lf 4094074909) (lf 7453223273088327909388) (lf 4094074909) (lf 4094074909)) (lf 7047274597) (lf 918834388870463542)) (node (node (lf 15235113123) (lf 963875880085143616) (lf 15235113123) (lf 15235113123)) (node (lf 5436399625) (lf 999881586957221910) (lf 5436399625) (lf 5436399625)) (lf 132506990739632) (lf 8264898035527627112476)) (node (node (lf 1044931881915957384) (lf 126458870415456) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14295916691) (lf 855774094523088932) (lf 14295916691) (lf 14295916691)) (lf 3195173) (lf 11274764328)))) (node (node (node (node (lf 1204359) (lf 963862685274521640) (lf 1204359) (lf 1204359)) (node (lf 1062946280693907620) (lf 909820591069544490) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215052822) (lf 8560199068592405823526) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3473717)) (node (node (lf 1433739) (lf 98962086772788) (lf 1433739) (lf 1433739)) (node (lf 12148170917) (lf 7969786148149640167432) (lf 12148170917) (lf 12148170917)) (node (lf 1585320401457315872) (lf 8781695132953935151192) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506557)) (node (node (lf 18143888236557) (lf 8855401025763917086774) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567392) (lf 5903651740395191353366) (lf 12953567392) (lf 12953567392)) (lf 1117024664621465768) (lf 12886040640)) (node (node (lf 810742502202318980) (lf 9150539935839179931724) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13893214411) (lf 7231862355198526914592) (lf 13893214411) (lf 13893214411)) (lf 958517) (lf 954848888547131420))) (node (node (node (lf 1155205) (lf 131952670539816) (lf 1155205) (lf 1155205)) (node (lf 16040468655) (lf 5903633718300100444168) (lf 16040468655) (lf 16040468655)) (node (lf 6510288983) (lf 7969903260431649685546) (lf 6510288983) (lf 6510288983)) (lf 3195211)) (node (node (lf 10805715081) (lf 918833286741590068) (lf 10805715081) (lf 10805715081)) (node (lf 8120623157) (lf 7453376393276635529224) (lf 8120623157) (lf 8120623157)) (lf 13134604255219359170628) (lf 1116985075625295912)) (node (node (lf 6375596055) (lf 105559827677242) (lf 6375596055) (lf 6375596055)) (node (lf 5704884293) (lf 7231871356900223533078) (lf 5704884293) (lf 5704884293)) (lf 1941677) (lf 1080981567373705302)) (node (node (lf 1384489) (lf 9150548947436481200212) (lf 1384489) (lf 1384489)) (node (lf 1062970472097415308) (lf 8560145022098342395936) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1007677) (lf 136349911810076))) (node (node (node (lf 756683911430455428) (lf 954857684640153644) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751783085) (lf 7010483398720960593928) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509781) (lf 8560199074089963962416) (lf 123709622509781) (lf 123709622509781)) (lf 3408225)) (node (node (lf 14295474309) (lf 98962758123572) (lf 14295474309) (lf 14295474309)) (node (lf 34638576050203) (lf 6051207673089068548108) (lf 34638576050203) (lf 34638576050203)) (lf 128108608413863) (lf 98965375107124)) (node (node (lf 1335331) (lf 15435874362) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 8560145016600784257046) (lf 127008023109831) (lf 127008023109831)) (lf 62129856716849) (lf 1138788)) (node (node (lf 92919941079177) (lf 9150666042126304673878) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192783) (lf 8560036937906308562980) (lf 62128917192783) (lf 62128917192783)) (lf 3260687) (lf 810740297943646248))) (node (node (node (lf 80999653353768227677749252) (lf 8486457131592242069548) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8855301943827497320616) (lf 7231871349203642138632) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832803997) (lf 1044939574134571070) (lf 14832803997) (lf 14832803997)) (lf 3482023)) (node (node (lf 2214780937) (lf 12214288438) (lf 2214780937) (lf 2214780937)) (node (lf 96111964126363120197550110) (lf 7231871351402665394188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 66528037642341) (lf 100064886997046)) (node (node (lf 55528357437477) (lf 105559827890240) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352517) (lf 7010483408616565243930) (lf 5973352517) (lf 5973352517)) (lf 974931) (lf 7084324429206577840156)) (node (node (lf 10994520702001000833034) (lf 1080990361923141732) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12544308436063486623812) (lf 882795692287361060) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3260711) (lf 8265006128515753967656)))) (node (node (node (node (lf 1335435) (lf 11275026472) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 107760394567748) (lf 1433647) (lf 1433647)) (node (lf 122610110881943) (lf 7969786166841337839658) (lf 122610110881943) (lf 122610110881943)) (lf 3211577)) (node (node (lf 1695919) (lf 12080070708) (lf 1695919) (lf 1695919)) (node (lf 4228309015) (lf 7305766411889671651336) (lf 4228309015) (lf 4228309015)) (lf 123709958095064) (lf 819740903416971292)) (node (node (lf 10805813389) (lf 8855446061760190873654) (lf 10805813389) (lf 10805813389)) (node (lf 5033730115) (lf 7010483406417541988374) (lf 5033730115) (lf 5033730115)) (lf 15906660555) (lf 1008918476045942860)) (node (node (lf 88859811084653856798556166) (lf 9150593979034708475980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921925) (lf 8560036935707285307424) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495) (lf 7822284264148849655836))) (node (node (node (lf 13221798021) (lf 7822230229749414133804) (lf 13221798021) (lf 13221798021)) (node (lf 12819226791) (lf 7231799291609604079624) (lf 12819226791) (lf 12819226791)) (node (lf 729175) (lf 8560262121186212380714) (lf 729175) (lf 729175)) (lf 3424597)) (node (node (lf 1237139) (lf 7896161325630509187124) (lf 1237139) (lf 1237139)) (node (lf 8120623145) (lf 8560181037701221892104) (lf 8120623145) (lf 8120623145)) (lf 13134604255219358924836) (lf 11274616843)) (node (node (lf 4362346525) (lf 12885426234) (lf 4362346525) (lf 4362346525)) (node (lf 117111747289283) (lf 8191102048734865047574) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 123154631229530)) (node (node (lf 26940786663433) (lf 1080980466318475348) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 8560172043696106668064) (lf 6375989319) (lf 6375989319)) (lf 16376496348) (lf 7084324435803647606824))) (node (node (node (lf 92368641532038) (lf 1080958476085575724) (lf 92368641532038) (lf 92368641532038)) (node (lf 132504104607919) (lf 720650712538939400) (lf 132504104607919) (lf 132504104607919)) (node (lf 123159866687700) (lf 8781623053369664536624) (lf 123159866687700) (lf 123159866687700)) (lf 3375461)) (node (node (lf 116558702723204) (lf 9150593965840568942644) (lf 116558702723204) (lf 116558702723204)) (node (lf 4362575931) (lf 7453160222693544607756) (lf 4362575931) (lf 4362575931)) (lf 1071984270166999238) (lf 963869285632622644)) (node (node (lf 11208532131) (lf 918839883811356736) (lf 11208532131) (lf 11208532131)) (node (lf 1035945575865442438) (lf 882787995705966614) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1657386792259289136) (lf 16644104312)) (node (node (lf 128104447402121) (lf 819290) (lf 128104447402121) (lf 128104447402121)) (node (lf 7584096337) (lf 8560054952304818077732) (lf 7584096337) (lf 7584096337)) (lf 3293467) (lf 8855247895680004816936))) (node (node (node (lf 112710479126669) (lf 1116987273641672748) (lf 112710479126669) (lf 112710479126669)) (node (lf 8855301943827363070096) (lf 7969741112153366380552) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 53332690034775) (lf 8560181070686570725444) (lf 53332690034775) (lf 53332690034775)) (lf 3408249)) (node (node (lf 270345) (lf 864791190724673590) (lf 270345) (lf 270345)) (node (lf 12886466742) (lf 8560054939110678544396) (lf 12886466742) (lf 12886466742)) (lf 7047258153) (lf 100064887078966)) (node (node (lf 88253503491431971867082756) (lf 1035933474257403968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973254153) (lf 7453232287984164061210) (lf 5973254153) (lf 5973254153)) (lf 811059) (lf 810733698726395932)) (node (node (lf 1417261) (lf 16107044964) (lf 1417261) (lf 1417261)) (node (lf 14564368595) (lf 7969786164642314584102) (lf 14564368595) (lf 14564368595)) (lf 3162411) (lf 9150449844055423057960))))) (node (node (node (node (node (lf 286739) (lf 918826689671823400) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 720650715424620552) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 8191210143922015158310) (lf 14832804037) (lf 14832804037)) (lf 3326251)) (node (node (lf 7527046280383705464964) (lf 9150620983040286703660) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170915) (lf 765686708812726280) (lf 12148170915) (lf 12148170915)) (node (lf 123160269340878) (lf 1044943972181082182) (lf 123160269340878) (lf 123160269340878)) (lf 3187075)) (node (node (lf 50031738724379) (lf 7822338321638029361206) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592305) (lf 8191210129628363997196) (lf 4362592305) (lf 4362592305)) (lf 136905372803303) (lf 12214919222)) (node (node (lf 95119098552453) (lf 9150666030031676768320) (lf 95119098552453) (lf 95119098552453)) (node (lf 7047159817) (lf 8191210137324945391642) (lf 7047159817) (lf 7047159817)) (lf 1859795) (lf 8264952078723155656732))) (node (node (node (lf 7158066364012550996100) (lf 1035920280117870632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 6272523563778688778248) (lf 3154468903) (lf 3154468903)) (node (lf 999917878962176150) (lf 8560145027595900534826) (lf 999917878962176150) (lf 999917878962176150)) (lf 3244351)) (node (node (lf 3288473609) (lf 8265006135112823734324) (lf 3288473609) (lf 3288473609)) (node (lf 105015642742935) (lf 7305793433487435923464) (lf 105015642742935) (lf 105015642742935)) (lf 1892579) (lf 819747500218302504)) (node (node (lf 2214846491) (lf 8855473083357955145782) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 8560009908611962896406) (lf 13624729795) (lf 13624729795)) (lf 130857723248842) (lf 116557293060180)) (node (node (lf 127005875314855) (lf 13691027532) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871693) (lf 8191147090228696973344) (lf 130305886871693) (lf 130305886871693)) (lf 2039929) (lf 7896161312436369653788))) (node (node (node (lf 1237127) (lf 8855247897879028072492) (lf 1237127) (lf 1237127)) (node (lf 62125695672361) (lf 8191029983444245594120) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120901717) (lf 7305793455477668479024) (lf 8120901717) (lf 8120901717)) (lf 3424599)) (node (node (lf 12013723795) (lf 9150539922645040398388) (lf 12013723795) (lf 12013723795)) (node (lf 8120606761) (lf 999873890375827464) (lf 8120606761) (lf 8120606761)) (lf 108203214782563847118798918) (lf 94567328596012)) (node (node (lf 123705863938193) (lf 14227767354) (lf 123705863938193) (lf 123705863938193)) (node (lf 954875284410613892) (lf 7453277321781414592534) (lf 954875284410613892) (lf 954875284410613892)) (lf 16175194287) (lf 1035951068658057312)) (node (node (lf 2751766537) (lf 9150666041026793046100) (lf 2751766537) (lf 2751766537)) (node (lf 16040714443) (lf 8191264183819008819232) (lf 16040714443) (lf 16040714443)) (lf 3514795) (lf 8486276985408123666472))) (node (node (node (lf 614411) (lf 864785693166534700) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 6493992579054663139336) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909840411) (lf 891817185193279550) (lf 52232909840411) (lf 52232909840411)) (lf 3359079)) (node (node (lf 5838725143) (lf 12080414772) (lf 5838725143) (lf 5838725143)) (node (lf 4362575917) (lf 7453178237092054122508) (lf 4362575917) (lf 4362575917)) (lf 1908841) (lf 12080734260)) (node (node (lf 12013854883) (lf 8855392024062220468288) (lf 12013854883) (lf 12013854883)) (node (lf 4765294601) (lf 8560181045397803286550) (lf 4765294601) (lf 4765294601)) (lf 1085498367919587504) (lf 756690503197851676)) (node (node (lf 792726454291169416) (lf 1035951066443448416) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 8191147092427720228900) (lf 6107619411) (lf 6107619411)) (lf 3522845) (lf 9150404808059149271080)))) (node (node (node (node (lf 1204357) (lf 954855486690852904) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 765696606900404250) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232641372183) (lf 891803991053746214) (lf 52232641372183) (lf 52232641372183)) (lf 3309873)) (node (node (lf 1187975) (lf 864790088797077556) (lf 1187975) (lf 1187975)) (node (lf 1482805) (lf 7305703361494888349704) (lf 1482805) (lf 1482805)) (node (lf 14967029966) (lf 1044953867785797712) (lf 14967029966) (lf 14967029966)) (lf 3416479)) (node (node (lf 85772310036618) (lf 8855392018564662329398) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115691323553) (lf 7969903243938975268876) (lf 106115691323553) (lf 106115691323553)) (lf 136355549880550) (lf 1138746)) (node (node (lf 774711505958748292) (lf 954875277900152908) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12101532535098593280008) (lf 8191264180520473935898) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 991349) (lf 100066027552796))) (node (node (node (lf 9463472261) (lf 9150620980841263448104) (lf 9463472261) (lf 9463472261)) (node (lf 11879702699) (lf 7305541231908302716936) (lf 11879702699) (lf 11879702699)) (node (lf 5973401685) (lf 7453376411968333201450) (lf 5973401685) (lf 5973401685)) (lf 3547567)) (node (node (lf 9731940489) (lf 105565196386356) (lf 9731940489) (lf 9731940489)) (node (lf 104465886920854) (lf 8191237149027105013768) (lf 104465886920854) (lf 104465886920854)) (lf 1859747) (lf 92368037249064)) (node (node (lf 4228112411) (lf 136351656640566) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 7010501420816051503126) (lf 15235375299) (lf 15235375299)) (lf 130857051963562) (lf 117657073041494)) (node (node (lf 8486285992611741450374) (lf 136353133035596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1062962225558880396) (lf 855771895499833376) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136905574121688) (lf 123155772080156))) (node (node (node (lf 139273) (lf 100067101294636) (lf 139273) (lf 139273)) (node (lf 91880723694654925561987088) (lf 693629114774667272) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 794713) (lf 909823887121399856) (lf 794713) (lf 794713)) (lf 3440987)) (node (node (lf 14295474323) (lf 8486466143189543338036) (lf 14295474323) (lf 14295474323)) (node (lf 991273) (lf 8560262102494514708488) (lf 991273) (lf 991273)) (lf 128108608643239) (lf 1116987274916986924)) (node (node (lf 123156108116112) (lf 737338) (lf 123156108116112) (lf 123156108116112)) (node (lf 118211393151171) (lf 855766397941694486) (lf 118211393151171) (lf 118211393151171)) (lf 1974385) (lf 126452897726564)) (node (node (lf 7046766601) (lf 14362116182) (lf 7046766601) (lf 7046766601)) (node (lf 1071978770998051014) (lf 7010510435711887654948) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3162383) (lf 7084360464600666636328))) (node (node (node (lf 1663115) (lf 7822338316140471222316) (lf 1663115) (lf 1663115)) (node (lf 132503030800529) (lf 8560027915313891016712) (lf 132503030800529) (lf 132503030800529)) (node (lf 15101305037) (lf 7969903271426765963326) (lf 15101305037) (lf 15101305037)) (lf 3408241)) (node (node (lf 117657878806662) (lf 131953475846196) (lf 117657878806662) (lf 117657878806662)) (node (lf 4094009373) (lf 738667310071709708) (lf 4094009373) (lf 4094009373)) (lf 7584161895) (lf 954863185621057590)) (node (node (lf 8338730055520019054755) (lf 8486466149786613104704) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159879) (lf 1044917583902015510) (lf 7047159879) (lf 7047159879)) (lf 974965) (lf 92369446043676)) (node (node (lf 1044931881915941000) (lf 9150666047623862812768) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 14430134467) (lf 7969849213937586257956) (lf 14430134467) (lf 14430134467)) (lf 3162407) (lf 7822284270745919422504)))) (node (node (node (node (lf 1335431) (lf 8265105207707556298792) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907596) (lf 1103492970789290026) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311441748167) (lf 8191327237512327004198) (lf 119311441748167) (lf 119311441748167)) (lf 3506485)) (node (node (lf 1695883) (lf 1008905279020417076) (lf 1695883) (lf 1695883)) (node (lf 134152566751396) (lf 8560081958509419560968) (lf 134152566751396) (lf 134152566751396)) (lf 1585320401054597152) (lf 3539325)) (node (node (lf 1279055281669775386) (lf 9150548930943806783542) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 106115624206496) (lf 7010456384819777716246) (lf 106115624206496) (lf 106115624206496)) (lf 136355549880488) (lf 954875280248963148)) (node (node (lf 1368103) (lf 963882476483821644) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 8191093047033168429088) (lf 13758980291) (lf 13758980291)) (lf 2040053) (lf 1008892084880883740))) (node (node (node (lf 11074117765) (lf 136350717116456) (lf 11074117765) (lf 11074117765)) (node (lf 11745452199) (lf 6051207670890045292552) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 8191264189316566958122) (lf 66526963769431) (lf 66526963769431)) (lf 3457357)) (node (node (lf 11879456905) (lf 8855355988668131672116) (lf 11879456905) (lf 11879456905)) (node (lf 532535) (lf 891787498379329544) (lf 532535) (lf 532535)) (lf 13134604255219359170596) (lf 1116985075893731368)) (node (node (lf 6375858207) (lf 1035933474257109050) (lf 6375858207) (lf 6375858207)) (node (lf 6778626117) (lf 7305658333195195957270) (lf 6778626117) (lf 6778626117)) (lf 16175177933) (lf 1117010364392734806)) (node (node (lf 26940786663461) (lf 117661971955796) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 8781505950983259668512) (lf 5436465227) (lf 5436465227)) (lf 208915397509180) (lf 6641602578033813061672))) (node (node (node (lf 79174032212100) (lf 94564040261676) (lf 79174032212100) (lf 79174032212100)) (node (lf 132503030849709) (lf 7231844327605877866504) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043093) (lf 972874282441506864) (lf 136903762043093) (lf 136903762043093)) (lf 3440993)) (node (node (lf 14295670941) (lf 1116991671688183860) (lf 14295670941) (lf 14295670941)) (node (lf 94905178124558541550665770) (lf 6272568601973985820684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 131407143526599) (lf 864790093830291508)) (node (node (lf 2617548835) (lf 1117024657037197370) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 8781505945485701529622) (lf 963883583311200390) (lf 963883583311200390)) (lf 62129454063665) (lf 1117024658043895920)) (node (node (lf 128104447402149) (lf 131955757547606) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223437) (lf 7453250307880231714852) (lf 6510223437) (lf 6510223437)) (lf 3293455) (lf 8264952085320225423400))) (node (node (node (lf 81000833945388945089052676) (lf 9150539918246993887276) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8855234388183685070992) (lf 7305658325498614562824) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14832738461) (lf 8560262132181328658494) (lf 14832738461) (lf 14832738461)) (lf 3506545)) (node (node (lf 270359) (lf 7527136373262611120182) (lf 270359) (lf 270359)) (node (lf 11732417495893667069982) (lf 7453232280287582666764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 7584161893) (lf 1008906381149601846)) (node (node (lf 55528894308389) (lf 12885639232) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094341) (lf 7453205266386399789082) (lf 7047094341) (lf 7047094341)) (lf 1007715) (lf 7822194192156302082076)) (node (node (lf 10994520702000933650442) (lf 1117019159478976612) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1531287650886656082) (lf 8560181053094384680996) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 3309863) (lf 864783494143279144)))) (node (node (node (node (lf 1597579) (lf 1008898682219397160) (lf 1597579) (lf 1597579)) (node (lf 3288719403) (lf 1103509466550960216) (lf 3288719403) (lf 3288719403)) (node (lf 119311441649815) (lf 8560081977201117233194) (lf 119311441649815) (lf 119311441649815)) (lf 3277113)) (node (node (lf 927837190414745734) (lf 7527136372163099492404) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3691307031) (lf 7453340364479616499720) (lf 3691307031) (lf 3691307031)) (lf 123709958095008) (lf 963856091493089308)) (node (node (lf 14832378013) (lf 9150593966940080570422) (lf 14832378013) (lf 14832378013)) (node (lf 13356277955) (lf 7231844335302459260950) (lf 13356277955) (lf 13356277955)) (lf 15906463915) (lf 112159246549068)) (node (node (lf 88859811120685952419553286) (lf 123158993305676) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388921869) (lf 7453250305681208459296) (lf 44535388921869) (lf 44535388921869)) (lf 8121147479) (lf 864776897073512476))) (node (node (node (lf 188423) (lf 7896017206044386557996) (lf 188423) (lf 188423)) (node (lf 16040452263) (lf 7305586267904576503816) (lf 16040452263) (lf 16040452263)) (node (lf 8120901719) (lf 7453340386469849055280) (lf 8120901719) (lf 8120901719)) (lf 3473749)) (node (node (lf 1269907) (lf 954862083089530932) (lf 1269907) (lf 1269907)) (node (lf 991287) (lf 909801896888844296) (lf 991287) (lf 991287)) (lf 1892455) (lf 11275427880)) (node (node (lf 6509830173) (lf 954875276826345530) (lf 6509830173) (lf 6509830173)) (node (lf 116561924366530) (lf 6494019608349008805910) (lf 116561924366530) (lf 116561924366530)) (lf 13503521126143398363182) (lf 136348770959450)) (node (node (lf 2751782921) (lf 1117009263874310228) (lf 2751782921) (lf 2751782921)) (node (lf 7449731143) (lf 7453376406470775062560) (lf 7449731143) (lf 7449731143)) (lf 3293443) (lf 7822194198753371848744))) (node (node (node (lf 92368641532036) (lf 1116987273641410604) (lf 92368641532036) (lf 92368641532036)) (node (lf 106114751766697) (lf 7969714090555602108424) (lf 106114751766697) (lf 106114751766697)) (node (lf 1117015867454570708) (lf 7305793463174249873470) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3391845)) (node (node (lf 116560313417874) (lf 123157382692916) (lf 116560313417874) (lf 116560313417874)) (node (lf 4094124085) (lf 675616915288408076) (lf 4094124085) (lf 4094124085)) (lf 1071984270166999206) (lf 98965375451188)) (node (node (lf 11476967587) (lf 9150503900445091135552) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 8560172038198548529174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192107241) (lf 16644137080)) (node (node (lf 97318121808009) (lf 1117019159478976602) (lf 97318121808009) (lf 97318121808009)) (node (lf 6510223377) (lf 7231916400593078714404) (lf 6510223377) (lf 6510223377)) (lf 3375389) (lf 9150395800859894513704))) (node (node (node (lf 112711552868493) (lf 11543461932) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 8560036922513145774088) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 972885277557784644) (lf 53332690034767) (lf 53332690034767)) (lf 3424633)) (node (node (lf 729121) (lf 8486367065097252634678) (lf 729121) (lf 729121)) (node (lf 12886466734) (lf 7453277316283856453644) (lf 12886466734) (lf 12886466734)) (lf 8121098345) (lf 1035927979182309430)) (node (node (lf 95119098552483) (lf 1116998268758032448) (lf 95119098552483) (lf 95119098552483)) (node (lf 7046995977) (lf 8191102050933888303130) (lf 7046995977) (lf 7046995977)) (lf 679987) (lf 7084360458003596869660)) (node (node (lf 26941055131685) (lf 16643981412) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832804051) (lf 8560081975002093977638) (lf 14832804051) (lf 14832804051)) (lf 3195179) (lf 105564391079976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8855355982071061905448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 882780302010253320) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 7305793449980110340134) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178801)) (node (node (lf 7527046286980775231620) (lf 136350985551916) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12148170899) (lf 8560054936911655288840) (lf 12148170899) (lf 12148170899)) (node (lf 15034212566) (lf 8191327255104513048646) (lf 15034212566) (lf 15034212566)) (lf 3219847)) (node (node (lf 85231410240267290920763402) (lf 918834386253217846) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592289) (lf 8560145011103226118156) (lf 4362592289) (lf 4362592289)) (lf 132506789404841) (lf 12214951990)) (node (node (lf 99517145063557) (lf 131954281152576) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098593296452) (lf 7453376403172240179226) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 1859763) (lf 8855247889082935050268))) (node (node (node (lf 872488965) (lf 1080956277062664232) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 6493884492663606050824) (lf 4228243499) (lf 4228243499)) (node (lf 972895731106496662) (lf 7305793452179133595690) (lf 972895731106496662) (lf 972895731106496662)) (lf 3277119)) (node (node (lf 3288604689) (lf 864790091213045812) (lf 3288604689) (lf 3288604689)) (node (lf 104465887019174) (lf 7453367386077380771848) (lf 104465887019174) (lf 104465887019174)) (lf 15504007363) (lf 954855489039663144)) (node (node (lf 2214846487) (lf 126456051843126) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 6125057705276382412822) (lf 14161600707) (lf 14161600707)) (lf 130857723248810) (lf 1035944471588290644)) (node (node (lf 127005875298467) (lf 9150621000632472748108) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 7231979448788838760480) (lf 130305886822541) (lf 130305886822541)) (lf 13872496543863466164312) (lf 8265096193911231774748))) (node (node (node (lf 1368199) (lf 98967589650476) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 8559964864919107715080) (lf 62126769446957) (lf 62126769446957)) (node (lf 729173) (lf 882802289357127728) (lf 729173) (lf 729173)) (lf 3490135)) (node (node (lf 14161207443) (lf 116560312827956) (lf 14161207443) (lf 14161207443)) (node (lf 991285) (lf 1044909887320621064) (lf 991285) (lf 991285)) (lf 108203214755541699262988326) (lf 864785690750451719)) (node (node (lf 123708011454621) (lf 14362001466) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561924366468) (lf 7231979443291280621590) (lf 116561924366468) (lf 116561924366468)) (lf 16040911055) (lf 1117015862219309152)) (node (node (lf 7046766629) (lf 136353669906516) (lf 7046766629) (lf 7046766629)) (node (lf 14966972615) (lf 1044923081460154400) (lf 14966972615) (lf 14966972615)) (lf 3383707) (lf 8855211866882985787432))) (node (node (node (lf 1155211) (lf 8486367059599694495788) (lf 1155211) (lf 1155211)) (node (lf 132503030833297) (lf 7231862342004387381256) (lf 132503030833297) (lf 132503030833297)) (node (lf 12765696389844703002698) (lf 7969885257028256448574) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3285391)) (node (node (lf 5838921751) (lf 9150620987438333214772) (lf 5838921751) (lf 5838921751)) (node (lf 4362575901) (lf 6125039685380314759180) (lf 4362575901) (lf 4362575901)) (lf 62129454243941) (lf 864791193341919286)) (node (node (lf 15235080355) (lf 9150539929242110165056) (lf 15235080355) (lf 15235080355)) (node (lf 5973352519) (lf 909809593470238742) (lf 5973352519) (lf 5973352519)) (lf 132507124990128) (lf 7084306414808068325404)) (node (node (lf 1044931881915957412) (lf 15033204832) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 14430150867) (lf 8560081973902582349860) (lf 14430150867) (lf 14430150867)) (lf 3178785) (lf 100066832859176)))) (node (node (node (node (lf 1335429) (lf 8855392010868080934952) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 1103492969715548186) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511432038939215151174) (lf 909818389563260966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3375413)) (node (node (lf 1433745) (lf 954862082686664756) (lf 1433745) (lf 1433745)) (node (lf 4094074917) (lf 7453277314084833198088) (lf 4094074917) (lf 4094074917)) (node (lf 53332689952801) (lf 1071975465952673872) (lf 53332689952801) (lf 53332689952801)) (lf 3441021)) (node (node (lf 10403070090) (lf 9150539923744552026166) (lf 10403070090) (lf 10403070090)) (node (lf 106115624206496) (lf 8191264172823892541452) (lf 106115624206496) (lf 106115624206496)) (lf 131957033582760) (lf 1116998270033264704)) (node (node (lf 810740302977712260) (lf 8486457149184428113996) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1663051) (lf 6125057710773940551712) (lf 1663051) (lf 1663051)) (lf 958565) (lf 864776894657544220))) (node (node (node (lf 1122437) (lf 126455112319016) (lf 1122437) (lf 1122437)) (node (lf 11879702695) (lf 7453115184498247565320) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 891806190077001770) (lf 66526426882133) (lf 66526426882133)) (lf 3408201)) (node (node (lf 10805715085) (lf 7822338320538517733428) (lf 10805715085) (lf 10805715085)) (node (lf 4362526773) (lf 8560172030501967134728) (lf 4362526773) (lf 4362526773)) (lf 55531981545509) (lf 92368305684520)) (node (node (lf 6375596059) (lf 918839882200645690) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 7231862349700968775702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1974509) (lf 1008923973335646294)) (node (node (lf 8486322024707362447494) (lf 8265105231896812109908) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1062970472097464460) (lf 7969849211738563002400) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1007707) (lf 10469802012))) (node (node (node (lf 335881) (lf 864785690750566444) (lf 335881) (lf 335881)) (node (lf 91882494582086001678942224) (lf 8559982879317617229832) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120967257) (lf 7969903263730184568880) (lf 8120967257) (lf 8120967257)) (lf 3277151)) (node (node (lf 14295670931) (lf 8855401024664405458996) (lf 14295670931) (lf 14295670931)) (node (lf 11511308769138041061416) (lf 8781695088973470040072) (lf 11511308769138041061416) (lf 11511308769138041061416)) (lf 131407277777095) (lf 819754097288069172)) (node (node (lf 123158188531868) (lf 1117015860944044090) (lf 123158188531868) (lf 123158188531868)) (node (lf 127007486173379) (lf 7969849206241004863510) (lf 127007486173379) (lf 127007486173379)) (lf 62129856913489) (lf 131950455947364)) (node (node (lf 89464347790445215167578120) (lf 9150621006130030886998) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 62127843434573) (lf 7453232293481722200100) (lf 62127843434573) (lf 62127843434573)) (lf 3211535) (lf 7822230227550390878248))) (node (node (node (lf 1155085) (lf 9150503889449974857772) (lf 1155085) (lf 1155085)) (node (lf 132504104607889) (lf 6494001586253917896712) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101304989) (lf 8191264200311683235902) (lf 15101304989) (lf 15101304989)) (lf 3441009)) (node (node (lf 963870385950048390) (lf 136351522422836) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 7969732107153134878732) (lf 1564735) (lf 1564735)) (lf 8121032807) (lf 954863185889493046)) (node (node (lf 1351717) (lf 9150548936441364922432) (lf 1351717) (lf 1351717)) (node (lf 5973270537) (lf 8191327228716233981974) (lf 5973270537) (lf 5973270537)) (lf 1007735) (lf 6641602571436743295004)) (node (node (lf 1400875) (lf 131956428636256) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 8560145024297365651492) (lf 14430134419) (lf 14430134419)) (lf 3211559) (lf 7896071247040891846696)))) (node (node (node (node (lf 1597575) (lf 9150548923247225389096) (lf 1597575) (lf 1597575)) (node (lf 1062944631225090188) (lf 909820591472197674) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748119) (lf 8560262118987189125158) (lf 119311441748119) (lf 119311441748119)) (lf 3522869)) (node (node (lf 1433735) (lf 98962757861428) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 8781442887394336833544) (lf 1499191) (lf 1499191)) (lf 123710025179297) (lf 3383707)) (node (node (lf 1279055281468424204) (lf 117659958689846) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 12953452704) (lf 7453178242589612261398) (lf 12953452704) (lf 12953452704)) (lf 16040960227) (lf 954875280517398604)) (node (node (lf 56628540153895) (lf 8265105227498765598796) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198019) (lf 6272640670563140157472) (lf 13893198019) (lf 13893198019)) (lf 2007253) (lf 1080949679992553500))) (node (node (node (lf 1351813) (lf 7084360466799689891884) (lf 1351813) (lf 1351813)) (node (lf 12819226795) (lf 6124994647185017716744) (lf 12819226795) (lf 12819226795)) (node (lf 6510288983) (lf 8560199070791429079082) (lf 6510288983) (lf 6510288983)) (lf 3375445)) (node (node (lf 11879587985) (lf 9150503893848021368884) (lf 11879587985) (lf 11879587985)) (node (lf 8120705079) (lf 7969885227341442498568) (lf 8120705079) (lf 8120705079)) (lf 107598678058756990325784612) (lf 11274616839)) (node (node (lf 1318945) (lf 1080969471201902650) (lf 1318945) (lf 1318945)) (node (lf 6778691653) (lf 7453232285785140805654) (lf 6778691653) (lf 6778691653)) (lf 16175177901) (lf 14362402902)) (node (node (lf 2751782949) (lf 9150593983432754987092) (lf 2751782949) (lf 2751782949)) (node (lf 6376005711) (lf 7305793446681575456800) (lf 6376005711) (lf 6376005711)) (lf 2007277) (lf 6715389554328785485864))) (node (node (node (lf 756683911430455428) (lf 94564711350316) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 106114751783081) (lf 7305631303900850290696) (lf 106114751783081) (lf 106114751783081)) (node (lf 136904298930391) (lf 8191327243009885143088) (lf 136904298930391) (lf 136904298930391)) (lf 3490145)) (node (node (lf 14295670917) (lf 12080332852) (lf 14295670917) (lf 14295670917)) (node (lf 94905178124558541550665754) (lf 6493929530858903093260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 127008828350631) (lf 954862086377865268)) (node (node (lf 2885984291) (lf 16643981370) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 7305793441184017317910) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1657386792662138960) (lf 1117024658312331376)) (node (node (lf 97318121824393) (lf 136353804124246) (lf 97318121824393) (lf 97318121824393)) (node (lf 7583965261) (lf 765702101975515172) (lf 7583965261) (lf 7583965261)) (lf 3490073) (lf 810740298614734888))) (node (node (node (lf 81000834017446539126980612) (lf 116559775957036) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827497320592) (lf 7453232278088559411208) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1008927826794610844) (lf 891820483728162884) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3506547)) (node (node (lf 188425) (lf 7822284278442500816950) (lf 188425) (lf 188425)) (node (lf 11732412989545260630046) (lf 7453250294686092181516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 62129454227497) (lf 1008906381418037302)) (node (node (lf 55528894341157) (lf 1008911876358930496) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383241) (lf 6272631660065350516762) (lf 5436383241) (lf 5436383241)) (lf 1007699) (lf 8855211860285916020764)) (node (node (lf 11745468587) (lf 15435874404) (lf 11745468587) (lf 11745468587)) (node (lf 1531287650685304900) (lf 7453250308979743342630) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3326247) (lf 8486367057400671240232)))) (node (node (node (node (lf 1335443) (lf 8486511172588747358248) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 5682227753418909384712) (lf 3288719399) (lf 3288719399)) (node (lf 118211661586583) (lf 7453340383171314171946) (lf 118211661586583) (lf 118211661586583)) (lf 3359035)) (node (node (lf 1140957193) (lf 7822284277342989189172) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 855758701360300040) (lf 34638307581975) (lf 34638307581975)) (lf 123709823844512) (lf 1116978478823964700)) (node (node (lf 121506840682637) (lf 1080963973644058678) (lf 121506840682637) (lf 121506840682637)) (node (lf 13624713411) (lf 7453205264187376533526) (lf 13624713411) (lf 13624713411)) (lf 16040878283) (lf 1117004867103031372)) (node (node (lf 100616656707747) (lf 1035940071327170636) (lf 100616656707747) (lf 100616656707747)) (node (lf 42336231399437) (lf 7010555469509138186272) (lf 42336231399437) (lf 42336231399437)) (lf 8121147447) (lf 8855301932278463594524))) (node (node (node (lf 319495) (lf 8264952087519248678956) (lf 319495) (lf 319495)) (node (lf 16040583343) (lf 7453160220494521352200) (lf 16040583343) (lf 16040583343)) (node (lf 6510288981) (lf 7969849220534656024624) (lf 6510288981) (lf 6510288981)) (lf 3490133)) (node (node (lf 1466515) (lf 954862083760619572) (lf 1466515) (lf 1466515)) (node (lf 532533) (lf 7969903241739952013320) (lf 532533) (lf 532533)) (lf 61029942616103) (lf 810742500255236140)) (node (node (lf 6510092321) (lf 112156897542202) (lf 6510092321) (lf 6510092321)) (node (lf 954875284410613892) (lf 7453250300183650320406) (lf 954875284410613892) (lf 954875284410613892)) (lf 1648379043718479918) (lf 1106010)) (node (node (lf 7046766631) (lf 14227898452) (lf 7046766631) (lf 7046766631)) (node (lf 7449862223) (lf 891800692518862880) (lf 7449862223) (lf 7449862223)) (lf 3318163) (lf 774711500924616744))) (node (node (node (lf 106507) (lf 11543199788) (lf 106507) (lf 106507)) (node (lf 97318390276241) (lf 8560009900915381501960) (lf 97318390276241) (lf 97318390276241)) (node (lf 136354006221012) (lf 882809985938522174) (lf 136354006221012) (lf 136354006221012)) (lf 3424613)) (node (node (lf 116560313335940) (lf 1035926877187637300) (lf 116560313335940) (lf 116560313335940)) (node (lf 4094124077) (lf 6051225687487578062860) (lf 4094124077) (lf 4094124077)) (lf 1044962122311188646) (lf 1116991672695062580)) (node (node (lf 12013838499) (lf 112163071557696) (lf 12013838499) (lf 12013838499)) (node (lf 5436399685) (lf 891795194960723990) (lf 5436399685) (lf 5436399685)) (lf 132507192074417) (lf 6346436651858344083484)) (node (node (lf 128104984289445) (lf 15435874394) (lf 128104984289445) (lf 128104984289445)) (node (lf 1728595) (lf 7453277329477995986980) (lf 1728595) (lf 1728595)) (lf 3391773) (lf 98967321215016))) (node (node (node (lf 112711552966797) (lf 1008900881242652716) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959857203) (lf 6494019600652427411464) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001951) (lf 1044942872669454404) (lf 53332690001951) (lf 53332690001951)) (lf 3449251)) (node (node (lf 729097) (lf 8855301946572114755638) (lf 729097) (lf 729097)) (node (lf 105565935550638) (lf 7969786150348663422988) (lf 105565935550638) (lf 105565935550638)) (lf 66528037642281) (lf 1080963975187660854)) (node (node (lf 99517145063587) (lf 12885721152) (lf 99517145063587) (lf 99517145063587)) (node (lf 7047159889) (lf 7453250302382673575962) (lf 7047159889) (lf 7047159889)) (lf 111830139851395718072385586) (lf 7527082315773431414812)) (node (node (lf 26941055131661) (lf 9150666050922397696102) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916741) (lf 7305766428382346068006) (lf 14295916741) (lf 14295916741)) (lf 3244331) (lf 7822338313941447966760))))) (node (node (node (node (node (lf 1106053) (lf 112161460944936) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 1103492968507588616) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 882796791798988838) (lf 1761367) (lf 1761367)) (lf 3211569)) (node (node (lf 81605370723245044590002182) (lf 9150404814656219037748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 8781415865796572561416) (lf 12282388643) (lf 12282388643)) (node (lf 15034212558) (lf 8560262136579375169606) (lf 15034212558) (lf 15034212558)) (lf 3375485)) (node (node (lf 85232590831888008332066826) (lf 112162400469046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 7453376395475658784780) (lf 35738356162593) (lf 35738356162593)) (lf 136904835915945) (lf 112159514787898)) (node (node (lf 99517413499013) (lf 136352327729216) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535097922191368) (lf 909811792493494298) (lf 12101532535097922191368) (lf 12101532535097922191368)) (lf 1728691) (lf 98966515908636))) (node (node (node (lf 2483101701) (lf 1116985074618499112) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 7010393326728413020168) (lf 4228243495) (lf 4228243495)) (node (lf 999917328870719638) (lf 7453367404769078444074) (lf 999917328870719638) (lf 999917328870719638)) (lf 3309887)) (node (node (lf 5436088337) (lf 8486367063997741006900) (lf 5436088337) (lf 5436088337)) (node (lf 104465887019158) (lf 882780299124572168) (lf 104465887019158) (lf 104465887019158)) (lf 15504007331) (lf 963862688294420520)) (node (node (lf 4228128799) (lf 9150666024534118629430) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 6272631657866327261206) (lf 15235342531) (lf 15235342531)) (lf 130857723052202) (lf 1080980467862077524)) (node (node (lf 127005875364007) (lf 126457528238156) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472097464516) (lf 7305766425083811184672) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16712106216) (lf 8265105201110486532124))) (node (node (node (lf 1630343) (lf 7084369473998944649260) (lf 1630343) (lf 1630343)) (node (lf 62125695672337) (lf 7231817306008113594376) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901717) (lf 7453376415266868084784) (lf 8120901717) (lf 8120901717)) (lf 3359067)) (node (node (lf 12013756563) (lf 963869282344288308) (lf 12013756563) (lf 12013756563)) (node (lf 532521) (lf 1071931485487497224) (lf 532521) (lf 532521)) (lf 131407277777123) (lf 918828891312324652)) (node (node (lf 123708011454609) (lf 6711623738) (lf 123708011454609) (lf 123708011454609)) (node (lf 1630279) (lf 7305766419586253045782) (lf 1630279) (lf 1630279)) (lf 16040911023) (lf 15033491552)) (node (node (lf 3288670217) (lf 9150593984532266614870) (lf 3288670217) (lf 3288670217)) (node (lf 16040714439) (lf 8560262115688654241824) (lf 16040714439) (lf 16040714439)) (lf 3195149) (lf 94569274638376))) (node (node (node (lf 1269899) (lf 8855301941074556616748) (lf 1269899) (lf 1269899)) (node (lf 106114751733905) (lf 7305649318299359805448) (lf 106114751733905) (lf 106114751733905)) (node (lf 12765696389844703002650) (lf 8560181067388035842110) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3309935)) (node (node (lf 118209782145171) (lf 126455917625396) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 7453205258689818394636) (lf 4094074925) (lf 4094074925)) (lf 66527500755045) (lf 918834388602028086)) (node (node (lf 12013887651) (lf 116561118134336) (lf 12013887651) (lf 12013887651)) (node (lf 7047094343) (lf 972859988790345750) (lf 7047094343) (lf 7047094343)) (lf 132507124957360) (lf 7527028272577902870556)) (node (node (lf 1044928033423917192) (lf 9150621011627589025888) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14295916739) (lf 7305766427282834440228) (lf 14295916739) (lf 14295916739)) (lf 3277089) (lf 918826688061063208)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (node (lf 792728653582860428) (lf 91267317497894) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151126) (lf 7969903258232626429990) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424565)) (node (node (lf 1695889) (lf 963869282075623476) (lf 1695889) (lf 1695889)) (node (lf 11363716799950764785700) (lf 792708306576998408) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1585320401457315920) (lf 8560289168072744091736) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473789)) (node (node (lf 1286173) (lf 116560447045686) (lf 1286173) (lf 1286173)) (node (lf 12953567408) (lf 8560262104693537964044) (lf 12953567408) (lf 12953567408)) (lf 136355080093864) (lf 12886007872)) (node (node (lf 810742502000967812) (lf 8855392030659290234956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12175202411205714526218) (lf 6493992592248802672672) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 958549) (lf 918820090991296540))) (node (node (node (lf 11074084997) (lf 9150666016837537234984) (lf 11074084997) (lf 11074084997)) (node (lf 12819243183) (lf 630578719991365640) (lf 12819243183) (lf 12819243183)) (node (lf 5973401685) (lf 909820588586516522) (lf 5973401685) (lf 5973401685)) (lf 3490121)) (node (node (lf 11879456909) (lf 7896125296833490157620) (lf 11879456909) (lf 11879456909)) (node (lf 450613) (lf 8781532959386884407304) (lf 450613) (lf 450613)) (lf 57731139018789) (lf 1080956278874701864)) (node (node (lf 4228112407) (lf 954868679756480570) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8191093041535610290198) (lf 1613893) (lf 1613893)) (lf 1941709) (lf 1035945571099918422)) (node (node (lf 8486322024707295297670) (lf 8486466160781729382484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854107422429315212) (lf 8191210140623480274976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007675) (lf 126454307012636))) (node (node (node (lf 92918464454789) (lf 918828887084318764) (lf 92918464454789) (lf 92918464454789)) (node (lf 91882494649641645491159056) (lf 6051252706886319079432) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 991321) (lf 8191264192615101841456) (lf 991321) (lf 991321)) (lf 3318163)) (node (node (lf 12147990661) (lf 117659824472116) (lf 12147990661) (lf 12147990661)) (node (lf 34638710399003) (lf 5682272791614206427148) (lf 34638710399003) (lf 34638710399003)) (lf 131407277777063) (lf 819754097556504628)) (node (node (lf 123158188531856) (lf 819258) (lf 123158188531856) (lf 123158188531856)) (node (lf 127008023044291) (lf 8191210135125922136086) (lf 127008023044291) (lf 127008023044291)) (lf 62129856913457) (lf 136348770959460)) (node (node (lf 97318121824421) (lf 126458199326806) (lf 97318121824421) (lf 97318121824421)) (node (lf 7583965263) (lf 747687703466000420) (lf 7583965263) (lf 7583965263)) (lf 3244303) (lf 7896017203845363302440))) (node (node (node (lf 42334217805837) (lf 112161729380396) (lf 42334217805837) (lf 42334217805837)) (node (lf 7084346957107568115856) (lf 7010510420318724866056) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14832804045) (lf 972881979022901310) (lf 14832804045) (lf 14832804045)) (lf 3457393)) (node (node (lf 117659959222406) (lf 1116992771199549494) (lf 117659959222406) (lf 117659959222406)) (node (lf 35738356244535) (lf 8560027917512914272268) (lf 35738356244535) (lf 35738356244535)) (lf 7047274537) (lf 963870384875814966)) (node (node (lf 29140078370853) (lf 117660629778496) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047012361) (lf 8560262110191096102934) (lf 7047012361) (lf 7047012361)) (lf 974947) (lf 774704901707366428)) (node (node (lf 10994466657705893576714) (lf 136354475212896) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 963886882651390098) (lf 7305793448880598712356) (lf 963886882651390098) (lf 963886882651390098)) (lf 3227943) (lf 864783493472190504)))) (node (node (node (node (lf 1204363) (lf 117659019165736) (lf 1204363) (lf 1204363)) (node (lf 1062946280693858444) (lf 1103492971191943216) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 7453277332776530870314) (lf 122610110881991) (lf 122610110881991)) (lf 3178809)) (node (node (lf 1695879) (lf 1080962874132086836) (lf 1695879) (lf 1695879)) (node (lf 4228309031) (lf 7231979435594699227144) (lf 4228309031) (lf 4228309031)) (lf 123709890961569) (lf 819740903148535836)) (node (node (lf 1279055281669775372) (lf 1080963973643976758) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 1597507) (lf 8191048005539336503318) (lf 1597507) (lf 1597507)) (lf 16040960203) (lf 112159514902604)) (node (node (lf 88858040197222780681601030) (lf 112156897656908) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 927853687049044106) (lf 7453232291282698944544) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007221) (lf 10469457948))) (node (node (node (lf 1613957) (lf 7527082324569524437036) (lf 1613957) (lf 1613957)) (node (lf 16040452267) (lf 7010438362724686807048) (lf 16040452267) (lf 16040452267)) (node (lf 8120901719) (lf 8781559999676346351658) (lf 8120901719) (lf 8120901719)) (lf 3391829)) (node (node (lf 1812127763) (lf 112162266251316) (lf 1812127763) (lf 1812127763)) (node (lf 450601) (lf 8191246156226359771144) (lf 450601) (lf 450601)) (lf 13134604253569890156580) (lf 11275395112)) (node (node (lf 6509830175) (lf 1116998268757737530) (lf 6509830175) (lf 6509830175)) (node (lf 55531042086981) (lf 7969741119849947774998) (lf 55531042086981) (lf 55531042086981)) (lf 15906480301) (lf 14362435670)) (node (node (lf 3288670247) (lf 123159530176596) (lf 3288670247) (lf 3288670247)) (node (lf 7449747535) (lf 882793493264105504) (lf 7449747535) (lf 7449747535)) (lf 1941725) (lf 774711498777133096))) (node (node (node (lf 92368171745412) (lf 1035922479140782124) (lf 92368171745412) (lf 92368171745412)) (node (lf 132503030849705) (lf 7453205256490795139080) (lf 132503030849705) (lf 132503030849705)) (node (lf 136904298930389) (lf 8560262124484747264048) (lf 136904298930389) (lf 136904298930389)) (lf 3514795)) (node (node (lf 98966516678788) (lf 1008905279289163828) (lf 98966516678788) (lf 98966516678788)) (node (lf 94905178115550791936065562) (lf 7231799293808627335180) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 131407143297191) (lf 963869285364187188)) (node (node (lf 2886000675) (lf 7822338327135587500096) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575395639430) (lf 7453367393773962166294) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1657386792662138928) (lf 16107266160)) (node (node (lf 128104984289447) (lf 131948912345178) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192781) (lf 7969759141945038684196) (lf 62128917192781) (lf 62128917192781)) (lf 3195163) (lf 8486313014205142695976))) (node (node (node (lf 95118293082253) (lf 9150548925446248644652) (lf 95118293082253) (lf 95118293082253)) (node (lf 8855301943827497287824) (lf 747672310303211528) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1826911) (lf 7969885260326791331908) (lf 1826911) (lf 1826911)) (lf 3252619)) (node (node (lf 729111) (lf 8265006136212335362102) (lf 729111) (lf 729111)) (node (lf 106115691372719) (lf 7969759128750899150860) (lf 106115691372719) (lf 106115691372719)) (lf 8121032805) (lf 100064618643510)) (node (node (lf 55528357404677) (lf 123158187999296) (lf 55528357404677) (lf 55528357404677)) (node (lf 7047159877) (lf 6493992588950267789338) (lf 7047159877) (lf 7047159877)) (lf 811091) (lf 9150359765465805717532)) (node (node (lf 783720904639398026) (lf 1117024657037197412) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531287650886656068) (lf 7453277330577507614758) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 3424553) (lf 8855301938875533361192)))) (node (node (node (node (lf 1597587) (lf 8855446054063609479208) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 6051162634893771505672) (lf 4228259887) (lf 4228259887)) (node (lf 122609976533143) (lf 7969849217236121141290) (lf 122609976533143) (lf 122609976533143)) (lf 3440955)) (node (node (lf 3288473613) (lf 7896071253637961613364) (lf 3288473613) (lf 3288473613)) (node (lf 105015642841255) (lf 7969849198544423469064) (lf 105015642841255) (lf 105015642841255)) (lf 1859683) (lf 810740300963545128)) (node (node (lf 14832345229) (lf 1116992771199893558) (lf 14832345229) (lf 14832345229)) (node (lf 14161584323) (lf 720658409120333846) (lf 14161584323) (lf 14161584323)) (lf 16040878251) (lf 1008922873824018516)) (node (node (lf 100617059377319) (lf 1080976068271964236) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535388872717) (lf 7453277327278972731424) (lf 44535388872717) (lf 44535388872717)) (lf 7986798679) (lf 105563585773596))) (node (node (node (lf 581639) (lf 810742497637990444) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 675614716265152520) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 8191210149419573297200) (lf 66526963769429) (lf 66526963769429)) (lf 3539285)) (node (node (lf 1728659) (lf 8486457135990288580660) (lf 1728659) (lf 1728659)) (node (lf 8120705077) (lf 8191264170624869285896) (lf 8120705077) (lf 8120705077)) (lf 57731273252903) (lf 819749699241558060)) (node (node (lf 87046201075363972919820304) (lf 13690830906) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 112163408068740) (lf 8191120063133374562326) (lf 112163408068740) (lf 112163408068740)) (lf 16175194343) (lf 1138778)) (node (node (lf 3288670245) (lf 8855473099850629562452) (lf 3288670245) (lf 3288670245)) (node (lf 13893198023) (lf 8560181050895361425440) (lf 13893198023) (lf 13893198023)) (lf 3416479) (lf 8264916056523206393896))) (node (node (node (lf 221195) (lf 7527136367765052981292) (lf 221195) (lf 221195)) (node (lf 132503030833321) (lf 6125057697579801018376) (lf 132503030833321) (lf 132503030833321)) (node (lf 136354476007638) (lf 7969876249829001691198) (lf 136354476007638) (lf 136354476007638)) (lf 3457381)) (node (node (lf 116560313417860) (lf 1080962874132430900) (lf 116560313417860) (lf 116560313417860)) (node (lf 4094124061) (lf 6272586616372495335436) (lf 4094124061) (lf 4094124061)) (lf 1071984270166769830) (lf 1116991672963498036)) (node (node (lf 15235063971) (lf 7896161332227578953792) (lf 15235063971) (lf 15235063971)) (node (lf 5973270597) (lf 7969885235038023893014) (lf 5973270597) (lf 5973270597)) (lf 132507057856689) (lf 6641584557038233780252)) (node (node (lf 128104447385737) (lf 16107044954) (lf 128104447385737) (lf 128104447385737)) (node (lf 5839167571) (lf 792723699739787300) (lf 5839167571) (lf 5839167571)) (lf 3440925) (lf 7084369471799921393704))) (node (node (node (lf 6346382602072256233604) (lf 9150593961442522431532) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959873587) (lf 7231889363602151653384) (lf 3959873587) (lf 3959873587)) (node (lf 105784551419033653416149022) (lf 8560262135479863541828) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3473785)) (node (node (lf 1261056276323024904) (lf 9150449851752004452406) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 12819284142) (lf 8560081960708442816524) (lf 12819284142) (lf 12819284142)) (lf 7584161833) (lf 1080963975456096310)) (node (node (lf 99517413499043) (lf 8855473088855513284672) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352457) (lf 7453277323980437848090) (lf 5973352457) (lf 5973352457)) (lf 2007267) (lf 7822230220953321111580)) (node (node (lf 33538124898341) (lf 136354877866086) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832836821) (lf 7453340380972290916390) (lf 14832836821) (lf 14832836821)) (lf 3260715) (lf 918826689000734760))))))
set_option maxRecDepth 524288 in
private def p21031 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1994326461b8cca186a2f3c6650bcd17a634285e88b671a4c2d9468f8d2216ca33ac68f0b6515f633a857c99330b44095822505e1303601e8d56981302ac0158050970b011469b44678b5a119a33bc06919c1188e01a8cd8872f01ac1cb408580ca0212041c065010506a602281a8835f01140d741ab808a06aa0d6c045035907de03481f68c0301a46524355808e0d52077c04301dd0166020805881030194040407f80ca01fa076c04301d903ae02180ea880b165420245a78b26169a085c06702150d5e023835686b3011c1ac4353808e0d4a2fdc323198517e60228c9885eb046417a45f38bf207ba20fcc1700be0b441138157083d17be07c8b9a8bd712a401145d98a5e16e22e9c41b18560da4617441f83e617f433b841e8b7703e45b9441f8bde00f414b8d651a1510660998b8b083e10645c2836d17110f3620d8c0906d2303217ac0ad00ca020403f8ca1029503a602180e880eb343c03a424d852e188a082c1fd03f62ba203ac5bb00ea2ffc61d8b81183a2d2408280f3175104160ab805f043a00f40828b0103fa07bc2fe86770bde0a6c6b4410582ae087401e829b036e342c2f786770bfa357c0f7407580ea2dfc5fb8c171686017c09582d1044e055c14e81f3016f17ec342862105e901d610f8d35016e04145be8b3d15ea017c095829d00ea2f4c04380f31735021e0178cb880eb027c01e81530366080c01481970be617ac32786830ba61724302808700ea09341e68c2e820b087c0308157020a35ac58a410582ae018401e821f053a176414e815700c200f410f82d1020a07ca2eccae303fa07bc082cd6d0bf902de10f8bf516f22cd4579806102560b4405b81fd03e2180432785d9020a044468d8b969adb19dc2f78d689ad70b440f985fd0cee17bc01e821f1ac635a60db8d0a9a4f018403281f303e205540fc8d271799352e24a814a86b7011c1ad45bb8b7635a46b18d4b14ea03d459a4d4b9aca352c54680f51685352e1818623167a03d45404623844e00f40958d4b0c46342a6b2c1b71ac935a654d80f51691359e1818c168c4717bc33b86229acb06ec5464d63852e0a6459a45bb949203d458a4005800a16ec2f94d6182b2062a2e8c5d1010d357e0fc861c9327102c4c94d5d8166014e02080529ab700ac65c4d59892a1092305c60b010d355e1118d0a8c631a143184d55816a026a132c2650135354e05a814a9aa302bc6a7c045045a026a6a6c02500e9172e2e58086832306440cc4d4b85a20bc26a4c307049d182e305819a8c4b19943124d47845e0bfa6a2c64f0c01350e20d84e09a83010c20c80ea8c4f04ac02f86269a7f056c109462785e20414313864f0bb117362e6808688cf0f8c23c846699ff011467f4d3d845e0bea69dc6010c9e172269cc065015e082469345bb8c9e16ea69bc22d0351343e0218d0e8b87170c31e4cff845a33fa324c68b0c9119ee33e867a99a3174c04346378d1618da2fcc5f919a2092a69ac02b015632da682c3150c3b02b468245c58b8a187202bc02f00ad34ce1e484869a6300b402b4cdb805e336a697c6770bdd34b634a861c9a2f17ec68b824c9a5702ec08645c78d0a171a683cd07049934a666284b28d1b1a342d94d27806601fa68ec061007a055c68e81ef0bda349634285fa8c17182c2f74d23828a0c52690c333198d014e01680528b9f173c0434d1f8782122a68ec1570331346e0168cb89a3301c412585c71a2f1a14303405b805a02c402d460b8cee173a2dec5bd0c15341603281191a093456184824a9a271a0c2f540518082014202ac03500a9175e34285d69a2308bc18582fa8213019c0844d0f817203a2684c0a51a1134362de85f2832317cc04385bd0ba506260c4800d0321342e0ab81969a13092c683c0870c0a1a0c2e54d05806201fa681c08d05fd3406022823919ff05640d440578082015a67ec045047205640d5466f8aae17062e0866e821b019c0864cfb847a0bea2d4c59508a616a20b2c16302ca1622672c47319c9170e2e1868099f316542dc4cf78206044a67ac5a50b1616fc33c45c58b8a1a1e34385b299e71a24247440d8b3e0d242064cf189221a2632885bf8b7e1a242d94cef82ba008a676c5930b51177e2ef86398cfa18e22eac5c30ba933ae2c985030b4d191e34a864684df02d41374ce9828a1272320c6950c81183e33e860e99cf09b412c809a99cb050403c812099c715fc6534ce1846a07da66fc58f08560f7c1f84cdd8016007c19e4cdb8082077c02b4cd9852202f406b4ca9864632a2149c5970525335e66b8ac106ce2ad266bcccd158a0dac5594cd581ae00740c64cd38bd633463418604999f023c0a54ccd86fa0d9455c4ccb86aa13242c44cc98126025c0114cc78b1a12e4662c5b30cba19f4346415d82ba057c2c44cc3808e0efc1a94cc18162052265fc46b075932f62c18422997702c40a54cb9816232de0208052996b02e406c4cb388d60ec2658c5370b7116ae2c985aa995f16a42894055808202cc0ed8054995b02d413a4cab84621522654c06b077e0e5a653c4730b7132960b081f6994719e432dc68b0cb5328629b8c9f88d616e23cec79d05b20b943ca479d8f3a0b7c49a4c9d87ce0fa40114c9b848a156264cc161046606ba64bc5ad08f20f8c2324c9588620f4c64945a58b1616924ccc3d507b22662649c3490709) (ReplayFast.packedGroup 6 0xd522e3c2810525047608e85b8897f14bc29444bd8462157413942f185e207ca20fc30119320a546878d62877311bc2dc412d8a6a0852083c0d901be02f414941058a920276251852880eb02cc65b40298a82026a001c00317ee2dfc60b8a17007a088c02f8029151a359407c80fd01ea2e7c6268b4305e6343c05c8afb052a3504075809d181a313c20d8d0d025a041c623402997ee04140148d3500e900a65fb8c1702ae017c1118d3515f6346c5cf812301f603cc0888c4d168600a405c8d4117ba03ac6278cdb0836314462384bf07720642082c1b1036a015c5ee407595f602846254003800601d401e821d020a284c5be805f036e107c54080a301fa03d46188b3d1a1e02e414a82a101d6350420d8c33185604b41dc8cd11a1a065c0a9836317a6309c01a840108f701cc1a0441f836e2df402f821d007a346c5cd80a5024603ec0798c31167a02e407580e91a82106c14a8c3318560ee4668860b1a1a12fc0cb8c3502a6336c5e943d787920c7a10fc2a10b11043e2968528820b01d410e806102ae04140fe809f03de17f469781b70be60acc606410580ea043c57181b7043e041407c8d351491087e50682f2821f018403a821d007a043c052812307ae06dc07d80f316162b6405c80e901d6350414a841b161a303410f8b0687af043c03a8d3501f2048c0528061043a00f40db80fb01e62af451e80b901d203ac6a0829508362afc606821f15610f4630d85f08053080401442d384fa0b4a03acb7900ea2fd21e7c31b067904160828b72879b05740c543218b2616e218fc23d0a910bd6064817d0045043e03a81b7020b043c08280750146055c10d82f5063e07f40f781511a8a17241ea8664863f00f403080fd01ea2c2c56c8d0f01720a546a08c0d161a00966978024860f10041a0424f883a19c2087c105014601d410d810f044b018401e80fd01ea2f0458e80b901d203ac6a0829508362f0c6068bbb025a087e6868106821f0414051807502ae0184056821e820b01d40ab821b00c2093c0828ae703fa027c1124105820a027c68d8a2c820b055c10d8061020a043c51641058162189408242f582ae086c0308b09021f07f4112410582ae086c087810505e9093e1278d3514ad0bd60f782b3059f17bc2fe424f9ab6281c179422583de17cc2fe8d2f0566065a087c061021e17cc0fe8ae8843f187408c81f90be60c040a441518436345c0f741078772334203ac10702a201d20f8c6450af905460e481bf1822336c5e64107820e2e5c0a880f914e906e618d834082a3041c5cb80a51a6a2bcc0888309000307f410d80610cfa00042f940718a62084a014c02902aa01c469d81ee821f01840fd81550be5041e68d80b794ea03f407a8c0f166a02e41e680ea80eb071c53a407386420c7c2c44025825a0ed42e7400380ea0a540f8800318762dfc60b822505a204ac0ab80b703e5000e0dc81f100ea0a54012841f183a2e6c155800301f22a02001caf517360c1c5be8111021e2f4c04f812b00be284450a8151049e044418381b7013e087400080030c4e0b3c095805f0336182c2f685f11a26171c2eb85e70c0a01cc083813f043e11ec1eb80fb19e5093e25d80fb1862336c61a84bd097e30dc61583c705e905460db8307043a00f40cb85f11a1a344c2f38cd10c0a04fc1e8821e821f08740d9809f0052080c33e402583e206dc03a81f1083e2df40dc8af5013e3074095805f043a00f414a85ff1ace00946868d1319a2181412783cf185d009660e8af51502359c012809f043a0a540cb815102a62f4c087867d03f200d41528291031d043e08786828bff02c42ff8bd30c4b00bc65b45ff813e087401481530406065c2f68d130b8e1814038824b021e0c04660441f83e208740dc8075052a055c20f8ae303fa17fc0f7441f82ae087420f85ff8bfa34bc0db81968bdf34bc606441f83e607bc16881fd160106e60f88d35037230ec20f8b7e837334d40dc8a810bde284c17942f588360d62179c03105e906e60f88d3500ea17fc0dc8a9b01f22ea20dcc157043a0a5417981b914ae292418382d1193218860f98d250c410bce0ab821d052a30342f685f11a4a18940f982d116e60c1c09382f28d07188c15245ff852a35940ab821d181a17b46928d5f03dd0f461e88c2e83e301d414a8b7917fe2fd45fb82d1044a1a0c57981fd03e217fc312830319311a0e5ff8bf500ea0a5469a8a750d0603e45cb468396f204ac1688119015a08940a48d2706020bc62ff862505e117ce10d85f28cfb017468c4191807a0642305c03d0c1519c60238cca843f087c6a4466989c6335a333c03519a9199602e8d4c8cbb088c68e465786fe3332232c5ad08c912d62c684b4896f163425b4197807a065a0f7c06103dd041e02f810680e30174038438f80c60e3a0ccc03d0331066e01e819a80e7017403943a187ae0e82147c591051d0fde2c783f687eb163c1fa43f38b1e0fca0f9c06103e50b4e2d782d285af16bc16b42d58b5e0b521f8c58f07e107c603081f08973163425c44b18b1a12c2259c58d0965190e33e86428bef19f42fb462b8cfa19722eec68b0bb9172e34185ca8c2b18ac30a45e38c56178a32ac6570ca9191632b86448c7b195c31e462f8cae18ba2f0c6570bc118ce33886328cbf19c432f46638d2a198a314c6290cd1193e32786668c9b)) (q (ReplayFast.packedGroup 6 0x1a430f84b102da085429b83330dd10cf603782b909fa0cf432d866b01220bfc187823f0aad13f6571875688cb14342d3433d80d601a429c85310a4d0ae6271806f15c6169c19e87550dfe0ae4357433d867a13c427e86ac867b138c2d386b309ea1d3a168c06500d2096c0c0820e82270a645e5406f8e160b4403786db19da005c004845701b101be16886db0e0a044c365869d00de11ac2978af480df2ac4048806500ce1c74037873b02062b3c14c82ff15c10b46089875b0e0a2ac4032801b0012178c16886f50d361b6467684290d320cf436387210e721c641f0833107e22b5c31a864708ca0e6c3a4829b180d1b1e55887050bc60b4434d86d90036002434c833d0e2a0b7436487370d8d1c5655887050bc60b4437a869b0db2006c0048ced0d320cf421485af0e2a1cdc38b83e10de11cde1e98331180e0a6c5ac47158e2a0f4c24786510b7e282414d8a0e8e5705c425c46f18b1e176a36cc5a901a60abc36c469b8dea0b442f1870515621cdc2d4869b0126019c39584830de12b5e56b829b15e11cde00b800901b11bd637a85b70b4e024403580690a4e1cdc2ae8afa8e6f024c048806b00d2041237ac2d10b2616e423b85a70dea2ac404980910112006c03482ff061e09cc283854906aa281c2c184270e6d1bd6048855f15f50b4637a82d08e931d2456d839915ad1d261cd839d16b10b4616887048d3311cc57942d1880e178c558809301220bfc24482d08bc7178c2d342d180d2019c34c873f05a2039459f473f969e0a6c60146f58e7e11e43a446f182061a6658b829b16f5178e0488019035216ce28381ae88ab09cc18a42d78bfa2b9a08ac45519d9044e3608113160e0aec34c86f505ae1bc416e858b0b5e040c2d985e30d9e1ba403781148d9f11ac57942d78de211a42ca82dd0b1616bc2d985e3058a1b3c2dc82d705ba16bc296852f0df21bfc37484f11a410b5e08182dd02da0a4c13d82d704020452579c06b00ca006c004852f15e52c2619b84b0960f1b6c15d86f48ddb18f41f8457d8c7a15f2089c6c102260aec37643ad88e60eb2376c2dd0b1616bc34c8b070dda1a3c31e8ae70de12c1e06982c50d9d044e36082dd0b1616bc15d85b30bc61bc4081813b02252c06294852b0a5a152257dc2ff061d1b0615d86c095e70d041d746118cbe1842571c06500d2098c57146db80ca019c579464f8c9e3342350c6a102de05d435646a18d4205c436d4af580d601941d64af388da05140904ae788822b761f083f28c7f0f7c21783f28c2b185431f45d780ca005c00480670bad282e032806900ce2b745ba81fd16ed131e26385888b8b19d42e0855485af16bc034806705ae282c2e24ae38a6a084a337c66f0ce92afe33a865f09611c4638282ef0e212af602a83149563005c07445c38b860fca2edc5db0d192a6e2fe83f0951b162c2d286791503196c2df8573096505861198161035529d60e78d6094af08b40ac81cf0355292640583330ff9059e0b381690b1128f632486510921285e0ac81d3035528561e38358840b08ac102815b03ed284e00f8683193a0362508ca11152606ec5fd4a11839206dc0e38a7a941b0cc419a871a940f14ac29783968f2300d406e469589ae06ba349c069046a026a348cca90d1714bc29240c7818e0432342c03900451a0e252858880f7098429b807b04250d161df83448cfb083413cc0af010509c613c808d04e11996188811b0b71193617088988c8b2264173885c8c4f1e44172892e8c430a6459b461f894212ca30dc4690b71037e234840481b7037c00580da8bbb177432846058a5a16e21a2c32306a90cee19d800f068917fe33a85c10ab117f631e868e8be718dc32d84b10aee0fc22f6c5970b7117ae31c861e8bcb051418845db8c720fca2e9c5970449174613483148b9f178c2d942658302171a129c25304c9172e0a1809a8b7710ec2d244d38a2e16e2246c2630629107e69685da860f098c2b242f184b60c3a112c5310b7104fe03280ad013502de2518522814f00ac04040258a6e0eba001c003004a357454080fd01ea30c459e80b90ba603aa025c037060d0096012804b05e200940018d5d14ae029c55d4025827e00942dd8025027e089405b4419895617aa112c223037603e411242cf803e02f405f835b0267134c2c44025827e02dc0018025170e0b3c0998d3d170104ce16780b5044600f4030814f037603f414b8c0d1712343424a8b8b076a04cc66842cf844600f4030830b170206ec07e80f5052e2e2458a8c0d017234346a080eb171610641da8cd0804b000c05b813f1a2202d420f8223007a01840a782cf18d206ec07e80f518d62d2424a80251a1d0b3e0dd82ce883f088c0ab803d00c2107c63481bb01fa03d46358b490172343c6a08025852a31b40128c0c88ff11bc67c413f816e0bc42f68a49027e295a0f9c4710b7104fe091822302ae00f40308abb01f603cc55e8a3d0172350407480eb157e0a5420383b5091a173466885cb0ba2349468685e50c9a07cc606847f058e040c09f42cf84460b3a178c003016e088c0ab8d1b149217cc69e822302ae2a6c2e782d102560a5c16382f08be70c2c54d841f85a2188420f45f1864e17be1928588816f02dc2f6cd5d0005179e23583a68baf03742388120859f055c16745cf82ae2a6c167c2d1052e0b3c0f945c9878e) (q (ReplayFast.packedGroup 6 0x15c454d4c4f8086011415449b789f633d239bc44d136d1cc6398843d089a1cdc4d847318e62110c62747318e6226b2627c42b138d31362ce85991249312e07582aa988f235423c88ce98771f2c17187b2986f02bc1394c3588be10122ebc089029e175a619c14f024130c615e82c5055e23fa617c32d00452f0e2258bc2985b0f94229840498570f1c1a94c298a0e16aa613c17505ce331a5c7c24502722e3a60bc13b19e1192e1f28c168c87190c3254c1d81d2109a3dfc17502e61efa60bc453084115e63078579051d30462538588981f00c4057807e96f70b145bd4bfb8b062fea583cb071155300e1e9848e97ff328c2d24bfb834a13821b5c37d06ee0dac63a43078a6a0c1a376c6ed0cc12fde21e833507e12fd616488aa979b0cdc2f94bcb88d6126229dc0b30a752ed65da86608f8f05cc3e34bc3827a1a2254dc58f15352f062c78bc10d1d15ee2bd828e978318f431f426b84d2159212bc26b04ae026a0c8c32903212eee28485a6976f0bac4224033806602025dac63d07ed2ea623084208bfb17f41fb47a787be176a216c42d0f4d208e28084ed10452e7e2cd859d12292e6e15d8888972f04ec3cd4af3828a2bca5c5c2db12712e2615e8986970f096c10b4b8187d6008a5bfc01f001e03725bec56f0b492dee16488a496f30b6c174879696ef0fd45bac63d0cc12dce27d85a48af715ec1f94b698c7a0fd25b0c3d90d112d563358554969f052c18a4b49866a12e2334c3ed0b11195e334865696870fb40738426967f0f0c2b24b3d8b4a166c4674b35866a337a598c35309c12c7e2148cec8f270b6c1748792912f1e1416f8896961b19e42d2488b961a222c16f877a963b0f642ff4b1784c60c3a58ac2db05d20b843c64b0d85ca0b643bc4b07856a222201fc21b007d2bce23686c685eb061417a40a5814a3452167c3c7059d000604f80008e2b0b7c67b453b845a14ea36cc36f0db11c4e389871495e316543564ae189ca187a34ac23b0d291ce626587388c03114c37c42338466180256dcc2d18520d8c5414ad78a0a0d52567c3c9046e026a34ec1450d392b0e22b8cec94b3141c2d34a4389c6169a518c3330961285e2c284dc940f281c2924a0f8b0e0aa23ccc1cf19fd065e0a981b5032d189e31382d905be1e62506c59f0b3627fa504c4f309d613ec4f946f386d21c9a334c6070cd1195e3038ac50cae2b2a303c6070de526d627f84fb104d269e19989a68eaf270419b89a4844f054c1138196814f02ac053415b82b6062a3aac4a700451d3626685c88e970f0424347438a5e12a41c985228e8305640d747398afe160c0eb8165045a06aa39bc42f086a1cc621d89b480b302cc02c472180861c841b1836916b11cbe1ae8ac28e5b194424946898d12124a393c72706ea0dec641472798ea0e0463c472394a629641ae8a548e43010c0208a390e3f0d7451f46d986ce1b6238ec587084d1c661b5837715451c5638a8c77070631e238ac37906f6321a389c36306de0db463f460786da0da41b78c8a8bd317a4303470595720d7c556439d95760e7451746fb941a1c4c19987228deb2ed41b48bb68de71bcc1bf8381190d1bce640838319051b661b08aa68d57160c21246a98b2e329a353c175097118a637a86f2832b128425840158022001c00a860301ba33b436c809708a6122437d804106d20d742008aaa802b33b436c8047008600540ca836906ea03d42008b54832b33b400a86d9008e0114020819514e61004382419599da005422985a70db206541e983d90d4e1aa437e86e70a1214cc23785ed0c511aa607286a88d4f1cc428485030d4d1aa66768453012e010c020848914850656023804300821bcc39680e5056e28ec35483490a0e1d0a00ac5a70086010400a80070e2a1c641a081950de61c7c38e8740832b005400386d906820654021804107b21c8428486a30d4a1c7435547218086010439386fd0e9a1c7619a829b147106562c981950a060adc37ac3d90df906560d88015000e0d0428686f5032a0adc045804300820f4c19a86e7147214cc0798ca70296294a37ac6f50d491c6636c8375002a001c1a080f5008e010c38bc36916a91c5636c804500861c541ba80f50dfe2cc238ac0450082011c53986ff0e0b0d7453846ff802a001c1a046fb808e010c0208ab701ea2d820cac6f7032a1d2a37cc04700860f9421246f58e4a065437546a78d4e1bbc0ca872e8813011c02180411592290c2048ab68dd303dc51846d98db2025c24346d98082010c5b480f5158518a631482af056e1a7a314c6a305821b32301c045008617d614082a88b9b1bac19a86f6881b010c020840d147e03cc52c440d81f203d458f41f18b3e07c4206405983c2016229dc1d500a200340d4432b883603aa124ccc906a9091e251852a8483134450b41ef82ca06a201dc03b026233420ccc3eb03230cac2c44063817a003414180d6807f00fc260806302ae07bc0c881990cba17d412386290a7507be12081ef0c06349431485cd049214ea120c2430482193c29d46c98b2e32c2363cd2b02411ace02180eb002e026a357c5990b491ab61f285888d3b11b424d469b866613dc2584699887a13cc323c3350be5178e2db8557824200c404144fd81f203f4249433d8a6e01f4109409d80d601a404e42b98d7601bc15c82b70df61be419e84a100ca) (ReplayFast.packedGroup 6 0x13742c282a494c3288c530820314f937960798a549bc70604108473982c21ce42924de189c217ec291472d8d321cb26efc19303c5328e65184b49bbb068c28548d789c2142a43ecae300dd20f6270850e90371eb40b9876a8fa71f4c46b817110791efe3df887d02de206a6edc4a1157d19a628984da8be711bc6db407780ee085a0f9c59503e506a627085e9053e16220b1c2391a0206a40b182928bd308e40f7421b8b2a0aa46b78af101d507062c68cc482f317cc58641558cd2008a013c0a30436055401381fb0382092c2f481789bb316dc09040ab8b6e084a015c02b0155375e23484511bab00dc2024bdd89462f726e9c53f016d27364e6842f1381374611c81a89b9f068c0f2482f8a1216aa27fc4ff104e13cc41744ff89fe13e44fb474f8e9e1b2c0ba86de9b9b026c00c81a89b9703cc07c80fb148137262ca861a9627006c19f4adf82ce07da16ac1fd0436092a13fc1670ced049e0938b1280c309fc16a405f80c2017c56f4b25852e2c925fec29b17f9371e2988d5e9b8b02cc116827681830304075435b877e0c8c1ad47ab8f5625dc09d879e8f5704f409c87aa891f0ef41db848e9b8734d40f14dc18a6a08426dfc479092136f6252834f09b936ee2c68a8d0ade15b46944db98b0e108a341c5970d0536de29783209b470a5c6d183d187a20b326dac1a3055536ce25184da9b632cfc2a085229b5f17e40f24dad80722bda6d5c5af02760b7c344416983ee05a42914da98c6e18b21dcc53307712db615786ee8e7b1cf400a40978e7a025a204c3d90819025e04b801508bd025e39e80151b521cf404b84890e8e010c204843501ea2db26d4c6d7058a1cca233c10308cd369e13e82db05a92ff614c8bfc9b4b0d8c63e4b39861607a258ac299052e2ce2445c5850551170e2d78cf4844f170c2d241538a6a098c2b1400582a6001411345b5962a222a179c5b505e52f762968bdc804b01f40124a13817203aa1d5c02114250ea61d585b70751368e14b82269503097c0c081ea84c31634540425184c2094404d4da1806e337406c4d9f8272177a2ddc59b0b7536760c082928bbf0f841f985df0e29366e2928d998466138257ec06700ca2bf26cbc06500d60eba6bac713155235d45654d9581ce10946bc8422987b039c15446699ac619a2618c70d057a1b7a055c0ab01052c1e0a285d086070c0c61e830917590ab61568c31160d364e2c282a69b23050418a4d8f824202ec3c84d8d806e03726c5c289021935de6bb89869a8b0fac1964a0d941a35126c3c2cb0fbf0aec3ef4bd7824203245eb468385021a0a60cc5431b1615924a5c5ad0b5e252a5f0c487084d2f7629f852497af019c0114bd38466136a574cae917ba07f45e94afd811230ca57bc06b1b0d2bb65768c1915fa08045f04aed95da07ec1018af695db2bb40fe8bd69b1708ac11885249b1308ac0fb4887856e0b044434421890e10826c3c31d0045341e1628d069b0b0b7416d88449b0708f417f4d81813207da6bfc263042d0b4e16d82d29afb0ca41cb4d7b847206aa6bcc3c506a935de4aa82ef125531261408588988b2a3c6228363189135d61b08ab48acf17242b3493985ba0b8c49c4d739ac616226b8c31b1acd35be15480c5818a16226b6c08d05f535ae294854303ed35a606480229acf0a0c14280229ac70a1c6b14d65882a16226b1c289004525961e984928e7b1d1c39e84790e6910de21b896497eb0fb414485888e6f032c011443d887a110c39b43ad80fa0eb25d1c58705492e265fa8ba317112fd64c382c511552e8e15f8bf4887b271421e89ee974331342d24a6d87aa324a181c303060a2e82508c2bd0fb923fe47f830306122eba47fcc3f060a2e8a3fcc7f905660b1c3f147f991fe0adc3fc41c99422072c0e481bd14d9357e23683209ab702f405f85889aaf0a24152402588e600926a6c0bb024125b61e9896c9a9301dc0904d458b32273a4b6c331087a31ea4b2c96d12c910de223843699ef33dc4b349b3888e10ec4d949b1888a26c268cc9c3085e27424b6c42f12d9257e00b8d18886f10dc4af49b1887226c25cdc48b09312d661628b9a8e2f2d6438b8a3899d311b46744d4181d2109269dc46d0b710bf604682fc9a6f07a431281e493fb13a44fe481187be2042695c2bb11e5349e4c282bf11d5349667c829283330fac0cc832c9a430aec47e4d1d82ea221268cc00901b9345e047848a9a2b16243aac4a50ea9344660880229a1b00e419f8d0b8042062a683c2cb0fb933fe15788ec97132e244764cf982fa061401142b18fba0ac43f24cf7857e2312156c8ed130e0ab44954ce186a213821d8c5330761336e1f58682815302a42a882211a0d23d616488f48f8f05d43e34cd988a616aa66bc977057a236a65cc4f9009a32e43954c978c5e19823e3c7c7108928f623c813d086a28f464b4cd583a6169a668c0351ac130b62388c2c9997332c4be4ccd857a22f2665c2bd11c5330e15e88d48b67078c2d981ea96ab03ac1544971857a25c2321c3350d3201341ec8cc08b430f64279869916a9103e07285a107c611e42338643081d3306316838a99731984317838a90172584163880a996301cc19f4ca58be20d6a650cb750971326621483f298db108c21283c5090d31ae11d81ee98d3023c244466f87d61622122c2450cdd19ce32a867298a3)))) (q (q (ReplayFast.packedGroup 6 0x15a337c4250d56161c0aa43098b1a163c4dd41558cde0552182c30506122d022a7c74914122b641cf8b64825f2f245df84c1173104ae46c8b951299049e2d78954824b04945498551158904962a6854f151d048e0918129024a04bc5b84123824e048c0958b18824f049c588498d80d22b3a3cbc98d066a26723c5c78b0f2d2bae5ea8aeb03fa2f7a089c29b02251dbe16d876e9adf0eec66fc7dd02e205cc422491385461c52486c90d085e111c489490d921210ec4864c8d858a2112629cc8d0a9e314a218c337176a2c22215c58509b50e162158cdf1b520e121f1c4e9094228c20f8c43107c611e40f8416b895605aa448c5ad0b5e22426b5cd63004612ac578469b89ee1a6a589c009162516f627b87f2807716f401d479f82f6060c011478b8f161e7a454c3e501bd1e2e177878a912f27ac22089c28fab1f5444b47d98fb21fdc16088a88fb30b1c15e87d892f30b244bc461587ee18545ca47d5858e0af43ea4897914a0b043f9489396f625ec15e88e08f2b225c16d82e90f291e4e17482df111d1e0e3c987830f260b7c4494d5185b616fa1dcc5950771290e1b38a4285ab027c16a4cef8a5a36c2062c399018923de2bf88f698eb01946a841d583aa37122f3c5330bcd31261318dc0941b168c5064c318a6a35fa040c1190101017e2968dd280bb017402f4c1987ca375a1d5c01b075530461448d6e8f8f14b46b540a9876e02a21ddc28b0f8d00fe1dd803e9807165c6244b7d8a5a3062369c6d3186126c622789b0956b0a1c608482389ee208a4adc03519dd1276235849c86db2ad44ad836d06ca0d7c5534ab5956a2df41bc837115652df663a837f15452ad655a8c7691ef161447b4179866e10fc0bc469b8b161a3467a862b0ade1a6a329c44918061944329865b0cf62df434d4df18cb6162c34d85730b7d325664b8c949bdf14d40f94d9184ce36426f5c59909ce33d259dc53504c62cec6bf4dbf9a222cd26b8c53703e534fe172868c998b163427484a1198a28c2688cb7509613206175868c8987128427484c2956b2ad46404611896618445ca4cf38b2635f42c44b278a52148c11b8548935b112c222843913592b4e237840495a31004593420384062b445694c2f884a02e46a04bff806e100466e80dc972b09f416d828e84730a9c154823902c92dfe0f18715847206ba2eec7150bba36fa5abc4570b552cee0c4818d0a6a34fa535c30514a506f60de8a6a931f0cd4199898e954b03442008c2e8f1b10c423c8cf28ee31e343b882d90edd1e3617182dd0f1929260238d708bfb163c2fe439b954e0e6c5524a098e922d5a401ca091492200a593c03716fe0d02101c06d15a22c9c1018b3a972317c41a9400d801a007406c4b2d811a0522078ca65172203c45964a49866229225c0c0cf01921d52572c03708f5282619a8a4884032e345728201172927f63468573096127de05f8b80933714c4190468385021a0c68845cf85be173a040c0ad0062020247bc5f106ad08ae04c82310456281a479c52d0a6209d21d0c8fd11ee0e8447941c587b20f544cd41bd837a07124f8ca0913ee13dc27689f093ef28244fe89f694d707140dd81b514d527f650489fc97172e2c27b8bfe88fb00840fb82370e85104600e800b0315038e21a80e308fa104264fc533193d378e29a82630ad100a62a180289b9700d42e34db385020a4c153818701ce008a6cfc5710ada176a590c4a5069e136257fc537042d29d614085c7061e0a9401a8a7495f311a424e4aef803e003c06b41fb96422bfc57781fb15f1356623c89d299a7333c2444c358b0e0a9a55ac95b06ea2ad260dc4a30a152f960eb830e8dd3372c3744bd988e230d25e8c25b06292e2e27b84b8875b14dc1d64b29847a026a4c9c46313252c865908c1b04022f92590c20303fa2f620d5c0470136006c1aa416582ca06aa1d9c3450a450e3e266850a84df08bc185826e863313542c440c587660c641c740c38186031258dc0410166026a342c0730d092c56669819a836706cc0fd865c932f007c074498b9ab2109a4adc95b15520da463d495b86ba0d8c5604959852624f601a80d88f431e844cb898b12b2367c49e464d92b60b64326495b971622aa44dc89b058a0af44ad489b91360b2445a4ad58a6a097c6f14a5b93022544177892492fb24844be82ef129d217620985888e8321a442582ef10b906b63a081ac8dd31ba452d80f516411ba607e86e895a32b4410081fb15a92b4656881fd16511d063a081ea89af135c50a4a5f81f203d458d47578eae27ca0e5c53f1b6507160e28bd10396297a0e2c1c3038a29ea39fcb150e7d1da63b4813d02761d923b4c7f102721da25e2c90f12860bbc4b34945928a2454177896e94870da41ae8aac8e8b2dac0798bc48da30dcc64046c3812202240f38deb03d11af636186d105ba1af2087c06b00d2043a361c2db05ce1b0a096c06500d204b2369c2c9058a1b4a394c75109ee290a2e7c5cf0e291b9616486e48e1b03ac15342d78e121d142d6870d15fa0b6423887290b1e0b5a6f6c06500d201c26f5c18104e937a6298809c994f14dc65342d185a201ba123c06b00d2091a531c58509b11c9e0d181e886df138c1b7872694c329845318a1f03f62892531c1fd0402298a580c093012201ac0348b009bcf0f9422884249487290c3ad4a7d8346) (ReplayFast.packedGroup 6 0x153e53080f504050e762a780f5002300441ce8399073e28b237dcacb01ea2dba37cc277041d01d60f3807503c91bde6ee81ea800f001c4c6466f800e19ba0aac00702a91bbe0038d6a8dd7001c4ad46e7800e1e7a12bc00704ad1b860038aa48dbb001c6d946d7800e27da366c0070ea91afe0038d148d6f001c5c04683800e1a0a014c00700511a1600386848d63001c6d646a5800e2ca2351c0071ae51a7e0038dcc84a3001c1284697800e2bda349c00717ad19ce00387368c53001c6b34611800e358a301c00719f10eae00383aa8c03001c6aa45eb800e1a4a129c00704a504fe003813e8b97001c2e542f5800e0bd22eac00719cd026e003809a8047001c01145c1800e327223bc45919d910662cb8604881b05d4308440989e20cdc204840682f30cdc0bc84098ade15c437684b0880f2f3458643fd85da369a1f9c4a31b3501860818add0bd601821eecc9919d90e6e0c0825b03d6346c18a40c382360c5204bc589012b001c20c408b800e3492023c4930ce6326a022c33915a5010e00380cf1ad1010652980f3142628e200ac0c301d5004e25185311b3214aa008c39b1451001e0038703008a004c00884090c0633b422b81071a92351c2f240118e06004404a8603002a0bfc1884015808a00440098293002a11dc38e8ced011618a422c4011808a004400380970c020372009c04507fa004c08a873480271024203840d008a011c0218747002a11dc2ea84e300821bfc2e0842707ba1bdc00986970df61a8c1f980f30d3d1a8e02286eb0e4a0adc52c86a48d3f10340b6863b0c6e197c32884b912ca1c6a34bc40900220104003804501b219fe2398db68027004c20387030baa025425d850d03ba2bea009c011081201040038703008a03640098bbb03162dc45ea462981a6052a2eac5a7008910261fe84070812011430085d488132db436b4407808a33b43018b470ba90ff60228ced080e011422b83fd0083034c045814b00810ff62038045168e0ff2203c409080e1702204c6ff08121c0c0088007028a03622eac007002203722e6c363180d170639e8044881b2c7c02243fd99da0112089ca4501f22c8a07fc113164a2caa022c3fd0e0610343ac80ff008a010c16282bb00820c2c15580d30d99010602180410dd21004204440d808e010462c80ff0eb21c0c0a28011000e037430186ff159e0aec2e64409959e011c020840d0dee0d741ba8de481ff0ff4381869f04d2010c0208011000e03fc2e087530baa0364374845108121d1a2e0c69f0e06170407f860307fa09a402180410022001c06c85d50dd2114415d86288bab03fc008800701b20f9404580470086262c0a545c1800e004406b40ff800e004406b860301fd102e07a80f314b903fe351899d0022001c06c869f0e060ff412d8269047e0aec34b86bf0dde1bf421d85d508160bac021804101fe03e450089b688171a7c381804105761bbc21d83fd04b61afc175858b008e03d40798a551406102c67885c10e8d1756351808b0296170615d86ef08760ff4381869f04d21bf44ce823f09f62dcc33f85c10ab20f5421286e681ff2dcc35886810baa03fa358c047008613ec5b9867f0b8215641b486f708022d7a351c011000e036438183fd008e011402187330e02039421c86a306161ac435b8297166e2c4459946b78d62010c3878b1116991ac60228043008229bc51a46a381ca010c02086e908021bda34fc6dd0d621a7c15d86030d45089e2b68575044d1a7e36e869f0d611096297846b0bd90ff636e86b718d61b841fe84510df10ff61fe87030dc2348c003801118d6035c399842508021bdc07286030e011bde023804300821c8438b8b6516b910963998c6b0082109402380430c061c040728b5f14820da45b34425885210e437c873287fb113c63586e108d21c0c0088007169e05b41fe869d0932035c31184510bda313c15d899d0dee2e2c199852f0dcd0ff63708b4f02da31ac38180470086010400880071a46035c18a849506da0cbc1fe8603084a267415d8b8b0ded2d3e022804103c51a7e162869e8dc31d646358b4f058a1b825a7c70301162d3a314c62908192d3e0698b4e9a931c0c00880071a9131ae3818011000e31ac6a4cd2301b131ae023804118b31bfc5dec46106d929be14b8a6e8dbb0b2c5de82c10c061b725dec2b717792f56003801317aa290c0c54c479a8e0c4238ec04700861c725efc5330bd92f56003801303192f2618586e8977b0b2c3804b9986c62ef25b8c11b09192c461b1840116212d961ba8a3a9623011c02180410e2d2bfe19a84a11b7d2b6603e8afe8f4f163c3d3470395b21c0a387c047008a010c58847038e060acc3874b4788ae180404b4b1197fa2d1a537c04500860104537829b146d2b6604a804500860bec1554acf8086010455cca5f14722a4e0798a52948714d42f64a0989422ed425a49b5894213942584843828235223bac77505d2210a4cec59b0b3a1bba415c5b7046d13be41584ef09f227ca415c82709d220aa379c6f3158a369464148d78b0a161c26e8c6b14c514a60e988d6846f148c294823715bd1f4e04c82fe8de71bcc5218ab88f7f1efc3e9454d8a9a154c62c494d89e6254a3a4cc4711b51b46058831489ff13fc27b89b50a0220921b0c3610da11aae63f8c8706ba322a0e8cc8519120d9c647405783a2)) (q (ReplayFast.packedGroup 6 0x29e40e38bf8852f102c14d82971699102e3108c008227102c08945cd8b9a28aa658cdcb001a062a650cd0b068132763cc8d01061d326e2c2802d14812dbe5e380f316dd326618d86569923007c00780d898d72b2c63f83751915316660586fa98a702340a54c4f85362dba55ec0871579302e077828117013016140899c972317c46648b9095070d041b74a6794ce29a41ae8a64945728ac53b4a4b944e200c5254a738bd21f4c5984a4b81ea1c5a517c291163d28ae538835d14e528a622c84970b71289e0dd85cd8b9a0dd41b48c048b9b17346054a23945228bc1ae8a2a944329dc5258c4f150528765108a27143a09345114bfd83d21c5418746f386ae0dbe1b786f295770d041b64ab381ea2d7438b429998a60a641ae8bfd14750a6638b8299152d2a4e549871693272acc55d8a4b132628fa50fca1f14421e8c5134c5395b6292c53b8c4f849a2a725aec37506c62d725bfcb7f061d2b3601b881596be0d0216acadb188a0b5451747058e261c1221cc439102904960928acc9877035465b4c3581aa1874390807e938f112c21c89c695a70fa45698339019a2f5e21b808a8a9b15346488c570aa2322a22ac09908a927b6187871d062911560478ccf08a9018e3cc8b8500c60a4a4efc9df13d92f562e3817d169d2f2e1ec858d1b552ede2c2832c972f0f4c4d449df9ab2277a5c0c293006a32d25b9c4d505512db616f806096cf0cd46508b3496cb00dc0258b5f803e03625a7c5a70502372c2e3818b03a6267254dc58f0cea197c19a84b10aee2a6a5a3c3d91b550e161ea8384966f311c18a4b3383a6132c6bd4b0b89ca25ae2508430870b0cc41a483848bcf2f2c68f85e68f1b16642cd896a8ad715ac67a439987320e7c58542538cf219ec32d878c825b0194044809104ee084a03bc12d04a601dc04d4b2b88c2350257bc46114dd27f616c82e30f6d05ce17481730ec9213e16c82e3109d24b642f82dd125921661f2845110b125d60c088238a6a097c2fc479b845a06ba2fcc211042e17e46e140498092377a21fc79b02722e5c4ba4179887e05e2277c82309dd194e27b8652939b0b7457b43098b160c224c6c11b07fe036a370c3f90dc11e362c689fc8b9f16bc2e7403d8b5a1e32002c03d000915ae2b58d9e8d07165c34149598502256239cc1d70e711ea64c689cc8f4706d46d1479b8f3604f43d4442d885a10fc21987a2925f00dc083485190a2218416e892e90a30b8c16c88508f1f257417282d90f1d262619a8333120603944c448f58b0a23d43144acf9a6a085a49dc59701aa32c2499c335120524c619a833312751afe2cb83e51832033435f490d81220bea47ac34f09c1176e14081a30552165c0738cdb0c05167657884a7894a129c3aa443785061d5215ac437056a24322b8c58b0b7e19e42d285710b3a176c47a43e98b0e0fa43dcc3e701151d8e567876305d61eda170cc3b05ce0b843dc48a584b607aa2a6c54d18a51de60a2846d1a9909e6499893105b62292104c20904f11db65db876d05ba1de246bc13b0925232e07786e889cf139c52d48658b02235a0d6c1ad03d1215e43282e305b2215a42ac85511952a9615d82c3154a139c16182bb059223ea57dcafb0eca0b8c3ae4b2996520ba4173875c96531d7c17587b28c8b36143224b2585ea2252537c587050a350244ac293019e18a241fca6f112a0b7441f4b1f852624f6208893c96232b540c0825f1b5d00ce0198210945b2bbc2de49358a6e11fa36ccd1709350dbe1b786d915460dcc559486793b211e44e547df85921f7a42cc5bd069e30ba3c2c78505b20b8c42c478590ce0b7449a47758eea28b41758784961b15d41f84afb85d60b943dc4af785d60b9c3bc4acf85be0b743ae485585b20b8c42a4abf811a068469b4aa5859223e248ec2bb123929be16d82e710a92976047827494a708c40f44a419ab6036251cc585047128d61f68d94945b0a2c17387749407096c69147a58b5e250a216c42d0f4900ce0198212935f295c18748a7858a229a4c6c447087626ba499c2d905c22252465c86305ba24c2432c86505ba24ca426cb75096d0afe15f88ca8e8f0b2c3a347718ee2263416f82eb109913b6010800f03150b0e16184f709d91f2616288e68f3f002c0414165986a0592280c3e5084d13b627689f482d305a429344fb8f920b9c16d87b68587138c27d85010f3e378c50182c30e52138c2cb82810b8e372c2088cd10d9a0aa426d84dd12b604ca501c79f09f614042718de305860a042e38cd1133928065ee853f0396054c1194749858a1d223e4c7c905ba1eca4fbc08f090d0b0e27b82c2936f16542e086a2858720a416188e28757003c1d5499d94260aa23aac0d50ea9263617287708a031e7c16485009153160c26a84268b7b306445445018a0216f2454c33f1151256e2c1841d09b91e7e27d898d12b6068c271879e931b138c1348dcf0e4e021c2e8495b89ee2dea3cfc281054a35b469e8d3689f713dc27d475992b20034073866e89f713ec4fc4755819a008a3a9c26706191d1e16487f28e7b0b14464473798222d5239ac6d70b111cce1f586be8e4b051c390c26706291c76681814a893311a424c471b88a222a224cc45109311c3e12d8dc3170d1b2623586c88e0715142a3809a8e03163455f440f8206103a37fc26704aa026a37ec08f0291) (q (ReplayFast.packedGroup 6 0x4406f817d030a0b443aa801f07d212ec07781dd03a606040d883010b2e117c23485ed0e4a30d418a830f1a960a44381810917220cb428d82ff00ba086438b85cd05362acc511872f007604c41da80a10c15054e06f81b100220c0414585a314b2054c2e3829319da03bc16885870b0a0a0c1ff87551266266c19081d71b12065c111c5fb0fcd065e19687170b9a145c559829b14ce088c1e8819682a7004406f8181030a05f42f4806f025317043aa84a90b2e0c7a06fc0110b2e054c2e382930b0e161406f852d0c0a372403183ff080633b4094850f092904a6296853f1bc1037e00881530526161c2e380ef077a169c27f80df0802018c0de84390df5037e0a983bd0b4e13fc1498587002204a406f82988253054c2e3812900de0ef42d38293050616142c3845f00c60dbc2fd83fb142a0d646c0852a87f7136c59b81470e0504a60a983bd0b4e13fc00885970a62186c0948298877b144c0088293050616142c385c70b2e33b4031845708020ffc4cd83210a1a01bc3aa83bd0bf6133429581f704fe314c18843bd8b0a161c0adc32d0a2e13820a9c0110b2e0ef43028403077a00442968dc90b2e18141fd8607107a14fc5ee80d502a6056a303c3ff0b550fee1de80110b2e18144d780d5019a0fec303850f02b62f72303c52d1b922b8c30386830a1d26be00883bd0a5a372467585e90c0e13b41ab836d0b2e1c7e1ff86048c0f123438e8b16877b00441de871f138e26bc0378a010072100468684ff082213b40ad8425012a287411a8606935f004438f89c7140200e44d746078c0e2b2a500c4010b55271e38f8011077a03bc50084ff144201bc20884ed01aa056c04a89c69443165c298861b025208d437d4a018e3e169a4e3ca1d06dd1c7e28983bd0e3e00442868c9d094633b422b84ed08aa2cc459b871d061e02d425e471f802214c4289832107fe33b21dec0111b9617a4289871f077a26be00884010b2e14c40bf861b09fe0f2c11a833f15960c6c303471f802217a4289871f077920f622f84948e3f0a046e580110b2e14c40bf861b025212542518de9075626da2f4c59719da0ffc1fc815d13362d3a2adc55b1079018e2cb80630bd20c3a38bc71716ba1c7a43bc1a318090ef66688c0485ab33f44d7403b94462b1c54782d5147e0ef404f803a909334e468247e18a26074c6024777873a1f82207c8791092216c43f8877081e1dda4c9c723152603cc38fc71f14751c56044809104e518862e681b7144e2a2c622835d1511146650986fa898317ec1b74439889e10e224ac5ab09de0a62094c12908bd0f2e201833915ea1d5218fc2910b110a666358235889e271a094c3ff064100462cb80110252326c1494129957a004201fc6770d4a14aa008c597002200fc2e882990a5a1ff40c28a29102a15a42828565142a0db201fc29900220c7c01f85c7001a07ac499850a807f00440c2881500220c7c0c28129007e0db2094cb5f06ad00fe0088181053211745ea830f0c42165c14c845d062a00440c08185061e28a422c8425010a05f424a8bd50e2a0b443928c0b0b9a0f2c11a823d02122acc260851915661cbc2e6839d0006264c01f835d120a0a6c51d403f8e2e2a8c5238aaf14fe04a401f43cb8b2e0f2c28cc51914810f2e2cb809b07961454520431f8532004452c845d063e24bc0f581e309a20db24b6c531170d0c7e00881850946165c52042998022302c0d88301051609a412d825512da171c006892f052616141428d89020e003c0188a1d144206bc0f3850b0b4633b422c8425063e042c2e68ab314ce280414c87a3120a2a5a510ca5908ba0db250ec5fb185614aa4b6c01104d2077450e845d136225b44f88c5892db00444b682d103ba073c13384a30e06136a50ec01103ba169a500ca21143a0e7c5238a7f14e2093454b431f9b121f4c18f8a0692db00440ee81cf1816169c155845d179124f60d0809b0fa60c3a499ca5916fd1ffe2fd84cd0a551a5e19d8697097d1f9e50a852a802334c400842cf933226a44e1896d13d5004600887e7059e169c4d8845d125e041c5008d75001e0d5a3f3c011059e1f9c3fec5c705260c3c2c287fc8fcf1f9c00680110a5a098c53c8ced1b121ffa3f3c2cf001a0044296848d062a0a4c2ae8d890fcd1ff65be82fe859f1ff4008852d0b2e00d406c8017003e2a1c2b282cf0052051c22c8aba8ffb1ff400847ff97ba143a3fec48d12791f9e2c2852480231f9c0088cf08fcf144c008ccaf001a171c2cb8ced0b4e0a4c22c85870b0a041c004800f0a1a004424b814713361c0c1898a730bf60c3c3b3cd890a550c4e27081a9170a0c3a008ccaf0b4e24bc28681070062003c6768459084a0a4c2c285870852302c00685c70b2e0c4418982ed14e613342a283970b9a292c5338011036a1f9c3f087ff0ece2db43fe472f95561cbc55b490592662412657ccaf0b4e33c64d8845d09fe3162658c5250a4e01ac04a4caf8a26165c6578cb108b2125c4cd8a2e996333c46588b3699e3165c0c3850d1553128c520438198fe31ec1c08aa886272e146e8831299cf00dc5204bf9806e0d0254ac33b06d92a466c18306950f098c49e4a7988ba116424b832094570a4c1418b7e944b00d41e64223844608a454346218fa60d62260ca89151e2a2c54a8a25073e13043cb440b881606dc0dd8a908817) (ReplayFast.packedGroup 6 0x11841bb84cd0d21135e2998d330ac911d66268b8a886f0f4421b800900360b4443e8513150510de00883d108ea0a4c01a800d086d11d657b8010886f1b5c23a43d18632004423783d1086e108c1fd83450a2e00441fd834508de2f7c06a80cd09ae0d54124817f08a9135e237833909ad145e2378423052600dc26bc52f074d108e211806e886f0f4418c846f17be00441f2859705a203341fd84370dd60a442f8443785260a0c2858bfd04aa135a1fdc34f086d0f4618c846f17be0f441fd8511094f195c200836e87f711bc5ef801107ca165c1fd815d0a26219457880d5094e062c211c53715e90fee1fd829287a30c642378bdf07a20b4456984010a160dba1e8c31905a22b4c200801107ca10dc253839306590c660088597073e171c6e58281063216a42d38a4117020aa40e984cb05a90c66008839f0502372c2e383d10b2e145c2f88423063218846bc846114822e0465e462180220f441cf85c71b96145c211831908370a042cb8a4117022dca18cc2810b2e17c41f280cd02ba1bac1248b130a260c64154841b06ed108e14080110b2e17c46e585c702fa181c1248d79019a0fb405c84610845145e28b83d10a26136a28bc39f07a2181c28b460b96720a92303c2810022068c154837f17010e7e59b871d0c0e0c3a01fc5a3007e130402682b7143e0e7c54b8a710f462992260c4c1038606ec5e7403f8b46200c01f8c5d17e21e8c603439f873e2412303cd53166d0a6e2e687170c420a6c3bb45f58b4e12f405a8b368bd31184083800f1af2343c21145698a16135a28bc50b09b70dbc1168656849b2a1453d8a4d049a2a8226bc29303ce0a0c0d74437894e10dc57844c786760dba260ca69036a29da24ac293037a0a0c5c243d387060f4a23ac461185d0ed6230843d076910e60be84218a162ff2201c0f501410fee289886487a713b41aa43d18022165c1e885a919d62eec1e9828112b22e041f6823887a70f4c131806f0baa1f4c667831087a70f440088bbb0b520f4c1878a91163d0f4e14887fc87a300441e8826904c60f4c2e383e985020fa458f43ef8502165c230875887d3165c1f28a2487ab1b3427043d387a20f4c23a85ed0676157c1e543d387a20044131825904d2165c1f283d3199e0c44512819687a70f44136826300de096404d4037806e29221e8c3150022052c04483d108c227b46e5828115e2033404a43d1861e0c540a58089199e314c008859713da171c6e58281048232d407382a307ca086c37583270841090615481590cde1b5c12085f10632159a1e7c0d3079711841bb43b58a260ed2116c4011b4107be11681ee87070264047827286fb132442e43798cae0f3c1bbc37904320e0c1bb837d154d0d8e6ba87130e321c1201dc3cb00760d8c1ba8c628797317454b836918b502860508a44877b128c39a43b5867608621bfc4a315e1009e530837f06ea0da46218c25004e2fba1bfca61188a2b6c0138aea80c31ef43dd875d0f6a1d8c03087b686f308641bf837906e22b121bfcaad06fe31f21c0c52d0ad10826227844510e500fe01f83d307b2201201fc81f07aa2002008c03f0022033c68d8d310e4232da0cbc5c705fd00fe00881970cfe00fa063c5e51a8e348a01fc011019e065c01f8d2308da051406382090d8d031e69181450526357c33e80c71bb100fe008803f01a611620cbc197007f33b401f437b99320d02190c79b03d500fe008803f053311cc29785ec807f00440eb803e82132b2c07c8bc6807f004406989b10432042400885130a1621dc1688b25053207740c08315061e05041b684a5004217ec1a6803e85330424285851300220b4459284a500420db42fd84cd09a2078c12d876684330e0410c837306ea2b2a10ccac106f6322a0ebc0d30675065e00880d308b9042620c801108e211b422c80110212046c2e841098212004423885970192033c08d848d09da062c1f7815c8213171c00880ef02361ba206fc53f07e502865b5837516b500ee54c835d15390046008803b187634c413386d0807700442cb80df007614b430282691b9215a413585090a0a285422f840306d900ee06f80110076028401b81970b8e0a4c1688a490211065e05080df002205f40cb8b130a5e0f2a0cbc0df00760044050817d0eaa0c6c084c4010cad028606f803b0142004408485c7052607ac0f382d10b0e0a0c12a8755032e06ba084c03b01be00440c2817d0212075c5fe821900361bca10cc0cd0502165c1f4809683af037c01d810903d205f405080110e4e2afc16883e90eaa065e26081318946165c19684d715be14aa084c03b0982037c1338255039e05f401d80a10022042416883e90eaa12a419681311b12088a098c4a9065a0d3404d4109819a03ac2fa40a18302229201dc0df007600dc08481310b8e0a4c1688a490a16065c0f1830f062a028438e41978a16306c0eb82670e0613820a9c91f0f12246c4938bcb11dd04c601d80df0302004408487e105a205f43aa831d07d2142c0ee8c1b0b2e0a44263852b0cee0c3a084c03b00221004676403b81be00440a98c1b00760a4c2c3850b021210142db836d0bf6133405b410985260a0c2e382d10eaa161c22f83ff0bda14c405081e31b121ffc0ad40a18e4a075c49e403b82a6306c06f80110b2e06140be87e10a160b443aa801f00760a445c8836c8077))))) (q (q (q (ReplayFast.packedGroup 6 0x854148837d00c502860308011024a034c01b8597194e0cec2d381ab0142008400f800f07d61434366834f062635141e18b3702821a94128830e824b0184092800900360b44069851306820f3a0d5c89502fe010a092c037014201842cb8ca701a60ed2050c06100222c940c0825b0736008400f83eb01a6049201bc0a1006e018418a811b083100de03080cf01a600dc2d3846100df0dec1bb403780c200dc06780c90526028403780110b2e02d4676830f02c60bd4375850d193a104c6c183d482c70fac2548588816b165c289850b0e662c9201bc2850b0e01bc0308011016a058c2d38b2b006e0f3a0b1c0a100de018400881ab0a1a0c54187814102c61f4c35280cf11e906ae05a8283050a161c0508011052204920acc58717c1049649981e31656134428540a180c2028405a815904d2033c65081250b4e0f3a092c0a100de056413484ed00c20494021815f016a033c65080110b2e157c332830b1a1e1ba42cb885d00c5056603780a1016a1e6403080110b2e049406480cf02b2062c650815f032e33b42d38d6510ba14341ea84bd0282018a0cbc513079d056603080cf019200442cb8b2503ba1ccc2d3843d08c227c468786fa824b0a4405040b581a60182050c06f00c200442cb80d30526225406485870142096413680b506960d3c0d540bb86660cd443540b5965617542d387d30abe1992050c0610526161c06780c900de225406980110b2e02842d380b503de14342fa88f4816b0184149801100de034c44a80c90142296412a8267016a0d2c0d540b585260044037826704aa0a0c6c485850b0e343c04d842707820f2429540a18b0e10f42308b2b006e0d3c28582188103343c4c540618372004403085c71b96020418a80b50142165c64f8281017625645c08b1f003e0fb4154898b03a6068c2b340bb88a21c6c03985bc816b0a042cb86c904ca02d44ac8b8107da262c20d8238816b24ec38d40a180c2171c00882810372020405a82a902b221241878315028e0bdc6e581150b2e33440e981a313e202ec4ac8ae5002e0fb404d898b084a0f1c65480a1032e03d4092419781420e7407a899f131e2ab205dc5970e3603346f38073049102d600885c70502165c0738b8107ca1c6c0ae8685084a2c4a040c01100c20a040dc80b50616020453a871b0d9224ea05ac061037200441e880818502372c2e3859712b229045c080170552073c52b88a9086e120412840618102018418782ff047a14b42b2408183720184008826904c601bc62385d5090212642408d0f0b2e2c7c6dc84970c09018e559899280c306e4008811500c202043648181193a144c27f80bb0392343c031833b0169018e22880630cad02ee00881b9022a018404081810a26061c36485970416186c62385ed092e0de2040c1b9010201bc0308011052200d405d859703162c7c0af86ac817700d418a8d0f002204540be86d7073e1082040c08100c20a4403781b9002204542898b1f0d7e0f4c253408180de01846a381dd04aa06e439281b1006a1e6400881150602343c04d84810932036400f80bb068208141b7835113e2100c1264061837201843648197062a02040dec531042d065e0dc80610d92065c0088115037a0c2c1e8851309fe0cec24a8803177203e455641bd83720a4c18885870022343c4c580610d92165c0cb8585022a144c27f849500c6339c05ac80316b603d4556406388a21c6c18d85bc80c3065c14982830b0e06e4008811500de02d4187831500c60bb433b8d0f0c3a262c01b871b0a2613fc0de81fb0412018205ac0b506162cda05ac2930b2e065c2c381ef070601bc2c281b9002204541888d0f016a262c139803704621c6c520800f0cd20d520cbc1b90022065c16882930b0e0c545158d0f073f13544c54197873e09540cb43d188a22be21cfc255052606e439282d10b0e004408a83111a1e262c04d83510ad106e60088597037216a42d3839f0b8e372c140800d14822e046c98b3305510c6600d834107dd06e60dc85c707a205fc18c826500220a046e58597087211ec1f786d707d22e0411c43ef80ca14421f4c41b07dd027604e83bc87a300440dc85c707d20f440dc83190872004414085971b9611ec2e3817d1092144426b81548a2301ac1d444d78952160c04a84611b2910e60dc80110502372c18c846f15e203342978af501290f460dc831907a20ee4211843785022c7a211c2810ba214140d1860a87a306e41408dcb0b8e00442cb86071ac2062c28982a912b62ad21e5c0ad075106e6008831903720f2c1e884611a1e108c01a859709ae32f452044238526135c6dc43cb879606e41318269063210dc1e88c0f084600d41a28ca10751108e1e5843700220f4433e43cb8372098c037843700220d442ea41b9886e0f4428b842308721444341803503720f2a21cc4391455108e18c85170c4201a4032806f0156108a310c011086e145c1e884d50cde00d40dc862109ab165c3688035052205f439a84c909aa07a2368c1eb09a2078a28bc31907a210dc3798517068a1a0c69c80350da11bce004806500d61b460dc83a88d07004433ec2930b0e17a228bc43707a200442cb85170cde00d41488a2f02fe0ef2337c293006e188628983ca8a2f0f442cb825504b6303c28b829315ca07741e54517863210dc1e885970b0e161401b8adf0752) (ReplayFast.packedGroup 6 0x401b882f00a900de5dd8460800300040c28037010a00145c0852f02fa2054001859701320174614818501b202fc00f80a9185e018204cc0d9017e007c297814d08b20ef4054842713ee189403140858c5211f40dc403780aa2eec01b4061935a061440a806080ff2d340798bac80c330a41b6805303be31a40e880610d5500de02a8ced00020614002817d102a165c22c8d0f00fe18a401183bd1ab6127c0018185010a05b40a682f90132014c0ef808f06aa00dc06f80e501c210fa072cbab06ce2e9a070c4f309d2248c159897e81bf296c274897c81331dc4214814d00c60d541a28099011e09d40d6894b09c602f41ce87a0817b163469440a986aa17241a2809902d101fe0c28b5e80ab00040c28005102a000c230805d0a5a01fc5af843d08c2053417c80550a0a2f74251853f17a50156374805503be015c2b38303052e1aac47c84e911f501fe2cb8b810172161c2c2862901da29bc191823680bb000c0a68001000a061402e843d08c2165c55489f10a162dba02ecb81132e18a2013c52d0f8e148a002c00102fa061409440018006053414980bd0b0e0a0c0008107005a00145dd846111962eec083802d165617a43688d8917b900160008107005a000c0a6800501de116437440058002041c016800f00060a4c14185850b0e02f4002808d011e07dc0748c6d090e281c23084270a921a5428381e6800b03a46368461000a026413a85b2800b121c04d842704561b441aa400185260a0c3aa80d50b0a161c0018597000214b411b8395072632a406f802704ae001404685431876149411981e2800b02144a582f903ee06bc03a850908be0012013c5970526161c2c2852d046e32a438f8a6e80030a4c05e82830eaa042c06a8587004e023404781f701d2121c0dc807f01aa02140fb800312960be40a680010dd22c6c67680058ee2053411a8aed0606217c207869b10c500060fb80d5010a017400182f9029a048c3aa848712960c5c0d8842908be100400081af0a920d640848063071a2c6c07280a90f161d040028b8f01fe2402054c0e101e6080c5a08b5316960c1436280a881c32e745d98551175500163b8814d14b625f43a0820301e605dc2c68201053a00146628b6101c22652072c9df0e7e23f448c8917147a2442000c08500060be40a681b10a0e01d4098838d0bf6018c0ea800102a6277c0728be917da0d9c5f34153965e03cc5c9400185f2053400080e50222054c279843e82a72e742a98baa82232d440798bb081cb25f43a084f303f500064a582f913be03945c18b03175e308461f88ff02220002072c77105f2274c4be87410b1a07ec101867511fe12bc0728633074101fe2c2850106460d3c2a4852a804f035403f8c3b05260a0c3aa85850b0e02f4001814d0b2e009c104815308523504524832310561012104cc3b05260a0c2c28003029a03bc374845f0802296403181ef86b23604111415381aa0a4c141800302a60d3c2d481c882a70a4c537845302a60acc4c340279876035414982830b460724013845f11950726285832100e9009e0018c3b05260a0c3aa82f90b0a161c2cb828b07f629bc1ff84010b720cb40ad851b034209d401d87410592009a0dcc585023618a20cbc5ad0b5e251a030c06113bd058e1df852a82ab2c040aa4125895232c4664854882370e4c25f4109895214aa063c9c10882279a062c9b915ba275a061c337138502864ed8add1381018603080a109ca219a050c9dd08f2273a030c9e909ca279201fc9ef13c211e44ea40378e8a00440798bbf06ba2ee2008cb5b06ba2d8a001c0031a360c546ae80038022018401b8003028a1b6c2368d230bca0bdc36380af007d000e03080370006028406485c701a60a046e5859708f6030c00c801b03162eec211846104920db2061c003006e00441408dcb0b8e165c0618ced1776358451284150551030e01b8011000629d46e5828100c2034c2cb847b0b8e10f423080c3018a358451282a912b613bc0848c15159631fc08d81bb17be200a062c03705ee00441408dcb0b8e165c2e88269084605f430589130481030e0088037000601841408dcb0b8e165c062818b1ac22894287815f055210742ad8bfb0bda157406140c580c200dc06984611b960a042cb847b164a01be2f8836c800700dc03080d30502372c2cb800304ca11ec03781970b4e37a4286406f806e372c140801100c2034c2cb800308f6099406481ab19b617c428685a7018d000e01b801100c2034c1408dcb0b8e0a541808597051611ec0928067003201a400d806b0126062c0d8806f0b46169c0e981630006173416686190c2e18c46898c0d15b6031453f8369184901be23d8093003611841b6806f02c7074c12782a8824b00dc6e5828100220184069859708f603242e38125144a35842c182a91aca107467680c6824b00dc140801100c2165c0b18b24818f118405a8362806f01840638036807f026c240869c806f018401b803f01432dc4521403f806e01840088597024a034c67685a7194e0cec050806900ca01ac044809101260b4415c8ab10d3e00fc107829b05220df201fc12500c200dc2cb8ca701a602840dc82d10112024c048869f00ca0c04145830b007e082c332403f867600fa0dcc03701420b4415c801100c2165c0928ca715620194034806701a60cec2d38ced1bb2)) (q (ReplayFast.packedGroup 6 0x2a946268ba119ea19e442a8851179a04c2074c395003e03a40ac405f81a6142c2308112806f0c7425484d901a613840ec8bbc804f000c000803703aa009c2398afd164a0c6c0124027800200dc0ea8003004e2c9457e806901220f1c2db810500be0d52013c001006e075401083270222017c4ba8026822300dc010869502220f1c2cb8a59033232ac02985f10522078a088c1d7006e008434a800f0222060403a411183ae000401b80d300421a54192800f0b2e118421e807506f200ac4cb8111052204ca0ebc38f006d07560358323164907466328c6f06ce31ca012c52f08e6365c01281c9964a04a6254812388fa046a01bc001053200040948123105e034c01b41c192fa2f1452d894507be12840a9c84d07e1048e09485a70002075c09485070332014c091800102a60db20ccc08d011e15220a9c59701a611640a9829302fa06140648125160206645924125812a147c28a80910249054e2c38585065a2c045924129825206040a9800100ba034c54a4129800600040a982f9025106f625480268253034c2cb843d06760db40a4805305260234064858715be03a409441af85ae1cea0d6c1ad0476294a0d6c54914ba06b20a9c00101a61182097c97d1aee2f1419a84748247048c2908ad503020f0c0978cab0a6217e2097ca59024600040358b25063a0604069846100ba0db2091c00100d62c9418e80d300060be4290812301de11640974131909e24b2091c5970a3a00040358b25024604c20a4c36d03be044a098c31d0331048e000806b164a048c53780ef0a420c74069800305f204be4d6812980060db40898d351a3607840ec81df06060a5c5768846824734cc00080d30246116206fc2f903f61d0463880df18cd048e000806b164a0ca400f8c1c8227048c1b5811318fa0d9463c41238d560d8463d836718ed044e1b8835f190504464f8833b0d56322c63f8c15068a0e6462789048217078429d842a81cb25f46bb8bc5020e13dc19a83f70c7618f432f86810b4a15bc25840b3816603944dd41079aee110c5e240ff83d61e6c0f340f58b1a1a343158cc70c3e269a072c331066a2682059c333066a264204cc9d50f4e2712027c2270ad5012e2c18b010b8100c66118c4103fa2c12008c97d09ce35da000c003000200c40298d351a36013c17e80110096041c0c081df0132127419d40998b56343c07a80e5089e35da025c0010062346c57c80118062014c0278099020e060401880530006013c04c810700ae077c04782fd1a6a02340598d1b0002343c085811514b2324402583810021037e1ae8c6080230d642a480ff01be296c3a2812f01e60042085c42901eb343c07a88150a5e32ca07ac7710676048c072c0e502220dcc5a280f31749026601880530002346c22884690db101561b7832d0d9a142a018c031000602240a48ab10dd200c400d80930012005c001808902920364000845106a6100455880628063000c08580550132060408380311a1e1ba437e8b2d0c0206f2070c28501d102660858c9100aa00045fc8099022a30a4648835717f20db204cc0030216324402a837706da038437e8d0f15ae0262070c05501c10266001861d165a165c2858cad099204c408940558216000c000859701ea0604083803100aa2cb424b81bd0b72097447940558852000c17c800100aa045452c85a701de1b24271809912fa296c0a984a10c4e10c43c7405580aa000c00086c9085204a417c8d0f013104a64be8d7709ee04a43ce862708121e3a094c571044e2f1207ac129021606bc5b28001092e165c2ec80f48263061452040f58006000452c86fd022a0d64687877105f200ec38b897d14b6037c4c480f5026228140e041b986aa02020d7c0010252125c2cb85d9000204a40858597092e181419d800308ba1bf417c861d1a1e2cb43b884290b2e32b4091811300760a4420984d50be219c40d641298b2e0004094817788d61762094c1290002296408a80ef00061dc408582f90132054e4be8a5b01be04c44a581c08263128425883e3066a24c448182ef12ad04a60858d0f0852000c3b882f90132048e4a5897d1aee13dc2b8410b8216000423485d28217042c00084690006165c06680d502621014091833f063604a437e8153173503f617c8d7701fa2d3407a8a9e82a711a408a885909b6181428540fd81ee03f451b41318b0e1ee2094c10b01c1048e19c8bd68217000422b845108d2033406a83f90802042c2cb861d00062cb407780950c0a32b418f811385f207ac0f1850b0466134401d874115662982085c00108d21064066810b05220fe406a8597012d042e000829308ae035414181c90c521144077840108d2018c1a6848b093500060018001011224340298ab1029a0264388870a81ff0444072836706e6316a072cb4b01e62eaa030c8f503b22c82002c08d035d0006001814d000236740c085310b0a017402a8005020e24bc007803100c2038668786e880c3000c0a684611a1e018452c83a9068a018a030c46100c60184283874d0765018617c811300c2026604c80f901e628da04ccb1901ea2942030c97d09e6263c52f8a6b130901560c088230a0a2a02002c0011b3a161c14187550302017400182850b0a14c40a6800500aa03b4374405d80a634d405981bc80ab30bc191834b069e2c9a002c0010a620ffc2f64001800a) (q (ReplayFast.packedGroup 6 0x26c422e851881db30545878c3918ae027c0ab81fd02a103a666e83430d6206f2072c1cf03a6158a059c94b0165038604a81230045037e2e38000816b243458080eb1b25020e227808280bf16bc2ba893f00be250a059c58b19ea16643d7895113ba260409c85ce814303540918755033a021628580748107000414080030526020c0d182a9054a284c48685da800b0a04149817d019e032403f852f0d9e0014091804281070004140829302da0b0c001808310aa065c67a859912f1020e041856f0ada166442b80bc8107169454686790cb61e1442a8ae110ad02065c082a880ff000c2398afd039101ce297847e80c31c8c37a83751731017e19b8b7716110176171824480af27544e2842f0f62261c172809880ab1004566403b91ee088a01bc9df191d00c616780b318f5009e50a8560804b0d140548021037900462558005812a04940348cb080030004013846d0b2e1814002400f96de03dc07d8b22800b000c17c8031004e0004002829302da05f40c280c901a6003c6af81150a5e0cec0088025164a33241aa808900a600ea012c00305f2000400280d3004e003c1498d5f0a5e0cec08a803102fa367425481ef02da0044236806106de14bc19d808280232f144be833502b1003e000800501a60324149818502fa000c01880270b2e00440128b2519921b3c652800f006d009606982930612000c0b68d9d0b2e01cc0c880251296015c44280df0d1e19d431e865f13f601543d48ae11a3101560408ae1014100de285807e8023000400280c9052606140be8031004e11b40088b251992019c0328b010242160c0dc40118002001414981850192006c00180d302da367417c8031016a27c401b80110e860cec63080b3089e0442008c107025d00161488004801f35dc0088bc512fa26cc6268407059234aa002c055000200c42c28b01164a003c141827b004e11b400180d3000a371c04281ef00ba017c030c0531a361b6202fc33b05f200ea02ec94b00bd0016002800080af0ad40884055852200040138115000b00c42c28b01164a003c141850b01fe01d40028052806f00c400180368063000c0138a5900aa000417c805d1b3a034c0308057164a01a4032808901221ca4367827501c235dc01886ca81c31ca4032806905f2038401886c081c32e7c3948711178a25f44d984070e0d037e16e82e3126d020609889c30f4e274203fc2f9136211740e84057894a01742cb85ef094a0184000805d01a6032402a8d9d052606140be8a5900fe015c26f854703ee1174040407f894a0184000805d01a60324149818502fa367403f80df04661a5c1b140df83d2081434b814880ff00040698a5900aa1172030c00100ba034c02a829301de000c17c8a5903be074c4d8845d052e03f403086e51649018600d8001004e017402a829301de077c52c80d308ba1ba40a18597030a03240be8b910e061d0c54a405d80c20a0c01380010006017459280d3052201fc0488089048e37a434a827503c901fe3948093012202240358065001201a453181051bd21b3c479834301bd0176007801b050a015407680610506009c52c80010006034c148805d069a26c422e80750d2a06842e5807f02161ba202ec06114c6285c11d82910002034c007801b050a01541418585004e29642a285cb00b901fe17c830305f22dbc03f8d7712fa13c4690405d81da1174374805d0466020634b811280c30154000850700c22c9400480890126034c029835308ba2aea030c055000201840ea84d1099a0a4414185851bc2042429881f71b12023402986d080c3000c28385850002034c03084e103b21d0c0ad4061899e000428384e300aa12ec013800303620a1407680d3052211b42cb85d912960be422e89b106120cec07480e50a42300460f8c6518be2d345f5865d06ba02cc4c481ff036617fc48e4055804e0004069846d0006165c02a8d9d052605f40c280c900c20384592810d00ca0224048812104ea02040c08d36810302042c184dd0d9e015c26340e180360ef2030c00100aa0a4c0c2817d004e034c001806100360d0407084cd048d038608a81df01c101862cb83bc80ab000401380550506000c0308b250332022402986c303031a5412340618002009c02a8061001e006c0428393075901861a78b2101a611b42cb833b09a603a202ac055000201841238b2480c3015400180270002034c00d800f069e01843a1811502b70cec070c2f9030101560138001099a133c0cc800f00360454142858701a6165c0ad80e113161aa40868dd91a6a0e941d1805483330a0c2c3846d164a00240328ab113161a4a0adc33b0b0a161c236815b0b710606072803a806f066402981ac804f00040018037164a01a40048017004e2bf42db8cb0806f070401b80270a5a12a40c085231b3a2c441918a62838300dc01381c10301075e49c88848303003c00f80210a5a060465841c18a0a25d20c0cd890ac900de0138743006d020e0ef803a806f0004013803703aa0c9c001800f003e00840414159978a251421781c08267077c1b640e98b0e2eda01bc00f003e00840138001000612a401b80838a4604242db853103ee0234041810d1865017e4be8bc514b625142c684a107be167c2be863e806f00dc67685970322000406980e908b100de18e8027000200dc02f413193060b644a941119296) (ReplayFast.packedGroup 6 0x11bc08d83390726081c1d741c9800203fe16280fe81fb00043ca81c916f203f20e4c783085a10cc3c940ed8592072203cc01d050e03b2003c52f197e148c25f8079000d075629781f2835f01f42978b8708e606bc6c741d1808a19ca0e7c68d0af202f208cc119075106be0a0825b067a07d404d8391075904de09b81ae839716bc6a8412f825a04bc0864159894205620d9c8db03660f6446b40058b1a16fc130889102ea00120e0c5ad1031051e5718307162e12342a081470d4905e62278dba80af14146f14049838201245bd80570b8e01242da81c10092168c0bc889a83930b14451417980ae113c16181788383171c02b41b989461a8a02bc04900ae01242d180010559012e66f8dba8093012402585c71a0d012e024804b032106860ba85af0179012602480010209012602481a10002113416288da8367112446d41a183422de40d080010f0e0b7c44c41af844234220d0c4f7058a06820d6c1751b75068600088b702f31a6c2b685a51be219e207fc8db118a05e445b40fd8002231420488b681cb0eec6dd4049835a171c6838049035a168c05380e481df051c3a940e5858a03940d682c30b8e162c07e81af0b7619ec07740fd835a171c07282c311c622dc46781a10b7503960d685c7020a06b42e381b9009206cc3ba80fd01fe102407241b3835a171c0dc82c3058a113c02788c4809306b42e380491a0d03de165843b0f9d039616280f6809306b416185c704d206f40728049020b0b144714049858a113c50688b7119e055447383330692196433084a10cc618bc2628049070d03960d682c30b8e06cc0de81b90246041416288bd01ca22c2082c2c312960b1408288c5116e25ac4734105820a111c66288ac814f096c05386f703c5029e053896c837b09a42828dce8373114451641b395c61c940148306835f20ec175878081df03bc3c3405f8ae6017a0d6c00316b1068619982528333012c5ac419185960ac20c2c0011a61060600f8a34823712a408d404587ce01120bec5290a25056e06586e082b316b40f8415789e62bfa009c013016d055645b83e311cd0546579820d1a7502b62468b17199e02b42f541498b2a14c430d40e588860cc4072414381ce0fb463641398592229a072c58b01ca19e42d2856d18a1039631b80e48267166c2cc82bf0f1904c62c18a38825f1e7c579412d828a11b42ab4125859613ea091c76d139a0ba43b741138e6a008c2c3834f084d044624483c90ac904261f28dd50211042e60c83e508a204265778d9501ad041e35787c8820b111c45f40ff888e03f607e82e905ce1dca07ec83905d61dfa07bc77d05d60ba441b40ef8b623204174884481d3059c13f8d890619039658685be81bf000416482cb0ff5012e001804a81ab06945aa40b580d22bf42db812c813b14c404e40b39aca0aa2045c06900ca022404886f8810700042cb83cc8103128c6f0407f8ff2015e1648d8680970b2c00087de80570f844084011852605fc3aa40058b5a16bc429400180020a0400281a300220a94001890d000a0a042cb81a30552336c073808a8023001443b8000800b0014008802b01060454000826500fd00ae06f8001005603dc002402b800a16a4008c0050022000414085c701920422008c001009600ac008404b81fe0012015c005000233b422b81068023001422c808101de16aa002c0110002099402b802b0106012c002405781060044001800104ca171c06780c902fa03a2008c0110056037c0008281010614cc0018b8101020a9c67d80e4809702cc2e3402b81aa033400082810056165c3ad804a802300041408083000614bc02b80110102067c06f818501b202e4050c2fb054d00461408af1019a03540084057800600ac050812700ad0286041852f0002099400180cd01aa02d400880e902fa0282046c44b168d020e07e802b0006165c082808300020a042e3808d019e03240be81d302aa02542d381ae80630cec21e84610061020e08280fd0056000c2cb80d308da0454302800104ca171c0eb816d0105041607e8003020a042c00082650b8e033c064817d016a025419d845903de0522085c10501fa00ac001859708da181400082650502171c064816d0212075c041c94b010504262d381d316a9041606980fc81030004140808081fb03f4000810501be3354046404b812a012a082c00101fa0414083c0f70b8d041600080fd01ff0a040668b5519aa037a07ec00300560004132877113f6030e4a589ab198a27fa041c3090cea197c4fd80830eae2b8406140f785022e0466a82a88097086c2c4819d0095030e06189a881071a3c33a863d0cbe12dc2bb84a107ea2702015c02b04ca0002015c0830056141400081a3039503be0e985c681db06745aa402b81be020c000802b016702340e981cf070100ae01580df030a05f4000800301660334074c0b501c102ce01580df030a020c00082c30502168c001859708f611742f3807f029a2e04007814d03be1ba2015c02b0002034c16180030ee2113c059402b8002037c07b802b011b06140be82810006165c0aa82a9054a12a4073890d0c0500ae04180df02fa03dc00082c30a96168c0d880ef1362117407481e91a6e00ac04680ec81d3168c04180df02fa0614074845d0a5a009409940ef83ba076c07740ed83ee03b207bc0df03a6073c1c0808281df)))) (q (q (ReplayFast.packedGroup 6 0x21cc4a084a109ca0682072c33b10e226fc0728c2681ef163407b868f0d1a18f43158bf70aee13cc25841098bfa15cc2ba815281f712842c684b11bb619842ba8b6881ef15cc2ba8bf709e63442072c1c5143102962c686750d1a197c31c80e5136a0292072c3f7138502961fb89c0813f2fbc5f8836914cd021e0aa833302ea21ba03ac3330f2d013e093800e809726645cb89ea809309f40ac40458b1a19d432f861f01822392007c045001e163433a865f008a187c024833310d901162c680451bb6220a024c175095a28c445a40458b1a309c6ed88e4801f0ccc4d24005801e00140048019008a062c2e38005001e011416181110d421af40bc4045800a000409c4005813e000c0248045000a027c2148ce90b1a0b1407d84470efe22ec2e7888c8093341c022800f05860124162804a8093011404f80050b46348c6748d9104aa026c34e848108b9011604f8005001e1654234804f085233a403a81890092011404383e5183206e40844087858a03da03ac005013e013c2148ce90b1a021c16280fb08761e0446385cf111d013e68382c5000a027c00782c30b1a013c0438123119e039444c404f858633a42288b3d129619e432285be800b027c001844f0009012e4628123009d001600282c5001e0b0c05285ad0586003c32280ac800b113c002800f05860b2c03a8b29009501d6161800f000a027c162858d0f0e235409185ad1b7616fc6f5816d0ca2239c0de81b311d50016227800f05860014092804a800b003c64682c300ea235446d85ad013e003c2c68645000a36ec6f5862d0cd605b447380d1034606f44758b6107b2032c07c83890aaa0d1c29c83d482230b1416587b281ff068c15440e58b36170a06fc175018316340e7404b81ca012a056ca9b1189029643d807511a9027e06f81d8810f306406b828901ce0aa40d1810a80eb0b9c0d640578c6e0fda01bc64710c100ce1a48bf2805f1c0c345400f801e000c06f800f9a0e14c400781d904b6348c056400f83b2044468381d9029200cc02b82c3001e00bc29b80fe805f003c6e78727005e07e401b8075034606c425d83010586168c14a873108b6286c62b8c15043a066c69786090496029404f8bc7023a2c3a007cdcf0e4e003c0448624801f11c46e78727005e068c16185a31a6e01d4043845f1086030400741498066076402b8d0703ba1c9a019c1d90222341c019805703d614c4567411184b6341a019c1d91a0e096c01981d9022214dc01b81af0a6e00dc0c1817b0b2a1704065811b0dd504462988033058607cc0e4403383b2199c12d803301b500de0348065042500ce49a86670a6200cc1618037039100ce0348089006500de02b81d9006e0c540c1817b010e07a418785950b720a8c4c68110806f015c0ec83151bc6314c667854919a60b0c2d1844f08be153401b4133866a2032088c18118da0fac0114075834636f403a8611187a1b9a083c281002e243438640bf8502165c4ac8b81017e0aa415384cf09a2132c0d440ed85020a4c0bf8c9117021b7467e82a880af015c00180df00af015c68340a38502165c5c08959055202fc265858880ef0064004818c80af000402b8077014614140ed8b070216036a051c07700ae00042d1850b03b6096c69180a30a6e02b66e480da81470bc417b825b1a461c9400085a3014e04e40c181a3013612041a88b430e060f5203bc05703b6096c051807701da31246188ad9015903b628280010b460ee423081810f2101de0ed80a3162e0bdc246853504b603b40248c3100ee044408e40ed8146141402b81db0b46041c2308181162e0bdc571853505861b9c1f580ed1b22026c1a58ba91a6609aa076c16d0b4610f400080ec820f028c0838def0091041e0ed80a300ae0f942ca8b1715c6141429a82c302da060c08380e70542025a083c3e5000231b421481f301db041c6dd867916f2196c0aa40a383b6015c00082c30b46142c0d180ed01fe14dc0eb870f0306028c07386e707d60d3c5d48d3307a9028e0bd850b03460aa44458581014503b60ed85a30a1604cc00080ed02730b14371413383460522076c05703b60f942d1850b04b6060c07680e70d9a165410f830e81db05ec2ca850b03460aa444580a38512142c0c186e702260d3c699817c8103184461e407d89fa0e2a02bc05703be015c051807d0a6e00042d1845f0102096c5c3833d02f6060c03481d1035d02062278057014614dc00082c301da35c467b83350102141412f813302722b642d284a102da328a040c0010b46142c69381a30b4214e404040a380ae028c0efca0303b5028e00082c3014603fa088c57f19dd028e02b8def00ae028c2d1844f00020b0c28581a31426283c5ec832f022219e432d84b902da0526298870e82230b1459e40a38b46000444d80ed0e92194a02bc0a300ad03f6237853703461c3c22f8af5008a068c0c186111339028e000893501b5015e0ed85a3052a01240e981df022212ec02b80a3136203f439285311bd21c0c04040fd809205b416180fc8147000412d8301036207e40a485a3089e117c3a4848518263154564821d01462c5412541118092077c0ed82c30b46142c088814703910446246853504b600040a485a3089e117c0888ccf0e920d646428ac906d232220eeccbb062903f607e8dba83b700040ecc5a31711075e00483188237) (q (ReplayFast.packedGroup 6 0x546a985a700b20c4400e801f099a0154031403d805e128c6768593007a0204043c287034a02ca040c03d0b2633b401784a3001e169c187867700da01c42a284cd00eb01cc5078be080e7105410f407189461384348852a80db169c2c9801c807b164c676802f0946002c01e828701a900f6676802f08b2164c251800f0312169c18782f70cee005400e8455062a17cc02d813f003e13345778055072e042a00fc4a315de2cc200ec4a3099e1344345852b035211546be400b803a002c00f8bf5136e1162017c5a70a1a003e002800f005e1c2400086d300e2000436f874f05b616bc39480c0805f003c000803d001e00bc00086bd00da01c612d8dec80db175c2da402f801e0004017803d99da115c4af402f80da003c048803d05f600ba01ec06d001e005c004801b0032092407b806d001e024c01e84870c9501b6007806500d201b412d807080db003c00480010032063c5dd8093011232dc00d8a5906aa019c2c9809100d6019400b80690a92149c2db852f1626013c4af8c2d01ce03ac040810a809f005c00480d6805f068c61485070556355c1958a7c801f0004007802f0c9900ee24b899a805f0004017800511da00bc00782db000a2552017c02f000233b44cd898d17a100be00780010c89003e07f800f0076051c01d80ff001e09a401782f70e4a0212017c52d04d203bc017403b81fe003c002803b009e00044768145024e2f442c686871a5a01b442d894d01bd01b66c885e505da05145e88da70202001c096404f800a03fc01d804f05e2049c17680010b1a1a34343860f1a5a2554476825b172a0b4c0b681ed042214dc053405f8a62017c5ca816d042e084403681ed022e107c169405f8c1a184c69685e105a6045c0f6806d00e1013e00080db0076001407f800f0002163402781270d1a183c47681a30b2a02a4251873704f63474147404f8076001400089f100e6013a01dc00f01fe33b42c9803b17a2125c112403b801e33b422b84290b4e138c01d803100be2a6a01dcced08ae10a42d384e314b2164c00087a502ee01d443a8175015900c62c98176805b0cd41fb400f801e03fc01682690a5a030c6c8802f80521592016c0ff018e003c0028087006203fc063800f0076021c00081af013214bc251812908c200b40a1810d19ca1c0c01785eb072202da016c1a3054a1844070802d006a078a04cc0ff001e031c0438005000206bc0938111013202c4091858d0d1a183c347863d014a12bc2bd40878b2629642d38ced0cfe138c4a580870a622f4408e896d02da01d666380bd094201d2043c42909c600044a5858d0d1a18ac0688701010e02f2068c57709421bc445f807501c9032e1448c3c818f003c061c00101b502c644b84e5018d02662c6868d0c1e030c347863d15ce05e203cc49f0e0100ee00784770e6200140938098801f003c2f980cb001e03fc2d4807919da169c2718bbb14b2034417b803b12960c54667814b027e02c4089896d02da03d2089c35905ee1524000867714262bbc1168397140e222c0e9810b95660e74530886e807701e4000825b061636240f0803b17fe284c03140d18b4e2f942d480b88197003c07f8ced00470fe42d480e708e229642ca80d10196008c14f809681cf169c5f280b8801f01cc00740c391b221fc0ba812a808b27c4285845f046a323a007c00f01fe0014022800501850216296809b00522cfc0b44045808a068c1bf80e1062a052c058862303c50116093803f0b1a27bc3d889d5086a305a007c1d501fe0014022859508e21814042859508e218140028127000227c4112800e810b16540d184a31822086c14382a10096034408984871a660f14270404b890a00fc025823508be3222040c25b04ce0c2c2f185b8808b01142ca84710c0a039c08583e502ba0344040819f1ae20212085c04501ce1654238860502a9039e2ca81a3094636d45d18d57002a03440a486ee808b11c407381270b2a181400089f10a16003c12d830d0282034465b81eb02da0112073c1a31b6a355c075830f01c3128c13386ff0e06338205ccd57189502a6000810b183202e406b40078a5e348c67186ff0722001c34e40239b2232dc2d480790002266c0c78ced03c6362437f803b01960254011839502b502161f280d10a5e165430280e1003e0a2407380a9054e109c0fb874b07ae149a040c52f0b2a0f940ae8001010a063c08d80810ddd0576143819d02ba059c0b5417991a6276c4a4887902b3128420641558a1627c422f8235090a00fc64741538a1627c422f82350096322a0a4c4a3069e0e4c0a4410b88a233a4085414986720cb209cc5930b06161c39b40f7977603dc0a940e38692167c25081950cb2198432086630c5e038c26184c5192608a41db853d07b6193a07fc0ff1776055408a800102f216a40a48159066a13cc09c89b50cc218bc32a8cd700fb11141ec807c82f3296407f415581fe2eec000815519da2964214813902b205e40ab88ce82f30af44b7833507be1bb44da40f78002056407b8cd682ab03fc000815519da115c0a4415581fe00f60008cd700022eec2c681550b5a05641ec803d178625ba0acc8eb057a26120aaccc312e5054e0008149918a0af44b3413991ce0af44c04125866632541f140ff80022e2205cc289017203fa07bc33501ed048e47484e511c904464e089c31186) (ReplayFast.packedGroup 6 0x102012c00b19da115c015402199da003c22b811500420a0401240218b4e138c676845708520454007804d00ae01b401c817100420f845b3833500e21bb4353402185820082026cced08ae036a015c2c1118900760058ced0b4e003c2718457022a00742e3816d009200ac1ee863b0cbe2d22024c00f101d00960128b1e803b002c0248dc7003900a62c981511a4500760058ced0b4e003c2718457085204542c6804d005200e400e85ad066a0fdc31d86390cbe34fc25c87cb0fda05cc5e0404d801633b422b8429001e203c40c876b0fba1fa456e85df020618d409a8d2d07fa0c42024c5a709c633b422b8429001e012402b8039003a0b8402640578bca348c57982f7186d01260078048809b16b454d404999da169c271845708522ca40e08a9b101d00e601c82c1058e228201cc7ef057a1f42014c0490ebe0af43b2401d80521f32008c3351a21002e007800b002200742e3817f030e0a042c9803908ed011e163896680731b5c01c85a70a0603b406480968073002c00e800f002200e42d385c7030e05fc36b850d017e1adc6014039830a171c0bf82810b26116400f85ab01462b9403781aa803b007402a4029857a1faa00ec00b002200742d38503001e2c5c246805b008e00a419d82c104c6231419a804d151206fc0db801505aa29c2014c2f7060e1504014813f00f62cec618852100720f2a023c8210fba123409a8b1705da098c6768429101e0cd402b865112ca1fa440382db0c2a19fc02f881a80430b1c44e401d8022003c6768429003a011c00785a709c633b4214801d0582231432188ea803b1f7440787e9066a16bc16d85fc8023002c007801d0502004401080610502169c2d48503003d018600e80d30016164c14080110042003c1d5850d19b2007a00ec00b003a0182038c2c7113d00762d3850309c616a4007801d008e0b0447388cf024a24d445b401d803a2082030c00b001e00dc021c06314221fea01bc00f0b4e33b42718429006e010c16088ea8087003c2d384e319da10a401b8043008f0b0446d40438b1a0b0444c808d0f0e00f6238899a806f20c401b87dd0fd216bc16d80c0806f0c040fc858d0fba208435c86b50fd20f6414685af039617142ff86890ca2123c09b400d85020094006402d96aa33f438640258502171c06780c91ac22d52005c071001e002c676845905022c7c14085930b8e13b406780431ac2057c059400b801600940388037005a0b1c01b85a900e2034c0058025005a33b42d3850309c6003c0268429007a0ccc197895d0f560534299846f07620e9c604835b00c100f625c86610c5e0e1c4b78349130100b667684290b4e140c271800f007a2074250861f0cb21984331863d008e00b440440478b4e140c40e84e3050216a4409859f069213140c980cd16a900f667684290b4e140c271800f007a011c4fe80750212203a03ac335101d011e3f587f5066a282201ec00f01a6053457d87690b5233b421485a70a06138c2a5800f007a0ccc1978261100e1944299846f09260d741ba83b1074e30241ad8a54807b1ad435c881701c620b201bc025001600f40238075058e00dc4b184f9089601e619a8bb5097100de27a844b07b2013401b8cb9066a259a01bc861006e0cd46604047807a0094005800f104201e422580470f8a04cc40682e30211011e225813d09e60f6402383d90e5a1eea03cc7eb0fee0cd434c84f300e718b4328807c807b003c005802500e200f40398075858e25da039c00f007a0b1c140804d10d2261427c83d904861564335866d0cb617dc25981cd093e064c10d403d9042034c2d4803d09e620c201ecafb08961da41308651007a12441ec89de80e3002c02ac06300a901b616382c11069018e16382c11155015600787fb001e2842024c2c705821dea01ec7ab092500960b685c7004900be19a80fa804b003c6b7400d801a007e00f8d7b1339007e50982a6803b16343f4882d1032205c02487dc8017000c00540138b260594155400b801e062467685a709c6164c0058ceb0a5a0094009867f03e6181419d801d0aba016439c802f062200f402a801f01f2299a02ac1b50b9900f622c894b0676003c27d8803157201e4039402f931a33b200ec315061e050417b8084802b2f6c0e38a648027004c2d480da8027002c67685930e3e1162005c00f031233b42d38593002a19fc01784a3001616a4009803d00b20154188807300c601b400e801e80db0cec40180f080c70cec0c487bf1572200c4c783d9098101561378141055612f46a1403d89460c54187814105ee1c0c670809a802700bc25180150cfe169c00784cf09a2004c01e83831a9e33cc0a0829f062100f62d3802f09a2133c1f98233001616a42c98ced0946005433f800f03120c54187805b00e635bc179833b0a9e02ec04f400b8b2633b401784a3002a11640f9800b0272086c05c827f05ee00f40a08315015e362c6ec403d89461c0c04d816309c1002e00a8ced005e11640f985930946002c007803d070631d46a78141021a376201ec5a709a2133c2c98ced08b2003c18783f90351007e5c681bb149d007607980f9146500562c98ced005e128c01e8015010e00bc2c98ced094600f400a800f1aa6169c1c18d89003a01c42668075062100760368310802b354c2c98015046604e407440158946003c67683830b26))) (q (ReplayFast.packedGroup 6 0x7c0178908803f001400f401b86660f8c64b801a8057005c2c984bb0032008c00280290056010c3b08d2308da16e42af850c8057001449080190a1200ac08a800519da115c00f8914805700144944029802e009c01282bd000a240400c84e30052001449088f102b2212a014c593000a0bc45e8871d194e248448388f10b5e0b6c66240278046003a012c0051111008e15b800505822222010c00311d5007e0ab890e803b13a4092401b89d629b2004cb3516ea0f8a003c0070036000c004401b800223b2006c019055e003446d80010032003415982b700061fc200cc0150b4e005e0028b59125500560018013800a240415e82c7111200043f24009800a0644443800503220022006c0130006003400a8cff000a0054006892a802b00140cc400d802600345ab800301b5003600680138b4e001a006c0130bca348c67486db045e1a7404d8b1b015e1de42458003082e00341b740138b4e004c003c0071711004e0478ce90d3a0f14240845d0802014c1b7400f800a1f7415787e4800f0004003400d88023632005c4f309d62372004c7e3055e1f6a003c07f000b001c0028750800f002c00382810b2e004c0078035001205fc04e4009800a001c00080090026002c140859d1016163c0078035001a33ac2cb841104e2020c6b086cd055235944ad841d09c60f540cb8d310a720054222840a802b1fcc3e0805d1049004e0058007050200042cb8005000600342d48ced0026032c1548d65002a03b40678094802b002c00382810552105406580010b2e003c27686ea8027001c0058013000a0004001800d0b52058400a8535148603b42e3811f14ae084a00ac0070002334400740138012001c000800508ca0032005c00b000e0024140899d034e284c050400b8016001a007c5c7000d00363a38827058e25ea005c28100020034066802d0b8d00260018007802a003c00380050012045401140078016007400289fb000e096c004800519da065c2148453062a04d400988e305b6253a004c009001f2eec012400980320014004889304f2003c561801b19da10a400b40198012001c002802304b60c5401d8cec801300140118007001200f423b4009803a00640028105001229640254009800a00240a9401981b62bbc003801f06ae001400c85a30586113c506873d08be142c64383490042278a00cc0070032007e52c80fc8033121400c8ced007e011200cc46f1b6e117a003c0070017168c0124007800e002c0028019022a007a00cc027000e0064002801f19d6002c02b802a804f001c00c800700520014013801f001600ac691826d025d009e003802903120014299803711c222044e488270a1e27cc277816f004e00ca01bc67f005701340054029800a14342d389fa800f001c00ec0051995005e1ef86f1000a005a00dcccd12c1001e0058007022a0072003c00717760072003c00511c600a40028007003600142d38a5909c6272c4fc89bd13460e144fa40078016001c06d802980160014561801b11c1007e00f8826804b0014011c01b11c500862d286790c92272c3d6894f08ce276200fc2c111c1007600289fa80170014471800b000a006e16289fa803300143ea40178b5a25c4468400b800a002c665400f91920af44b4400b800a002c52c8829000a003a005c00b177600560028829001f0b04471400b88ca33b421485a709c6001441f8197001e114c00a823f00161a3431c89e5163a031200acced001e114c0028197107e10a418a81350027002c346863913ca1a241ec80c4801333b42148008801f11dc676842900460014004400b8b1e164445e40098f5a253c4f289d9139604ec2ee400580160024007800510660b1c4c3400b8006002c0048005058223b2005c009001e001441940098016024400b800f00260a040018009022a03ac0504009802a005c00480190b8e062c06c85a700060224035806500d2019c0a78afd016a3764055855d0a4d00562d48003020d004e005800f0012006c00b8593003a004c08a80eb19da169c22b8341003e008419a802500ee022400480510122022c13b806d0d420052010c00b003a004c6768457003e008457180288043004c676800b003a115c010801e8027002c00480170026037200fc2c10da9004e2d4800f0016007c01c801d0112024c04886b3090600ac2d3850305f6004a015c07701220224035806500d2022c3ec827700da1a84505824315d2118c5f1401f801e002c04480930122164c2d385a90d66007c012c5030262043a00fc5a90016024c00d8ced06a6022404886b3001e01dc004805100d601940348067009e11c40908ad1023200dc38a810a803b002c00786ba8017002c2d38ced08ae0454007801d0a060034012801f0052018c1318d2301b500a608a800f19da115c2d38503001a138c2148041066a0fc431d865f0e5635bc25a84a10582210200fc00f0016045467684570b4e0074281800d00560092006c281001a007c0bf85c6804b002c007801d004a010c2d38ced08ae011c01480da808f140c2718429066a0fdc31d865f032a1f5c35387c2804b33b422b8048803b002c2d384e319da115c214801d004a171c0b680790006011a012c05500160074010802480830f841ef82c1118d008601085a709c633b422b8429022a0cd41fb863b1336197c235849709720cec18a81c300b2) (q (ReplayFast.packedGroup 3 0x238c0058009000a0abc15d8007004e296400f88c50b52239c467801d0be622da005c005055e0aec003802714b2002a004c005055e008c3ee8009000a0abc15d80070062236a004c005055e0aec00388db19da115c006800f0a12138c08a800911be232445e83851161002600282af0576001c46d84570852003c0068509022a002400888b9161622ba008c157003622b2004c8c1119a0024459400f801a001415782bb000e141c47340058046003c00c80170a0e00440028924803f1a6419a80728023009400b80290056008c0078ac3022a006400285091242006427180050942007c488890b002218fa00fc2e9000a) (ReplayFast.packedGroup 1 0x14001800700021fec1598012800f0adc00a8005800a0abc15d800700122eec0134009800a0abc15988ab000a0abc0108005055e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21031 : (runProg 6 (evenMask 217) (s21031,get4 s21031 0) p21031).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h63 h64 h74 h76 h79 h93 h94 h100 h104 h109 h114 h117 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21031 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z5141,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,Z5963,Z1082,Z1082⟩,⟨(R u74 Z2177 74),Z7601,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3524⟩,⟨⟨Z295,(R Z5301 u114 114),Z295,Z295⟩,⟨(R u121 Z1265 121),Z6823,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2432,(R Z7823 u104 104),Z2432,Z2432⟩,Z3863⟩,⟨⟨Z599,(R (R Z5442 u63 63) u127 127),Z599,Z599⟩,⟨Z1606,Z7003,Z1606,Z1606⟩,(R u36 Z2686 36),Z4362⟩,⟨⟨Z901,(R (R Z5646 u63 63) u127 127),Z901,Z901⟩,⟨(R u36 Z1837 36),Z7364,(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u121 Z2953 121),Z4943⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5177 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),Z6718,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2236 u123 123),Z7657,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3608⟩,⟨⟨(R u7 Z338 7),(R Z5344 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,Z6854,Z1379,Z1379⟩,(R u57 Z2509 57),Z4128⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5498 u63 63) u114 114) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1695 65),Z7198,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2761 117),Z4564⟩,⟨⟨Z950,(R Z5741 u114 114),Z950,Z950⟩,⟨(R (R Z1945 u46 46) u54 54),Z7440,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3034 57),(R Z5006 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1194,Z6760,Z1194,Z1194⟩,⟨(R u12 Z2255 12),Z7703,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3716⟩,⟨⟨(R u65 Z424 65),Z5379,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z6874 u104 104),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,Z2632,Z4196⟩,⟨⟨Z798,(R Z5549 u93 93),Z798,Z798⟩,⟨(R (R Z1762 u100 100) u114 114),Z7239,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u117 Z2854 117),(R Z4650 u114 114)⟩,⟨⟨Z982,Z5781,Z982,Z982⟩,⟨(R u71 Z2018 71),Z7475,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3335,(R Z5067 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5237,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1222,Z6794,Z1222,Z1222⟩,⟨(R (R Z2294 u76 76) u100 100),Z7774,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3782⟩,⟨⟨(R u12 Z497 12),(R Z5406 u114 114),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u62 Z1513 62),Z6923,(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R Z2665 u123 123),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z5611 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1821 36),Z7275,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R (R Z2925 u104 104) u128 128),Z4906⟩,⟨⟨Z1015,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1015,Z1015⟩,⟨(R u57 Z2089 57),Z7518,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3456,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5150,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R Z6213 u104 104),Z1114,Z1114⟩,⟨Z2198,Z7612,Z2198,Z2198⟩,Z3547⟩,⟨⟨(R u71 Z318 71),(R (R Z5326 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z6831,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7843 u104 104),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3874⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z5464,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u28 Z1623 28),(R Z7022 u104 104),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2710,(R Z4416 u93 93)⟩,⟨⟨(R Z912 u114 114),Z5708,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u36 Z1843 36),Z7384,(R u36 Z1843 36),(R u36 Z1843 36)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4964⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5182 u63 63) u114 114) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),Z6723,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R Z7662 u104 104),Z2242,Z2242⟩,Z3613⟩,⟨⟨(R u7 Z344 7),Z5349,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1391 u92 92) u123 123),Z6859,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,(R u121 (R u117 Z2550 117) 121),Z4162⟩,⟨⟨(R u7 Z716 7),(R (R Z5507 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z7204,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u117 Z2770 117) u125 125),Z4584⟩,⟨⟨Z964,Z5750,Z964,Z964⟩,⟨(R Z1972 u104 104),Z7455,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z5036 u114 114)⟩⟩,⟨⟨⟨Z141,Z5220,Z141,Z141⟩,⟨Z1201,Z6773,Z1201,Z1201⟩,⟨(R u36 Z2259 36),(R Z7713 u104 104),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3735⟩,⟨⟨(R u74 Z472 74),(R Z5384 u114 114),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u28 (R u12 Z1413 12) 28),Z6878,(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,Z2642,Z4216⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z5564 u93 93) u109 109),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨(R u36 Z1773 36),Z7259,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2876 u127 127),(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u28 Z988 28),(R Z5805 u114 114),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2023 71),Z7488,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3378,(R Z5074 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5246 u63 63) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1226,(R Z6801 u104 104),Z1226,Z1226⟩,⟨(R u126 Z2386 126),(R Z7782 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3825⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z5415,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R u62 Z1519 62),Z6953,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u36 Z2669 36),Z4328⟩,⟨⟨(R u65 Z856 65),(R Z5619 u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1825 36),(R Z7284 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R (R Z2930 u104 104) u128 128),Z4914⟩,⟨⟨(R Z1021 u92 92),(R (R Z5846 u63 63) u127 127),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u121 Z2119 121),(R Z7534 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3489,(R (R (R Z5114 u63 63) u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5157 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1124 u94 94),Z6469,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2214,Z7621,Z2214,Z2214⟩,Z3568⟩,⟨⟨(R u71 Z325 71),(R (R Z5332 u93 93) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u74 Z1322 74),Z6835,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7851,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3878⟩,⟨⟨Z654,Z5478,Z654,Z654⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z7173,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,(R Z2717 u100 100),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R Z916 u114 114),Z5715,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u117 Z1900 117),Z7403,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z5191 u63 63) u127 127),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u71 Z1165 71),Z6749,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2247 36),Z7674,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3663⟩,⟨⟨(R u71 Z365 71),(R Z5367 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1398 28),Z6863,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2581 u54 54),Z4182⟩,⟨⟨(R u7 Z723 7),(R (R Z5515 u93 93) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u36 Z1723 36),Z7219,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u126 (R u117 Z2807 117) 126),Z4610⟩,⟨⟨Z970,Z5759,Z970,Z970⟩,⟨(R Z1976 u104 104),Z7459,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u62 Z3183 62),(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5225 u93 93),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1210,Z6784,Z1210,Z1210⟩,⟨Z2269,Z7721,Z2269,Z2269⟩,Z3759⟩,⟨⟨(R u74 Z484 74),(R (R Z5391 u109 109) u114 114),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1461,Z6903,Z1461,Z1461⟩,Z2649,(R Z4260 u93 93)⟩,⟨⟨Z811,(R (R (R Z5580 u63 63) u93 93) u127 127),Z811,Z811⟩,⟨Z1808,Z7263,Z1808,Z1808⟩,Z2888,(R (R (R Z4692 u63 63) u114 114) u127 127)⟩,⟨⟨Z999,Z5814,Z999,Z999⟩,⟨Z2038,Z7499,Z2038,Z2038⟩,Z3386,(R Z5080 u109 109)⟩⟩,⟨⟨⟨Z268,Z5272,Z268,Z268⟩,⟨Z1230,Z6810,Z1230,Z1230⟩,⟨(R u126 Z2393 126),(R Z7789 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3830⟩,⟨⟨(R u12 Z551 12),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1574,Z6963,Z1574,Z1574⟩,Z2677,(R Z4340 u109 109)⟩,⟨⟨Z877,(R (R Z5626 u109 109) u114 114),Z877,Z877⟩,⟨(R u36 Z1829 36),Z7298,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z2940 57),Z4924⟩,⟨⟨(R Z1047 u53 53),(R Z5854 u114 114),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z2157 u46 46),(R Z7541 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3503,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5171 u63 63) u109 109) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,(R Z6611 u104 104),Z1129,Z1129⟩,⟨Z2222,Z7639,Z2222,Z2222⟩,Z3582⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z1347 28),Z6849,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R (R Z2501 u104 104) u128 128),Z4064⟩,⟨⟨(R u74 Z689 74),Z5491,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u1 Z1666 1),Z7193,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u117 Z2751 117),Z4528⟩,⟨⟨Z940,Z5736,Z940,Z940⟩,⟨Z1925,Z7421,Z1925,Z1925⟩,(R u57 Z3020 57),Z4981⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5198,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1172 71),Z6756,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 (R u12 Z2251 12) 36),Z7683,(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,Z3710⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z5373,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u28 Z1403 28),Z6867,(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R Z2586 u54 54),(R (R Z4187 u63 63) u127 127)⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1743,Z7224,Z1743,Z1743⟩,Z2825,(R Z4624 u109 109)⟩,⟨⟨Z976,(R Z5776 u114 114),Z976,Z976⟩,⟨(R u7 Z1995 7),Z7466,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z5060⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R Z5232 u93 93),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1217,(R Z6788 u104 104),Z1217,Z1217⟩,⟨(R (R Z2290 u76 76) u100 100),Z7729,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3775⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z5401,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨(R u62 Z1504 62),Z6911,(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R Z2660 u123 123),Z4280⟩,⟨⟨(R u65 Z840 65),(R Z5602 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1816 u100 100),(R Z7267 u104 104),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2904 u54 54) u64 64),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨Z1006,(R (R (R (R Z5827 u63 63) u109 109) u114 114) u127 127),Z1006,Z1006⟩,⟨(R u36 Z2047 36),Z7510,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3447,Z5085⟩⟩,⟨⟨⟨Z288,(R Z5290 u109 109),Z288,Z288⟩,⟨Z1234,Z6814,Z1234,Z1234⟩,⟨Z2402,Z7801,Z2402,Z2402⟩,Z3859⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z5437 u114 114),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z6980,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,(R u36 Z2682 36),(R Z4348 u114 114)⟩,⟨⟨Z885,(R Z5638 u114 114),Z885,Z885⟩,⟨(R u36 Z1833 36),Z7326,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u57 Z2946 57),(R Z4938 u93 93)⟩,⟨⟨Z1076,(R (R (R Z5861 u63 63) u114 114) u127 127),Z1076,Z1076⟩,⟨(R u74 Z2166 74),Z7584,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3517,Z5125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5142 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z5971,Z1088,Z1088⟩,⟨(R u74 Z2180 74),Z7602,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3525⟩,⟨⟨Z296,Z5305,Z296,Z296⟩,⟨(R u121 Z1270 121),(R Z6824 u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7825 u104 104),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3866⟩,⟨⟨Z609,Z5454,Z609,Z609⟩,⟨(R u28 Z1611 28),Z7006,(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2697,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z902,Z5650,Z902,Z902⟩,⟨(R u36 Z1838 36),Z7367,(R u36 Z1838 36),(R u36 Z1838 36)⟩,(R u121 Z2961 121),Z4945⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5178 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),Z6719,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2238 u123 123),Z7658,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3609⟩,⟨⟨(R u7 Z340 7),Z5345,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1384,Z6856,Z1384,Z1384⟩,(R u121 (R u117 Z2544 117) 121),Z4130⟩,⟨⟨(R u7 Z707 7),Z5500,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z7200,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u117 Z2766 117) u125 125),(R Z4566 u114 114)⟩,⟨⟨Z952,(R (R (R Z5742 u63 63) u114 114) u127 127),Z952,Z952⟩,⟨Z1960,Z7441,Z1960,Z1960⟩,Z3071,Z5012⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5205,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1195,Z6761,Z1195,Z1195⟩,⟨(R u36 Z2256 36),Z7705,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3719⟩,⟨⟨(R u65 Z427 65),Z5380,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1409 28),(R Z6875 u104 104),(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2634,(R Z4200 u93 93)⟩,⟨⟨Z799,(R (R (R Z5550 u63 63) u93 93) u127 127),Z799,Z799⟩,⟨(R Z1763 u114 114),Z7242,(R Z1763 u114 114),(R Z1763 u114 114)⟩,(R u117 Z2855 117),Z4654⟩,⟨⟨(R u28 Z984 28),Z5786,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2019 71),Z7476,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3337,Z5068⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5241 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,Z6795,Z1223,Z1223⟩,⟨Z2310,(R Z7777 u104 104),Z2310,Z2310⟩,Z3784⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5407 u63 63) u114 114) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u62 Z1515 62),Z6926,(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2666,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5614,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1822 36),Z7276,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R Z2926 u128 128),(R Z4907 u93 93)⟩,⟨⟨(R Z1017 u92 92),(R Z5838 u114 114),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2095 57),Z7519,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3458,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5151 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,Z6245,Z1115,Z1115⟩,⟨Z2207,(R Z7613 u104 104),Z2207,Z2207⟩,Z3550⟩,⟨⟨(R u71 Z319 71),(R Z5327 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1288,Z6832,Z1288,Z1288⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z7844 u104 104),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3875⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5470,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1640,Z7023,Z1640,Z1640⟩,(R (R Z2713 u100 100) u114 114),(R (R (R Z4420 u63 63) u93 93) u127 127)⟩,⟨⟨(R Z913 u114 114),(R Z5711 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1844 36),Z7385,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5185,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1158 71),Z6724,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2244 36),Z7667,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3620⟩,⟨⟨(R u71 Z361 71),(R (R Z5351 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1392 u92 92) u123 123),Z6860,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,(R u121 (R u117 Z2551 117) 121),(R Z4166 u114 114)⟩,⟨⟨(R u7 Z719 7),(R (R Z5508 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z7206,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u117 Z2771 117) u125 125),(R Z4592 u109 109)⟩,⟨⟨Z966,(R (R Z5752 u63 63) u127 127),Z966,Z966⟩,⟨(R Z1973 u104 104),(R Z7456 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R (R Z3123 u92 92) u128 128),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z5221 u63 63) u127 127),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨Z1203,(R Z6774 u104 104),Z1203,Z1203⟩,⟨(R u36 (R u12 Z2260 12) 36),(R Z7718 u104 104),(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,Z3737⟩,⟨⟨(R u74 Z473 74),Z5385,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u28 (R u12 Z1414 12) 28),Z6879,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,Z2643,Z4248⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R (R (R (R Z5565 u63 63) u93 93) u109 109) u127 127),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1802,(R Z7260 u104 104),Z1802,Z1802⟩,Z2878,(R Z4674 u114 114)⟩,⟨⟨(R u28 Z990 28),(R (R (R Z5806 u63 63) u114 114) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R Z2024 u104 104),Z7492,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3382,Z5075⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5258,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1227,Z6804,Z1227,Z1227⟩,⟨(R u126 Z2388 126),Z7783,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3827⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5416 u63 63) u127 127),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R u62 Z1520 62),(R Z6954 u104 104),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u36 Z2672 36),Z4330⟩,⟨⟨Z859,Z5620,Z859,Z859⟩,⟨(R u36 Z1826 36),(R Z7285 u104 104),(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u57 Z2933 57),(R (R Z4920 u63 63) u127 127)⟩,⟨⟨(R Z1022 u92 92),Z5850,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u121 Z2123 121),Z7535,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3498,Z5117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1126 u94 94),Z6470,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2217,Z7627,Z2217,Z2217⟩,Z3569⟩,⟨⟨(R u71 Z326 71),(R Z5333 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6837,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R (R Z2480 u46 46) u64 64),Z3879⟩,⟨⟨(R (R Z675 u10 10) u46 46),Z5479,(R (R Z675 u10 10) u46 46),(R (R Z675 u10 10) u46 46)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7179,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2718 u100 100) u114 114),Z4514⟩,⟨⟨Z917,(R Z5717 u109 109),Z917,Z917⟩,⟨(R u117 Z1903 117),Z7408,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5192 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1167 71),Z6750,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,Z7675,Z2248,Z2248⟩,Z3675⟩,⟨⟨(R u71 Z366 71),Z5370,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z6864 u104 104),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,(R Z2582 u54 54),Z4184⟩,⟨⟨(R u7 Z725 7),(R Z5516 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1724 36),Z7220,(R u36 Z1724 36),(R u36 Z1724 36)⟩,(R u126 Z2812 126),Z4614⟩,⟨⟨Z971,(R (R Z5760 u63 63) u127 127),Z971,Z971⟩,⟨(R u7 Z1981 7),Z7460,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5057⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5227 u93 93) u109 109),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1212,Z6785,Z1212,Z1212⟩,⟨Z2271,(R Z7723 u104 104),Z2271,Z2271⟩,Z3760⟩,⟨⟨(R u74 Z485 74),(R Z5395 u109 109),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1469,Z6905,Z1469,Z1469⟩,Z2651,Z4264⟩,⟨⟨(R u1 Z814 1),(R Z5584 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),Z7264,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2897,Z4722⟩,⟨⟨Z1000,(R (R Z5815 u63 63) u127 127),Z1000,Z1000⟩,⟨(R u36 Z2041 36),Z7506,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3388,Z5081⟩⟩,⟨⟨⟨Z269,Z5275,Z269,Z269⟩,⟨Z1231,Z6811,Z1231,Z1231⟩,⟨(R u126 Z2394 126),Z7792,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3831⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z5432,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R Z1578 u63 63),Z6965,(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R u36 Z2678 36),Z4342⟩,⟨⟨Z879,(R (R (R Z5631 u63 63) u109 109) u127 127),Z879,Z879⟩,⟨(R u36 Z1830 36),Z7301,(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R u57 Z2942 57),Z4927⟩,⟨⟨(R Z1049 u53 53),(R Z5855 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2159 u10 10) u46 46),Z7550,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,Z3505,(R Z5121 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5172 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1132 7),Z6694,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2224,Z7641,Z2224,Z2224⟩,Z3585⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z5341,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u28 Z1349 28),Z6850,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R (R Z2504 u104 104) u128 128),Z4088⟩,⟨⟨(R u74 Z691 74),Z5492,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨(R u65 Z1689 65),Z7194,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2755 117),(R Z4530 u114 114)⟩,⟨⟨Z942,(R (R Z5737 u63 63) u127 127),Z942,Z942⟩,⟨Z1928,Z7428,Z1928,Z1928⟩,(R u57 Z3021 57),(R Z4985 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1174 71),Z6757,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2252 12),Z7699,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3712⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5374 u109 109),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z6869 u104 104),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,Z2613,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨(R u12 Z771 12),(R Z5532 u93 93),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R (R Z1759 u100 100) u114 114),Z7227,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R Z2848 u53 53),(R Z4644 u109 109)⟩,⟨⟨(R u28 Z978 28),(R Z5777 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1996 7),Z7468,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3325,Z5063⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R Z5233 u93 93),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1219,Z6789,Z1219,Z1219⟩,⟨(R Z2291 u76 76),Z7769,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3776⟩,⟨⟨(R (R u74 Z489 74) u76 76),(R (R Z5402 u63 63) u127 127),(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R u62 Z1507 62),(R Z6912 u104 104),(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R Z2661 u123 123),(R Z4292 u114 114)⟩,⟨⟨(R u65 Z843 65),Z5606,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,Z7270,Z1817,Z1817⟩,Z2905,(R (R Z4732 u63 63) u127 127)⟩,⟨⟨Z1008,(R Z5830 u109 109),Z1008,Z1008⟩,⟨(R u36 Z2048 36),Z7514,(R u36 Z2048 36),(R u36 Z2048 36)⟩,Z3451,Z5086⟩⟩,⟨⟨⟨Z289,(R (R (R Z5291 u63 63) u109 109) u127 127),Z289,Z289⟩,⟨Z1235,Z6816,Z1235,Z1235⟩,⟨Z2403,(R Z7808 u104 104),Z2403,Z2403⟩,Z3860⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5438,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z6986,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,(R u36 Z2683 36),Z4352⟩,⟨⟨Z891,(R Z5641 u114 114),Z891,Z891⟩,⟨(R u36 Z1834 36),Z7329,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R u57 Z2947 57),Z4939⟩,⟨⟨Z1077,(R (R (R Z5862 u63 63) u114 114) u127 127),Z1077,Z1077⟩,⟨(R u74 Z2169 74),Z7586,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3519,(R (R Z5126 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5145,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1103,Z5999,Z1103,Z1103⟩,⟨Z2183,Z7605,Z2183,Z2183⟩,Z3545⟩,⟨⟨Z298,(R (R Z5312 u63 63) u127 127),Z298,Z298⟩,⟨(R u121 Z1271 121),Z6827,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7827,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3868⟩,⟨⟨Z620,(R Z5458 u114 114),Z620,Z620⟩,⟨(R u28 Z1612 28),Z7007,(R u28 Z1612 28),(R u28 Z1612 28)⟩,Z2699,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z904,(R (R Z5651 u63 63) u127 127),Z904,Z904⟩,⟨(R u36 Z1839 36),Z7377,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R u121 Z2962 121),Z4949⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5180 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),Z6720,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2239 u123 123),Z7660,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3610⟩,⟨⟨(R u7 Z342 7),(R Z5346 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6857,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,(R u121 Z2547 121),Z4150⟩,⟨⟨(R u7 Z710 7),(R (R Z5502 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z7202,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R u117 Z2767 117) u125 125),Z4570⟩,⟨⟨Z958,Z5745,Z958,Z958⟩,⟨Z1969,Z7453,Z1969,Z1969⟩,(R Z3092 u64 64),Z5014⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5207 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,Z6762,Z1197,Z1197⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z7707 u104 104),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,Z3722⟩,⟨⟨(R u65 Z428 65),(R (R Z5381 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z6876 u104 104),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,Z2637,Z4201⟩,⟨⟨Z800,(R (R (R Z5558 u63 63) u93 93) u127 127),Z800,Z800⟩,⟨(R (R Z1764 u100 100) u114 114),Z7257,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R u117 Z2863 117),Z4668⟩,⟨⟨(R u28 Z985 28),(R (R Z5788 u63 63) u127 127),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2021 71),(R Z7481 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3341,Z5070⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5242,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1224,Z6798,Z1224,Z1224⟩,⟨(R Z2316 u46 46),Z7778,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3823⟩,⟨⟨(R u12 Z503 12),Z5410,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u62 Z1516 62),Z6933,(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2667,Z4320⟩,⟨⟨(R u65 Z853 65),Z5615,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1823 36),(R Z7278 u104 104),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R Z2928 u104 104) u128 128),Z4908⟩,⟨⟨(R Z1018 u92 92),(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u121 Z2112 121),Z7520,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3469,(R (R Z5101 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5154,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,Z6270,Z1118,Z1118⟩,⟨Z2210,(R Z7618 u104 104),Z2210,Z2210⟩,Z3563⟩,⟨⟨(R u71 Z321 71),(R Z5330 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1299 28),Z6833,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2463,(R Z7845 u104 104),Z2463,Z2463⟩,Z3876⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5471,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R (R Z1653 u92 92) u94 94),Z7024,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,(R (R Z2715 u100 100) u114 114),Z4464⟩,⟨⟨(R Z914 u114 114),Z5712,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1871,Z7398,Z1871,Z1871⟩,(R u62 (R u57 Z2970 57) 62),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z5186 u63 63) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u71 Z1161 71),Z6725,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,(R Z7668 u104 104),Z2245,Z2245⟩,Z3653⟩,⟨⟨(R u71 Z362 71),Z5363,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1395 28),Z6861,(R u28 Z1395 28),(R u28 Z1395 28)⟩,Z2570,(R Z4168 u114 114)⟩,⟨⟨(R u7 Z720 7),(R Z5510 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z7207,Z1706,Z1706⟩,(R u126 (R u117 Z2800 117) 126),Z4594⟩,⟨⟨Z968,Z5754,Z968,Z968⟩,⟨(R Z1974 u104 104),Z7457,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u62 (R u57 Z3130 57) 62),(R (R (R Z5046 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R Z5222 u93 93),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨Z1205,Z6777,Z1205,Z1205⟩,⟨(R u12 Z2261 12),Z7719,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3754⟩,⟨⟨(R u74 Z476 74),Z5387,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u28 Z1416 28),Z6883,(R u28 Z1416 28),(R u28 Z1416 28)⟩,Z2645,Z4254⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R Z5570 u93 93),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1803,Z7261,Z1803,Z1803⟩,Z2884,(R Z4682 u114 114)⟩,⟨⟨Z993,Z5809,Z993,Z993⟩,⟨Z2033,Z7495,Z2033,Z2033⟩,Z3384,Z5078⟩⟩,⟨⟨⟨Z247,Z5266,Z247,Z247⟩,⟨Z1228,Z6807,Z1228,Z1228⟩,⟨(R u126 Z2390 126),Z7784,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3828⟩,⟨⟨(R Z543 u76 76),(R (R Z5417 u63 63) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,Z6955,Z1553,Z1553⟩,(R u36 Z2674 36),Z4332⟩,⟨⟨Z864,Z5623,Z864,Z864⟩,⟨(R u36 Z1827 36),Z7287,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z2938 57),Z4921⟩,⟨⟨Z1023,(R (R Z5851 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2125 121),Z7537,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3500,Z5118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5163,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1127 u94 94),Z6471,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2219,Z7628,Z2219,Z2219⟩,Z3570⟩,⟨⟨(R u71 Z328 71),(R (R Z5334 u93 93) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z6838,Z1341,Z1341⟩,Z2487,Z3881⟩,⟨⟨(R (R Z677 u10 10) u46 46),(R (R Z5480 u63 63) u127 127),(R (R Z677 u10 10) u46 46),(R (R Z677 u10 10) u46 46)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z7182,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,(R u117 Z2746 117),Z4516⟩,⟨⟨Z926,Z5718,Z926,Z926⟩,⟨(R u117 Z1909 117),Z7411,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5195,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u71 Z1169 71),Z6751,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2249 12),Z7676,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3707⟩,⟨⟨(R u71 Z368 71),Z5371,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1401 28),Z6865,(R u28 Z1401 28),(R u28 Z1401 28)⟩,Z2584,(R (R Z4185 u63 63) u127 127)⟩,⟨⟨Z758,(R Z5518 u93 93),Z758,Z758⟩,⟨(R u36 Z1726 36),Z7221,(R u36 Z1726 36),(R u36 Z1726 36)⟩,(R u126 Z2813 126),(R (R Z4618 u63 63) u127 127)⟩,⟨⟨(R u28 Z972 28),Z5772,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u7 Z1986 7),Z7461,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3204 126),Z5058⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5229 u93 93) u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1213,Z6786,Z1213,Z1213⟩,⟨Z2274,Z7727,Z2274,Z2274⟩,Z3762⟩,⟨⟨(R u74 Z486 74),(R (R (R Z5396 u63 63) u109 109) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1470,Z6906,Z1470,Z1470⟩,Z2655,Z4276⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),Z7265,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2899 u54 54) u64 64),Z4724⟩,⟨⟨Z1002,(R (R Z5816 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u36 Z2042 36),(R Z7507 u104 104),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3437,(R Z5082 u114 114)⟩⟩,⟨⟨⟨Z270,(R (R Z5276 u63 63) u127 127),Z270,Z270⟩,⟨Z1232,Z6812,Z1232,Z1232⟩,⟨(R Z2396 u109 109),(R Z7798 u104 104),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3840⟩,⟨⟨(R u28 (R u12 Z554 12) 28),Z5433,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R Z1579 u63 63),Z6976,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2679,Z4344⟩,⟨⟨Z882,(R Z5632 u114 114),Z882,Z882⟩,⟨(R u36 Z1831 36),Z7308,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2943 57),Z4934⟩,⟨⟨(R u117 Z1053 117),(R (R (R Z5856 u63 63) u114 114) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2161 u10 10) u46 46),Z7572,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,Z3506,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5173,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z6715,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2230,Z7654,Z2230,Z2230⟩,Z3589⟩,⟨⟨(R u7 Z335 7),Z5342,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z6851 u104 104),Z1358,Z1358⟩,(R (R Z2506 u104 104) u128 128),Z4116⟩,⟨⟨Z693,(R Z5496 u114 114),Z693,Z693⟩,⟨(R u65 Z1692 65),Z7196,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2757 117),Z4548⟩,⟨⟨Z945,(R Z5738 u114 114),Z945,Z945⟩,⟨Z1931,Z7435,Z1931,Z1931⟩,(R u57 Z3022 57),Z4988⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5201,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1175 71),Z6758,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2253 36),Z7701,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3713⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z5376 u114 114),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6870,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,Z2620,Z4192⟩,⟨⟨(R u12 Z777 12),(R (R Z5536 u93 93) u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1760 u100 100),Z7232,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2849 u53 53) u63 63),(R (R (R Z4646 u63 63) u109 109) u127 127)⟩,⟨⟨(R u28 Z979 28),(R (R (R Z5778 u63 63) u114 114) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1997 7),(R Z7469 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3326,(R Z5065 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1220,Z6791,Z1220,Z1220⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7771 u104 104),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3778⟩,⟨⟨(R (R u74 Z490 74) u76 76),(R Z5403 u114 114),(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u62 Z1509 62),Z6918,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R Z2663 u123 123),Z4306⟩,⟨⟨(R u65 Z845 65),(R (R Z5607 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1819 36),(R Z7273 u104 104),(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2911,Z4904⟩,⟨⟨Z1009,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1009,Z1009⟩,⟨Z2083,Z7516,Z2083,Z2083⟩,Z3452,(R (R Z5087 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R Z5292 u114 114),Z293,Z293⟩,⟨(R u57 Z1242 57),Z6818,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2408,(R Z7810 u104 104),Z2408,Z2408⟩,Z3861⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5440,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6988,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,Z2684,Z4358⟩,⟨⟨Z892,(R (R (R Z5642 u63 63) u114 114) u127 127),Z892,Z892⟩,⟨(R u36 Z1835 36),Z7337,(R u36 Z1835 36),(R u36 Z1835 36)⟩,(R u57 Z2948 57),Z4941⟩,⟨⟨Z1079,Z5866,Z1079,Z1079⟩,⟨(R u74 Z2171 74),Z7598,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3521,Z5138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5147 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1108,Z6006,Z1108,Z1108⟩,⟨Z2189,(R Z7607 u104 104),Z2189,Z2189⟩,Z3546⟩,⟨⟨(R u7 Z317 7),Z5325,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z6828,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7828,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3873⟩,⟨⟨Z621,(R (R Z5463 u63 63) u127 127),Z621,Z621⟩,⟨Z1614,Z7016,Z1614,Z1614⟩,Z2701,(R Z4380 u93 93)⟩,⟨⟨Z907,(R (R Z5652 u63 63) u127 127),Z907,Z907⟩,⟨(R u36 Z1842 36),(R Z7383 u104 104),(R u36 Z1842 36),(R u36 Z1842 36)⟩,(R u121 Z2963 121),(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5181 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z6722,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2241 u123 123),Z7661,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3611⟩,⟨⟨(R u7 Z343 7),Z5347,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1390 u92 92) u123 123),(R Z6858 u104 104),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,(R u121 Z2548 121),Z4154⟩,⟨⟨(R u7 Z713 7),Z5506,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z7203,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R u117 Z2769 117) u125 125),Z4578⟩,⟨⟨Z961,(R (R Z5746 u63 63) u127 127),Z961,Z961⟩,⟨(R Z1971 u104 104),Z7454,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R (R (R Z3119 u92 92) u123 123) u128 128),Z5022⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5209,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1198,Z6771,Z1198,Z1198⟩,⟨(R u12 Z2258 12),Z7712,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3733⟩,⟨⟨(R u65 Z430 65),(R Z5382 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z6877 u104 104),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,Z2640,Z4212⟩,⟨⟨Z804,(R (R (R Z5560 u93 93) u109 109) u114 114),Z804,Z804⟩,⟨Z1765,Z7258,Z1765,Z1765⟩,(R u117 Z2864 117),(R (R Z4670 u63 63) u127 127)⟩,⟨⟨(R u28 Z987 28),Z5800,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2022 71),Z7484,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3373,(R (R Z5072 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5244,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1225,Z6799,Z1225,Z1225⟩,⟨(R Z2318 u46 46),Z7780,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3824⟩,⟨⟨Z535,(R (R Z5411 u63 63) u127 127),Z535,Z535⟩,⟨(R u62 Z1518 62),Z6940,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2668,Z4326⟩,⟨⟨(R u65 Z854 65),(R (R Z5616 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1824 36),(R Z7283 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R (R Z2929 u104 104) u128 128),Z4910⟩,⟨⟨(R Z1020 u92 92),Z5845,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u121 Z2117 121),Z7532,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472,(R Z5104 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5156 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1123 u94 94),(R Z6429 u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2212,Z7619,Z2212,Z2212⟩,Z3566⟩,⟨⟨(R u71 Z322 71),(R Z5331 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1313 u10 10),(R Z6834 u104 104),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7849,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3877⟩,⟨⟨Z652,(R (R Z5472 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z7032,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2716 u100 100) u114 114),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R Z915 u114 114),Z5714,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1894 u53 53),Z7400,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5190,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1163 71),(R Z6726 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u12 Z2246 12),(R Z7673 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3658⟩,⟨⟨(R u71 Z363 71),Z5364,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6862,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,Z2576,Z4180⟩,⟨⟨(R u7 Z722 7),(R Z5511 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z7212,Z1712,Z1712⟩,(R u126 (R u117 Z2806 117) 126),Z4602⟩,⟨⟨Z969,Z5756,Z969,Z969⟩,⟨Z1975,Z7458,Z1975,Z1975⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨Z179,(R Z5224 u93 93),Z179,Z179⟩,⟨Z1207,Z6779,Z1207,Z1207⟩,⟨(R u36 (R u12 Z2262 12) 36),Z7720,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,Z3756⟩,⟨⟨(R u74 Z483 74),(R (R Z5389 u63 63) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1450,Z6901,Z1450,Z1450⟩,Z2646,Z4256⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1805,Z7262,Z1805,Z1805⟩,Z2885,(R Z4688 u114 114)⟩,⟨⟨Z997,(R (R Z5810 u63 63) u127 127),Z997,Z997⟩,⟨(R u36 Z2036 36),(R Z7496 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3385,Z5079⟩⟩,⟨⟨⟨Z267,(R (R Z5267 u63 63) u127 127),Z267,Z267⟩,⟨Z1229,Z6809,Z1229,Z1229⟩,⟨(R u126 Z2391 126),(R Z7787 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3829⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z5429 u93 93),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1554,Z6957,Z1554,Z1554⟩,(R u36 Z2676 36),Z4334⟩,⟨⟨Z875,(R (R Z5624 u63 63) u127 127),Z875,Z875⟩,⟨(R u36 Z1828 36),Z7288,(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u57 Z2939 57),(R Z4923 u93 93)⟩,⟨⟨(R Z1046 u53 53),(R (R Z5852 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2131 u109 109),Z7539,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3501,(R Z5119 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5164 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1128 u94 94),Z6510,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,Z7637,Z2220,Z2220⟩,Z3581⟩,⟨⟨(R u71 Z329 71),(R Z5337 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1346 28),Z6848,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2493,Z4062⟩,⟨⟨(R (R Z678 u10 10) u46 46),(R Z5485 u109 109),(R (R Z678 u10 10) u46 46),(R (R Z678 u10 10) u46 46)⟩,⟨Z1659,Z7185,Z1659,Z1659⟩,(R u117 Z2748 117),(R Z4524 u109 109)⟩,⟨⟨Z938,(R (R Z5726 u109 109) u114 114),Z938,Z938⟩,⟨(R Z1919 u109 109),Z7417,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4978 u63 63) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z5197,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u71 Z1171 71),Z6755,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u36 Z2250 36),Z7677,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3708⟩,⟨⟨(R u1 Z398 1),(R (R Z5372 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z6866,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,(R Z2585 u54 54),(R (R Z4186 u63 63) u127 127)⟩,⟨⟨(R u12 Z765 12),(R Z5519 u93 93),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1729,Z7223,Z1729,Z1729⟩,(R u126 Z2818 126),(R (R Z4620 u63 63) u127 127)⟩,⟨⟨(R u28 Z975 28),(R (R Z5773 u63 63) u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u7 Z1987 7),(R Z7463 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3207 126),(R Z5059 u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5230 u93 93),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1215,Z6787,Z1215,Z1215⟩,⟨Z2280,Z7728,Z2280,Z2280⟩,Z3763⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R Z5397 u114 114),(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨Z1472,Z6909,Z1472,Z1472⟩,Z2658,Z4278⟩,⟨⟨(R u1 Z823 1),Z5598,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u100 100),Z7266,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨Z1003,(R (R Z5825 u109 109) u114 114),Z1003,Z1003⟩,⟨Z2044,Z7508,Z2044,Z2044⟩,Z3443,Z5083⟩⟩,⟨⟨⟨Z287,Z5283,Z287,Z287⟩,⟨Z1233,(R Z6813 u104 104),Z1233,Z1233⟩,⟨Z2401,Z7799,Z2401,Z2401⟩,Z3854⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z5436,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1584,Z6978,Z1584,Z1584⟩,(R u36 Z2680 36),(R Z4346 u114 114)⟩,⟨⟨Z883,(R (R Z5637 u63 63) u127 127),Z883,Z883⟩,⟨(R u36 Z1832 36),Z7309,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R u57 Z2945 57),Z4935⟩,⟨⟨(R Z1070 u93 93),(R Z5860 u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R (R Z2162 u10 10) u46 46),Z7582,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,Z3510,Z5124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5175,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),Z6717,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2233,Z7656,Z2233,Z2233⟩,Z3593⟩,⟨⟨(R u7 Z337 7),Z5343,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1378,Z6852,Z1378,Z1378⟩,Z2507,Z4126⟩,⟨⟨(R u74 Z696 74),(R Z5497 u114 114),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R u65 Z1694 65),(R Z7197 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2758 117),Z4562⟩,⟨⟨Z948,(R Z5740 u114 114),Z948,Z948⟩,⟨Z1937,Z7438,Z1937,Z1937⟩,(R u57 Z3032 57),(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5202 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z6759 u104 104),Z1182,Z1182⟩,⟨Z2254,Z7702,Z2254,Z2254⟩,Z3715⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z5377,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u28 Z1407 28),Z6871,(R u28 Z1407 28),(R u28 Z1407 28)⟩,Z2623,Z4194⟩,⟨⟨Z782,(R (R (R Z5541 u63 63) u93 93) u127 127),Z782,Z782⟩,⟨(R (R Z1761 u100 100) u114 114),Z7235,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R u117 Z2852 117),(R (R (R Z4648 u63 63) u109 109) u127 127)⟩,⟨⟨(R u28 Z981 28),Z5780,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u71 Z2016 71),Z7472,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3331,Z5066⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5236,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1221,Z6793,Z1221,Z1221⟩,⟨(R (R Z2293 u76 76) u100 100),Z7772,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3780⟩,⟨⟨(R (R u74 Z492 74) u76 76),(R Z5405 u114 114),(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R u62 Z1510 62),Z6920,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2664 u123 123),Z4308⟩,⟨⟨(R u65 Z847 65),Z5608,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1820 36),Z7274,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2917,Z4905⟩,⟨⟨Z1012,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1012,Z1012⟩,⟨(R u57 Z2086 57),(R Z7517 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3454,Z5089⟩⟩,⟨⟨⟨Z294,Z5296,Z294,Z294⟩,⟨(R u57 Z1248 57),Z6821,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2423,Z7813,Z2423,Z2423⟩,Z3862⟩,⟨⟨(R u12 (R Z568 u10 10) 12),Z5441,(R u12 (R Z568 u10 10) 12),(R u12 (R Z568 u10 10) 12)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z6990,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,(R u36 Z2685 36),Z4360⟩,⟨⟨Z895,Z5644,Z895,Z895⟩,⟨(R u36 Z1836 36),Z7347,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u121 Z2951 121),Z4942⟩,⟨⟨Z1081,(R (R Z5868 u63 63) u127 127),Z1081,Z1081⟩,⟨(R u74 Z2175 74),Z7599,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3522,(R Z5140 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21031 ok21031)
