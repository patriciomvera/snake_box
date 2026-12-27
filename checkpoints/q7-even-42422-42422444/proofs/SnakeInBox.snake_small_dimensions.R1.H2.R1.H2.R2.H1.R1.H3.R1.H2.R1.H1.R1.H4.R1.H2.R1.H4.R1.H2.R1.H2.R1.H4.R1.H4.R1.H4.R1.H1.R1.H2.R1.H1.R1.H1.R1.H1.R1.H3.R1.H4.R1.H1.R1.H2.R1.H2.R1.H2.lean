import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s35264 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 7822284270745919422504) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561924366468) (lf 138004682154094) (lf 116561924366468) (lf 116561924366468)) (node (lf 1630363545428901930) (lf 1044953870201716748) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 352267) (lf 837764098019508268) (lf 352267) (lf 352267)) (node (lf 11342766217) (lf 1080958476085919788) (lf 11342766217) (lf 11342766217)) (node (lf 8707854107422429315212) (lf 1130514567479771162) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 8781650066171335786528) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 1812111379) (lf 1812111379)) (node (lf 11745468585) (lf 102261293006906) (lf 11745468585) (lf 11745468585)) (node (lf 9003002018649834406084) (lf 1130525565549002822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3244301) (lf 1044957172897398858) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 810733700873879580) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 1080976068271964236) (lf 1531963) (lf 1531963)) (node (lf 123710025179345) (lf 8191237149027105013768) (lf 123710025179345) (lf 123710025179345)) (lf 3408193))) (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 92365688356904) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 1130534357481406472) (lf 5973254153) (lf 5973254153)) (node (lf 15906480301) (lf 1044943975133790228) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552966797) (lf 1035926877187244043) (lf 112711552966797) (lf 112711552966797)) (node (lf 90068884478223274941366282) (lf 8633941016587685855284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 138004279853088) (lf 16040730831) (lf 16040730831)) (node (lf 2007253) (lf 7305793449980110340134) (lf 2007253) (lf 2007253))) (node (node (lf 46732801122309) (lf 1035951068926492768) (lf 46732801122309) (lf 46732801122309)) (node (lf 864786797510852752) (lf 9150639005135377612858) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 729173) (lf 138004280361054) (lf 729173) (lf 729173)) (lf 3162395)) (node (node (lf 88521223397525) (lf 918820092602056732) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1080980466318475348) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 8781623031379431981064) (lf 7181492323) (lf 7181492323)) (lf 3539277))) (node (node (node (lf 2483200005) (lf 126452897726475) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499043) (lf 810742496966901804) (lf 99517413499043) (lf 99517413499043)) (node (lf 129206509478091) (lf 1130525561656688652) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407411994831) (lf 7674593214670058078230) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1302673) (lf 954868683179196480) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 1008905279020679220) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1130507971215212582) (lf 6510223377) (lf 6510223377)) (node (lf 2056429) (lf 8191327239711350259754) (lf 2056429) (lf 2056429))) (node (node (lf 117110136348821) (lf 136348770959460) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824099) (lf 1035933474257322048) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275530) (lf 5682272789415183171592) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3227943)) (node (node (lf 6375596059) (lf 9150593952646429409308) (lf 6375596059) (lf 6375596059)) (node (lf 12953567392) (lf 136347495727194) (lf 12953567392) (lf 12953567392)) (node (lf 1612349146651181094) (lf 1044916486805815308) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 3473755))) (node (node (node (lf 319495) (lf 954855489039663144) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 9150503889449974857772) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495237412451287052) (lf 1130496975025029142) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175194345) (lf 7674593216869081333786) (lf 16175194345) (lf 16175194345))) (node (node (lf 5435957261) (lf 1008918476045942860) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 9150620987438333214772) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 1130534359763107882) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 8781587035567761784900) (lf 3252619) (lf 3252619))) (node (node (lf 87970997764232) (lf 7084306414808068325404) (lf 87970997764232) (lf 87970997764232)) (node (lf 16577454231) (lf 8265096220299510841420) (lf 16577454231) (lf 16577454231)) (node (lf 778331) (lf 1044925282630533128) (lf 778331) (lf 778331)) (lf 3522869)) (node (node (lf 53330676293661) (lf 8486276985408123666472) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 1053968763756265572) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 7231871351402665394188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408231)))) (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 123708011454609) (lf 8633941009990616088616) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177349128326) (lf 1130491476527284232) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411765419) (lf 6051225691885624573972) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 94567328858156) (lf 1400971) (lf 1400971)) (node (lf 15637749925) (lf 8855491092258906521644) (lf 15637749925) (lf 15637749925)) (node (lf 5436465223) (lf 138004279803930) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 1044926384021225508) (lf 2056403) (lf 2056403))) (node (node (lf 5570256915) (lf 128649974726663) (lf 5570256915) (lf 5570256915)) (node (lf 16174669993) (lf 1116994970223067194) (lf 16174669993) (lf 16174669993)) (node (lf 9003002018649834291348) (lf 1130522267282505802) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244303) (lf 1071984268622544976) (lf 3244303) (lf 3244303))) (node (node (lf 837756402579759242) (lf 8633886960198017777692) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1414164371814629402) (lf 9150666036628746534988) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123709890896033) (lf 7969885227341442498568) (lf 123709890896033) (lf 123709890896033)) (lf 3408201))) (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 8486511172588747358248) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061658411016) (lf 1130485979237498892) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 7584211051) (lf 1044953870738587668) (lf 7584211051) (lf 7584211051))) (node (node (lf 7527046286980976582794) (lf 1116991672695062580) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 102816082665643) (lf 8265060178308352278580) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1130496975964553252) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 8191246172719034187814) (lf 2023655) (lf 2023655))) (node (node (lf 10537312403) (lf 1117015862219309152) (lf 10537312403) (lf 10537312403)) (node (lf 1080969475363504272) (lf 8265060184905422045248) (lf 1080969475363504272) (lf 1080969475363504272)) (node (lf 991321) (lf 138004683096174) (lf 991321) (lf 991321)) (lf 3326235)) (node (node (lf 720662262378037388) (lf 8265096193911231774748) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11732417495893935505438) (lf 9150621005030519259220) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (lf 3391829))) (node (node (node (lf 10000343173) (lf 837755301926486044) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 837764094731173932) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634004080183119200394) (lf 1130491477332590612) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 7305793441184017317910) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1433739) (lf 105562176782400) (lf 1433739) (lf 1433739)) (node (lf 1351104630041640972) (lf 1080962874132348980) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 132505178595533) (lf 1130517866820010022) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941725) (lf 1071984266072408106) (lf 1941725) (lf 1941725))) (node (node (lf 1237139) (lf 1080990363735162982) (lf 1237139) (lf 1237139)) (node (lf 3557187605) (lf 8486511185782886891584) (lf 3557187605) (lf 3557187605)) (node (lf 12765570287405265141786) (lf 8191029983444245594120) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162411)) (node (node (lf 10805829787) (lf 1116978477548732444) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 1080992560946430042) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 6125012663782550487052) (lf 128108608643239) (lf 128108608643239)) (lf 3375457))) (node (node (node (lf 1368199) (lf 92368037249064) (lf 1368199) (lf 1368199)) (node (lf 15503515811) (lf 8855392013067104190508) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 1130514567211335702) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175145169) (lf 8191327230915257237530) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731940489) (lf 1008922873824018516) (lf 9731940489) (lf 9731940489)) (node (lf 7449468967) (lf 7822284280641524072506) (lf 7449468967) (lf 7449468967)) (node (lf 116562394103954) (lf 1130517868430622782) (lf 116562394103954) (lf 116562394103954)) (node (lf 3416479) (lf 1044946177512521798) (lf 3416479) (lf 3416479))) (node (node (lf 118757994446984) (lf 756690506016423964) (lf 118757994446984) (lf 118757994446984)) (node (lf 135251876954262) (lf 1008918473160212556) (lf 135251876954262) (lf 135251876954262)) (node (lf 123160269275294) (lf 7969741112153366380552) (lf 123160269275294) (lf 123160269275294)) (lf 3277113)) (node (node (lf 10625756967207516225552) (lf 7822230227550390878248) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5704884293) (lf 1117021358502264932) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803241) (lf 7674611223571009454092) (lf 136905372803241) (lf 136905372803241)) (lf 3391851)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 9150503887250951602216) (lf 2885984291) (lf 2885984291)) (node (lf 5436399685) (lf 1130507969201946632) (lf 5436399685) (lf 5436399685)) (node (lf 9224444023324234301610) (lf 6125039689778361270292) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80999653353768227677749252) (lf 837768495797583924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8633913994989921583156) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130494776672829472) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1044942876695887908) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 136348502523994) (lf 14161207443) (lf 14161207443)) (node (lf 16174653609) (lf 1035930175722520634) (lf 16174653609) (lf 16174653609)) (node (lf 6376022087) (lf 1130534361910591562) (lf 6376022087) (lf 6376022087)) (lf 3178773)) (node (node (lf 18143888236565) (lf 8633913981795782049820) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1080980466318393428) (lf 105015911276699) (lf 105015911276699)) (node (lf 1013431976714698912) (lf 7969903241739952013320) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 1053934678895788072) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 1130494775330652172) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960527) (lf 7305631311597431685142) (lf 7449960527) (lf 7449960527))) (node (node (lf 647185) (lf 1008908580172857402) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 9150503893848021368884) (lf 129205167055019) (lf 129205167055019)) (node (lf 1712209) (lf 1130514568150859812) (lf 1712209) (lf 1712209)) (node (lf 1121531563521933528) (lf 8191291208715307974694) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 117110136283283) (lf 128651921014884) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840787) (lf 8265096213702441074752) (lf 3959840787) (lf 3959840787)) (node (lf 8120967257) (lf 5903588682303826657288) (lf 8120967257) (lf 8120967257)) (lf 3178785)) (node (node (lf 990879889489035404) (lf 9150539909450900865052) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12953575583) (lf 123152013983834) (lf 12953575583) (lf 12953575583)) (node (lf 55531981545509) (lf 6272559594774731063308) (lf 55531981545509) (lf 55531981545509)) (lf 3539285))) (node (node (node (lf 11074117765) (lf 1053928081825431559) (lf 11074117765) (lf 11074117765)) (node (lf 810740302977712260) (lf 7822284272944942678060) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 1130514567077117972) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 8191327228716233981974) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 1035933476472012864) (lf 1695879) (lf 1695879)) (node (lf 15906218155) (lf 8634085131775761973300) (lf 15906218155) (lf 15906218155)) (node (lf 132505178579089) (lf 1130507971483648042) (lf 132505178579089) (lf 132505178579089)) (node (lf 25636487230) (lf 7969885260326791331908) (lf 25636487230) (lf 25636487230))) (node (node (lf 14563860629) (lf 1117021358502264839) (lf 14563860629) (lf 14563860629)) (node (lf 134152566751396) (lf 1053947873035321408) (lf 134152566751396) (lf 134152566751396)) (node (lf 14832804045) (lf 6051252706886319079432) (lf 14832804045) (lf 14832804045)) (lf 3375405)) (node (node (lf 10671579287) (lf 9150638988642703196188) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1053965465221365856) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 6125039685380314759180) (lf 131407143526599) (lf 131407143526599)) (lf 3514795))) (node (node (node (lf 2751602697) (lf 1035920282600914984) (lf 2751602697) (lf 2751602697)) (node (lf 2751782949) (lf 1035922479141044268) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301381) (lf 1130534358420930582) (lf 121510062301381) (lf 121510062301381)) (node (lf 679987) (lf 1044925284241145888) (lf 679987) (lf 679987))) (node (node (lf 10805715081) (lf 1035944469373550603) (lf 10805715081) (lf 10805715081)) (node (lf 1564847) (lf 9150449853951027707962) (lf 1564847) (lf 1564847)) (node (lf 12544308436063486623764) (lf 1130534361105285182) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3383707) (lf 8191327255104513048646) (lf 3383707) (lf 3383707))) (node (node (lf 50029725442067) (lf 6641602571436743295004) (lf 50029725442067) (lf 50029725442067)) (node (lf 8120705077) (lf 1080976068271882316) (lf 8120705077) (lf 8120705077)) (node (lf 14966964382) (lf 7453250292487068925960) (lf 14966964382) (lf 14966964382)) (lf 3440955)) (node (node (lf 123705863954589) (lf 8486313014205142695976) (lf 123705863954589) (lf 123705863954589)) (node (lf 6778560517) (lf 9150666053121420951658) (lf 6778560517) (lf 6778560517)) (node (lf 136355080093864) (lf 1044942875085275148) (lf 136355080093864) (lf 136355080093864)) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 8634031081983163662376) (lf 11208532131) (lf 11208532131)) (node (lf 5436399625) (lf 1103500665089097736) (lf 5436399625) (lf 5436399625)) (node (lf 15906726093) (lf 8191120062033862934548) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479126669) (lf 1008905281637974068) (lf 112710479126669) (lf 112710479126669)) (node (lf 32438747488291) (lf 864790090541957172) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 1130512368859136032) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 1044949473765752868) (lf 958565) (lf 958565))) (node (node (lf 1220629) (lf 123152013983755) (lf 1220629) (lf 1220629)) (node (lf 12953395345) (lf 8634112156672061128762) (lf 12953395345) (lf 12953395345)) (node (lf 1540282755513466902) (lf 1130534362313244752) (lf 1540282755513466902) (lf 1540282755513466902)) (lf 3211543)) (node (node (lf 1279039888305635348) (lf 8633941003393546321948) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1126004372998078618) (lf 8634085149367948017748) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6913040483) (lf 8191291192222633558024) (lf 6913040483) (lf 6913040483)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 3473791) (lf 2483101701) (lf 2483101701)) (node (lf 55528894275589) (lf 9150638995239772962856) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291179273090748661770) (lf 1130512367516958732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090855) (lf 8191093041535610290198) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647215) (lf 1053944576715079738) (lf 647215) (lf 647215)) (node (lf 8633859947400709554314) (lf 8486457135990288580660) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436448785) (lf 138004279885860) (lf 5436448785) (lf 5436448785)) (node (lf 136905574121688) (lf 1071984265803972646) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12147925125) (lf 131950724382820) (lf 12147925125) (lf 12147925125)) (node (lf 12148170899) (lf 8855392024062220468288) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 7674476113383164837896) (lf 16711950553) (lf 16711950553)) (lf 3326241)) (node (node (lf 4228128799) (lf 1116978477548650524) (lf 4228128799) (lf 4228128799)) (node (lf 1581121) (lf 1117015860944044122) (lf 1581121) (lf 1581121)) (node (lf 1603345245796859940) (lf 7453151215494289850380) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 774711497837576199) (lf 13221798021) (lf 13221798021)) (node (lf 10846892702916925472774) (lf 9150449846254446313516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 44535388872717) (lf 1130488178931875862) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723713616) (lf 7231844337501482516506) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7600842271574581133446) (lf 1116998269764829248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15906218149) (lf 1053941275965554740) (lf 15906218149) (lf 15906218149)) (node (lf 1080987069898670224) (lf 1130517867088445482) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3187075) (lf 1044946177378304068) (lf 3187075) (lf 3187075))) (node (node (lf 10805747849) (lf 1117024658312331376) (lf 10805747849) (lf 10805747849)) (node (lf 12819259543) (lf 9150620994035402981440) (lf 12819259543) (lf 12819259543)) (node (lf 1826911) (lf 7231862342004387381256) (lf 1826911) (lf 1826911)) (lf 3522861)) (node (node (lf 14966579351) (lf 7822194198753371848744) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 9150621011627589025888) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394278) (lf 7674566187574735667212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457381))) (node (node (node (lf 756683911430455428) (lf 1116985075893731368) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1333088032240467976) (lf 8486511174787770613804) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8707854109071898132676) (lf 1130496975293464602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2007267) (lf 8191246169420499304480) (lf 2007267) (lf 2007267))) (node (node (lf 14027071633) (lf 1080980468130512980) (lf 14027071633) (lf 14027071633)) (node (lf 16040452267) (lf 954865382295502906) (lf 16040452267) (lf 16040452267)) (node (lf 121510330785941) (lf 1130534361507938372) (lf 121510330785941) (lf 121510330785941)) (node (lf 3260681) (lf 1071984267951456326) (lf 3260681) (lf 3260681))) (node (node (lf 85231410240267290920763402) (lf 8633850931400998748188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 171531867521076) (lf 8634085144969901506636) (lf 171531867521076) (lf 171531867521076)) (node (lf 1585320401457315920) (lf 7305793433487435923464) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211583)) (node (node (lf 12953329821) (lf 8264979106917989695528) (lf 12953329821) (lf 12953329821)) (node (lf 116561924366530) (lf 138001460928574) (lf 116561924366530) (lf 116561924366530)) (node (lf 61030076604459) (lf 8191264172823892541452) (lf 61030076604459) (lf 61030076604459)) (lf 3375473))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 12953329809) (lf 864783493472190504) (lf 12953329809) (lf 12953329809)) (node (lf 1630279) (lf 1130480481410842632) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 1044957168736649228) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 614411) (lf 954857688062918700) (lf 614411) (lf 614411)) (node (lf 15637749927) (lf 1116987273641754668) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 1130517866014703642) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 1071984265401319456) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 123154631229530) (lf 1812127763) (lf 1812127763)) (node (lf 12953444525) (lf 1035930175722438714) (lf 12953444525) (lf 12953444525)) (node (lf 9003002018649834406036) (lf 138004280164422) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 1044953874765119568) (lf 3293453) (lf 3293453))) (node (node (lf 102814874558611) (lf 8264952078723155656732) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 1117004865827799116) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1044942874816839688) (lf 123710025179297) (lf 123710025179297)) (lf 3440961))) (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1053934678895706152) (lf 12013854883) (lf 12013854883)) (node (lf 5973352457) (lf 666609718516678668) (lf 5973352457) (lf 5973352457)) (node (lf 1080994218401956012) (lf 8191264177221939052564) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 6346382602072256233604) (lf 1053941278180196404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267570048622602) (lf 9150449850652492824628) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1130534359092019232) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 7674728331454972461094) (lf 2007221) (lf 2007221))) (node (node (lf 10182836931262867980292) (lf 1080987064931844192) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1080969475363537064) (lf 9150666026733141884986) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 8120901717) (lf 1130534363252768862) (lf 8120901717) (lf 8120901717)) (lf 3195163)) (node (node (lf 88521223397517) (lf 8486421093999130017820) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362592315) (lf 1117009263874310228) (lf 4362592315) (lf 4362592315)) (node (lf 7181459491) (lf 1044957168468213768) (lf 7181459491) (lf 7181459491)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 756690508365234204) (lf 4630683653) (lf 4630683653)) (node (lf 99517413531813) (lf 8264952087519248678956) (lf 99517413531813) (lf 99517413531813)) (node (lf 129206375243971) (lf 1130534357749841932) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994799) (lf 1044926383081701398) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433745) (lf 105562176700480) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 98962758123572) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192721) (lf 1130511269750145062) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056413) (lf 1044953872214982698) (lf 2056413) (lf 2056413))) (node (node (lf 7822230220957683957892) (lf 1053968763756265483) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550824083) (lf 1053947873035239488) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275482) (lf 5903633718300100444168) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260711)) (node (node (lf 4228112407) (lf 1035913683048103964) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 1053968763756265562) (lf 1597507) (lf 1597507)) (node (lf 1612345298024710182) (lf 8781316788803793485836) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 3490139))) (node (node (node (lf 581639) (lf 92368305602600) (lf 581639) (lf 581639)) (node (lf 11342766243) (lf 8265096202707324796972) (lf 11342766243) (lf 11342766243)) (node (lf 114912724082885) (lf 1130507970141470742) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194321) (lf 8191120065332397817882) (lf 16175194321) (lf 16175194321))) (node (node (lf 2214731785) (lf 112159246549068) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8855491096656953032756) (lf 4228243499) (lf 4228243499)) (node (lf 745555) (lf 1130511271360757822) (lf 745555) (lf 745555)) (node (lf 3285391) (lf 1044953873959813188) (lf 3285391) (lf 3285391))) (node (node (lf 972865490509791368) (lf 7527028272577902870556) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 104465551376534) (lf 8486457149184428113996) (lf 104465551376534) (lf 104465551376534)) (node (lf 6376087583) (lf 7231871349203642138632) (lf 6376087583) (lf 6376087583)) (lf 3178809)) (node (node (lf 10625612834976808796176) (lf 8633850937998068514856) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 1080990361923141732) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 7674593209172499939340) (lf 136905372803303) (lf 136905372803303)) (lf 3424615)))) (node (node (node (node (lf 286739) (lf 3473779) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 9150449844055423057960) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 126457193447558) (lf 1130493675550572552) (lf 126457193447558) (lf 126457193447558)) (node (lf 129207851638955) (lf 6125012668180596998164) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 94567328940076) (lf 1663115) (lf 1663115)) (node (lf 128104447385737) (lf 9150638997438796218412) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 1130534358689366042) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 7305793448880598712356) (lf 2056371) (lf 2056371))) (node (node (lf 10134659219) (lf 128651921014874) (lf 10134659219) (lf 10134659219)) (node (lf 16174817455) (lf 1008908577824047162) (lf 16174817455) (lf 16174817455)) (node (lf 6376071239) (lf 999910175803162698) (lf 6376071239) (lf 6376071239)) (node (lf 3260687) (lf 1071984269159415896) (lf 3260687) (lf 3260687))) (node (node (lf 837755303000948874) (lf 9150395794262824747036) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1414164371814563866) (lf 1008922871206723668) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123709622460577) (lf 8191246156226359771144) (lf 123709622460577) (lf 123709622460577)) (lf 3457353))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 8634085125178692206632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 1130488178260787212) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1044957169273520148) (lf 7584211047) (lf 7584211047))) (node (node (lf 7527046286980775231620) (lf 1116991672963498036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 102815948431523) (lf 918833286741590068) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1130507971080994852) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 1044943976341749798) (lf 2039929) (lf 2039929))) (node (node (lf 12147925139) (lf 126452897726564) (lf 12147925139) (lf 12147925139)) (node (lf 1080969475229286544) (lf 918839883811356736) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 6510288981) (lf 5460866824533992112136) (lf 6510288981) (lf 6510288981)) (lf 3391773)) (node (node (lf 990879889489084564) (lf 954848889621086236) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953575611) (lf 8855491114249139077204) (lf 12953575611) (lf 12953575611)) (node (lf 15772442819) (lf 5903624713299868942348) (lf 15772442819) (lf 15772442819)) (lf 3424597))) (node (node (node (lf 11074084997) (lf 85771235835932) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 837764095402262572) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1053955576194228362) (lf 1130496974890811412) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 1080995317913600174) (lf 7674737329858134196246) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695883) (lf 105559827677195) (lf 1695883) (lf 1695883)) (node (lf 164929764360204) (lf 1116991671688183860) (lf 164929764360204) (lf 164929764360204)) (node (lf 132506252353743) (lf 1130525563401519142) (lf 132506252353743) (lf 132506252353743)) (node (lf 137455329968348) (lf 8191291221909447508030) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1302679) (lf 1117019160485757030) (lf 1302679) (lf 1302679)) (node (lf 3557072917) (lf 8634085138372831739968) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 1044917586049024008) (lf 15101305045) (lf 15101305045)) (lf 3195179)) (node (node (lf 10805829783) (lf 8634112140179386712092) (lf 10805829783) (lf 10805829783)) (node (lf 5570650179) (lf 1117021358502264922) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095)) (lf 3408225))) (node (node (node (lf 1630343) (lf 92365687947275) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 9150539918246993887276) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849541) (lf 1130517865746268182) (lf 121509793849541) (lf 121509793849541)) (node (lf 1085498367919587536) (lf 1044953871141240858) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10805715085) (lf 1008922874092453972) (lf 10805715085) (lf 10805715085)) (node (lf 7449600047) (lf 864793389076840506) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 1130522266477199422) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 7969930297422576746566) (lf 3449251) (lf 3449251))) (node (node (lf 118757994430600) (lf 8633832917002489233436) (lf 118757994430600) (lf 118757994430600)) (node (lf 135252682260630) (lf 112156897656908) (lf 135252682260630) (lf 135252682260630)) (node (lf 15034212510) (lf 8191102041038283653128) (lf 15034212510) (lf 15034212510)) (lf 3309881)) (node (node (lf 10625756967207516209168) (lf 810740297943646248) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 6778626117) (lf 1117024657037197412) (lf 6778626117) (lf 6778626117)) (node (lf 136355549880550) (lf 8191120057635816423436) (lf 136355549880550) (lf 136355549880550)) (lf 3441003)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 954855486019764264) (lf 2886000675) (lf 2886000675)) (node (lf 5973270597) (lf 1130512367248523272) (lf 5973270597) (lf 5973270597)) (node (lf 9224435015574619766954) (lf 7231844334202947633172) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81000833945388945089052676) (lf 864790093561856052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747504683) (lf 9150422829054728552500) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1130496975696117792) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 8191246171619522560036) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 136348770959450) (lf 12013756563) (lf 12013756563)) (node (lf 12953428113) (lf 1053944574500438074) (lf 12953428113) (lf 12953428113)) (node (lf 6376022039) (lf 972891876573773904) (lf 6376022039) (lf 6376022039)) (lf 3195157)) (node (node (lf 18143888236557) (lf 864776896402423836) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1117009263874228308) (lf 105015911211163) (lf 105015911211163)) (node (lf 1013431976446263456) (lf 1044946173351772168) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244363))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 1080956277062664232) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960495) (lf 1044923084546768918) (lf 7449960495) (lf 7449960495))) (node (node (lf 385035) (lf 1008908580441292858) (lf 385035) (lf 385035)) (node (lf 129205167022243) (lf 954862083089530932) (lf 129205167022243) (lf 129205167022243)) (node (lf 6510223439) (lf 1130517866685792292) (lf 6510223439) (lf 6510223439)) (node (lf 136905708437736) (lf 1044949473899970598) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10537312389) (lf 131948912345095) (lf 10537312389) (lf 10537312389)) (node (lf 1482931) (lf 954868680830386240) (lf 1482931) (lf 1482931)) (node (lf 136904298930389) (lf 6124949611188743929864) (lf 136904298930389) (lf 136904298930389)) (lf 3211553)) (node (node (lf 1302559) (lf 85768618590236) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 1035951066443415642) (lf 12819325103) (lf 12819325103)) (node (lf 1603345245797105732) (lf 7010429357724455305228) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3359063))) (node (node (node (lf 13221601413) (lf 1053928084040663068) (lf 13221601413) (lf 13221601413)) (node (lf 810742502000967812) (lf 864785692495446060) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 1103503964429336596) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723713616) (lf 1071984264730230806) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433759) (lf 1080969472745799744) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 8855446060660679245876) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 1130511270018580522) (lf 132506252353681) (lf 132506252353681)) (node (lf 25636356158) (lf 8191246189211708604484) (lf 25636356158) (lf 25636356158))) (node (node (lf 10805764233) (lf 1117021358502264843) (lf 10805764233) (lf 10805764233)) (node (lf 134152566751380) (lf 1080969471202197568) (lf 134152566751380) (lf 134152566751380)) (node (lf 14832803997) (lf 6125039683181291503624) (lf 14832803997) (lf 14832803997)) (lf 3391789)) (node (node (lf 12819095707) (lf 9150666010240467468316) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1080987063388242016) (lf 14161584323) (lf 14161584323)) (node (lf 135805726941383) (lf 7231844329804901122060) (lf 135805726941383) (lf 135805726941383)) (lf 3375461))) (node (node (node (lf 9740061023700435124228) (lf 1053934681110429736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 22542605918217) (lf 1053936877918961708) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323589) (lf 1130491477735243802) (lf 130306155323589) (lf 130306155323589)) (node (lf 1666395640378834994) (lf 7231871362397781671968) (lf 1666395640378834994) (lf 1666395640378834994))) (node (node (lf 1187977) (lf 1035944471856726100) (lf 1187977) (lf 1187977)) (node (lf 1958063) (lf 8633995063081749282874) (lf 1958063) (lf 1958063)) (node (lf 102762974708232082422267924) (lf 1130512371275055172) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3178761) (lf 1044953874094030918) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 7084324429206577840156) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120606761) (lf 1117004865827717196) (lf 8120606761) (lf 8120606761)) (node (lf 1843297) (lf 7969759126551875895304) (lf 1843297) (lf 1843297)) (lf 3473723)) (node (node (lf 12953329823) (lf 8633886966795087544360) (lf 12953329823) (lf 12953329823)) (node (lf 55531042086981) (lf 137998105485324) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549880488) (lf 7453376395475658784780) (lf 136355549880488) (lf 136355549880488)) (lf 3211631)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 8855392010868080934952) (lf 11476967587) (lf 11476967587)) (node (lf 5973270537) (lf 1130522262853320712) (lf 5973270537) (lf 5973270537)) (node (lf 15906726061) (lf 7305793440084505690132) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 98965107015732) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831894059) (lf 8265006135112823734324) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 1130514567882424352) (lf 14027448523) (lf 14027448523)) (node (lf 958549) (lf 1044957170347261988) (lf 958549) (lf 958549))) (node (node (lf 29139004465171) (lf 123154631262304) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817449) (lf 8855473085556978401338) (lf 16174817449) (lf 16174817449)) (node (lf 1540279456575832086) (lf 134705745428568) (lf 1540279456575832086) (lf 1540279456575832086)) (lf 3227927)) (node (node (lf 1279039888305635340) (lf 9150449837458353291292) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1126004372998013082) (lf 8855446078252865290324) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7181475939) (lf 1044949471886704648) (lf 7181475939) (lf 7181475939)) (lf 3375437))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 9150666016837537234984) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99740291233317385855918090) (lf 1130514566540247052) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507192090831) (lf 6272640665065582018582) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 81605370723245044590002182) (lf 1080966174479351866) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 8634031088580233429044) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 62128917192781) (lf 1103512761596231716) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056427) (lf 1044942877098541098) (lf 2056427) (lf 2056427))) (node (node (lf 14295408773) (lf 136347495727111) (lf 14295408773) (lf 14295408773)) (node (lf 1532083) (lf 9150539929242110165056) (lf 1532083) (lf 1532083)) (node (lf 136354476007636) (lf 7231790284410349322248) (lf 136354476007636) (lf 136354476007636)) (lf 3178789)) (node (node (lf 6375612447) (lf 1008892085149630492) (lf 6375612447) (lf 6375612447)) (node (lf 4362592289) (lf 126450683117658) (lf 4362592289) (lf 4362592289)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (lf 3359067))) (node (node (node (lf 7231862348606289805445) (lf 774711503944515624) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811084653856798556166) (lf 918828888023990316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104516) (lf 1130491477466808342) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 24696987728) (lf 8191093043734633545754) (lf 24696987728) (lf 24696987728))) (node (node (lf 1187857) (lf 1116998270033264704) (lf 1187857) (lf 1187857)) (node (lf 15906218125) (lf 1080962874132430900) (lf 15906218125) (lf 15906218125)) (node (lf 1080987069898653840) (lf 1130522265135022122) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 14563942549) (lf 6346436651858344083484) (lf 14563942549) (lf 14563942549)) (node (lf 12013854871) (lf 8855491103254022799424) (lf 12013854871) (lf 12013854871)) (node (lf 6510338139) (lf 7305649318299359805448) (lf 6510338139) (lf 6510338139)) (lf 3375413)) (node (node (lf 14966841503) (lf 774711500924616744) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8855491120846208843872) (lf 15235342531) (lf 15235342531)) (node (lf 8781695141208057757862) (lf 8191075021639542636556) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506533))) (node (node (node (lf 1138699) (lf 810742494416699399) (lf 1138699) (lf 1138699)) (node (lf 11342766245) (lf 8634085127377715462188) (lf 11342766245) (lf 11342766245)) (node (lf 8117504253868195217548) (lf 1130507970409906202) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007251) (lf 8191291205416773091360) (lf 2007251) (lf 2007251))) (node (node (lf 1712273) (lf 1117009263874179079) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 8634031091878768312378) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 1130514570432561222) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293449) (lf 8191291228506517274698) (lf 3293449) (lf 3293449))) (node (node (lf 85232590831888008332066826) (lf 9150359765465805717532) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 171531867422760) (lf 9150593979034708475980) (lf 171531867422760) (lf 171531867422760)) (node (lf 1585320401457315872) (lf 7453367386077380771848) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244351)) (node (node (lf 15100813469) (lf 8633913988392851816488) (lf 15100813469) (lf 15100813469)) (node (lf 954875284410613892) (lf 138001997799494) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 58830516477995) (lf 8191291194421656813580) (lf 58830516477995) (lf 58830516477995)) (lf 3408241))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 15100813457) (lf 8265006128515753967656) (lf 15100813457) (lf 15100813457)) (node (lf 843847) (lf 1130485978969063432) (lf 843847) (lf 843847)) (node (lf 131407546245347) (lf 8781650055176219508748) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1155211) (lf 94564040146951) (lf 1155211) (lf 1155211)) (node (lf 128104447402121) (lf 8634112148975479734316) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 1130522264061280282) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 7674593222366639472676) (lf 2023603) (lf 2023603))) (node (node (lf 5570224147) (lf 126452897726554) (lf 5570224147) (lf 5570224147)) (node (lf 16174669997) (lf 1053944574500356154) (lf 16174669997) (lf 16174669997)) (node (lf 9002984002601856041108) (lf 1130534361642156102) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162383) (lf 1044957173300052048) (lf 3162383) (lf 3162383))) (node (node (lf 6862900449933387776138) (lf 810733701544968220) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32439015923739) (lf 9150621000632472748108) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 8781532959386884407304) (lf 123710025113761) (lf 123710025113761)) (lf 3522881))) (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1116985074618417192) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658427460) (lf 1103463281961631756) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1957999) (lf 8191291198819703324692) (lf 1957999) (lf 1957999))) (node (node (lf 7526974222789667537028) (lf 1080962875676033076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884532267569981440010) (lf 7822338320538517733428) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 1130494776941264932) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 7969876236634862157862) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046450943836164) (lf 1080987065200279648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080959579624636560) (lf 7822338327135587500096) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 794713) (lf 130857453920366) (lf 794713) (lf 794713)) (lf 3244315)) (node (node (lf 86322065875085) (lf 8633995046589074866204) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592287) (lf 8634112170965712289876) (lf 4362592287) (lf 4362592287)) (node (lf 15772475619) (lf 1071984263790706696) (lf 15772475619) (lf 15772475619)) (lf 3342673))) (node (node (node (lf 4630814725) (lf 774704907143184412) (lf 4630814725) (lf 4630814725)) (node (lf 95119098552453) (lf 8633886968994110799916) (lf 95119098552453) (lf 95119098552453)) (node (lf 129206509461699) (lf 1130485979774369812) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913796814) (lf 8781397859094644441110) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695889) (lf 1008911878707740736) (lf 1695889) (lf 1695889)) (node (lf 1351104630041640972) (lf 1035926877187555380) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298487312) (lf 1130512369261789222) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007277) (lf 1044957170749915178) (lf 2007277) (lf 2007277))) (node (node (lf 1237015) (lf 1080990363466727526) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 1116998268757950528) (lf 1482805) (lf 1482805)) (node (lf 1558297154224209946) (lf 6124994647185017716744) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309863)) (node (node (lf 6375596055) (lf 1053928081826021404) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1080990361923141722) (lf 5033730115) (lf 5033730115)) (node (lf 1612349146650951718) (lf 1044917586317459468) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 3539291))) (node (node (node (lf 1122439) (lf 1008898684568207400) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 954857685714108460) (lf 127004935774371) (lf 127004935774371)) (node (lf 121510062301387) (lf 1130511268676403222) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175177961) (lf 8191264180520473935898) (lf 16175177961) (lf 16175177961))) (node (node (lf 5435957257) (lf 112159514984524) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 9150639001836842729524) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 1130512370872401982) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 1071984267817238596) (lf 3293443) (lf 3293443))) (node (node (lf 118757994446996) (lf 756690505345335324) (lf 118757994446996) (lf 118757994446996)) (node (lf 135252682358950) (lf 8634031101774372962380) (lf 135252682358950) (lf 135252682358950)) (node (lf 778271) (lf 7305658325498614562824) (lf 778271) (lf 778271)) (lf 3211577)) (node (node (lf 10625756950164884652048) (lf 9150359772062875484200) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5704818755) (lf 1117019159478976612) (lf 5704818755) (lf 5704818755)) (node (lf 132506789404841) (lf 7231889365801174908940) (lf 132506789404841) (lf 132506789404841)) (lf 3457383)))) (node (node (node (node (lf 548883) (lf 3506547) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 7822338313941447966760) (lf 1335331) (lf 1335331)) (node (lf 126457663250566) (lf 1130494775062216712) (lf 126457663250566) (lf 126457663250566)) (node (lf 9224444023324234498250) (lf 7231817312605183361044) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1155085) (lf 1035922479140667403) (lf 1155085) (lf 1155085)) (node (lf 15637749897) (lf 9150666019036560490540) (lf 15637749897) (lf 15637749897)) (node (lf 7449747535) (lf 1103472079396962336) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 7674728330355460833316) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 128652189450330) (lf 10403094675) (lf 10403094675)) (node (lf 12953428137) (lf 8634085135074296856634) (lf 12953428137) (lf 12953428137)) (node (lf 6376071191) (lf 1130525565817438282) (lf 6376071191) (lf 6376071191)) (node (lf 3293455) (lf 1071984269562069086) (lf 3293455) (lf 3293455))) (node (node (lf 837756402512576650) (lf 837755298638151708) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1414162721943142426) (lf 116554944168020) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1013431976714764496) (lf 1044943974328483848) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490121))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 9150593959243499175976) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 1130491476795719692) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210991) (lf 6125012669280108625942) (lf 7584210991) (lf 7584210991))) (node (node (lf 253969) (lf 102263910252602) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 8486421107193269551156) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040845519) (lf 1130512369127571492) (lf 16040845519) (lf 16040845519)) (node (lf 206716307144792) (lf 1044946175365038118) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14295408787) (lf 126450683117579) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 9150503900445091135552) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 5534653800828964536328) (lf 66526963769429) (lf 66526963769429)) (lf 3440925)) (node (node (lf 990879889489084556) (lf 8634031075386093895708) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691405471) (lf 9150639019429028773972) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772442787) (lf 6051198665889813790732) (lf 15772442787) (lf 15772442787)) (lf 3473749))) (node (node (node (lf 13221568645) (lf 1035913683047514123) (lf 13221568645) (lf 13221568645)) (node (lf 810742502202319010) (lf 8633913990591875072044) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1053954476615417994) (lf 1130507970007253012) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080995317645164718) (lf 7969885235038023893014) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302663) (lf 105562445217856) (lf 1302663) (lf 1302663)) (node (lf 11611234469) (lf 1008905279289163828) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353741) (lf 138004279902246) (lf 132506252353741) (lf 132506252353741)) (node (lf 7449862207) (lf 1044953873557159998) (lf 7449862207) (lf 7449862207))) (node (node (lf 10805764245) (lf 1117019159478976523) (lf 10805764245) (lf 10805764245)) (node (lf 11363716796102272647188) (lf 9150593972437638709312) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 5903651732698609958920) (lf 15101305037) (lf 15101305037)) (lf 3244331)) (node (node (lf 12819112095) (lf 9150620974244193681436) (lf 12819112095) (lf 12819112095)) (node (lf 6644392003) (lf 1117024657037197402) (lf 6644392003) (lf 6644392003)) (node (lf 131407277777063) (lf 7231817308207136849932) (lf 131407277777063) (lf 131407277777063)) (lf 3440993))) (node (node (node (lf 1122313) (lf 92368305684520) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 1008900880974168108) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 112713566560397) (lf 1130525562327777302) (lf 112713566560397) (lf 112713566560397)) (node (lf 811091) (lf 1071984264998666266) (lf 811091) (lf 811091))) (node (node (lf 1187981) (lf 116557293060180) (lf 1187981) (lf 1187981)) (node (lf 1433771) (lf 864793389747929146) (lf 1433771) (lf 1433771)) (node (lf 46734814781461) (lf 1130525565012131902) (lf 46734814781461) (lf 46734814781461)) (node (lf 3482023) (lf 8191291226307494019142) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 8855193845887406506012) (lf 1269787) (lf 1269787)) (node (lf 1107989973884518550) (lf 1035940071327088716) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123160269275294) (lf 1044926382142177288) (lf 123160269275294) (lf 123160269275294)) (lf 3359035)) (node (node (lf 10805829789) (lf 8264952085320225423400) (lf 10805829789) (lf 10805829789)) (node (lf 6778691653) (lf 9150639029324633423974) (lf 6778691653) (lf 6778691653)) (node (lf 1117024664621465768) (lf 7453367388276404027404) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 3422904355) (lf 8265096200508301541416) (lf 3422904355) (lf 3422904355)) (node (lf 4765294601) (lf 1130514566271811592) (lf 4765294601) (lf 4765294601)) (node (lf 9224444022773874507946) (lf 7231862348601457147924) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 81000834017446539126980612) (lf 954862086109429812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 7527136372163099492404) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 1130507970812559392) (lf 6375989319) (lf 6375989319)) (node (lf 2007157) (lf 1044943976207532068) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 123152013983751) (lf 14161240211) (lf 14161240211)) (node (lf 16174817453) (lf 1080966172667314234) (lf 16174817453) (lf 16174817453)) (node (lf 6375923735) (lf 1130525566220091472) (lf 6375923735) (lf 6375923735)) (lf 3227925)) (node (node (lf 15944730714125) (lf 864776897073512476) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1008922871475208276) (lf 102816351084699) (lf 102816351084699)) (node (lf 1013430876934635680) (lf 8781559980984648679432) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260747))) (node (node (node (lf 872488965) (lf 3408255) (lf 872488965) (lf 872488965)) (node (lf 55528894308389) (lf 1116985074618499112) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979607107) (lf 1130507969470382092) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449927727) (lf 7231862349700968775702) (lf 7449927727) (lf 7449927727))) (node (node (lf 385031) (lf 1053944574500093959) (lf 385031) (lf 385031)) (node (lf 6862972516324592599178) (lf 8265096207105371308084) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6510223437) (lf 1130525563267301412) (lf 6510223437) (lf 6510223437)) (node (lf 136905708437720) (lf 8191327237512327004198) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12147990677) (lf 131950455947364) (lf 12147990677) (lf 12147990677)) (node (lf 12550840499) (lf 8486457142587358347328) (lf 12550840499) (lf 12550840499)) (node (lf 15101272277) (lf 7231754255613330292744) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 2214846491) (lf 1035913683048022044) (lf 2214846491) (lf 2214846491)) (node (lf 12819325087) (lf 1053965465221333082) (lf 12819325087) (lf 12819325087)) (node (lf 1603345245797105700) (lf 7231790286609372577804) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3408215))) (node (node (node (lf 11074183301) (lf 1116978478555529244) (lf 11074183301) (lf 11074183301)) (node (lf 810742502202318980) (lf 8265006130714777223212) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388921869) (lf 1130525562193559572) (lf 44535388921869) (lf 44535388921869)) (node (lf 24696987758) (lf 6051252716781923729434) (lf 24696987758) (lf 24696987758))) (node (node (lf 1695903) (lf 1080969471201902603) (lf 1695903) (lf 1695903)) (node (lf 130303739125925) (lf 9150593965840568942644) (lf 130303739125925) (lf 130303739125925)) (node (lf 1080987069898670284) (lf 1130512369530224682) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 210014103650366) (lf 1044943978355015748) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14563942551) (lf 1117021359777448042) (lf 14563942551) (lf 14563942551)) (node (lf 1098977826827436180) (lf 1116998268758032448) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14832738461) (lf 7453205256490795139080) (lf 14832738461) (lf 14832738461)) (lf 3440941)) (node (node (lf 14966579355) (lf 6641602578033813061672) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1117015860944076896) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7305631306099873546252) (lf 131407143297191) (lf 131407143297191)) (lf 3391845))) (node (node (node (lf 11342520453) (lf 1080956278606266408) (lf 11342520453) (lf 11342520453)) (node (lf 2751782921) (lf 1116987273641672748) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 1130493676758532122) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023669) (lf 7674593220167616217120) (lf 2023669) (lf 2023669))) (node (node (lf 14026940553) (lf 1053958868151468039) (lf 14026940553) (lf 14026940553)) (node (lf 11745452199) (lf 9150503897146556252218) (lf 11745452199) (lf 11745452199)) (node (lf 12544308434414017740820) (lf 1130522266879852612) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3211529) (lf 1044957172628963398) (lf 3211529) (lf 3211529))) (node (node (lf 50031738740763) (lf 774704903854850076) (lf 50031738740763) (lf 50031738740763)) (node (lf 8120705065) (lf 1008918473428697164) (lf 8120705065) (lf 8120705065)) (node (lf 53332689952801) (lf 1044928581165465608) (lf 53332689952801) (lf 53332689952801)) (lf 3506491)) (node (node (lf 15100813471) (lf 9150395800859894513704) (lf 15100813471) (lf 15100813471)) (node (lf 117111747289283) (lf 137999045009434) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 7674737324360576057356) (lf 1925227) (lf 1925227)) (lf 3285391)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 9150539916047970631720) (lf 12013838499) (lf 12013838499)) (node (lf 5973352517) (lf 1130525561388253192) (lf 5973352517) (lf 5973352517)) (node (lf 16175177933) (lf 8191237155624174780436) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479093893) (lf 98965375451188) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831861283) (lf 864790091213045812) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 1130517866417356832) (lf 14027448519) (lf 14027448519)) (node (lf 958517) (lf 1071984265669754916) (lf 958517) (lf 958517))) (node (node (lf 46732801122323) (lf 1035951068658057312) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174620817) (lf 9150620990736868098106) (lf 16174620817) (lf 16174620817)) (node (lf 1777753) (lf 138004280311896) (lf 1777753) (lf 1777753)) (lf 3277079)) (node (node (lf 1279038238836817932) (lf 918820091930968092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126002723126591642) (lf 9150593983432754987092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6778806339) (lf 8191327221019652587528) (lf 6778806339) (lf 6778806339)) (lf 3457357))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552483) (lf 6862999537914772619308) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291233317385788735498) (lf 1130517865075179532) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 7305658333195195957270) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1187979) (lf 1116994971229945914) (lf 1187979) (lf 1187979)) (node (lf 8633913990596238000266) (lf 8855392017465150701620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750395921) (lf 1130534359360454692) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056379) (lf 1044943976610185258) (lf 2056379) (lf 2056379))) (node (node (lf 14295670933) (lf 136348502524004) (lf 14295670933) (lf 14295670933)) (node (lf 1466531) (lf 1008911876090445888) (lf 1466531) (lf 1466531)) (node (lf 52232909840411) (lf 7305577260705321746440) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 2080595991) (lf 8486511165991677591580) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 128649974808666) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 7969660049559096819724) (lf 61029808136231) (lf 61029808136231)) (lf 3391835))) (node (node (node (lf 73735) (lf 774711497837576203) (lf 73735) (lf 73735)) (node (lf 10847144904496058220550) (lf 8486421102795223040044) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12248998395249496195084) (lf 1130493676490096662) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175194349) (lf 7231871359099246788634) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140957193) (lf 954875280248963148) (lf 1140957193) (lf 1140957193)) (node (lf 1062944631225090188) (lf 1116991671688265780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 1130525563669954602) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 8191291225207982391364) (lf 3219847) (lf 3219847))) (node (node (lf 14563844233) (lf 6641584557038233780252) (lf 14563844233) (lf 14563844233)) (node (lf 12819161239) (lf 9150639008433912496192) (lf 12819161239) (lf 12819161239)) (node (lf 6510338139) (lf 7674584199774221926408) (lf 6510338139) (lf 6510338139)) (lf 3391797)) (node (node (lf 8191210140627843104918) (lf 8264916056523206393896) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14161633475) (lf 9150639026026098540640) (lf 14161633475) (lf 14161633475)) (node (lf 9076843046387410583718) (lf 1044923083875680268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539301))) (node (node (node (lf 106507) (lf 810742499986800684) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 9150593961442522431532) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707800064226900869260) (lf 1130511268944838682) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 8191327234213792120864) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1117009264881107028) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 9150539925943575281722) (lf 16040452263) (lf 16040452263)) (node (lf 119311307415701) (lf 1130517868967493702) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 8191327257303536304202) (lf 3178765) (lf 3178765))) (node (node (lf 85232590957989897477251082) (lf 7527082315773431414812) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 171531867521064) (lf 1035940071327170636) (lf 171531867521064) (lf 171531867521064)) (node (lf 1585320401054597152) (lf 7674728314962298044424) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277119)) (node (node (lf 106113677893777) (lf 9150422822457658785832) (lf 106113677893777) (lf 106113677893777)) (node (lf 112163408068740) (lf 138002668888144) (lf 112163408068740) (lf 112163408068740)) (node (lf 1630363545429098570) (lf 1044949472155140108) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3441009))))) (node (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 15101075617) (lf 864783494143279144) (lf 15101075617) (lf 15101075617)) (node (lf 113263053914246) (lf 1130488177992351752) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407411962027) (lf 1071984264059142156) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269899) (lf 94567060422700) (lf 1269899) (lf 1269899)) (node (lf 11342749833) (lf 9150620983040286703660) (lf 11342749833) (lf 11342749833)) (node (lf 5436465227) (lf 1130525562596212762) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 8191102056431446442020) (lf 2056419) (lf 2056419))) (node (node (lf 3422773267) (lf 126450683035659) (lf 3422773267) (lf 3422773267)) (node (lf 12953444521) (lf 1080966172667232314) (lf 12953444521) (lf 12953444521)) (node (lf 9003002017000365523092) (lf 1130517869235929162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 8781650092559614853200) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 8486313007608072929308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414164371814629418) (lf 9150639015030982262860) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709890961617) (lf 7674737322161552801800) (lf 123709890961617) (lf 123709890961617)) (lf 3547567))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 1008898682219397160) (lf 12013887651) (lf 12013887651)) (node (lf 1477229060987322376) (lf 1130484879725854732) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 62129856929895) (lf 1044949472692011028) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046280383705464964) (lf 1080962875944468532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 96218878664867) (lf 918833286070501428) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 1103475378200330276) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 7674737338654227218470) (lf 2040055) (lf 2040055))) (node (node (lf 10182981059645553156100) (lf 1117015861950873696) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1080969475363537040) (lf 918839883140268096) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 8120967257) (lf 134706148212846) (lf 8120967257) (lf 8120967257)) (lf 3277083)) (node (node (lf 88521223348365) (lf 9150503880653881835548) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341807) (lf 8855473099850629562452) (lf 4228341807) (lf 4228341807)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (lf 3375445))) (node (node (node (lf 9463472261) (lf 810733703893778460) (lf 9463472261) (lf 9463472261)) (node (lf 99517145063557) (lf 9150395803058917769260) (lf 99517145063557) (lf 99517145063557)) (node (lf 927853687049044106) (lf 1130488178797658132) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1080995317913796782) (lf 7305676347593705472022) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1302667) (lf 105559827677191) (lf 1302667) (lf 1302667)) (node (lf 164929764409380) (lf 1053941275965472820) (lf 164929764409380) (lf 164929764409380)) (node (lf 123709085573325) (lf 1130514568285077542) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007261) (lf 8781650071668893925418) (lf 2007261) (lf 2007261))) (node (node (lf 1252017190627065862) (lf 1080990361923141643) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 3557187621) (lf 1008911876358930496) (lf 3557187621) (lf 3557187621)) (node (lf 1558295504352788506) (lf 7305586267904576503816) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408169)) (node (node (lf 6375858207) (lf 1080949679992897564) (lf 6375858207) (lf 6375858207)) (node (lf 6644342851) (lf 1117019159478976602) (lf 6644342851) (lf 6644342851)) (node (lf 128108608643271) (lf 6051225687487578062860) (lf 128108608643271) (lf 128108608643271)) (lf 3318163))) (node (node (node (lf 1237127) (lf 92365687947271) (lf 1237127) (lf 1237127)) (node (lf 15503532199) (lf 8486457131592242069548) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323595) (lf 1130512368188047382) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177937) (lf 8191291202118238208026) (lf 16175177937) (lf 16175177937))) (node (node (lf 5436088337) (lf 1035940071326973963) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 9150666023434607001652) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1130514569895690302) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 7674755370644922777670) (lf 3318163) (lf 3318163))) (node (node (lf 118757323341960) (lf 8264898035527627112476) (lf 118757323341960) (lf 118757323341960)) (node (lf 135252682358934) (lf 9150539935839179931724) (lf 135252682358934) (lf 135252682358934)) (node (lf 15034212558) (lf 7674593206973476683784) (lf 15034212558) (lf 15034212558)) (lf 3227961)) (node (node (lf 10625756967207516225564) (lf 7527082322370501181480) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 6778560579) (lf 1080992560946430052) (lf 6778560579) (lf 6778560579)) (node (lf 136904835915945) (lf 7453250294686092181516) (lf 136904835915945) (lf 136904835915945)) (lf 3359083)))) (node (node (node (node (lf 548899) (lf 3252619) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 918826689671823400) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 1130496974085505032) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9224444023324234498218) (lf 6051252713483388846100) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 42334217805837) (lf 1053936880133685292) (lf 42334217805837) (lf 42334217805837)) (node (lf 1044928033423917192) (lf 837768493448773684) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214727) (lf 1130493677161185312) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 8191237164420267802660) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 131950724382810) (lf 10403111059) (lf 10403111059)) (node (lf 11611218065) (lf 9150593969139103825978) (lf 11611218065) (lf 11611218065)) (node (lf 5973270551) (lf 138004280197194) (lf 5973270551) (lf 5973270551)) (lf 3326223)) (node (node (lf 1286173) (lf 837755299309240348) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 1053958868151517268) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976714764448) (lf 7674755336560062316552) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162443))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 55528894275619) (lf 1035920280117870632) (lf 55528894275619) (lf 55528894275619)) (node (lf 50032947060803) (lf 1130493675819008012) (lf 50032947060803) (lf 50032947060803)) (node (lf 7449960551) (lf 6125039690877872898070) (lf 7449960551) (lf 7449960551))) (node (node (lf 385041) (lf 1008908577555300359) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 8633995059783214399540) (lf 129205167038635) (lf 129205167038635)) (node (lf 8781650092566125297862) (lf 1103492970386636836) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905775456473) (lf 7969930279830390702118) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 117108525670547) (lf 126453166162020) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 954868680159297600) (lf 3959857203) (lf 3959857203)) (node (lf 8120901717) (lf 5682227753418909384712) (lf 8120901717) (lf 8120901717)) (lf 3522845)) (node (node (lf 990878240020267148) (lf 8855392004271011168284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575599) (lf 9150666041026793046100) (lf 12953575599) (lf 12953575599)) (node (lf 1053968771877191842) (lf 6124985642184786214924) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3490133))) (node (node (node (lf 10000375941) (lf 1035913685531148316) (lf 10000375941) (lf 10000375941)) (node (lf 774711505958748292) (lf 9150422824656682041388) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1053955576127045770) (lf 1130512368053829652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1076488969238724782) (lf 8191246163922941165590) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1433735) (lf 1035933474257108999) (lf 1433735) (lf 1433735)) (node (lf 11611234445) (lf 8486511179185817124916) (lf 11611234445) (lf 11611234445)) (node (lf 123709085556881) (lf 1130534359494672422) (lf 123709085556881) (lf 123709085556881)) (node (lf 25636487262) (lf 7674737355146901635140) (lf 25636487262) (lf 25636487262))) (node (node (lf 10134659209) (lf 1117019160754192486) (lf 10134659209) (lf 10134659209)) (node (lf 99517816152213) (lf 1035933474257403968) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101304989) (lf 6125012661583527231496) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 14966595743) (lf 8855491083462813499420) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1035951066443448416) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 6051252709085342334988) (lf 128108608413863) (lf 128108608413863)) (lf 3490145))) (node (node (node (lf 2751537157) (lf 1035920282332479528) (lf 2751537157) (lf 2751537157)) (node (lf 1384489) (lf 94564711612460) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 138004279771158) (lf 121509793849485) (lf 121509793849485)) (node (lf 811059) (lf 6125057710773940551712) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 1035944471588290644) (lf 14026940557) (lf 14026940557)) (node (lf 1433767) (lf 8633941019886220738618) (lf 1433767) (lf 1433767)) (node (lf 12544308436063486623812) (lf 138004280098878) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 1044949476047454278) (lf 3514795) (lf 3514795))) (node (node (lf 32437539397651) (lf 9150341751067296202780) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362510377) (lf 1053954470105006156) (lf 4362510377) (lf 4362510377)) (node (lf 123160269275294) (lf 7231889363602151653384) (lf 123160269275294) (lf 123160269275294)) (lf 3391803)) (node (node (lf 106113677910173) (lf 810740298614734888) (lf 106113677910173) (lf 106113677910173)) (node (lf 5704818693) (lf 9150666050922397696102) (lf 5704818693) (lf 5704818693)) (node (lf 131957033582760) (lf 7969876222341210996748) (lf 131957033582760) (lf 131957033582760)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 954855486690852904) (lf 6644129827) (lf 6644129827)) (node (lf 5973352519) (lf 1130517864806744072) (lf 5973352519) (lf 5973352519)) (node (lf 16175177963) (lf 7305649324896429572116) (lf 16175177963) (lf 16175177963))) (node (node (lf 95118293082253) (lf 98965106933812) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831877675) (lf 7822284277342989189172) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1130511269347491872) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 8191291207615796346916) (lf 991349) (lf 991349))) (node (node (lf 7748434236364146507923) (lf 123154362826848) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174653585) (lf 1116994970223149114) (lf 16174653585) (lf 16174653585)) (node (lf 1540282755513466950) (lf 138004280246352) (lf 1540282755513466950) (lf 1540282755513466950)) (lf 3162391)) (node (node (lf 18143888187405) (lf 8486367050803601473564) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 8486511196778003169364) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1859683) (lf 7969930263337716285448) (lf 1859683) (lf 1859683)) (lf 3293515))) (node (node (node (lf 1409359877) (lf 3441023) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 9150620980841263448104) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1130511268005314572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7305649325995941199894) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 385055) (lf 1053944574500093963) (lf 385055) (lf 385055)) (node (lf 8633913991695816810658) (lf 954862083760619572) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7583965261) (lf 134705745002532) (lf 7583965261) (lf 7583965261)) (node (lf 1121531563521933528) (lf 1044953871946547238) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14295474325) (lf 131948912345099) (lf 14295474325) (lf 14295474325)) (node (lf 12148170915) (lf 8634031095177303195712) (lf 12148170915) (lf 12148170915)) (node (lf 16711885013) (lf 7453115184498247565320) (lf 16711885013) (lf 16711885013)) (lf 3277089)) (node (node (lf 2214846487) (lf 1053928081825939484) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 1080987063388209242) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 13134604253569890156580) (lf 7305577262904345001996) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 1116978478823964700) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 864785693166534700) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1130534358286712852) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713616) (lf 6125039693076896153626) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695919) (lf 1116998268757737479) (lf 1695919) (lf 1695919)) (node (lf 11611185293) (lf 1035926877187637300) (lf 11611185293) (lf 11611185293)) (node (lf 1080978823360118928) (lf 1130514568553513002) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162371) (lf 7969903274725300846660) (lf 3162371) (lf 3162371))) (node (node (lf 14563860617) (lf 1117024658043895920) (lf 14563860617) (lf 14563860617)) (node (lf 134152566636692) (lf 8634112159970596012096) (lf 134152566636692) (lf 134152566636692)) (node (lf 1008927826794610844) (lf 7674566185375712411656) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3457325)) (node (node (lf 12819095703) (lf 6862963506918730334248) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8634112177562782056544) (lf 13624729795) (lf 13624729795)) (node (lf 9076870068535266394310) (lf 7453205258689818394636) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3424613))) (node (node (node (lf 11342585993) (lf 1116985075625295912) (lf 11342585993) (lf 11342585993)) (node (lf 2751766537) (lf 1008900881242652716) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323533) (lf 1130494776270176282) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056437) (lf 8191237162221244547104) (lf 2056437) (lf 2056437))) (node (node (lf 1319057) (lf 1080980467862077524) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 8265096210403906191418) (lf 12819226795) (lf 12819226795)) (node (lf 12544308436063486509076) (lf 1130525565414785092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3227913) (lf 8781650087062056714310) (lf 3227913) (lf 3227913))) (node (node (lf 50031738707987) (lf 774704904525938716) (lf 50031738707987) (lf 50031738707987)) (node (lf 171528109326376) (lf 8486511192379956658252) (lf 171528109326376) (lf 171528109326376)) (node (lf 53332287299617) (lf 8781415865796572561416) (lf 53332287299617) (lf 53332287299617)) (lf 3522875)) (node (node (lf 10805813393) (lf 837761895707918376) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289221) (lf 137999716098084) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801099) (lf 1044943974596919308) (lf 61030076801099) (lf 61030076801099)) (lf 3309935)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1008898681950912552) (lf 15235063971) (lf 15235063971)) (node (lf 5436383241) (lf 138004279656456) (lf 5436383241) (lf 5436383241)) (node (lf 16175177901) (lf 8191246162823429537812) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552835717) (lf 1035926879402246196) (lf 112711552835717) (lf 112711552835717)) (node (lf 90067113590792198824411146) (lf 8486367063997741006900) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 1130525562998865952) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 1044928583178731558) (lf 2040053) (lf 2040053))) (node (node (lf 46732801187861) (lf 1035951066443415563) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174817425) (lf 8855491099955487916090) (lf 16174817425) (lf 16174817425)) (node (lf 6510288981) (lf 1130534362850115672) (lf 6510288981) (lf 6510288981)) (lf 3293463)) (node (node (lf 1279039888305586188) (lf 8265060165114212745244) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9224227823600260169882) (lf 1035944469373681748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6778806307) (lf 1044953869933281288) (lf 6778806307) (lf 6778806307)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 102263909990407) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063587) (lf 7822230229749414133804) (lf 99517145063587) (lf 99517145063587)) (node (lf 113813212455107) (lf 1103500665357533196) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058063) (lf 7453232285785140805654) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187975) (lf 1116994971498381370) (lf 1187975) (lf 1187975)) (node (lf 8633913991695749628042) (lf 9150539922645040398388) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7584096337) (lf 1130496976098770982) (lf 7584096337) (lf 7584096337)) (node (lf 3113076) (lf 8191291210914331230250) (lf 3113076) (lf 3113076))) (node (node (lf 117108525670533) (lf 136347495727115) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466515) (lf 105559827890240) (lf 1466515) (lf 1466515)) (node (lf 50033349713947) (lf 1044916486537379848) (lf 50033349713947) (lf 50033349713947)) (lf 3211559)) (node (node (lf 4228112411) (lf 8634085118581622439964) (lf 4228112411) (lf 4228112411)) (node (lf 12953575585) (lf 131948912345178) (lf 12953575585) (lf 12953575585)) (node (lf 1612349146651181126) (lf 8191020978444014092300) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 3440987))) (node (node (node (lf 188423) (lf 774711504212951080) (lf 188423) (lf 188423)) (node (lf 10847144907794660253702) (lf 8633995055385167888428) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1495239061920104460) (lf 1130494776001740822) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507192074449) (lf 7453232287984164061210) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2214731789) (lf 112159514902604) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 8634112153373526245428) (lf 1433647) (lf 1433647)) (node (lf 696403) (lf 138004279935018) (lf 696403) (lf 696403)) (node (lf 3227907) (lf 1044949475913236548) (lf 3227907) (lf 3227907))) (node (node (lf 14563942537) (lf 6862945485923151052828) (lf 14563942537) (lf 14563942537)) (node (lf 16577454247) (lf 9150666030031676768320) (lf 16577454247) (lf 16577454247)) (node (lf 794719) (lf 8191093033839028895752) (lf 794719) (lf 794719)) (lf 3424565)) (node (node (lf 1318945) (lf 774711501595705384) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 9150666047623862812768) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266164902) (lf 1044925282898968588) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359079))) (node (node (node (lf 221195) (lf 810742500255236140) (lf 221195) (lf 221195)) (node (lf 128104447402149) (lf 1035922479141126188) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854109071898132620) (lf 1130512368456482842) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 1044953871543894048) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1117009263874179083) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 1008908577555562554) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 1130522267014070342) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195149) (lf 1044953874362466378) (lf 3195149) (lf 3195149))) (node (node (lf 85232590957989897410068490) (lf 7822230220953321111580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1405189058732654632) (lf 1053954470105088076) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123710025212121) (lf 7969876220142187741192) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 123705863938193) (lf 7527136365566029725736) (lf 123705863938193) (lf 123705863938193)) (node (lf 116561454579844) (lf 138003608412254) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098538) (lf 8191327223218675843084) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3457393))))))
set_option maxRecDepth 524288 in
private def p35264 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18410982e104b21d0437087091fca0c641df8ca314be0364242849f01763d760738d1894bf328c3618085010e310c0d68c8b03262112526c08113ae08bc033885b1fca3f6c178835d199e018410982e104b21d0437087090176036c1df8ca301be039c6218d19010a3f8c06c8c8b093614f468849e388d2112a4ebc85b1fe908be42d86bd0ac2348c11783b7111f035c2b842b781fa040c7e4422f85e20ee42b08d2318e2216c3788fe50dd61af435d868b0cfe0da40348263056e33844eb8c8b0206276c11783c3111e34444bcc08b1eb9223e35d8435111e25e2117c7190dba1b6c38b86d90dfa040c040805f045e00cc0088211197a0154028827d18ae310c61080dd032a02424edc05f028d08be1dc805f0e2e1c6436c86dd0ec61b6c4f1825306ee276c65e822f0021278e1dc834506ed276e1298377047232f24bccc8b0d7a1aec21a83c9085e29346828a5f02e612a44bc81fd01b1275e02f86bd0d1619dc043818d002e03f40868c5706a6094c0a38cbd0e2e0d2c36c876306ed275612c86e78dce1d1242fc59b0bfa21767dc87e68de3276c378885b83b6158469146f190ba1af4345867f0de20edc17d836890b320d43f4c8270fd11bc6378885d18e21af442f885910b63f94345867707720efc17889d7031a005c015810d049e315c1a98cbd069627524ebcca3031e1b0c64581ad0356040c02780ed028e036405383250e2e132436c8d190e62039c0f146f190be1af44eb89db12b60624378485d8d76278c35e89d710be3fc4670829b053a216442d885d13b63f9436181d71fc6322c0b98ff312b6328c0d681ab009e075c17880ed01b2029c192835d090a13246678d1904b2039c7fbc74501761b9c3864ff58d7a09527f1c6bd1fc53fce0eb8fec9fe31af435d8fef85ee0aea7f6c6bd077e095617883b6849b093400c82549fcb3fac65181b30d7a3f941df83b69fd706cc35e81b5036e322c6388fe9810e3f8a7f3c21304b13f960d980c901ae3f942b88d229fcb1af40e281c118e2322c7f1c10f03193f8640f87048dc7322c6518fdf1fb601fc36186bd0d7614f45398a49053625d40bd81ad03561c8c393804f014e1b7437184510e0e1e5421b80bb078a039c67c84751a313f7e0c781910326315c6218fdd809e028a7edc6bb092a12447eccd051ee634427ebc0651fa53f5603482fb043209b23ffc6550ddb1bb43ff4fd381e601e27e8c04d00f13f3e3688fcd9e3a3c427e5c6870cfe099c2ec4fc99916299635e8a4b810e0632445c4a90ae11bc60b98c8a8dd71bc437587b38d1619fc1b446f18f662a0c1d086d110621bc44088fc91a3e1af45258a6f11161b0c344867703ae05240c68523191629940b98503026e25da375cd290f662a0c1d086d110621bc44088fc9106e1bac3f1825706ba3f2c20185cf0b8a29fa7e5cc711a3e143c6824fc98a3a3c423d9c7b30a7219fc33b86b48f6729bc53b855d0f66348a7e3c6bd0d760bfc32780d5076d3f1629884bf1efd089611182250d2507f62aa81fc9f8714dc7ce46ef8dde206a7e0c6a10d951ece1d08a770ab21ecc54186d310621bc440885311e213efe1f184829f7b3c4434b8fbb8dd2204a3aec8270eb93eb609a8a818d463eb23d9cfab0a3a1a9c34f8a770ab214dc532869b09be1acc5408a7f1f5e1ecc7dcc6f11f6f208c35f4fb58bd20c82540c5e315023ece25f8fb1904a15e27d7c4050a2d3eb619983529f571a9c7ce4fa98af620963e586e98dd2209435f4fa39f4615ea358c69f0d613e9e09a8fa58d3e0cd41a94fa38f52209c3e54fa183ee04dc0d54f9f8d420cd409e83529f3b1a7c35a4809901219ca396c72d0f57205c3d54f9b8d3e178c35286b29f331f0c3e887749f2f1e9c3ddc8330f753e563dd883310211ac62f186b09f2703dc1904f918a2e3e3e3d38f8d90661eca7c5c6bd07320e6c1a082b88ebf205c3af4f89863e0c2c06c41fd83fa02640d64f878d0e19e479b4f8585ee0ad27c1c2f505713e063678653106220cc3fc4f7f9e2215e426dc815102e1f3226ac4d5018a136a7bec69b0a42137c2774f7b802e00b41fd4f7980ae100210ec21d04360e727bbc399073a3dd6044821b05ee0ae27b9c08b09460f5c2274f718d460d421cec6bd07393dbe20b8d8c9edb01ac2034f6b8fea1c727b4c33506a13d9e06580d100613d9634c85b91ec71afc3eb881710513d8610e821f0d253d7e03584a3080d3d76252844e9eb712b406c4f598a9a11fa7abc6a50d6d131624384c49eab00b41e983d502860d3c3494f538a9a120a7a8c0bf019a082a7a7c6210d951ae634f86b89e9b17cc2f786a50d693d2e03280f3050e01e27a4c065051601e27a3c0f7064d3d16095824100613d0e179864c8b1316243654f41893e1364060856c9e77305429e8c1c8ad7022c1e88f3a8acf15ac06a85669e7f127426c4f3d80ca03d403c4585839e161424f856c9e77118c24d84469e7312742034f378aaa1b2a79ac4310a823cce35f87bb1e6320cc4114f2f85f20aea796c22105693cae40987d5904e1f52794c2c71e4f1afc3ab880110553c963108f238a9a1b2a790c6910d06099c1b44f1f8d221a0c0e881d306cd3c764088f1b906620c233dc6830cf614e435a4f19822a061a78bc5270a462e6a78ac4e509ce00c2789c55b09c61502788c6970d593c3e25b84bf16f5) (ReplayFast.packedGroup 6 0x407680e8468a0c71aec66b8f7319a9418635d844b08d2114401a8092a0bf084c2de8260a0bb01847f3825f0b7a335282dc80f0e8141660a38c60a0af1cd437bc80f0ded4156419876c88d31aec0458f73089630e42348cfca0a706dc0de8c72a0a3331c2de8cfaa09f208437f46dd8e961b7439f8fe69e6319cc35f8f311009413634b903aa0973c6c3e9504999fa222c68a4a4d8ce629343e950479ec616d2414c8290d7d411602880a28dc31b8405d4ff19fe240ca370c7090dc21d0412f504381020184109902305421cfc820c8210e953fb67f68740a07f0184811503d87d63d9281dc6d320733ee44185037836a064c05d8093206b1c1440f86fca067021402380a2a0631af435d862916313fc636181531fe140be3618047009206ba4f1c49b13c540b6249849719f540ae37090298e1202ea813c06100c63312812c4a50ae1408e109825aa043127c2b849e3810a1aec4f1501f80560afa80ec03500e5406e2fc83c90a7a10f27f1c0871fc540667b98d00a02f017c393501581fa040c43d8c78a02731fc7b98c80a02301cc00181469e93012c7a4500f82061c9a806c08b2017126c06c5009a00202ea803c80f0e35400638d8fed901e1c227f5cfeb190e071462c4feb837a07046364fe18bf231a262bc07f010231e24fcc81f0e2d221602f88848e77017c01c80e300e602ec7f086f28e4f02ec36cc7090dc208ee38d8146845f1af435d8221057d00063938fe5056e328c7f58fed197a0d74638805f2002051c38b86d90de600041408c210072038c0394001845e0b040008fed197a0b3c67082111fca1c9c1ae8c7100be0adc6518feb2002051c38b86d90e7608ec38c86dd0db6020404289f91a32011462b80391e7a308262bc6bb00220f0c2268d11078a0ff467c423b8066013c11d834b18ad0116108808108ea11a467c8d11008a0f1400849f99fca0d74638805f056e328c7f59001028e1c6c37087090e4e08bc00082cf19c2020417d86c30d7a1aec25880e7200e0ee41db81db1a4616447ed8575017628ac14d89f8a00f3f9415b8ca31fd60d74638805f2002051c38b86d90e62039c0f485730aea159c691500181fa040c43d8c8a8e4f3fb47f28069197a0004393826f04ee3f7c6104fe59fda32f466782711fca3fb465e8ccf041e018400080850e4e08bc17882cf19c202041709001200e09643a0880f11121c2406c84850175401e1178001059e3384170808100c2076c6918fdb200b02ec38486e10e823f9a800c22f00020adc65180e301ce308468c80472002075c3d95003861a01e2800c2f10d7a0edc1868f3c93ab275405d4ff38206051a7f6c00105ae08ba371c6e30e793f260de814690ff068c52f487d903e1cf2000cc43056e328c06f807d0002076c0eb81d31a4631c464581930206017c7f581470e2e21f438c4001845e0adc65182f118860b0435e83b7077200040c7819314be322a000c0df1fd601f40f187310e661b6436e87170dfe02440008003007a00d40a38c571842053c638479590421c8a393c22f0d7a03040618313076d08be15b822e8e431aec7b9846d08d2341467c84111a310ade0e68fec845f08bc4eb8ce10102328c7f582b70182031c0ed81d703a6348c6388c8b1fb628f4081872101be038c0738c431842346402380a708a211a423a8d1119f214f41e2817b086e1c9c3fa87948e43040c02f80810d7a1aec43f80bb05260a540bc8b050e42157436c873103c921fe081887e856f328c7e482b693ab275438642b793ae338415b835d199e0b84109806119463fac35e8ff30186036c1db83b903c603cc3988c210db209d439e82589fe7275c670822f10920adc1ae8ccf05c201846518feb111202047f982f11ffd212636186bd0d76021404381ad10a60a5c4244fff8d7a0edc06c83b9090a3ff60f18ffb81763fe67f087309fe70adc65186c301be038c6218c21010a011c7f180a31fe3053c0d542b799463fac44486bd0d1619fc638805f06d20bec1db83b9056e051c38b86d90e623f240f180db01be038c6218c2105023f7e02380789f93063c52f8c8b147a064c0768c4294bf1af4524c087031128f67ef8193010a310a444c68b0cfe019c0348368910f1b643798072910b040c05d887f8e0a1c1c43ec6d90dba1cc439181e50ab605ea43dc1d314c9216e38e87f50e851bc60a380730dd71c5c371c81f0de50a764108712845f1b8c1dc829d045e09bc7f286eb13ae338404086bd0d760e84378824d197a08d413b887d147a291443f887b184234a4178829b01e60efc06c8325194612143348d1901ce02ec38286d90e621d8c0f483790aee3f3a378c22f04de1a2c33f867706a20d4c02a824f0432333c1b48275029e3082371cff5053b216c371422f8d7a08bc371829d04a91b8e44488851fca275c67086bb0182076c0eb81d3039a348c6388c8b02061b8c6888f731f910a76178822f11121bc47f18c8b13ae338435e8a490d7629cc14d829d110e22147f2808114be0d746918ccf1fb6096439f87410dba1b8439187910e1202ec06d80d9077e328c06f80e301ce3f7c6218c211a3205ec023849b001a029c6888451086d1bc6378868b0cfe0da47f7c2831a513f2628a8d04845f275c1178ce0949b20cc40249d78d7a1aec0448fee845f275c117885b149a348c1788a5f8102019c378835d199e)) (q (ReplayFast.packedGroup 6 0x427464750b78cd20c92858c1b3018e017435e814703c603f485850b58aea3fe605d8ff903d142ce1608320a163063c0c550af9fe6401c39250ad8cc2191a855c2f30c9d42a68548c8aa13b086c84e50a987063382853c0850d761af416782baa14b198432550a3a06a02ea850c2f30cd5427e044901ca13b1aec35e8089059a0af282bd05703c50a4e343867f0d760a4a84dc38302f142660608320a12f1bdc380509587060a7a849c4e32123156c2a1508f81020a7a0c4c0870d861af41778321018203b40c4908d94ca04340d84fd3845e1c4c345867f211e3f4a83dc6c10d761af416e906b85da0afa80ec6bb0d7a42327e9c22f00da311e389868b0cfe058483583668edf209c3b746ad80ba038c0db81e3028e14368038734845f1ab4623822f04de14342bbc06500923f4a286c22f04de301c2868577075e0adc444827704ea31d463b8c8904320d741368c590b9e31fc0b4901d0a2a321a80ec5670b0210646414c858ace321a2bbc68b0cfe0d9c28686ad203a311a286c50d045e09bc35e857705e20edc06680c103ae0ca4137868b0cfe0da413b8c7519120864334826d1906173c83d45778d5a311c345867f02a20d9a286c22f04de1a2c33f8c850a1a31ec2bb909106520bbc1b2450d990a1af417883b703ae076c62c850d190d1c0e3a787c70e0515de64286c30d761af407d80f7190631cc2ca8577161a0e8c5a55091884632243348c829e3b15747e246ad8d86046411786ad06de0dcc78e909103560d2c63a86bb212614e42b38c87208a41a44db855d137d41160429044a1271b0c0d586bb12aa2744834904581da0b5c82250918d1619fc0aa908f856e0d9a78ec1190d8619dc33f86bb0d12140c35a8bad16ba047c4e881f903551ab608c868b0cee0d4c36186bb0d12423c57286ad0a0632142978aba97eb081c2ca46ad8d7608bc8478ae506ea2a845638bf50ac2321c2b386bb158e158428e858307820e843698f1d0d59423e35d8ac70cee19fc35a85390ace1584643508d84420bd415f508b83be0f02843c6cd18e141f6641907b883231fa80ec14d07813f8e331864a9f8f18942f046ef8dde1eba50cc543104720d43dec8270f7908be11781450d1619fc1b382b71045205640b8814916f1c3405d422f90461aec35e822f13f621cc45b8c59039206240fc8a0907460adc63148b78e26208c11786c30cee19fc35d868902aa053435a8c850a0628e42918a1890471aec35e822f13f622dc1d083a3104522de11788b7106a209c3de86bb045e288c27185610a852f863dc87d110751ea641387a8916f1aec51185610da5208e1e08a0887130cbc1c4476d889e339a13ec68b0cfe0d92117c27d0d1619fc35d86bd1fc60bc4117871303a60edc1b4830d0636099c544864720f62a12117c27d1fc60bc435d822f061a0c6c4eb8a8918f2407435d8c7705c2410c2dd862b0c8e3f92117cfe305e21a2c33f86bd076e075c1b486bd05e20edc0ed8c8703ae31640d980c7056e31cc13d82811f8e08bc63a8c07000231e462b849905ca1cea36ec26706c90b161418cee852717642ee84ab0c9509f6345867f0d761af413e8fe305e20a4c38981d3076e0da418d8267163e2c64323907a85273f8c16089d70d7a1aec13e88b7116a31e41628c7705c2084c14942c58cee1a2c35d86bd04f631d41a88a91046e2c4a149c6dd054909f6345867f04fa1db441987511fc62224411871306d2021c35e81d30312063c13382f1076e41ac38986c30d760adc13d828106360c640d88647011a000483e8293046e2f843158be6852731741628c8f1816017c0db80810526038c7ff482384fa1db44198823210d42262af86d2a10f2fd435f4fe39fc61cf463d508599ce124c678427d9fc609f2819c08905da0aea7f1c3a11fc61a2c33f8365203b0a0c6444fe387421cf638983318d1619fc1b3427d87120e2c198832f052609f237ac71306cd09f637a827d20fa301c16082b701e61b0c33b868b0d761cf40d58353206641a44c4473d8d1619fc140814f06d109f61608c7b18221cf461a871318c603a481981a3192a06dc8408c4d00be051c38b871d103e1fd43888743210a3f9c0208cc104fa32aa39ec2c3050e32aa37ad01d18f61cf464a81c910fe30d406e86f48e7b038c37a471383a23f8a37ad08300ba0b0403986f30dea207c410873d0e263f9c6609085186a0b0c13d8caaa10b021c35e9081189a048c0c781890316030400b80a2a103021c35e9080a107021c35e8035006e30d46269081821a06940c5501d80ba020435e82f120fa42041db80d50366075c0ed81cd18b2321c63980e3028e1c5c38e881f0fea1bcc38580bb092a1244245901d1901420602e83b9077e31cc07183770ed61da43e387f50df61d0c0398fe7007231dc13d8c74a0fb0bc435e81d320fa0eda83fc1f9036141f60e98fe320d619dc345867f0d760c6c183835306d2099c571864715be41ee31580009f733ee43b650798d760bfc250865f0c9520c641988310da541de63c85f9190141d679d8c06a0e7128406c507188323362837c3c900213f1e1338fc6a0db03a4819506b821a21ea7eec0c1018e3f72834d06920d6309c0c88c2aa0d7065c0c98c46a0d3312463981951859419e64d81b718d1414e8298c59036a316a832c1b3192606d40db8c791fc631823a4c81f0e91) (q (ReplayFast.packedGroup 6 0x1db2809d02d1a0a123c6884fdb99da07646314ccd8e0a02ea661c9e319cd1ece84f8cde8077330c3d9803b21b2429469047b39fb6035406986bb0076193c2dd87b30396000c0d980c700ba1af48648ccd18e6038c8099061057e00bc106844f079a020c640506198ae31e410983cca0271aec2488495202533368648fdb01aa034c35d803b0c9e16ec32587b3039606cc02e807f199a418486983cd0922125485d50d381ca198c64e506181a6031c35d86bd041a084c8694887910e1c12666c0e300fe43247ed80d501a61aec01d864f0b76192c0d9805d199a083c1e6848b214a198c68b4ccda0c23332864cccd04e6000c01d90c90f66072c31280d50d76034c3259061217943268528c88a0c300ec3d981cb21b2035435d80d30c96193c36186870cfe1af485286630bba32e42c88d171ee642742ba8d0f19be14f480cc38315fd333601d87b303ae33327edc03b0f66075c66182e7199b42946774cc3999a00ea660c1930aea259a01dc7b303ae00ec63ecc7d05d20bac6604c7d999e0b9c678403ba1b61ecc0e581d721b2000c0d980d3018e017435d86bd0076333c6458ca319e2348c7ed807f01761c1440f86f318fa338415f821b216232f263ec003191601fc0d9805d1fb602ec38388210e961c8c06a80c1018e1aec1c18213053e0b0451e817d0a7a34447b9844f1a0a0f4438bc41519f100ee86d87b303ae436400186bb0076332c6768c870e2e33741c18c7d0926125c64bd0191a1931f638b8cdd0426000c643807f03660354063805d0d7602ec38388210e960a942fc90c88e2f000c643807f0366035406980cd018e017435d86bd057e00bc106821b089e32d4686827309260f342dd85bd0812340201dc49921b6000c06a80c70d7600ec7e98c770e2e41dc7b9844f18fe30de1e8841518f91c5e00181b301aa034c06680c700ba1aec35e82bf214e4274017820d185631d403e8273079a16ec2de840918fd00ee24c90db0f66072c0d9805d00fe02ec382881f0de600ec38b8c912162323a38bc49921b606cc02e807f017600ec382881f0dfa1ecc0eb86cd00fe034c06386bb0d7a334415d90a705821c5c61a406f8d9a334201dc49921b606cc02e807f01761c2440787410e0e20843c88705103e1bf43d981cb03ae035406386bb21c23dcc225844f08a243941e884b113c6325c01d806f1872064c830403b80fe330c618803b0326024a037c07f00ba16f4811806f082a40dc61b4c979932105464b50e58f661aec0eb84990366017403f80bb0e0e20843c890e11ee61b3467490e388323392870c07f09321aec35e86cd17f2339c29e85f9160a10f486fc38507953fde35d86bd1fee325286ec5f91609436e3d981cb03ae436400180d30d761af407180dd01ca31cc64a8c9f194630b464e90a713c6324c7fbcc9b070617e429e8b04879b3fdc12d43cb87960f347984c6587a2105463250d98d1619fc0ed81d906d9429606a80d30d76429286bc6bb0926125c85d50d58bf23342869c2bf192543460e781db1929201e41388070ce5433e160829ea19b19a419450cb901e1c6c7f94ccd81aa034c35d864b0cc23332378c2750de142c602e8273007201ca843c3830751420e081807f202205e2840c1df028a000c0ee908319d24204671842119d616042b350818006077c0a281dd01aa03342b3858119d6143c8408ce4a10703540668419083e33946719081879e101a808c72310421ccc62fc1e50ae6159a624c03904ee01ca38bc0350326024211dcce1213a32f2001c68b0cfe1c4c0e9836d18be035406986bb213e432c11d9011000508ee04080830a2a418a001d0cb213e317c0e481d30366017438b8cd11926038c84080bb0e12312440780030475420684f80d501a61aec1758ce10c9e175428a8cd49893317c0e4909f1926038c86581b30182034c063805d0d7a1c14384881f101e1bf437987310e3601cc0a390b104de03f41dc818b031e0c8462482c101211c5e8438c5f03a606cc02e87170006420c0a382e320111c5e84390cb18be074c0d980d3019a031c02e86bd219a062c01580fd028e1c5c38e881f0fea1bcc3858073017609bc17182e504da4204678508781ba421a866c18f2196317c0e981b301aa034c02e86bb219a421c62480bb05c60b94678864f2103175428a8ce49893317c0e481b300ba1c14384881f101e1cc438d814701fe31242af81e4989330b48408c48a10f05b47e981c901aa034c35d80e301ca327461689e3210e326a866c18f02da3f4c0e481d30366017406e90cd05820a5405d8705103e1bcc039826f07820622866c0dd2196317c0e981b301aa033402e80910dfe208438380bb0a2a0b8c1728ce519e2175420650cba13e317c0e481d503a606cc02e8ced193e3374071808105c6432c05d87050e12207c40787310e360eec85850cb83aa035406386bb218e43266868f73089e34041e8841519ed431e06a80d30d76123c2498d011a4643162ea864ea18717e46865011893212547ed90110c9d42fe1758ce0a10f17e47f18ca2a023175437d8d0298bf1c4c0ea8c6d03a6318c85f8c5f210e31bc37dc0d501a61aec2e6864e8de3017437d87c70e8a096400580050de11bee02e86fb0e3e4042860c4991fb542fe38981d30d1619fc12b836ca17b32843308ca2a177326c7b98c98a1731b346704c8f9926) (ReplayFast.packedGroup 6 0x29262fc6bb0d7a0e0c6278b051ee628f636690c2853f328c6788a3d07060b040bf800b053d221686d8cd0808b05bc001803b213e315c0d980d501a6017435d8045039a073c61b8c510eda3f6405d870710421d2c37d842d1ee622145ff86cd1a192ffe1c185f90a7a14fc1528bff21e130a6636853d18d12216691853d18b910b668286cd1a0101160b7803b0366035406986bb110a076c0ec804518a230a462f84331ee6429484283831fb6420c2164fdb98e2124c634443383b2076c0b780030076427c62b81b3193240442194c5fa13e33548528c6e98a3314417182e519ca42946784c51a13e334466a90a5217d30a6022888503b2076c0b780030076427c62b81b301aa034c02e86bb01761c1c41087230e9610cc7b990a515e630a40bc800b02060a947f08c70985322140228af30e0a207c39881db03660e0c62f8c9495e71c24407871b21c910ce6338cd519ca040c84d404598521bec022842da0c2328a022c03b213e05bc63780b902e205cc0c7800318ae035406080cd00ba06440c98045091a124c2348c51187633ec8228fdd19620b0401c8211053e1d3440786df0022101e1e18406808b064c05c817102e61aec35e8c5d147a310c2438433085a0b0416b8d1915e60a8c65e80450e9a203c36f4c6fa0c6124c6704c29910a076c01d909f0df630a4622d0bf21fd30a644281d90df605cc0c7816f000600ec84f8c5703660304063805d0d7602ec38387091042203c391874b0f221c6c6328c4f1ee630a465190d1193610d42fc84390546114404782c1015230b2614c173031e0764001803b213e315c0d9805d0322064c7f98c451852411487a4c4f831e32640c88193189e30e48228fdd219e32b2632c0030076427c62b81b300ba02ec384880f0e364382442c16f000600ec84f8c57036601743b68fd918ca077437d800105ca02ec384880f0e36221462acff318d9221662a803b213e05bc3b6800318ca077437d800105ca3f6462b81b30d7614f46378f73193622146344c6f82de000c01d909f18ae06cc64c888518cd3156001803b213e315c0b78fd9036601743b68c6503ba1bec00082e501761c1c410874b0d76063c0b9856118aa3402632c03b02de3f6484f876d0006315c0d9805d0d76075c61b838305c602ec637870710421c8c3a586fb02f2002c1528c651a02348c7b990c298cb05bc6324fd981aa034c35d8cab21823404863902c99571aec32590a50cc634042458cfc98df063c01d909f02de1db40eb8c3705c60e0c0018c570366017435d80bb0e0e20843a586fb18de34046918c55993e3dcc0c881931a1a315462085f91fba0b041514c6f986e319629e86cd18bb1aec7ec46fb82de00ec06a80d30df642946814c378d7633946768f730a7a339a3b6d0630a7a33720b7cc3721e6431401d909f0d761af487c816f0eda2c1462e81db19a233c487e85f919cd317687c816f0d761af43b68b051fb6435c8628403000600ec84f8c5703660174343867f03ba32ac00080bb0c5e18a46378b03160e43dc2eb81030cd21064635476da1f205bc7ed90f303661db462e81db21a2420c6314c5da1f23f6c86b90c5000600ec84f8c570366017462e901b01753176632876da1f23f6c86281710eda076c80d8c5ca1f33f6c87981df21f105be0b78fdb21e6435c86280030076427c62b81b300ba440c63780bb220232ae0ee8cab000131be7ed90f3000600ec84f8c570366035406087050e0e207c41087310e4605ec0818c6318b6076c63681e50ae615d463584d90cd231ba881c16f1fb643cc86b90c5000600ec84f8c570366017463280bb203644060ed90ff99a20b94678501b8076427c00180d5018e1aec0ee800105ca337429e8cd7089e0f4486c4c65a1e606cc382881f0e62319462f90d098cb1c24407871b036601747f98fdb01aa031c35d8c6d0a7a31a4632844e9fb743cc86b90c5000600ec84f8c57036601740a281d71fb6334467882e501761c1c410879121fa406c67350fda1e6035406386bb089e43ee20a83d119c505be879816f21ee077c0e590f9839a42ec28a8c62a1ef1db40ed90c50eda00040eb803b213e3174655c2e518c2145466e4c5d8eda075c01d818f21e6435c001909f18ae06cc02e80bb0e0a207c3798cab0326312428a8c41208a32d439dc2770e75312602e8c29208a312462e4caba176145462d476d831e43cc86b90c5000600ec84f8c57036601746688cf1192a0b940c881930176313461a8707208a3f744108cab05821b6c3a5876c8663072c19850dba1b6338261bd0c50006035406386bb21de30dc2274c4b9926064462550f598c230a462e8fdd219f084486750f387421a2c33f814b06cd0ea61dc83a8a1e3085c10a8f30a1df00ec84f800321db3f4c875d077191543a62fc843ca1cf1b3468850e5800600ec84f8c79036601740ec90e19fe6318286dc6cd19b942fe17190bea1b3105466950d7a18a100c01d909f000606cc24b84950912404c6458ce10002348c68c89e319e2073c0ec8c430706328c6388193210543262278cd6a18b035435d80d30c96198c01d86fb0832345a85dd0d119da073464f50a58d76431221ac2e307060034007817f086a0a92830c4930d76435c24c8497039e325a816cf731a191db601d909f19a2000c62b80d5018e017435d80390422004415083c30bf2)))) (q (q (ReplayFast.packedGroup 6 0x14f4687401d803a1b0c36086bb0e76022c253844b089e0f44241808d110a0bfc14f8419186d221636086bb0e76022c253844b0d86113c1e8848300462212624d07120c51cee00e853d053205dc0b980030d7a30a467382ff076e0ee43568433856e326a00ec53d0d761af41c184330042007401180cf01a20afc864429982ee05cc0ba86bb00ce0a642038ced05fe0d746658c4904ea000c17f86bd076e017435d8d1501ca312c39d8d0c9897345403f848718963374170900498973454215816d0d861b0435d86bd01120aec85382b7061a310423f81ad08aa258a203c07f0d761af41c18cdd0112407417c86fb057e332c686820d04360b9c65a82730072101c68a8c4989423f8a203c05d0d76039424383cd017616ec383864f104212ac36d906f1a010a6603386bb0a7a10cc14c8c37080e313483c8f731a1d101e35e806708660a6461b82ff00060edc29e817500fe1aec20386ff0e77022c25380d9063e192a37fcd0709163122203c067086614f40b9873a8533019c219853d02ee05cc0ba807f00ba1aec2018495080e312c25884a1189a0a7c67380dd006a022c225844f08a20f0c04987010dfe203c41086df0e0e004414c80ba989b1284343867f0d760bfc83c864f06ba1772625c17502e614f4033843308061254203807f0d861b0435d8c490116129c225844f07a2120c0468c4b05fe106414f4c4b8d821aec03f81750a7a1254624808b094e112c361844f07a2120c033888580062212624c05d19ce341c072835d198e0b844eac21304ea2752203c06700061aec39d84a1080e335c668808b08960bfc3258af389a2036239dc06700061b0c36086bb0e76022c253844b0df6113c66883d105fe259e241888581da036239dc16d00061b0c36086bb0d7a335c6738d0701120bdc80e82bb076e331c13a90a7062a0adc18681ad08fe25b42c889670976258a219c53d02ea01fc35d86bd070610cc3b68089203a0be415f820d04361bec67d8469093a3f8a37dc6bd01121aec17c82bf005e129c227446980ba1aec67d8d07198e32c425580e509160b9c139864f0b760f32219c3830a7a05cc0ba807f0006017435d8403092a00ec02284b101f212842038cd702de022c22580dd006a0364228809305be428a022c53d00061b0c36086bb001a022c253844b089e0f4424180eb0832036417c8cd880771254201853d00fe017435d803b096212842038cd7192605bc045844b01c600d4228903705be0114325440789421a1c33f86bb0112407417c864b0c9e197c2ee403b8a7a1b0c36086bb0d7a003404584a70896113c01783d10906023420c816f05f20afa006c4191a0d000e35d80d301aa000c00680dd01ca00ec6158c8313c63f8c87743cba13e2212198c6bb0c9642943318cfc807700ec0e68330870b348c28a8c70853f33b46748c350a7a330a0b7ccdd1866336429e89e319ad01163318cd88077003407280dd01c600ec84f86bb192630b464e89e31936011465185f902de0e8485d853d00e2288c1418ca082df003407180dd185a039464e89e30076427c649804519461a2c33f8ff7193e07641b34045801a038c06a80d30d76434c325400d8076000c06a80d30d7605bc0068c7f1ee64294877400d82de000c01d909f18ae06cc06a80d300ba011400681cb039a073c6288fd901761c1c41087230e961e4420390a50d76101c7b98885053e3124081817f07060e145fc8ce7079643a214fcc71053e33c2203cc6719aa339414fc103070605fa006c04502de000c01d909f18ae06cc06a80d300ba1aec35e800d03b6076462886fb053e10cc7b9840708d21c8c410870701763f6c8428383160a420c3188ca288d305ec0be81030706318a203c0d301aa00ec0b781db18a2000c84f8c57036601746378af301750a7e37d800d03b2076c022816f000600ec84f8c570366035402e86bb080e0a7c2348f731fb642140818383215e05fa234cd051932404c246819308d10a7e20386fb01a6035401d816f001a076c62881d9008a000c84f8c570366030402e86bb01761c1c41087230e961e4414f873b1ee63124081817f0706420464a4c4998c631a421a90e88e7733941c18c4e880f1bec06980d5007605bc00681db18a2076484f8c6f18c90036022816f000600ec84f8c5703660354069805d0df6003462881d700020b946309015080e42bc0bd44078076427c00686fb01a603540b78c5100020b9464990631fb201140018c570182031c02e818f1896064c6199045009e32a4052803904ee114403986f3103e1e3c319843a801b1bec01d816f1fb20114001909f18ae06cc02e86bb01761c1c41087230f2231340eb8001080e05ec006810318ce31847b990e918d1101e35d8fdd1ee6317c001803b213e315c0d9805d01761c1c4108791008a1cec64d840721d11cee35d8f73031e000c01d909f18ae06cc02e80bb0e0e20843c88705103e1bcc02281931892101c8748c3b208a1cec658440781aa03342034fdd831e05bc001803b213e315c0d98c9918ce064c61c90450e7632b262fc18f000600ec84f8c570366324c63081931866411439d8ca8989b1c1c41087910e961c8c62b81b30d7631340be817b001a22141c18ce519e23dcc8748ce6989b06cc06080c70d76063c442829f18be339464a8f730322064c6738c4d186a17e4027843b08a2) (ReplayFast.packedGroup 6 0x16f413983cc95e71c1c41086db0e0a207c37e807f00ba32c461783c9006a05c60b8809092cf000c4b389d5911633524b3c0030832408466c4885803a1cec44248b39116404a442c003110a222c68248858006106c20c8d1f1a32127c3b6c5810ad908ee382881f0de63384044901d199e42c411d473b80061cea3a6ccd90b02336a39dc4ad0ae105be69182e5092e01fc02e80bb0e12203c38d816f19960d7462a416f85ca125c219401d82de007414fc6bb1ee6340420a841919ee15ac68a401d803a05bc691807f1a1a0a7c06d80e301ba039464f8c411a2a0adc67684d119ba17e41c1873b1a420bbc35d86bd050619a44fd832504ee0b5c65a473b8d761af406e8c4109a233740728d15015e348c6658213054a1d3440787410e7618ac58f87458cd2348239dc0af00ba01c4811470d8bc21bee2de8b1889a30bb4853429f803a05bc6918d0d092601fc0b6805d053e33b42178cdd05ca1344665835d1fd6403c61444d1803a05bc691842f19ba0b94219c07f00ba0adc64f81b513a910be03f805d0d761af4044901d05ee332c15f82e9041a086c65a827304b21d143e3870d017606d4268429f803a05bc691849300fe01740df82eb01761c1c410874b053e427c5ff8cdc853f00740b78d23092601fc0df805d05d602ec38388210e96332c14f8cdd0bf20e0c10982a4853f05bc00e8d23092601fc0df805d05d602ec044870710421b6c382881f0dfa05bc03f805d0d761af417690a705760afc62082c1041a00d414cc6ff012210bc0b8c171002105be00e800305321bec219816f01c60374072829f05f6221a0b7c01d218201fc0e0816f05321bec219872105ca017405d8709101e1c6c382881f0e62000c1778177110a33a41ae87179fe631aa219c2ef08651bee00e82990e761c5c04586bb01ae113c1e882f10df630da38bc08b0d76035c22783d11ee61c5a39dc29900061cec3b680e301ba039414f888782ee0adc64e476d803a430403f81c102de1cec39082e500ba02ec384880f0e821c1440f87310d760a647b9800302ee1db4442c6bb1ee6000c35e855d083233941db82b7077207a464c476d8eda33f20bbc08b0d7605da3b6c2e500ba417c664473b803a0a64219c6cd086501161e8804488671aec7b98d050116000c20c8d1902ef126c07d8885089d05be219816f213e1db4668835d0a2a31820b7c4330532022c35d817702de035c17b844f21f630da37dc41519c505be0bb801d08661c8414c808b02da000c36186bb0d7a05bc15d82bf005e086c227849b0df631f417483b7194a332418690a7056e30c42c881ad192209dc66046fb8d76022c35e82bf005e1134228844f09360aec1608f732182070403f805d01761c1440f86fd0dfe429c37d4721800233c20bbc6bb05323dcc00e90c1038201fc02e8ce1197e0ba40bb816f20561c820bbc29901161aec06b844f07a205da390c74105d209d482e44338866035c00e86bb05323dcc045844f07a21c5e36687171a0910ce14c801d02de10cc84f90b882df022c00186bb0d7a036c06e80e502de0afc01080d90936429c61e4433803a0e8463e82992182070403f805d01761c1440f86fd0d9a10ca37fc03501291bee61e8419187110ce045807f0d761af467082bb057e0b04017821b089a32f422887210072025462142998a7a0a6421982f119cd10ce29e801d21cd101e07184328533007429e8d11080e335c17290c1038201fc02e82990176038c64d82b70dfd0a6600e853d1a22101c66b82e503820174384880f0e361d04873829919cd101e00e853d1a2243040e0807f0e76101c37d473b81ba429c61d46ff8d9a339a37dc05d0d761af4044901d057e331c010802f041a086c1748cb104e60f342dd840920a10a6637d8299198d1bee02e82751fcd101e065801d0a7a344486081c100fe017435d86bd203a0afc663821b05d232c405d82730072221a00ec2f3080e128400e86bb0c96197c690440785e6007468a84070d76193c00e84191a02172c6904407803a345425584191a010a661ae8ff3185105de29e90d920c500ee20c8ce8803b0bcc29e80030d760a6400186c30d821aec203801d011605da00ec6bb080e192c00e803b0a7a000c36186bd19ce341c1db82b708d2164464d8575116511a64448f88880f007401d84070a7a070403f84ab094e33ec37f85151851101e29e86bb080e192c23486fb189111a600186bb0d7a339c66b83b701120c5415d440782da000c36186bb0d7a032c2538ce719ae0edc80e82bb057e331c10d8cb104e6429c15b830d1876326c0d6819312bd00ee29e80030d7600ec14cc4a10c96101c045844f00460a62203c4a10d76192c32f8d0e8077000c36186c10d7600ec04584a702ef112c227802307a2259a022c0ed090500ee01d82e30a7a070403f805d0d76341c072848b01761c244078741008a193c2dd841919f64294663821304c100ee29e81c100fe1aec0bb803b0116129c011844e85331aec0458af30895011668384ab083233ea01dc53d038201fc0bb86fb20c6011401d41778d761af466b8089203a0afc006820d043611a200ec17502e605dc14c801d0e760bfc2038cec8e7731b400186bd080e33b41db83b90d5a134615b8c9e803b0bcc00e84a100061aec325873b0116112c22784d1110b008c06c473b803a128435d864b0cbe)) (q (ReplayFast.packedGroup 6 0x30bc4458d02943f0bc400090c1092e124c82481772026222c6864863890a12242b88cc0885f09f417880031112003435d8a1f085e218c66480fb02ee33fc06c8cc70002022448685f9197d218e50f827d00060adc43185711fb5218e13e800d143e218c7f1800090c71af41788003076e1aec431442f943e1af413e82f100060edc15b800d0d861aec25885710b2210bc6488ccb0aea2ed448184690c962edc3148000885f0adc7ed86bd05e2000c1db83a1001a1aec217872110c7192c234831b04ea218a50fc27d056e312c50f81b51fb6127c64e4a1f989609f450f800100fe2fdc7f08cc9093a3312219c05d08652fde625827d143e000406586bd05e2000c1db82b7001a05b436186bb17ee33246488177198e0f247ee82e5197e427426882bb194a30c40d6830d04ee064c4b24bf7943e09f45fb8000989709f400182b708323fac0da8c4b1fb53fae20c84b104fa287c00086bd05e2000c1db83b9056e003403f805d0d861aec7f18cc51922222c2c88ccb0aea2ed40f486331ff53f8e03f8fe180ba0ba405d87050e12207c40786f30e8210ce13a8073000a0962217c2e900fe017405d8709101e1d04647800305e21af41db83b91fc210cc2178cdc991f0adc02e827504b23f9c1078c8e9fc301fc02e82e921693f7613e82b719220bc40018a1f000203140658889001a01fc02e80bb1ffe1c1c0c9882118621e4426890e9197d2fde03f805d05d216f413a86e0943f032c001827d05e21af41db82b7001a01fc0b6805d0d861aec25684a11fb6287c6648c9d04ea2fdc37082e1189e33640468193057606b41868964943f09f415b84ad09421b0c2c884ab01961af41788003076e003435d84191a02331464c857504ea2bfc5da8a1f061a0aec536829719a93f6e0e081b5193d3f661708fe69a3f324c68bc57503d1342635d808921aa243267fc6bb05e63f8a679c88b090a000c2b6901319fa15ac2c08cf3084233fa681c4850d7630bc179864b1ee6198c68a84911a0d33de3668d1519ba33d607d8cce99e334543668d1899c704240838f3097ef1aec2dd8bf70c8d336e4108790999f022417680d89987022c2254cc18d76122c2438c96996b1aec35e808905761c3618b80d8886b43a421b8cd108aa134461a417d8e0e20843a58723037e01fc62e823b086a1c1c41087910e4606fc24280c50196003403f8c5d047610dc1c1845108a611540be8cf91886063c02980a48df732fc2688c3082e312c43618591001a1af46918ca3047615d480c401d986a1344668400d80060074006817101b6038c06e80e5196a1c3417882b7010a327424f86fa996b33a42c28c9482e3007400181710ae132b60b681b520a60d7464a488785e2221a650c585056e33a2637c6bb1637022c22746fb911203621e6c6510c561bea0b8c00d003a12a41e68ce5095a1c84242807f00ba0adc64c81b502e2427c1ae8cd51636319a0b8c01d09520f340068ce5056e32640da84ad0e421294242807f00ba3314174827502e202ec7f6905c879b003400e849f083233a42568721090a01fc02e82b7193a06d41e6909f06ba33646358b1b85ca403a1e6c419003a127c0068ce9056e32740da84ad0e421294242807f00ba332417485bd04ea05c41e6821319b1278e37d862b163d1bee35e90311635003600e8003001a038c07286fb13c61614625c88b1931278e2ac9048910b127c2548cfc8df7007400680e301ba0394386808518be0e0c06d80030d76312c2b68c650df6278c2258c9d08da160c4424c6580d20bbc06c4c4b803a1294625470d987a161461646fb88061a1c33f86bb0d7a30bc2f0870d0b0a326c6518c910bf21bea386cd071a3217e43864c5f989e161464984d11859313e61e84d119b1313667084d1188530be343867f0d7630ba625c00d01ca037400e849f095a259c6838c3d09a233641c185f90e1a039435d86bd00e227ec614c2831a2d0856391874b0f220852386c4030d0e19fc35d86bd0e1a3322442c41b082a33d239dc08b0d76113c1e8802308961b04177817701b203b47a9400d801a221400e400d803a000c00684850ae10bf617e90a485331a1c33f86bb05e6192c327888b1851003639d82e3037e007403f800300ba02ec38388210e461d2c3c8800d1896085414c4c4b801a00740018af30ae1312617786bb214a192c3308d0298731aec325866317ef198468b4af3895212b4682400d8e760b8c03f81bf00ba02ec38388210f221d2c391801d00062bcc10a800d0ada2fce20d84191a121604683400d8e760b8c03f81bf00ba02ec38388210e461d2c3c88af3042a007424f800c842b0e0c17181bf00fe1aec35e853f086a17e421c82a511720a8c228800b0422085c10a82c102f2063c0478f3117e62fdc02880aa985f0bcc325864f185319842ee4af3803a10644eac0030ae2259e24f84ad1a311cee00e88850e7522ce84b8094910b000c812473b803a000c39d88b3003a000c442909f13aa1d3684f8967000615b420d84190e99259e84f849f20e1221644282eb037e00740b889668533222c67d4171811201fc02e80bb003a000c35d86bd05da427426882bb057e0b041068171111633ec38388210db61c1440f86fd00fe01746568c3900720a620b8c07f00ba02ec38388210db61c1440f86fd15e600e45ff8cc718620f240b84bff80ba) (q (ReplayFast.packedGroup 6 0x34001805d0d7a31fc389818d18ce03f40a3417d885e0bcc00680030d861af40be909f19b231e40438a5f031a04341628c65066303b407b81b0858b003463c8087095610640b741c7801a000c35d86bd18f63344037c08700dd05f617980030d7605f4617864f0c9601ac2e58cb519bd05f617980cb095605bc00681098832320c0be8713021105be00680030d761af463f806f19a901c600680030d761af46408cd700df407c0c6401d8386071c6368713190d003600e806f01ca037407180b1015a02bc06d800d00fe000c02e82f1056e221c64e8c9b185a0214268888901b2324c24e84a1193200045fd8793101e1c6c3a08c8f19220d747f98c5a803b0074001800d00de0374072833102de1aec13e82ef02ee10b43908ce70bf201c41628a22885b000c006806f01ba0394198816f04fa0bbc0bb801d01b61aec35e8383160a22b4632849f147a0034198827d0d7a01c47f789f6879716f45e1401d80de0374072833101c6317c00e83cb00de037437d80e301ca317c1988c4d0006003421a8631085a01ac67b46318d0e19fc20185bd0bc2241467b44358006003403780dd01ca0cc40b786870cfe1aec24e85e1085a16f45e186290d9a1d14083416f8d0e19fc35d86bd19d2346462783830d9a2c1468a85f90c5e341c5818f73094a05bc2f04331866210be2508cfe866301bc07280dd001a1af46748c4f070609f40388c2913ed01c6038806e82e31aec64b41078d762f243178bc480df003400186bb085e01a484f82ef00de121408381710662430421a8721092605bc07d80d90c62243221ad0c1001a000c679843482e3041c24282ef0806123c24a816f02ee33fc809416f9a2a341c39d856c820f1214244848d090e330462e856d05fa1cec67d406f885e05c403781bf195a0adc6508c3080df05c421782ef213e01a4006807f02da000c02e86c30d761af4083806f056e0edc1dc835d0e2e0cc4000874d05ca02ec384880f0e3605bc07d817701b2021448681ad0bf2212c64d819318751d360018cd91926318407d810301b21ab4042819318651c5e03f805d04760a7c17280bb0e12203c38d816f093a33220b7c05d0e2d01be0838171085e0bbc84f8069001a000c0b78331110a31443a6806e910b33a439080fb02ee331406c474d8d7a240a037c06f19c105be442816f053e1d3436684348e9b33a424e8ce4853f05bc68c849d1a0908ee66c849d19a905be25084ab19f9041e0b8842f05de427c0018107047630e4000874d0a2a15c40b7423b820e10bc1ae8171213e003403f805d047600043a6851502de127c2528cd91a0e0b9414f474d820e10bc00182ef06ba05c484f800d00fe01746358c6102ee0b94634829f81762fec66d8706847712840be81098a2a31aa083c171085e0bbc84f800d00fe000c02e81071872311405d870710421e44084823b053e15b439d874d17e62fec4ea423b80fe0174217909f05de05c40838c39188a02ec034800d00061af411d8903870622b436680d901f63462083c171085e427c03f805d020e05f462280bb0e0e20843c8817102fa10bc84f800d00fe329414f849f094a259c5fd8d0682fb12b42508d14820f05c421782ef213e003403f800300ba05f462280bb0e0e20843c8810702133344674872102ee2fec673410780fe017405d870710421c8c0b8800d0d761af411d8383160a10540bf86cd19f204240838c011a3215ac87385fb1e6105f603f86bb0d7a129c2508d0719d22ff46258cd882e310bc001817d02e206fc65682b70ae230c20b8c17d085e427c001817106ba10644818bf9000215c403f805d19ba3154172900897f3000c17e85711a01240e20c8171085e000c17786bd06ba0edc1dc82b7074205f4258909f001a1b0c35d855917f2164439082fd0c9632642348575120505c60be842f000610640b88c4918a233b44458ce4998b34246734c51a13e00340018571086b1aec35e8d0119ba348c7b9838321ba34320b8c07f00ba05f421782ef0832314405d870710421e4484f800d0d761af46628171086933160be8c49085d0a7e006807f1a46337414f8bfb1a1905c60be842f05de427c034800d02da000c35e817101ee036445686cd215105c62ac86cd02e1237e22a88de82fb10bc177909f00fe000c02e86bd02fa0e8415b83b7195a0ee41ae8419198e00045fc8cc505ca02ec384880f0e3631542548cc99fe6319a62ac05d18a92fe603f805d19920b9405d87050e12207c40787310e363fcc5fc4cc980ba347c63090cb0e69331e02e84ad095634046338c990aea3fcc286c50d03d12fee1e490e882df05bc66e4bf99a2e316a583c55f176905f620c817d037e30c42548ce482fb1064217909f17f63114006807f00ba1aec35e80bb0e0e20843c8817d086b2fe46688ce50e423dcc67385f9086a437c582417d885e427c5fd8c4500fe017405d84190962003436086bb0d7a05f43668cc507062c142fc86290c5e2c1c581866b0b9e34042528cfa998b33742548cd4994b427c3a68cdc84771b3411d4bfb885e427c006807f00ba1aec35e84ad094e12ac618841919ca2fec66a8cfb18970e0c1718b05017617ec38388210e46338c0bf4c31837e070467643a789621b0c0ef85750b220e9a5fbcc9505c6324a1d3c6bb0d7a2bfc5da829b074e3342217c00304fa10bc2428863143e) (ReplayFast.packedGroup 6 0x2bfa149c0f3004200640b8423b81f6127406c41c789c63cd20c6c0fb0313127c06c417d8d9a307204ad0a3012905de0018c11080601ac35d8c3700f20124023902f20d226da0b8c28d00f105be2ba8bb4821343ac117407181761c24407874120bd011633485ee8077341c0738c9a803b000c60480e7182d0036149864680071af4001801d008a00ec17d83b707720d7400682b720a601c42528316801b042400e803b00061af417d835d076e0ee484f82b7062e003403884ad0001042600e803b06ba011415b9052801b01140068fd320ca17e483340718d7a021c001818d01fa297c0c78713008a01c435681c5193d01c662d81bb18d900ee022801d001a000c345867f056e0da43898c730376321c445803b18fd01b62568c2e808b0074036810900e2000c35e82fb06ba0edc1dc909f01160adc0b78a5f031a011418b818f01fa129c14f82e5000105be001806d003a01c417d81770d763dcc006907c8213007400180e301ca221a038c06d0d763dcc00e800d00061a2c33f82f102ee0da4389907c80db00740068fd300061af4038909f05f60edc1dc835d00da10b42038109010e297c0c6818f01fa0adc217829f0bf20002036c01d00e20bec1ae909f02e205bc00e806d056e311a0b7c6bd003a000c1db800d1fa61aec0b78c7905360a540be864b08d20c54440417d98b212b42558c870a2a31fa0b8c07102e2011635e80870006063407e8a5f031e007417d835d076e0ee484f806900ba0adc18b829f018a12140408fff0176011462d4171803a01c417d909f001a32040b78c570006007435e83b70772003402e82b7085e31cc641848701761c1440f873103d215cc2ba8c8480e31a2c33f8071028e0426071801d001a0adc63940718d1619fc0388109028f1c4c1b44109803a02cc0068c8118ee0b841748c791916427426889d7085e31d461582c1190600e48588455116501c600e800d00060174345867f05e20da43898c8118ee020c03880bb090a218c61c8a1e80e31c14384881f101e1bcc3a08432808b017436c403b8ae21064318401d801a3f4c00186bb0d7a042400e8c7b0e42021c0c6802d008a17e46738f73089e339424d803a808b00740e382ed19a1007608480030d861b0435d8071003a427c1778317047605bc258808b0896113c0228c64803b06240848c7d00e2000c0be83170ae20bb4006801d053205c435e80870006063407e8713001a3f4c02e8083092617e463081470e3a1fd438580bb01c60374649887f18650a66006801d0d7a021c001818d01fa1c4c02e8ce11a4610d404090c10e3a1fd438582c5017505f6006800318fe322c445817c831301c40018571021201c400680030d760a64045844f005a29940c44299821201c40068fd300060a6418b82ed21b628f43898384858b038c06e82c4862f1b0c35e833082df0034876407182de01c406b8109213e1cf411d429f98c21ab4649423b801a3f4c0018c83191605dc83b4071801a05bc318801d01ae032c0848fd300061aec35e8c7d062e0a7c37d8713031a00ac07e82bf047617e40388f7302ee33f2038c071085a127467d46fb9906127463f463181ae032c0068fd300061aec35e849f12ce12946418d07031a17e401582bf19b10c5e084816f01ae000c18b817719e10c5e006801d021231f406b80cb1fa6000c35d86bd062e1c4c0c6802b01fa0afc03880e301ba436c16285f9193621fc61d4317890a035c065800d1fa61aec35e8c8b18ee320483b8083213a134415f8c751856083406e8bfe82df0424006841902de0074318909f217e1cf418b41718d9a05c2318c00d083205bc00e810918fa18c20b7c0d7019600347e9800315e6222c252816f0bf233ea318c0e5090a035c065800300ba1aec35e83170e26063401580fd057e01c42158f7320c6319c040872680e312140068fd300ba01c404080bb0e12203c38d84350bf2051c634443580ba051c6384071890a035c065805d00e2020c05d900120b10c5e072848501ae032c0068fd300ba1aec35e8c7f19163dcc83b8c81213a134415d808318ea30ac16080bb0072115481a8094858b328c43f8c42853300340c4cc8b02fb1b346434109801a000c36186bd05e610bc14c842f05e6003400186c30d7a042421a810902fa10bc00682c5083218c435d82f30c960034001806905fa31947c48c7f01ee0c7418b81888c631aec17981090c961984006868b0cfe0db43898c88858b1b0c3608087010a022c615847f11be3202084c42f001a042400684ad003a12ac24280cb085e10b4179800300ba1af40b78c7f01020b8c389818d0176319c07e86d882fb10bc179800d00061b0c35e817d053331ec674808714be063400f810d053212ac871417d885e10b4179800d00061b0c35e82c502fa10d66418331810e297c0c6801f021a0a6619880d882fb10bc21682c5001a000c36186bd083205f417e8c7f010e297c0c68c65021a0cc20bec6bb05e610bc21682c50c961984006817d010e32220bec6bb085e10b41628c2f1ee601ac20c82f30c9619840be82e301020034001805d0532036400e8cc101ee02ec382881f0f46343c3308651085e10b4312800d1fa610c42628d210aea42f2216c00d0006038c06e80e5193a30f443f8c82858b0034256801d09561214065817d05c60204217805d01761c24407871b0212))))) (q (q (q (ReplayFast.packedGroup 6 0x337c7a48ca882df0bc407982b71fb6020c29e8ccb19ba310403082e1032601c606f8ffe803b1af400582f10cfe1a2c1b481d7076e222415b80030d86301c6048c0d003a022484e84d113ae302c0d68c0305320c3418a831304e2064c06c896512da41d431484ad184100760018c0d00c2301c00582b7181206d435e82f10cfe1a2c1b481d7076e22240418c0f05c20a4c14c808501da05dc06c8001090a05bc0c6888b003a01c4609416f801600040018c0d056e0bc4343867f0d7641d40b7823b182617841e5416f8006307460486c30d76305c2c8816e8533002c15b80031812301c17886c30d821aec0d68c030532064c83a8853031a305c23f845513490a4e0018c0f180e30240da86c30d760a4c2fc8085019630840d68c03053f192c0c983151092211214cc003181208bc36186bb035a300c0c989b68527000c6068c0f05c217e40bb8c2084fb1b0c3608f3d08fd002e39e800a842b101c66e417d8d761af4835407980ca01e2006c6bb0019012e0258f4a82ef020c03080030d761af4179842f182e007424380bb0e12203c3a0817704c2083410982bf181d05de17980030d7616ec3238661183d002e005827d213e04240bb8c8882a7290453a837114a5002e0a9800b00060a64608415384fa002c149909f188a054c14c8383037e427c62b80030d0e19fc36086bb0d7a3054610849302fa17e40e78585160a0854445882118261c1c3bc83c9085a0a7c141866b0bae278a14fc003182e30842fc849301ee0bbc1d4832105820a8c3a787c70f2e12e421c4153801609f484f80030d1619fc0a98c0e852709f4005829305331a2c33f815382a60d9a149c003183e05de17786bb0b9a42b2058c219049d00ee06080c50ae1002e13e806900061a1c33f82ef001600ec608828102ee00ec673827d213e334400587210bf2000c60880f3050232540348fdf053d00ee005827d05de01a400186870cfe02c460a8281007605de29f83170cd2175c13680191e7900ee0bb80b105fa000c60a80f304fa0a040058d11213e335c0df8c4505de315c36083171a0e00ec335848d01760a4c14c42fd80be018c634844f19f50a66079828105de1c1c38588210fea1d2c3be9095074e42ca149d09f19ae000c60a8069041a08441368cb100960e12058c00b02ee09f4177909f18ae01a4343867f05fa0a040798293081202c429f83170cd20f32058c383016203cc140909f188a0bbc03486bb0d7a0c5c32886ad0bf22c1410a88210fe618dc2dd82988d5b3d74651440981e60a0484f80691926037c7ef8c32852709f484f8c5702ee002c17e828100d20a4c29f80f305020bbc20486318cd20c5a29fc0f300f2006c79c440980d21a1c33f83cd8bae0a6614c826c852709f484f8c5702ee002c17e80f3037e311403486c105260e0c18b866b079a10b425481710b9e006c204442d8d761af480980bb00c622d42fc8d04879b0e0c079828105de01a4383870b10421fd43a5877d074e0c8416082a3212a0834108826d070a012c2fc8cbc874f06fc1dc908685270a0484f82ef00d21b0466c83a719aa0c5c33582930b9e09b21d3c0f30502427c03484110a7d0c5e079828105de0f0419442fd837e427c62282ef00d2000c35d86bd1842303c24985f9070622e458288b5042a208438380bb003a06340ec8c0505fa304c18b8003213e303c1c185f90d761af458f83cd0b9e307a17ec00305fa0c5e3348c1e85fb000c2878f410b02306a005c17704fa0bbc35d84ad0c961984677827d05de1aec0bb84ad0c961984687827d05de1aec0bb84ad0c96198417e842f0c4a427c62b8295050203cc1e083210f660e0c318800b217a10bc079828100d23f7c216400b87060b8c16083a7037e02ec38388210e461d2c151909500160014108817f08620254356831721791ab665982d7187918c617e84ad0d7a017c031883f18ce0764632431787060b8c1d381bf0ca20c5c05d87050e0e207c41087a30e461d2c1519095001605fc0bc843103c2131229fcfd119a511a62168c9d01c230b2216c0e701be30f21d3c48f090e33f218bc2e3037e0c5a14ac003183d05de13e909f18ae01a400186bb18620a546088ce719a23254676828101e6124429e83a70e4231142fc890902ee33945fd879110421c1c05d80df1fbe30d21d3cced0006304417e8ce50a2a142c631815719d50a5613e909f052a343466b838321ce343464d86c30d7a10bc2c88d070aea158457f429584fa427c14a83c1074e327c66e8383077610b21d3d0b907061b3421683bb19450a56618827d05de427c62b86770cfe1af4217829501e60bf4234853f074e0a041e0832106520b0433086b30d5a18c40738c93193e0e0c29e8b0915d60dd44fb46ad8d7a327468a8cd90a7a0e0c1dd8aea8c6302ec38388210e961c8c690853d19be0e0c84a800b02fd0e9e1718bf719ba336429e83a68a7f0bbc242848f195511a636185910d7a018c66a8d0119fa32641c18575115d0bf625582fc852b000c60783830529113e0ec888a88970224797443585f2193a219c53f1e6105f6001817c885b1aec35e8aeb15de14f4203c5f91a450e162f2807886631c2c05d431781761c2c3fa877d210d0b160748ff0853f33a467386c30d821aec61a847f035a11540c989a48533006403c42958d86164400186bd20ea307460b8c090aea) (ReplayFast.packedGroup 6 0xf447a94885839e03e40c448818b4a0f3243fc54f0361218e4318d5501ba375a431c0e301be34da42dc2f30cc61284324485383a2043c0c248518c421202427c289216d212e089833503092086079804d1041212619280d709ad05be2d6816e8ba317442e98692908b15447e0483f8aa61b2a419c2f1064d0f6e1ed83d90d2520be2a68478905b0f4c1fd482b877e209e0e683b690430a3403c481f895601c240bc3331ee1203e07d90cc901b019c0eb80d8901718642174809802a01e2402c6670d9520062a886ca8fef0edc3fac33b07391fce30f82dc8fdb0bc40ed818c8fa3076c3e847e78b4a10ba3f2c63b01b11f8e24e835083cb079404987dfa09e1cca020c0410696048a3ecc3d307fd05de01a819302ed1f5e7dc83868fa30bfc7ad47cf89520d423e3c53f10b6097a3e1c617085d1ee62548f6c8f171e2c2c247b7865e0e1a3d9c45901251ebe2a884368f4b0f3c7b647a3805e0ff23cfcf61049d1e7634f86ca8f330bfc3264791885e16b412947038e0602423c7cf6104a51b8e37185848f1b1cec358478b8e861e1e35a83768f0b161442d853e8ce71c3c339477f81d201e23bec3cf07f91dee0778475014d0f4e1ea83d30d251bae03986eb0a7d1de681c86ce8eef1c6c2bc436b8e121ab21b1c3630d0a0daa04ac07d01291b8603086e08ed7015c7aa476982723d123b3c6bd1eed05c60358170847701ac11d46ff80fa1bfa3b0c2e120851d662118f6e8007000c79d407380ba01ca2dbc6990b6d05e603f817884b3018412c42a181020a820bdc07f02f505fe03f817e812301f40484439810610e212ec06104b90986030826084b7018412d425f80c2097a21dc0830875024e03e8092869b1a741a644f38d3613ca27bc69b09ed13d634d84f489e31a6c27842a581020a9221ec083087913be34d84ee8b731a642dc45b38d3216ca2dac6990b691d5e40b88088ea7205c3f1474f902e1eda3a6c8170fad1d2e41387528e57209c3954611901e18423a2c80f0ecd1c5640787148e83207c666460d903e183239ec81f0f1d1cee3c387848e6f1e1c3bb472f8f0e1d82391c7870eb11c763c3872e8e371f443e747178fa21f0a387c7d10f711c2e3e887ae8e131f443cf47078fa21e32382c8010fd91bee40087e48dcb20043ce46df90021e2a36dc8010fb1184e41986128db320cc3f346d790661f7a360c77f0f491afe3e387f68d6f1f1c3b546b58fea1da2359c7f50e6d183e410860e8d6320bc35f46ad905a1afa33bc82b0d7d19ce40686728c2b202c3394613900a19ca008c6e50021184636f80108c1f1b6c008460d8dae00420bbc0e300ba05da2c2c0611fb114fe081805f1f9114262a98fa08a0f02247c1450581123e12281c69f1ead14060358f3889a303d479f44478116111a055c0850155029e04280a686ab1a8c1aa444981161122226c08b089912e635d860e84db01a413642bf81120afa15ac08905690ae604482b88577022415d446981123cb215ec08905790e6635e8398886f1a84281442f8d76184a052c0850149028e04280a281530214054442d8d421422207c6a10a091036350850088171a8428344098d761842203c6bb0c290f3635d860c86a71a8c1a943578d460d5a1e5c69f0d650ea634f86b6873f1af41cf439b8d7a0e6a1cbc6bd072d0e9e0438f18830f021c0c34185810e06120c5c08703150e16035840a86a301ac206400d8856003218bc6a50d610bf63518f68858b0f5c7af42a38006308214fc00318390a6e0018c1a8533000c60a42938006302a13ec003180908560018c0682fb000c6084177a0ae01ca0b7c5ab0061051e30c86ca821320043ab40bb8c4211e2038c06b081d01b60e78570803b0b9c03081bf210e3f9c3a0880f0ef50036345867f028e002c15b82f107421b0c33b868b0cfe1aec35e836903ae0edc00e800d0112427426889d702fa06b41868019029e09f483481570d6a01b411789b713a214f4826406d8d1619dc1a8806d086225f44d3837312c501b64c0896506e626e2006c01d001619fc3458369056e0e84036800d00e2156436181ad0d76053c834904d13a2055c7d540718d860adc0d686bb029e01c4834885280e30adc1178fdb0d8606b407981d711120bc404186bb029e41a44db88510a7a332c64f8cdd18820b84038406d8cfe1a2c1b48889058a002c0eb82f101e6011c35e9003076d0036005867f0d160da40eb8889056e0bc436186870d8206b4006888b00da178400081090bf232fc6498c3319aa064c2de884f136a0634218847f13450036361800b056e06b400e867f0d160da4360800d18e6321c0848c2b085e11fc64185910aea11540b7899e801b1b0c00582b7035a007435e82f10cfe1a2c1b481d7076e003405d8177193d02ee36181ad017605de29e884b02df053c83440bb81961aec66e8215053e3102006c00b056e3f6c00e80f30cfe1a2c1b481d711120bc404180d9090a00346488c9f192630b403082e10a7a17e47f2842f095611a464e8c99017611541e4870f086e041e3bf8798801b002c15b8fdb003a1af4178867f0d160da40eb83b711121a1c0b7817706360a3400685d9000218a40834177801619fc345836903ae0bc4444801d01e6036436182b7035a020c35e81770bf23f9421784ab08d2409c0a79069131a0a6c7ff4177997e30cc0c9896504e2)) (q (ReplayFast.packedGroup 6 0x30e62ae8c390cda338e2fe88590d9d30e62ae8c3919ad338629583ed182d13b633684ed0b6d337e3648cdd835a06ac02780a699b316642d9845b0e121f6a482c6290b3624142fe4cd78aba15023f3c08b01121f9a66ac5ef0795334e3a687fc99a3166c8234ccd9f1a1462616c5971859332625b8652998f166434c8f3082ef06d40bb4cc58d4a0f2a660c4b50af1004635b8010997f12d41f48edc997b14e47ce4c9d8a9a327265ac207078132ce78d86d0996308b47b24cad83f206b2655c42f080e185c3264ca98c4a1b42652c52d1f79328e1f684ee993b187464e4c9b810a021c64d4ca18d7e22da64fce0f032636b20cec6b10e3a067264ec08b010a133423f4c9b8a9e08040d64c998862150264bcf8f09e11cbe39787b0992b00d40394c938e0a1dca648c7ff0ced323e33b86db0b65322e42e85fe991318946314c878cee1bb432b4c858b3616d2641c4e11903157479a4c7f83f20f0263ec085010e153c63dc1fb035931e62708c77960620a263acc3509dd31ce1f18f6498e30bd4110826c98db09ec058421985de086413d826c98d7014c0534a0d942e0fac5064c698cda145a633c62f18c71ba441a86d0844f089c114869298c33c4c293855b18bf1ef43e5857a98bb086413f826c8b07160c2b74c5b810612443a04c599cbe115c72e4c5782720d5a471c0f7039e0362418c4ab06a11f7e334849d09ad1d2617682cd0e7b086c15a443b90622042152c3ed1ec905d62cd85b6801f0fa41f688e2800f124c2fc82e501c2115404986fd0e921cf421c843b000e003c3ef81750549315604482f701b1314630c84b8989f03fc0818da8989b044c5254c4b80b200c2624c2110586423a623c5a70d521a4a622c0c50186192a621c0d7018a31061368c3d803201e2200c4a3080130ee2ff83a105220e5a61cc71710760cae31486ce86470cac0618322986f0eac19d8396985f155405081b098533c6c3674c218742422a344c2070a961a22605c7ed0b2927de3158f8093c7157c7d749b58b3216d24a6c4df0a3e13c236bc6d70fa5241e26f8906928f137c28f855f1f4613c24a1c8350b321f542da492da11215ec48fc71b1075241e28f908909e21eac41b49038a72153c2c748f1826a0d4a473c55313c522ce09e83529143152c365488d8a961032426c10d03091e8631486d080f7213403d871b0e1e1c2c60f894d0a3a223448f85370f4223c2446cc1f0a7225323d0c55f09be3df43d08578909b24b434c86ac8f431474208851688bf1c145ff445d8c2e1b2a200c3d700e101ee03f808300fa117448f807b136a23c42a888e708be241a03dc07b183e253420088a1120d117622e884d11191a262ca858f0fda0f0222ec92d0f42307c4a6869f010601f434486cb0c42187c30d88e7128e250c1f5845c909b1e8403d892d0d322134478884187da2102426c07d0102103434889f70f82042442688b305911a2603d8689120610341f688f08f43152c4da88f0880323c420686831f3901ee20087a111e224b461084ff00f6223431083e3183e253434f86cb12071aec4a1859b120624162d988af8e9a1faa450c07f010630a4456407b9842100403d87a111e1210661a8f7c8f430f8c2908c2102321e6e34d8751986a13da03dc05707c60464420807b09fe0fd4496879b114204c40188337109a1d443d086d90d76302a426c07d01020b241168f708f43307c4a6869f0ea21b64482479b80fa020411b82c90eaa1d7c3a6834d0cde16da22ec4b708b9100661088e7080213fc1f18c1f129a1a7c041807d08c21e6c3d086d90e3a1c8c496890312861aec457811900fe01f4040819d0592213411b8141114110067bc8c2087f30fe400d8400985712fc5fdc6770dda196a22ec45d17f6240a3f8c7f10e460b1a610cc2111e201fc0418c2b185d30d638586ac985b0fb42d94c2b984223c4614cc29185a1efa4dacc2b123e26d42a687bf11ce30ce3d58c3187d23df2615c07f010630ac617c8ad120d30b63d58f7c9857241c3df87ab0a5613842778c2987da24b2610c07f010601f44838c210aa2152c473891f08bf12d45fb87c10dca117a610c4370d06307c7ce894c983f14a47de4c1d8aba15ea60dc3350739305e3d487d50b6619b427745498ac2152260ac4df0f5213ba1c5c3a30715304e35d86ca8e1b02843864c11866a0d4a300cfb70db21802607c677181b1c143014905920a1b2a605c9031285302635186ca980f0abc1ce4c058a3a1632601c4f10e16300640d8f1097ff18a43004bfd84020f025fdc6d90f352fe63d4855f0f9615e25fbc55d0a8927de03f808309ba27da5f9c8ad178b138458fc7bf16071eac2784aff8a5a3c42579c2f7076d2bae38e86b094cb090c40b4a5f827e102a520c4b10af128f629684f109de04641f1870d8362120c0ef84b10af90c16182870c943f19d436549f78a8e241a0ffc1ff03e203624f1c137086d27560848772936b01fc041854b120e22b4478499f855e12e24c6cfb7065e41541c6496d9f763c424b3c2af072d259637287c092c70cd41cb490d865e0e32484c21b0571241630c8943125a240e04180811169237e40a87ea833707840cd48b58b36180a459c237114122be446861b0d9522b627085468fbf020c249874083fb021407580d883c715540fe80d9010a06b2048c1e30fbe0242443ccc31636) (q (ReplayFast.packedGroup 6 0x3fde7ed885d16a53fce1f681748e5b1ea43f484ef0cda180a0ccc11f09ee1cb40cc4ff198562eaa7f7c4bf0cb53fb608f8feb0e5a13da7f5c1e103313f9e11a8f649fcb01e40b142f584420bd415f4fe3959a3f745684fe18d3a263457d4fdf956e2aec7eec6991fb7166c6074fd986e227420cec69b023e06727e9c37116a10e36301866f0b360e34547438b87162a427e8c37513e5217642e8bfe9a432a8c5508a9d1a2f3c442cd88df0c05340e2498d0299f3153c67c4cff8d7a33fa01ec0df007933661f58cd891a312c44684c398202348246ec2f51a2d234e46988dc838318a461c417f838205fa481c1fb12051ece07087b28fbf03ec3ef4583839e160a427c0fb109d152627185489e9301647a4456d83aa15b243ac55510e905c607981708dff037437f4ed383aa3b4a70dc5c91c351dfe023877e88d30bd42344fcd80a2094a7e4c5a10c053f0603f808112193eee25682f901b13ebe2d08c0e9f4712ec2bc4fa18a6a16327c7c2070b1d0b2611b82c89f0b0fcc1b5c36b08c13e0e1008ce69f030cec1b24f79846a16d27bbc5e719893dbe2cd8ce49ed300ac00b82509ebf1a3c2ee4f5b8d220da212cc20f04e20962130c21304c1325e26f8f5b0a46325a7aec3f302e93d6e29184df0a3534f62a5843681ef03ec07b859291a3106469e489f873a0b343b34759913e366c3ac8d9e913f234444f4f57823e241a7aacba907e62e127a5c20f05ce09627a4c289059a3d1610d824e9e831a4c1e98f3f8b5200c2797cfcd0d9d3cb61e785009e33172c40f45078442141a769c115149501ce07180728adb12942b649778c3216ac22183cc92b7256c7698971046a25da769c231046626124adc95b12d208dc4ae46478c8e2cc42918b4c8c8f147c2938b3a8c8b191406b86469c371a0433c86870d1a0a0c11282ef04d9375e02980a29b3b006c7b64d998a46149c4744d8f8aaa06c22bec551081507963d487cb0af900f601e81e4904b20942be4d818b0e1b2a048c0df012134f676a841f1ddd348601e81950249251638a872487f7008c009854b07f524ae31080a283cb065c0f248f7803e004c29a81428e0f18ac2df44258e0e109246eced508423bca469c41508363b8a468c41b08323c0a464c2e1207d0fee2a683fa918336342098d82853306dc0f4400d801a0a62452cd8f08ae34e2007c00f11ba0fac476489f9dde108c77947078e0e206a2efc85503c223622edc5df0d02176a44dc1b71cad21d631080a1090521be0a1816090d308dc2dc45699f5614dc49585690bce1abc28e806900ce0da443a832d0d3a21a44748917123a137c43748699f5614dc6cc892b0ad217a42f3851d097e23dc49a89451a7a3cbc1f685990fb60d2c2db45699f5624ac2b48d9900d6008c00980210a6e21a444d88c5118212fc72e88d30bc60ffc46482511b3a23441f684051d15226e1b788759f5614dc49586af0a3a366403480671cba0da444c8895065a12fc34d84df114a178c44d889f10df1664339486992563eac28e8d9910ca218443a886910de0fb426f8d211f5d34f603380650e1634ee38d894d0af604640ef81608ad33eac29b8568925724ac6cc45699b3215a4495cdd71e3115a66cc8d3d0046004c1ff80d1019a01ac032892b0bc623dc49a83ed0ad231a66c084191da524ae7d58d3b023234f470d851d18d224ac79688ec98d334ec08c8d991a7a008c00983ff00d601940108c6911de23dc20285e9062a2184127888304663a2c20f8d5a98d33eac28e83ed09ee1eb43d386db1f1a31a279dc5990b653ce626f8fae98d33eac28e83ed1b32034406680650b6631a420c85691b01386e7d5851d11d2245c49183ed0bc6247426f8faf1f1e13ca69ecd991f5634ec08c851d097e23a448b83ed09be13cc3d687a70db63e342d98c690832386a69dcd3d1b32008c00983ff1a753cbe49189451e5b137c7d78f8f129934f61dc8d991a7a3cbc6cc806b00d2106420f8f2d1d413cbe01b80e50d5609d403986f90d6a0df269ecd3d1c37034406680650046004c2b783ff1b0134f66cc80d1019a01ac03284110ade362a69dc06b1a76106420f8e1a9a7701ac0328d3d082234ea43ac5e70bc621d2796c02300260ffa78cc06b00ca3bd4776c4191b4521d625f88749d1f137c2774e5d8d4e347a6cec893046a23226a4c06b00ce01946ce8d490a1e362a6cccd991f55375e06880cd0add36666aa8d99019a03442b78dd70cd201ac2028eec9baf16ec06880cf017e01ac03484d90c9a3ac477685bd1e0d36666aa86af01a2033405f806b00ca008c00985370ade375c26c8d991dda0ffc20a8edc9baf008c00980210bd2178c43788ef12560ffc68f83ed04a2227c11a8e8e8eef1b4c3bb883a9aab1a9c1e54d219f1e13ba68fc06900ce0ccc1b446738ce63eba68cc4df1f5e15e47c687c89a2f088463883110571345634686910455344615f833b0731343e10782e904b534367b380709a1316942034d078b9e3172682c1b907763ff20bdc101032a05ea681c4390c6e1afc3cb4cff81463cdc053417f8a7a05fa67ec0eb0346028a130c2e104c13286650863699f71a8c7a742098412133c2c84cf9835a21fc0868a4a83ff133c0ff8ce699ef1c143e04cf380d209b401380d899e31af43654cef89ca0ff2675c3ed19d3166c2d94ce78a9e1642672c3eb0b65) (ReplayFast.packedGroup 6 0x3f6c2918bbf09c2300a740c4a70c9539de2a682911cee2eb44b6851d06e2163c10390749cef387473b4e7b8a4613c273bcbcb09c2376e7db87bb1a2f15842a04bc58c022b9470e8aba874b2f1434e8ddb20921a7422f83a51cee39ec29681c11a2e26ca73dc1c1137139de34e811f20a2303c414852d160719b458143a5939e1a7408f90511fb614b41d28bbe9bb71a746ed8b99175a149c4b64ddb8d3a376c5ee8e1d8a4625b26edc69d181a30d6296896c981b3ffc5e54b1f91ba13842968b1e978b2f147dc8c0d159a2b542918d16981b303461a852d1a2e07045614c5391be180a61ac1c1159530365648adb17cf303446e4bc595ca2b1c56886471575273e34e8fdb138d23d60b683988c5b07840cf446b95d6067a21ac599191d025669084a70936121406a80c50d3e058c35e842b08a21b2c2a6846f08d610d404a44c38a560e965e288dc812b0a4404a8c530d3a412470e8c52812b082c14882c11fc61a744e78bab17322e3c4d68b3711ea15740f08e7b1d0239dc6ed84c30c5a00fc04a83a50f19273e1488fe30d3a082c4e78bd1137e2ed45adc3ed023e138461a84f4939f1a744e78fed1ffe2d0c0f0852b104b12fc41249cf939e2d6c5f3901517913f8e7f18fdf158e401634d8fff9e66237221ac16308693ff619683989fe31fac3d5875309ea13c420985be99ef33dc46e4fef8ff6194a4b0c56112c1208e5688ae315762b1c56f855d11ba208c2d7c62b0d9d10d635e869f0d961534148842b086a16ba7dccab31f2b2af40e08ab4886b10d434e90491c3b1a7422f869d10ba40445df89c711ba13842959076886b10d4566907d156910d621a8e1d038241f45614e1da0fa2b6a2d7cd5508561af434f86cb0a9a3e542358fb90d4a179c2d78bd1145608d470e45af9fde16bc08c8f9d02b60f041d089069fdf1a747f84fed936e27142ae84bf07da3b727e8c51d1f553ee618685ee9f2b2b445718abb158e138466b87c10dda3fba77bc6a50bad16be34e8c2b0b5d38765e882a5173116be5f38bab179216bc70e4d21963631861ef83dd17e70cec5f94c539fbe1a6c3004bf38d3e1af4353869292c3101477b45af939e047c5d544c983e60f0221acab303822af20b1c29108560c540b184c9087e129c21a86c70a9a19ac18885af12c22fcc629869d1fb60dc462ac36f1469314e8088ffe97e742045a58b5d166e191c5a1496186223f448118fdf18aa3f6c561864715b923762708cd68c8f138466b852d1f2916be15585e30b5e2374323495d89de145c20885788c8f3eac3578f810d7a0e3c3498369022213a221ac4a7087e132406a80c501a20c5435e829108561e74167831109060f8c21a858d0b221b2c28e81df0d2a19f40ad83ff002e061c1cc83a10c8e25741de87810f061ea440a90811fb625847888ba292c313dc277811f2105257634a8ffd20ea25744cd90671e21257634a811f1fb6314c2b08b3e8c8f34847ef8fb920fa257221ac2cf09060c4435e879d062a0a44215820b205e10d4842869d07c6191c7ed9005203a0d0c4b08399074231824b0c16d0a3e3fb44d984e1212a22b2323c69d20ea0d0c4b083990c8e2fca4b0c3a112c12fce0b68bf2a10b0c4435e879d21023ff221ac2cf09060c4435e879d0522408c1f18fdf213a421428f84351a4142765638ad115ca1384296909b99ae42567cb84eea05f0b3c24182ab1ee6022c018818700ae0134188902e915f166c45785b2a05f1af43ce86cb0cd619f433a86790be20e642f0835d02c140562ae81e107da39da4b0c69d202a25847ab907498c30dc4817443598c210d2843c05907fd058e0458b1b0046058c8438304a11f2f742ae8bcaa10f0ed4843508b83c23ea2843c2ab05523442842c98318c22a6a841c4e1136542061b783711471257656e837513dd10d64c5837512b9058e58d802d0036050c35e8395030e03040e881c9059e0c44837843500f214ec0b14bf397e625827f2c371166d3e567ca8f10886b2c6c016801b02860f7c1ee869f0f3a1a4c23286a5086a19ac3578fe4a0eb41d459b507d8b36180c3f590798e9a33aa83bc11f163d41d67ed8b3297e71a7408f8fdb17e62cfa70ec55d07da3872630cfdb15862b346308adc92ff25fc55a8abf18c30784630507186ea27b2837c4cd110d30362cd8c0d0f8131567ed8acc83ff0bdc0ff8c54a0d72d4c1b78a32a0d30dbc5184aef86e22bba7e8caa11f733f44572438b95762a8434d8fb907151e363c683bca0cf1cb440948af915e180a812d0251f91419681f8ba2a0c714a47e75061880a16fa82fc6291e5d40ae1d18b168c033f6c8158600a0bb157c28f83a3125b0784496505987da3df282bcf6d0bc1079628f811f03c207944a650538a3a3e723ebc32f0fad3efe34d86ad104a1c2c2588fbf09dd41467ed885d17d541267ed885d1741410e2cd8806a07f0dc459950378d3a40d608f8c76a0630dc44cc502f9eae2722816c5231e2140ae3148adaa007400c59b502786e22faa812c7570fd5408e34b869b157d407e31586d088bf3f6c33b845f17a540761b88bd4a0372f7480cc371169540568088bd520270dc45a350118d3a3f6a804c1e1104940161b88ba2a0070dc45d6438d8d6219dc39b87050719237e46f8f10a003285c1b98ba292c3266c1b989609fff281c1b98b549ffb2d74504c3731411)))) (q (q (ReplayFast.packedGroup 6 0x19a41ff8874931f2c845ee83a311ba3e643db47759fc60bd47b98b5d16961e742ae8b191a461dd42f18b568fdf2f2c5a18b190bd20dbc511406f862a02842aa842b15222a841d187ef0e1a41bc63d80d701aa01ba3f7cac71fc60bd42aa8f730f3a2c6439085e315be15843bacd010b7a332a396c095052210ac3968be70eea1fbc40dc69d20911fbe3f7881b0eea1cb415482910856263c07c8bff08560dc46ed490586e22cfa3f7c81b0eea0aa40508a3d052210ac588890505222bbc3f781c117fe314c5ca47ef85222e845cd88b50fde2e3638b8f1295df2e446888b8c920b028451e8b11014210ac48280f9116a2ffc5774aff8a5a07e44854aef93f62f4a482caef17fe1fac3f488150ff6241457f8bb095df2efc5778bb690371dd4396869d052210ac40d90489bb722d45a9498f8d3a263a5adc69d2001206e3ba82a90522206a485c4e10142155461781ad023205b42788f971159206e35e85550f3a10ac40d80f90c06166c5ff8bea90371af42aa879d08562f046888bcc8eeb1cb46ed881b1fca1cb46ed881b055202842aa8a3d011610ac48589fb203207ec0d6877519cd242e6ed872d178a206e15480a1147a2c4440d8bab171e3c745cc481b9216206a51ec0231479242e0508555085607e45ad81ac903702844858bbd16222ed42968f111026206c3ea866d1ef20c345114ddb8e5a1af42aa902d1bb61e745d6503f82da31ea6edc4e10d3a10ac6ed502d8aaa1e745e5502589ee13bc1a584ec97cf025439682a9052210ac5f38315204a40b4828903f0d3a0a447ed5051862a028421580f913f622d4818c3710aaa26445a3502d8aaa1af43ce869d085640b4817cfdb174540b635e842b01f222d42aa879d08563fc44c88bd49fe313847f85025852240944e5c69d052210ac7ed89caa04b155435e879d0d3a10ac800cfdb17812f9e04a85550d7a1e74396829108562f9c8008bad062a405634e837120e94006050855508561384800906f099a10fc43a858d07c6147427783ff0f4e015c3dd81af201705b445650018aaa1af43ce80a1085640044fd83152035400627085550d7a1e742158bdd1fe3157466b87bf0f7a1eac3e5851f0af613c40ef8fed823230ba5f3c5550d7a1e7480a872c8eeb126c26787748e5b0aa4148842b0e5a2f9c5648fe10fd203e43fd8ab7120a2af27f0c6030b362ffc56d4ac995862b24688cbff18a7241436c87f881f313840508555011610ac3f587ef0f561c5c456816d035e046427a83e310ea126c58d802301f1241631489050ca60f8c258887497cf1af4050855508562b1c55d879d15ca1c3463d8b5b82da22b43df881520592c462aa808b040208240d68ce70302402a07cc1ad01f226b60f680d88e5b0aac1548291085626b43968ab71566166c30187eb0fde1c143a6871710722c4455a84cd10ea0f8c6744b118aba2fdc369816d07423442396c5550d7a1e742158b11099a21d42c683e30a3a1cb44098f1120fa2b72588c5550d7a1e74050842b1622138458989fb159a166c30187ef0e2e345a589cadd17ce2b52588c5550d7a1e742158ac315962b04577c59b0a5a314a576c2670bb526b656389ad157528f60688b1a8e1b2b1c3868aba90371554409881b0f521c6c51e49fb89c2155446e87bf0f7a1eac3e58a3c935b1af42aa842b0f3a1c344c8c4cd03f61642386cae50aaa2b4484e852d11ba2c7c1f187bd02321f2c3864775830203622a4cac71fb62b0a1c6c54d0f39025604a829108560e342a4877513221a747ed885d1742271c8178b1493231a74148842b131f3f6c42e8bbe8eeb02541c6842b131e1dd44d684e10d3a376a3bac29108561dd434e8afb16b62c4a3bac173121a1dd438b88ad1fc1263e04a838d05222c144db8b8f023e2ef4197869d10523edc3af9055069a1edc11a83a314460c345a145498d3a3f8c17a8f73052210ac2a48fdb1322263c57c89ab02e624343b987051f922e7c2ed85e50bc640024c7c54908560a4434e8fdb13223f8c17a8f7309c227ec4c7832f15da270c2ed85e50bc625a41b989c895db168481249fb88560a4434e8fdb023e40bc27089fb162e0c541b88aec93f70a442158b190bc62c442d0862f1fe23f224c8cb8d1366047c4c88bc113970dc418a8b3e93232c04197829108562c642f485e314422eec2d0862f1f921fac3af8753069a170613885c08a930a442158fed13222bec4d68173121a1dd438b854893233fb414889911396274418a9030939710ac8178b21062a2bba4c8c4e10d3a0a442158b190bd2178c4fd896b138a26444e5823507da0cbc2cc8a4d0b6d27ee270811f13f640be0b988ad1f3224324fdc9fb16252c667f1866b05da126c7ca49fb8bd2178c4fd8b19046a16641f685b709ea407638587da9fdb0a4458289b7171e2ef408f8feca02b2f2c808c37120213fb61978fed0eb641543db83a320230c545a14fed869a08d41888a229fc7129c17c8f94871b02541c64f339e6622b21c6c29108560e347ef4fb98d520d921c6c69b1f6e1eec7dc8fdb071a2a3c561817313093ee65488ac7131205cc4564f95857e00bc58d4e7795663e5455d4bc586e22d0a4e7c62b1f9d0e961b3816383a2043c0c34095812a058c2158291074a153435e86cb0d2a2f1473b89cf0d2a2172581cc0f160620a24e7c29120a2412414889cf023e) (ReplayFast.packedGroup 6 0x1a6c42f86771fb618cc36d86e51eba118422d8239189203843815003867630dc1d586a70a0e0d92237c55f0d9d112630e846f0c3e176c2248507186d1126354861d08de187c2eb85db07be09ac1338449200303141904ff78b4218bc8304fe3998a193a4aec71b0e1e1c2c4ae4fe18abe40ea4aec4df0abe25727efc33b1fb31aa41b4498797fe17f44c38fbf8c4a178c3354c758d3631d24dec59b0bc616d44de87d30db22ffa7dac69b0cee1b6c7f94f99874240ea7cbcbe9195a41a27cac4cd0b213e1611b8ff29ef3178c5174f69899a3012656c6a719593cce266858c9c3b1a6c70e4f1d8c5e2b8277bc4cd0cd539f618e830901b139de2838f809bb714744b64cd9811e3362691c6db19d1344634e8c529a03166c11b85b499f30dc461b8b36815701440554993932620a2676c51d062d268e5ff89a2930b0dc44ca497d92fa2614161c3f30d361ab44148fdb0e121d3423082c31eb9336634d8f84999719dc3828bfe948b03145224cad8bd20f2a63dc69b18a708dc6684c2d86e229525ffc5a10c5e17f25f3c59b191d2f162f183ca96af03ec1904b4b87e6166c5a1c69b191d2cf634d8b19a0f220a258ac33b07560e62588c6a91f01291606b849b094e3ed4335436b8d36291456c8aaf07e6023c1b54b0d8d3638745724a0586e62812582c37103352c063178a9e95ff0fcc5644afb8d3625b2564c5b3151f3cac7884a5f8e1613da511c62f10bd28268018aba94070dc450449ff86de28424f3c37313fd26661ba89e693271d34672498d896a33624bfcf9b15bd25861b88b2a9217178c77b48af8a3e2f3a3a8cfdd0d3a1d4445789988ea33f7434e8fd9023e0dc45c383f30ea122be26f90349037137c63b47f592fa26141f988ae8faf1af419d8c468d2b157c7d4446f87ae128c224419b86de28b20ccc06f033211bc16e83111ed2066c1b680d503a62c6c10e8aee86db061c3fa419b872e0e6c1a0836d04a1066603783150d7a10ac3ce819b099a16442c68cf103be147434a867d073a0e5c0b683a103321e34395c96d16750666395878d1e662cfc4c983ed03311cae3c687d6833701bc395819a8a8b05b42a247ef8c4a217a395c33b033b0ed41cb419b80de066c1ce867d19e1066e35e879d00de0c54215816d06da061c1a183970742066c0ce872b17162e742b0904c8e571a7439583710fde2e4a395c7ef165d0676559897f152d066e015806f0d361cac0cd881b0622094416e808d06e206744e0481b8c022cf20cdc42b00de1cac015881b0622094416e808d03360dc4411c36f12dd206e34d831104a20b7404686ad033a1c5c45689928e571a6c395860115811cae34d802b0622094416e808d1036066c3f78980833707840cd872b0779206e34d8a990fdf157481d4781873a0e5c0e981868e571cac3c047d792da2a8a3e2c5291e211dd6294896c8e5b126c26c4721862217c2389c1e11cf91c3631789608c03158481d44dba1022d72264c57b09b63c4222fcf1316850db600b801b030e035458d417d87a205f215bc55107ee297a0bec537081903e634b869915b9025634b869d115101be148842b012a1554050872d00de0adc1b68a4b035a07e40fd80f902fa206c2158e7682fb0a442158abb15f62cdc5cc8b8f1e261f1439b83a30f6d03e60508555056e0db452581ad03f607e407c817d0142155415b836d149606bc08c829108561a6c42e869b1fb63fdc22f8b150746241a1b6c02b005a0afc06b8b1a82fb0adc050817d06da180421587ef17890db615b80a106da0e2e1008cf886db0a4421582a30d3602842aa8aff07162c3215bc0d301aa3e52151c69b186a2ed20becfe309921a6c148817d16421c345ae417d85ea02842aa879d0cfe1a2c0be871306da0bdc0e983b682fb06bc0d68159056e0a7c15186cd02f91c361d187d6899302842aa870d040206b467c81d309911c367f182f51ee60a44215869b01421c3434d87210eea1f066068bdc8eeb1a947c385e08e43138434d87750e4230323bacb0d17a22f5c19785991e611c862aa879d0cfe138405090531216077c7df470d8aaa2c141c5c98d02da32b2153cb5f06de28ea07cc29108560a9c1c58ac91fc2028407c438b81421554563870d207e0e2a386c5550402163c28e890a81f303e4069860183f633e2153c69b1fc60bd47b9829108561804563870d15a22b6441188dd0d4a1efc2f0874d185901be3968095052210ac18a806f0e42405434e829108560a9c8178bac8e430a442158fde8a930dd44f4406f812a1cb43ba831500de15243e0872093970dc41b98a028f831a6c05082910856272c4fd8fdb20611c8621582910eea01bc34d85490aaa0c543908fdb054e3fc45ea42a78142155404582a68e430a4421587c11fb63f8c148842b16b62c043ce83a316321c842f189918c5e2eea3e0c2911fb62cfa2a4c0a10eea01bc148842b0f8215244fd907d1599263e4fd8a9a8a931a6c148842b0a911f063ba806f0d360c54148842b131e1f0483e87750aaa2a3c56e8acd07461e742ae8ced16320bdc51147c185222a6c46e87c1153a1c1445a498f852215223bac555132101be0378315014210ac3ba90110fdf0dc44fd8b4a8eeb0c542aa87ef0eea028418a87ef0aaa0a44045842b131e0a9e3ce8b190bd2288c06b82a7163641ec577c01b04a1288e15f8019005e)) (q (ReplayFast.packedGroup 6 0x18bc5ff89e10fd620d43ab87c10da11c56021869f062e1a6c7b9842b19e21fd4661844d01aa129c01683df12161c542a7836d052241f47d789c28feb15540cc47159ee610ac661844d0936129c1ef83d112161c545a5869b0ea21fd446e8a2316ed1fd683c87be8ea3288c5b647158d36130c323871519962f3a38ac4e10d363202323cbb113f62eea261cb6b16ea2df42ae89e1106a2952104c19b04121f4c67542098f761b64808419b959a2aac5618ad70aba12d43178f068203158c7c182088087066c2b183170086130c0804563893629ca261c4c30a9a164434d856303f625ec62989c88ac71a6c1b881fb041225cc629899489df25d462989b2898710ac661844d01ae0354017802d0572130c2b18f8309dd158e34d86bd09de153c67386cb03be19f41cb83a10f1a2d546298a5889df269c4bd82c31391130e57d851d0b1a153c1b641ff933a25d416189b28203010c0cd8317085604042a684cd0b22163428e81f101ae0314253866b0d362bec4c58add04020c842f28f1d10bd07c651e808b1636221c00d80eb19fe33f4051867d073a0e640f881fe8203010c0cd83170856330c24d8101024707ec673410192fa25c2021c19b062e010c3fb842b1986113406b80d5093600b4188831505820e0408081230d361ab4323902e82471d445e041018d362bec28e858d0a9e0db41488fdb1309010e0cd83170fee10ac661844d01aa126c01681010a9e163428e804315ba2b2c55884e10dc9010e02184c282030db414887f4808713841c08f1110261ea43de84f109de150445681010086158c0bc87250e2a048a261cac31302166c2a78c0509851fde266806f80de066443a80a107a2421c16e464785221c5c456816d0fee0e6a296c42b0d3614b4323900519962f62323cccb178d14b6215852d0d36191c33b870517fe0dc45a449e18b42138434d87bd0fd2201c45689e11f91191e34d90050cee0dc438286468a5b1a6c54c8aff11ba1574296871715c220ec52a4aff99962b3a296c52d11ba157438b87bd10761f2c36786d30af60eec5804a9999962b1252ac62f0d9d27ee31783e9096a3b82323cbff168111862708c7483371a6c215819b08c2191c70e903513f61a6c6298a7494a70fcc60b49fb9f6e1eec45689eb82da2c524e5c3ab120b099c58846478856191c5658b13052230da323cb3d08562b0c3238acc8dcb0fcc297cd230f5a13ba230c19b08561184372852f120a401463d8a54931f0d2479849058d363ffc5a3452f89c21a6c1b8852f20691b963728a5318f62cfa372c42b0d360dc453a8c532069118623084e10d364014566852f8b36303c7db8f3105221eec196900a88c31a6c5608c351595066e18a831708c214bc3728905169a0c440cd49058856066403780a105ba0c441168c55116a23743df874d1fe522d65a2836f14491b96372831106e228123e0c3a1065a0e5a372c42b033202844fd8311139514be1608381085614bc3728bd504722dea372c2c10d361b947ff875184722dca372c69b1782320c5c1452f85820e04372875109c2404c1b8852f16511d465b4823917611b9634d852d1ffe24142cd837115fe2c9a230c42b08c206643728acb1fe22b52372c42b0332028418886e513f641c44c746e595320dd44f5446188561b9456e8ab115962b54270851f08c11b966528acd15522b04270852f8a5e1182261caff154d11861f984ef0f5a1b6c37287051eba118445a822d06d7023414882dc862f1d4418b84c320060dac08f818f08561f041048cc3089a035c0178b0d857230da3e0c69b16321f0434d8c4916192c6658c8be886d7063c34d842b158e0dac1048fb715a22c0e3dd88dc94e7133466144c3831e0c5c3a886bd16062c7c5228b1b005e00b400d82530286291458d83d10d56047c7b9842b071a2d44261869b046e20a470b8e150ebe1eac1a68671082613c2261c11f14e6130c53d4b519f2e2d421c6ca45071a330a58fc11f0d3610ac70e8a8b17d22f2c66c84e1105230345c387ab17ba13c42a68f68961b29cc58f8a7a96071a6c2158ac706d63edc3dd88dd15a20e345864751831e06642268315062e0f7c1ee842b16061d441888bf309b51d462158317031e066466183151606113401680d506da0a443558fd30a461d4258ccbbd163e2f42581c69b158e2abc56c84e107e620a47db86770f561eec37284f5115a065423049e18522405218bcd17031e2c0c0cc83170412387434d89e118a610ac801903494df19ac18d8f7893c3047c2158b3d14dd22be335831b19a208d44f285e313c10826045854d099a0824678859101ae035433e83bf1f160e5c0c3802b05710c5e70e818f1606066468b811f0d361af418b854d099a163428e838d16321a6c63c8bc0862f047c34d8b190d363dcc2159035148a2c6c1ef88291f6e1eac36c8bff207e18942fe866d09e2147418b88aea07f242c5dd84c3179d29be53784c314ed40d634d8bd51ffe2f02818c33b0f012c0e226802d1986035468b811f031e1a6c215836d05221484581502f9fba315662a8b54a05b0dc450342099636006c2a6906f0412028a799c54d1e65402e805839ca02b05b4196839c9a2f1a6c58c869b08563edc3dd8d16a0232ffc56288dd159d345e56184e11a2d312611b8a5f8cee20a436d875f0e070d3433785b48c67297c3ed423987e6) (q (ReplayFast.packedGroup 6 0xb0c34e8bbb038e2df20bec04303e2152422683dd02f90c5e42f83170aba0b0c55683eb11b91c365e7870d1761217e2a28ace8e2b08dc11a89dc83e3010c0f886c58a96158c7d041f18c8e11341ee81f100861a8421586c515962b542ae82c30fae2b82362c0430d121b1430f86a10aa633c2362c64719861a74226802d01aa07c4215836d05223f745ad8b8317aa1c542ae86c48d13191c34447f59cee0e5a3f7c6a90b521a4a363c04f0a5b03b405141f18c8e330c02181f10c8e11341e883dd008614b4338859b089a00b466180d50d2e10ac38a452d8a5a10ac3634689889a0f441ee802d005e330c06b8043057219c434447eb82da3e2a3abc33b0ea340c4086839c8e570e741cc82f705711b1e34b8fb70f762b0c7898acc8a5b010c2968549089a0f441ee86710a92330c226802d01aa061c58a452d8c8e11341e883dd0d8e010c215872b0ce21a841b8852d0fae265a395c647089a0f441ee86c700862614338c553026e102a0ccc67103311b1e34b842b031e1b1c2cd86471986113406a802d0e2b0db41488c0e8dcb0e841cd46c78086191c661844d0d8e07c62a581f08d8f063c06a802d06da0a4434b842b20260dc459f8b2b0aba303c362c66d1e691a2606a836c8c8f010c2a4c6a10c3a154467841998ebe1d341a681990b6d15162cd862f17fe10143f587530b7d14b634b8a2288cb14d434444498d2e376a0f8c49b1f4106661f18119081504063548f4080df3f9455d404383e21874021869f0fee06648018a451a41010e021806f03e2187455d869d171e10ac224846502022e64356871713d62fda232c04300de2822224c04300de2eb4021806f15760c547f241f1808601bc22683df07ba07c4037804308922aec226802f1986035c15c8cf88893010c037844d07be0f7455d8315166e0dc40f8cbf3175901be0f8844900de010c7cd852c8893112430e806f0d3e1fd467841f188921874037869f0fee010c35e842b156e1a640cc85450f3a040423281f11f7e217a2a2c04308921874037869f0fee066455b86991ee610ac5228b1b07be15143f7890a8a8b010c55b8ab90d3210ac511452d88561a74665869d173e314c53344c38c5e2ffc42c86d0889301bc630844c83e32acc55a81f1157101be03784490c3a0c54185833b186e2c541d582b90a0e00ac0178b1b01aa061c3fb867506c911260378cc3089a035c0178315161907c62ae82c280df15142b1804303e214b403784490a9a163428e869d0e551126592859b0d3a264a037c52d0a8a158c02181f10a92112434e80430cee01bc36d8d0114d5112634e842b1986129c42f862f1752130c224866a8a930dc40f8406f8c3a01ba2a2c04303e210ac296859b0a8a2cbc59d8b310aba0b0c59a8ce30c4a010c7b983731402179457645458d3a10ac1b88b93173a14be5c686ac8a5b010c83281f089871a7433b86db0bca33446748235141907c60218ab700862afc2968563152e10ac297861d0a9a16442c6851d0a8a2ae42a484c303e1152630e8043152e129c33585e50a91151646f8bfe8a5f166c021852d0ac62afc811842b089a2a941ee8a2315721f5c363858d0a3a0fac564452d80862ad4559855d204610ac55b903b1fb61ab41d0829106761c5c2a2839e8987010c188854885872ffc42c8a5485472f747898bca8473137c1f6852e8413153c0c3839c8087010c30f861d1986113406b802f0572126c36482090b22035401681fb06d90826021861f0c3a330c22683df094e3dcc21582a312160824456823905860fcc1c68a7b131a2a121c6c2371ec90b0e34d8b791ffe2dba11cc69b177a3ffc5e842098086187422683df1986129c7b982a31216187c06b802f05720f44016849b01aa10ac104838d07020db40c782c304721d5c34d8fff16ed0b0e34d875104730b0c11c438d8986191c2708757179e0fa42958c74862f2a9c560898d15890a8e21582a30086187c30e8cc3089a00bc06b82b90d8a30dc1ee87d70a59010e4b586e50d7a010c801838c808725ac372869f00860c5c67887f50a9e2624188871492d7010c372869f062e10ac4b889730fee330c24d896a92e71a6c4df8fff136d25ae7b9842b1986113406284a7148a006c1ef83d1063625aa4b8c0430dca1a7c7b9842b19e21fd4661844d018a126c253801b07be0f44188896b921601e43e0896b07da15846348edc92d72f445bf855d197d237625a8edc915b2b645688aaf131a2b7a3e0cbbd176a2dbc4c68bc28dcb0c5c02186e50ac6387409189d08e2b27144d2896b07e63f9a372c04308560a8e1518e1d200a2f72151c2a3179513be1f98c7483ff14ac651404380860c5c7b986bd08561c542778563071a04047c18cc3089a035c06a84a7005e00b41ef890b06360ae40c3895b073a1a147ce851d0f82166c2da87d30db2268c37284e103fd1f064d98757138513be34f86bd0f821fdc27784650f3913be21588ad0b362374277866b2142129c7f144ef8b361a6c2f4895b137a16d43e98b0309dd23764c1898119ee261a456c69b13763ffc4d947f78d7a3cda3e0c69b1ee610ac661844d01ae126c2538a45005e006c1ef83d11216094c15c82090f82166c62987f707e616cc3e987db0db21c245ff845b096a29e23fbca5b0eae29723e0c4c30c8e1d5c5378a7f179e08c425a855d1d2d1d5e270869b0b42) (ReplayFast.packedGroup 6 0x21662b08ad28eab166c0cc8755186e0a4428388dd0d5221745368a790ac218bc42c86ce8eab2aa40cc817d20361d545548199185a21763aa8aa9046e21725e1c68d09ca217a42ec52910b92e362d38f3e8eab05f40cc8bb9155229f42b082370a121b4c52a83a10eaa2f62569c4e30d5a180438b83a111ea150a560c2370ac216d4825832a955306645e18aa902822b42554cb8d0a522f0c0cc8be1171a2b0434c84e30ac2417c56985491e6a2aa25f3c7ef00612f860a08bc391e2066455a8e1d17192eee1fa840a971b06640be8b5b15a92dfe017824e96ef2f8428c4b5b828210ca0ccc1990a622d6a594c11916512d6e4ba819894df05141b149758d3225b23dfcccd102106663df84330aa605f4478869914de20a47db87bb0aba2d6c0b689750a8608dc26e866d03312d6e34c839907421802594c3e3085929be34c8b2915c91efe0be88f1159629d45e582370abe14245e586d314aa0e843aa8bc68dcb08fc1238030886729bc0be8bd517461a6c5f48bc10dca1efc2fb843294df05f45bb8a7d14de2b5411b8bdd1f6a2d6a3aac6a90ea92dde0be869916ee2a2c5948a7496ef0cec0be869916b63edc3dd86e9106a2dfc5e584e102da2dda5bfc17d16b629bc34c8fb70cee1b6c3dd8b7f02da13847c28aca96ff1a64374883516ef0e645b6c3a121112dae31489ea96b705f45358a6f16b62afa42cc8590bfd2d6e6888bac95f7404c5664a5386e22ada528cafb058d2866529881293d71a646484965947e0dc4528485d9e223cac64246d98c3a1fda323c6db02e9116e4b2845a82fb400c0be864717a22d1c4f58b7506762ec436c8b9502822b3434e885d17a632b44dec36f144d1b66323817d13d62dd45d8833b17a21a6c50c8fb70db226f41f48bcf19da11824f5c17d0c8e1af42aa81c717a627ac5d84aa799661fe24f5c64702fa2f44314856113d6195250cc17d0c8e2f4c5e886290e971a6c648464782fa191c34c8aa71769195e271856114321b4a323c17d1f4e195c32383a10d3219dc36d8601158229b411b8b5102e9195e0be8fa70c8e0e842aa86bd038e1a643008ac114da2edc5ad82370c5202362cd883510721f543a587e90dda05d416585fd011a195a553c561154d2d6e3d08bb696a30fac5b44b4b813a363a0bed00302f92c6634d903a9627156481d4509a09632120e0c555038d05f62848b190ace2d447d3855f16962c4c34e8ad908620704685817d15b52d2e5a58aaa96a3157c7d38ac316971a745534b4187c621a2594c59b0dca10ce7db87bb0dd220d4844909308660e840b68ffc964f0fb463a4b2584fe0f2a58fc05501611efe2ae869b0ef11426284816d0d7a15540e38b190abe2c7c5df90930e2e20ec3df86d2963f2c64284816d1f4e2c7c2af90930e2e20ec35686cf0d3a18a456c4b1f8abe2ef456186290d3a1de258cc69916271ba441a8b1295db0e8436a408d811a0f8c2158aec96271efc8444aa79f32191a284c6bd0aaa071c34f833b0d4e191c55383b30a120c9a588c69917cd2c363148afe96071a643744b01826e14dc21b4aff8b3617fa57dcc850e461f72576c4b108f52b2601784e8958b05b48494aad87e626da553c6bd0e560e74015802f09d2089a552c69919a12a6628e84f094ff0fa476d8ed708aa37ba539c4b708b5200e401857894df0cd44784a678936330a52ec42b07c611e252dcfa9077640ea522c7bb0a8528f62958bf91ef9288e2af85ae90071c6c40140eb81d6014c0d74a1387d231d2504c3db0bb927ee1b78a1293d730a43fc49e18c521de24eec3bb1f5126fe10d8970937b319c31785a1187503ae0d581af01d6029a270c4e121211f0606387c0936f137c63a49b380ca019c0b449a38a4a268a4d2c343072d268e29085291739265e7b685da932b019c0328166931b021c013872a862f154c09b8537062e10da0a0c14106a5261e21886e4930b07340d5498385da03b4192498187320e6c044834292fb021c044839a92eb424c53a434386820d0c0184973810e02140d7497185da0ae20e0c431038107c62a981f092d7017c807490b8982341246fc13720fd1b7635486dc91bb0eac7c048af8942136242ec43110ba3edc1488f1b072e0e843d048ad875631fa42fc5dd0bb21fd62558f6c8f83034c0ed8f8a8f7f0e8432346e59f6e1eec33b87050aba2fdc66b816d0cda180c81d82910dc91e0e2af85271e5d151e0b685468eab0cec3fa41f18a6e07c2386c7550f060b1c1658291011a0e5c0d883a103be0ef2281c5e70a051b16270909a8d13189432a464786761a9c3fa456390d21516669865a8a5f3a2c28a8e3488bf1014383444d87560f021efc15b07810c5e3418fc285873edc315855f18510a8e28b874f0f7d013e02780a28087010c36282a302fa2b442158ad90d3214bc56342a38c8e11341ef83dd1986129c7b9817d08561a7418b845f05861a742158fb70f760a8a22fcbf317b90c5e344831502fa40640be842b062a1a747db83710f76117a161c90b0a5e1f020f8c1370859071e30e879c8337187c678417d808607c40be854b0a66158c2c6417d83e2010c7b9854919861134062849b094e00bc00d83df07a2242c0be86c90aa619ac05285e904a2126c253842b03360c5c21581c70936129c34c8c530d5610ac5228545115d071e16e82911fb9066e0cd870d0abe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18542f489270d2e01ac0348f1108763f3c40885110c4a16f4309891d0b2e338a37bc9230dee23a60ad8a808def248c2f4806700ca058409e853a8a5f019c03285e9124e01a41b1852f02c22a0444c8371077e2312297c06900ce0d8c49185e9124e01ac08c815b1c6214bc1b88899027a325c474452f80d6019c0328d4701c6185429780d1019a23141d5856f1c9e06ec0f487350dee416c85885851c6e1d2472349238bd2249c033806502ce04644918cfd11d1248e033806502ce05a409b8f51116701a40338865877e0d8a30ac06700d601a471e80651a8a14bc43280d1017e10642028e431c8224742f284d88bd315a4297886500d2019c2f48e5d0d4e32b46aa889906d2248c2f3869d065a247448b8599080a144c30a86fb0e0d17a66aa852f10ca034405f806b00ce019401180130bd222cc26c8e4b1a8e107c2118e491c9a14dc1ff48b38a5e21942f38405123914be45989270ad209bc03580670046004c0108e5d1f5622641288917046a14dc47483ff07da14ba459c37311320ccc459835311d2046467ecd9919f3137c6014cf78d52347a676c7ff1071267e30d899e99c71aa42f04cdf9b3223f428f892699b32a041284c0f8c2e303a33dc0a10cf52c062a98b0081f31a7407c487b8d7a21ea668c6a7197911f634c8fa888f711f4364847a905b015c4164ccd84863dc2377c6ef1861332e29a8d3c91c70bcc4714cc38a6a3e3a65fc1e10af532ce855866a887710ec7884ca5859a30da234c4b908d21782651c8d31b3d320e0a4836899031a0c342811698f71aa4133885e81d303a40534c7982be06c2637c3a3207531a6131822a98c3052c1db4c55840221fa629c6a90bb904be1a1812e9893139c5254c3b8aa604dc4b9412f8aa63c540978030986b15842af8bb8985b00c40c18980952b157c7d849ff93fe2ac24f3c9e7152930a61998c46982f0a5c16344c38862130a609c6bd0e19303e31c84b8980b11a46024b6b85222daa1cec08701120e72606c1db07310c8605e80c90641301616285da97ff1b2c84681ac97f3035c8004bf785da0bcc25c47b381a6426201fc03f0f652f8610d82bc9723074c52542a18bf20a8243dc02f0056292c43d80d5171f31bc0054b6b8c4a12e25adc69d20452cfe17d826c8c9f0bfc3274b278d3a319a4bac4e309be2e4a097c975025e060c08b815503552c163548a050d252bfe2fc8d0295a72cec1d18afc82230da408886929583030c06083b695373bd47768f04867310bc31e82b4866f0cdc19c8030940b0cf45024a5b80d2033c0a0477b80a61dea502c33f006127ee6a585151b1926b67618ecd070639aa4c6c1a3034a05aa42cc55f10b111de590862f163911d623b847492f3068c087816092eb154c78a8031025e10da4b2c1b1035e07b4525490390a22cea443c69106c921761d1838690b315845c54851943a0dbc55f47c183ee26b2368c1ad02b606ba33dc55510a111de5828a05169911d656a89ed06ea2a6a21fc3a3203d060625b8bfa8283019c06683b706c5023630d8c1280df0604037817d0a9e1474100858f0f822172037c1810a3a05f42a7806f099a27ea037c1810a52060428e808d00de05f419d854f02823eac23a408d830214a4046406f83020cec34c8fad08ee10fc368852300dd11de0c08fad011a11dc291896488ef148c23b885916d619ea42cc59b152e2b0459c447792062cba046c18106761a647e88859011910fe7e88180838f3d64443843f12f1060635e817d0a9e071c35081810d9611dc311898d02fa08042a786bd100a165223bca5b0d7a05f42a786a10d9608042ca858f08ee1f044ba81ac9567098c68a418182fa06044c681fb02fa153c2c785950f8229b62658570830306040e386230d4229b2554c683081929b635e817d0e1b153c365447595162b945ae8237026e10b438683e30e9a21a20c0c1c7131a05f42a7813703f610b40d581b108ea060404c85930ae2035c19349758a9e21744ba4a5b8a6a05f226dc4db15c9291611b823513c928662f985d693f707ec2ca49758a9e25d40d0858e93d71a147ce498d82fa14d40e34987879e0e122fec59b0bf925d621684730b19240e1b88ab2838f25d40e347f18d52176233dc3711579189e3728f70838f0cec0e344cf8faa3fba0e3c1c70cf61fc431384ce8fe31a6442c8b928cf705f42a786bd0f3a188c33d82010fe206042a789030a7215c426585948fe305f4100854f0d7a1e744c683990e56337c1d68021018a3e2233dcfa70fe219ec0b6856109c61a6445647f182fa153c35e879d0c4615245978ab3195a27ea33dc17d0e560e74114867b17e5071e0e387f08f8306043e047f18d321b4431387f0915b29147db47f184722e4a368c859179502360be854f14ea2f343148fad159608dc04686d107420e5c14887f115fd21762b884c70b29071e0e386278d3221620e3c1c70a93137c59341c782fa153c35e81c717222dac5c744cf955a2dca195c62713d5066626784c701b105f619d819906562ec40be8bd50d2e2162195c17d03320cac5f486970abe0cec5698bbc865722b419d832b0332149c34b8fad0a920dc459f855f15a5152634b8a9d0867157c52d432b833205f442e8add0d3a10cc5e0855d130e1ba45c188350a920cac5f5485d866a2d6a0ccc33b03311d5650c8f10833306643aa8699176a) (ReplayFast.packedGroup 6 0x36ec2c08dbc9c9b03ec7248dba85c7020417190289c971e94724c41f1b6933d61708cf51b61312e1e98c4a9c8f3704721c411104236d2285c50b1b4e05546de4c3d987a031401780710b9e370271ace351b7538f62098db49c6f20846da815f082636f271ac419082e34ac0af8dbc9a070abc02184a51a05387670e8db29c6314fc6d44e1f984e30943654e1d8d9a36fa6cbc6cd1b65025e04b81b09aff365c6bf84191db5365e20884151b2d385e8158b5495f32ccc1d18af89c2b2cec4cd811f1545384e2f8866a8f7f1efc7884e119eaa2f92707d02d13dd19d633a867d06d1013602680789c1b0f441ff45278c72149a6b6ce8904ee35b2089c1130309382e30b8bf69b0710642088d829c1314e42b34dff89be284a6f7c08b01121f0a6edc4df1cf51fce04280890fe51f9e30d87e69ba7188479b4dcf8746318a684c08b0112342264fcc9f1c1106566e78e55032a383a6e8c4e30a8537360ca8dd09b971a147af4809817a20221cec33b073932ae06580c9011602246554dc984ce17743478364983702240438c1a951f2a3c6744d9983f204dc61740a585ba03b40524d0b85fa304402a8d0a9b1731c470d84b89a971b243354d499e4e0b2a6a3c6790cea1a7c2f985eb0506178269ec575037607a269dd0970dfd348e103853a948705541b349ed93da2b341198a428e2b1c5453b8231144d3486100858e9a3f0abc61b4a4d949a16ca049d04f0125238e471866a8a1314243d04d178c36169425c4d0b855e0acc127483f8d4220fa528c29714a1340e1ee8b1a8f4700643d14cff896e3a32471c4ad11c5334e13b85458a8a16e2606c1d518190406502810080c7017402f80631a8d32660de81b51a8506b636481ac96ef2ddc36940e989be42242af851f16ed011e02380e898530b441914c0f80ae1032601ce8f09be3e424c0c4e31931250e2568898924f169460749238aa6102a417c4cd105d247631c8880922f065c0c88dc884bf0b9c12f48878d06221a1cdc29102da0e0c1cd8afc921b154421648dd91ba06540c88dd291bb37340cb8e58917b22f46d748c59c1a064c70948bd9c16064c70848b19b6a104c6db489985fe192a449c227056920163658473100a03ec26b48918182035426b4843802e210a423c08100fe372a421c02d07f914360db850d13b520e61778328902b09340588801866601541a947c980b2094a3e3c337006204ac1a9452389be148c60147c58d4630a2389c6bb0c321e72388c65319a616ca2f4c13d06ad177e32d87fd102a1f122b7c2891aa915a613383628a4f16942ec44258b4a220416285e084531bec41c41a7884a3c420d0c943203d062631483c1074233b43d0410f80ce2604087803082f303d403281db0311049615d82b504520f3207fc61d1001001607f8125000905062d2899e824b147449340ff806e1444034806701fe046448b856911520d8c1b483a10676422448388bd106a23f43b78137071221540b9891081ff001428e851100d2019c032816103be157c2bd87c91e3617a4844400580ce01940b380d1019a15bc288801f002600140a1855f1a9215a466f80671ca201a475a806502d209d40d081a71cd237fc06e80350dd5001648b856901a203342b780370a2202fc034806700ca007c07f8005122204dc0b48855030e082c45881250a1e39a40b988dd1179049603385251ca1001607f8d490a220334035806900ce007c2938ef11d6a39444918125031e061c734853f0e3e1b9c1b987c704ba02bc00286ea824b144429380691d6a019c728806b1de2248c07f80cf019a007c0108137030e39a40de81030a7e1c6438f87950dce05e413083811d820dcc15a8141061a210a07fc5690a2222a429380ff026e211a07fc8970a22033400f818f030e39a40b98891162a3d443898892806f1a9c44c80370a3a019c03280ff1ea205a207fc0370d0614744738cde806f226449389170ad2231429d890d1132249c48b80d1019a15bc2b4851100d6019c03280371cf233fc2ef403789d601a448b806b01a203342b7890d00ce393c0328d8b1132249c4628569017e082c0ad818f1c3e00dc07f812506c61c441d0891113f214fc32b490d924e245c2b4890c918b0344066856f0ad2144437b868300d601a448e8ef11d6a23f4462883b0e3632fc47388548def144437b88d8924f245c4934d0188560f3244ccd01122e249c44c4d018a2214c444c4cff826e058267ec1732125041608280ff09e1325e26f8516924f01a403385e90875248e2de8f2e9133144444c86f71151247603580691d6a3bc448e88c58d9e16f4462491d80ce019441a883b0f5234ea48bc55f0a21226606880cd0ade144444c88b1121b1014462c6a9129522c62af83b900d601a403380651c9e362c754827506c60df41d083ab0ec6422445e89f910fa20d429f85850ede243244cc5110def157c2b44615823e13da2f4c3a106c51446288891d0bd2249c035806900ce1aa41b186130742178431290628c2701a403385138d1e1a041b445118bd2249c034806706c6144c44c83710a2223141d588b08a2717a44938817045a245c2cc85b50db620643e2451180d2019c1b183a10a2217a44938697065e245c29485991e2210ec4098513100d14be19786128a2317a4493806900ce14bc37b889906e223141b183ab074222c419789230a3a)) (q (ReplayFast.packedGroup 6 0x34aa05ac01f004a05e406d80e501b212846dd40b387320afa057c0af1b8602cc73b80b305be00ac08a40af816a02cc16f802b0c4a0bac1728db31b6202bc05b81159c6e09b205bc88104ce185c30d8c2907560ad2057c0b505ca36c430582eb1b66189405b8db7016602bc16f802b184e309419f835d06be1a4c6d381151b52045c2eb817f1a56072607a8e431b7505fe20a8db50ad639e208bc26d043209bc1408dad1a5600e437540b7816e36e42518111805a3db205bc0b5016600ac21581111b6602dc08b8dc305ca36c4282861b079a386c6e04117805a1752088c0b3005a0bac08b40b7870202cc05b80fd06ba369c0888d2b13b61c643ca81c9095612a46e18dbf05ca05fc6d883931b51072601281c8822300b472c80b306be0cfc08841178baa370a088c2e3016502d605980b51b860b946d882f505d636cc1c98da9070203f40bc835d1b4e04446db888b1ee636fc6dc817f0e4a401c29f4111805a009400f8017016602d46e182e51b620bd41a182eb1b660e4c1ae81170756141c166835505be04446dc8b1b1a0603141428328822300b4012801f002e02cc05a8dc305ca36c417a834305d636cc1c9835d022e00ac78a8da70a0e0b4416f8179085614546df8567031a3d646dd84111ef636d205ac0b5094212ac083cdbb017312446db40b581660b7c00f8025005605e406c8e770c920c7413640b385be007c012802b02f236bc17482e11b8636c405980b505720c1432540b59b5e0b9c6d980b3016a39a46df40b59b5e0b846d882e91b8618246dc85f505ce36cc05a83931b520e0405c80fd005a14f40bf8729020e10f41e487f51b6d02d66d78179004a0b7c05982e71b66007c06c82e11b6200ac282831315e502ce00f8daf07a636ec1708db105ce36cc1748dc3015e0b7c07e802b02f2309c61284ad1b7e02cc41583b7057e0cfc6d583b90c0e15d408883610a1a369a059c2e91b86129c6dc84ab1b6e0f242568dbf003e0f4c6dd82e11b620b9c6d980b9016a02cc07e802d002e00941c08343072636a429e817f0e4a1ca4083843d0bea227c6d6820f0c2200e40e643d385d2370c0bc84a119e90cc6017838485c7309c612841f1b6a0f4c20c8db71b82173c1c242a180c2039413a858520b60b8c0dc81c31b56369c0aa84231b790886176863082e312ac0bc82f31ca200540b840f581f60a3407a8dbf02f2019440482211b8620846da82a11b6e08ec1788d96854303d46df84131b7a055c398422185e641ca0ecc3b901ca0efc6d581bb1ff634f20eac2e5054103d624f80f503aa36f42c084d90cd237020eacdc103aa36dc4108e3c83ab1ee400d817182e237020e4c17905be39420bcc1b302f236bc0e48dbb01ca308c69588b11b5608846df81d903b607546d38db31b52313c173807f202e12cc4af4221839236ec6118d2b116236ac2ba848b01ca05e46d78061036608846d381d703a236cc6d482e700fe0cc435983d6844307246dd848b184634ac3668db701aa1b9c0e98db3187a0882373c1791b5e308c695804b1b5a083c6d486cd1b6e035429f82710e3e1b9c12e8c3d8b760d42611c1c91b761b346db80d51c95257e1dd850c87af0eec0f4422182f236bc0e48dbb01ca08840d982e70d9a36dc370826f188108863668db701aa020c6dc83d71ed9039607280e70441224610d82cd05711b360e484999b76124620c81cd9c8e34aa0e4cdc1039234ac6138c2501aa0304069828d0cd20c9426c8f25112107260e48db303ae074c6d38da9039a3dac29f41cd9b8207246d981db1b7e074c0e68dab01c6308c6db84911b5201fc0bc8daf00c206cc37c90b11b5a1b341984491893212446e1895f1b711b360bc8daf01a60b843664c23839236cc0ed8dbf03ae1cc628a8da6839337040bc8daf0366035406082e70392369c0e881d9039636a46df8dab00fe038c33483bb18461cc40f4857309b1308e0bc8daf00c206cc62d87411b72126424a8dc31b6e257e1eb8f18839305e46d782e70366257c0e48dab01c61bc24afc1791b5e1c7c373827502f236bc6e080d31e9616146d686cd9b6218c6166884e88d7198c26c439f844e0afa110cdab116234aa0bcce3702f107260e581c91c62369a0bcc14b044237046d3817901a630f4111c5cf04d908861108e8b1b4d08866d581cd1b66073c6df82211d521b32110cdab039a36cc0e48da90c62035406980cd018e308c11182211b620e7c1c187c108d6257a620c0d50182367403c46318c62052c6d3463198ba31041378dc10b9e05e66db80c1009a36d42088dbb02f218c46d94c4184de03040698c4098bb034c6958dc11c3a31747444e1d9b8217346e18e8f1b4e075c0ec8e1c9d1f37042e78eb51b7e073c7474eb58a2a36da754c0d31cee09b2747ce8b1b553a3616683249d17077c0a281608bab175440f4e8984ee36b269ec0e51a7938de1418dc082f30bec40481790e8714546df40098e86416c7b590290012276a318c8b1074218c46e046cd8d9a370a458cdc1116238da72cc5011b7538de71b8db69163396414680f102be013403c8dbd00363db44584e59893a39646dd421184220b84139825a9cf703cc69580fb1cf310646dd4285893636ec6e08285083234aa73bc5cd1b8139a60ed85709cb320840af8db5083a36f272ac5cf188601c2728c06501e60362727c4190836) (q (ReplayFast.packedGroup 6 0x9d41388d60854300bc15a82bd05f225da12dc02b002e093a12cc61d1e4508964c88bbc8447139463d42218d761172109c6390281084631e87e4841f0fdc2be41d99002205a0eac54b0b2907262af8bb2830b157c5db417f867631320bcc6830d220d9a08bc4050b8904566bf841f1b11041e2cc871081eb10c422d898081e7186c157842e81df00c478a83f51245039630c862102f902e607780a2816f30d436740af8d1e1a041b2405d8c8a1934253842e808b1864440403988da31aa004c0091b6e39ec01c4009807203140048d2b0f4a393201ccdc1016e00e46d782ef0b9e088a01cc0091a5609d401c8dbb016e01ac02280091a5605e40578dad01ca36c4464873f2082017405c8db90116036417982f11b8636cc24682a0817302bc6d680e51b620114464873f2082017405c80391b7602dc0358dc1001234ac0bc842b090e0a846d982f101b221c42e385cb080e370c2fc887280bb084c1708081017200e46dd80b7001234ac02e80d7090a12a425184ab054236fc6dc8dc31b6607540ec90b281cb00e46dd8dc1001234ac7a48e48815f00e46dd80b700d601140048d2b02f202ba05cc0391b7602dc03580451b820024695817904de0a241418dad1b5e02be05786f310fa08446878db11b8612ac66740af801234ac07290b0807302dc03580451b8200246958179184e309408a8669093a370c667811709b236c417280b91b5e084c057826f0512096c6d6887d00721bcc0398dab0b1636f4210817e815f05e46e080b7093a02e46d780af00d6333c6d882130cd204546e1804506460b04079873f208207546dc84011a2e3dca079c009039234aa05cc28305de173c67940af9b8219a405b849d09b231546128c27050a04546e1817900d6333c6d882e5022e1f7c228804501720c94057846708e636e46da84930bf20f1421c818d0f2502e610983b9001234ac0bc826f05120c1c12d8dad047621f401c80870de636a4039801d017102de0228dc1001234ac6138c251b6e03d408381150cd2370c05b82251b5e0ba426b811709b20a1462a80f3109e0c946d6826f0072083c12d822110fa36ac379807281e7002469580af08e60962057c2ed1b620bc46d983b9001234ac0578179184a33c40c2827501e50a1626b81171e9d089605b8107022a370c07a8dc1001205e4034828305de33cc6328ccf1a1230dc043808b1b6236a46dc85f911720e0c6d9835d077e058205bcdc1020e19a405b8daf050620e205bcdc1020e19a407a8db7001234ac05b8db9044a096620a8db4844b118c26b40b79b6e041c6e0866901ea002469580b701c636ac110c0091a56106c26c858b1b7902de0418107022a370c1748db7092e370433480f5008a002469580b7083613646de8e4f0b1636fc6d581bb0dc1072613a88c8831b416c130411185da3a3207acdb7008a37040048d2b01ae03d4088818d101e39e20c6c18d062a12446dd80091a5610546da847109aa152c1fc418d808a03d406b8dc1001234ac19286691cf102de00480b6822301146db80f501ae37040048d2b184e04440c683250cca302413b824d1b5906360048d2b1c3e0b6474441119b6e00246958e79008a03d406b80d1019637040bc81150cd2063424d8dc3064a36fc6dc82c10cd204446d781c91b5a08846d885f90ec1044628a81111b4d07261608c271a1e083c39f90410be607543ce82d11b6103d606b80d1019637040048d2b02f209bc14482831b5a36bc01c80f51b86343c43e86f300e636ac20c8dbb031a36fc28a850a81eb00240e48d2a808b002469580451b5e03d46db85bd1b86072608a8e7881eb16ec07a87e31b7503d60048d2b0b76107c4c38db4817303d46d940458b76370414180b9008a36ea05cc5bb01720bbc1114171844a09b207ac3bf1b5500260048dc081e700746d44009851a22c46d580f51b7603941428da7036e017c07981711b86123402580791b5a006c0e48db71caa36bc174800904b105c607a8dbb02e2390c6db428582ae36f414280f51b750a16410841d1b69088e6e082830662088a0e6c5cb0bd504566e0865f0942309c61280fb022a03d42e58d2b1b6e045c20a817f900a36d208bc4d70a9a136208acdc10942197c7a1411186ba365a05ac2f1077e3e4a057c179004a007c01681111b6e02d46d480af090a125c24a848f0912370c6df8db91b76111c2b682f3033102be08a8dbf022236dc0a48da702f2143c6de80af01ca045c6dd80d70ed902be0888db70292369c2878dbd022a36fc00f8025015e06dc6d5817f110a38d20bfc0d70b0502be0e681491b4e02bc07e9017022a36fc00f802502f2020c6dc84a502fd073608a8dbf02f2223a08bc01f004a05e406d80e501b2127c6dd41158292369c0888eb4816b045c6e181151b5e05246d381bd015e00940bc82f3016a073472886f11a55073608b8dc3022236dc2508498822f073406b81111b6e05246d381790a2a143c08b8dbf1b7a03943b68dba839b073408b417f8076036208ac1111b6e007c012817902fe0bec0e68115090a125406c803b1b7d07360888db70292369c00f802502f2036c07280d91b76127c3a1417f829205b4640833f06cd045e0888db7092e04560a48da7037a01fc02f80af01fa1c9a088c111095236fc0a48da7090a071424e8dbb01ca03f405784a31b72020c80b40b784ea) (ReplayFast.packedGroup 6 0x1a3c342868b0d221a843ae804482f7158428b4045808a14d429b806b1eda032c398817b0a3a069a07fc6a101fd069e20184e30ac2069a0bdc3850b763db4242851d080605ec4a9895117ba138c2ad85170f6a1c3c3a787bd10761f34849908908de30742bc82eb037e039c25f8ca082f71474196840309c605ec61a85170f6a2f5434c904282f73db406584a901ae1fd428e84030ab605ec348806b05461a6407c8b83041e0cda151c55b09c60cb4348840300d605ec1518517057e1ed41a18807041e166c5c142a389c6156c28b87b50f7a201c78985f70bf63b1a0d3c5170e1e30020bdc4e30546260207ac55b096a03d2022c06b1eda032c39882c5070a1fd429b85350a3a100c0bd8bb905be1c1c0228bb70e861d540d342df8d222ed45d88a8f07c615f43a1417b8a6e0b1428087f5070a3db406584a900d61cc427e851d05be1c1c1c78f2f058a3db4254806b0a3a14dc28087f501961cc427e838505be1c1c1c780d5018a035c348817b041e1cfa0bdc7070e62147434884eb06760afc1ca8c4d0dc228143b0872902f606fc21d47618ec2026c7bf84c9096a06444ce476198d619c405443959c4a38641ca8e228e5337e46fd83951bd51b867318e651cce0e562fc84b516dd0e3e06b869117960e3c39f820f16e612d477d85f91d7e0cec15f438f81961a4478384b50e522dca16fc2c51eda12a406280d7070a1fd4280838f05be2f2c5e684bf0c523c1a16fc69108060b7c2be83e3072a2f245478bbe872b12fc0d342df85be3dfa1c7c68f0d0a1a2c34886a109d60f3430d8045080e1b2416f8893081638941c7839518d63b2c7338dfb037e05ea27ec06b1eda032c16280c501ae1fd428085370a6a13f43b0851d0abe1d0c37047618d1e1a1434586910d421d761e6861b080e0cec4494755897e12dc5b4474396a22ec239fc0cb14091cc6096813b006113f634884fd0e53083c50246e1976230d45478bb48203052408044fd8aa213f409d813708f624ac23c446788ce1b82393c52112b911ae07d846a8e4b0b3c4c1471f8aa22eea38cc61d105d1c4610f87c88e0f185c48e470380fa211a379c1d11fd11bc634e878c8673185c19c46eb8d4a415a373c10d12f11b3e19e87ee8d670f3c1ec840a8b7b0b14796847e82f705ec4a28c38838715342ca405f80be070c45b44218d063d6a08ac1151afe106c20b84131af9045608a85bd084210746c345bd9d9e108c6bc4115822a3b42005c00b0b79162e258865a8453157c3bb400b8d6608a4557800b1bfe2aea005c58b001608a426a8ad1155e2b8c25d86b30a6e344c1c38ac68b171a9c29b8229155e162c1d443d78c3e20fa114c00b15b21a6434f86cf0dc21ba441a800b15a208a41eb46e18d9a05f2367cad90d321b3c57182291542002c56889890d6612fc80446cf93121a9c5e28adf080a1acc0058ad104522a842af8cbf0f9a1d3c28b84e3158d1b3631087f68d7f157c7e244e182e6138223ec4050abe300a114c00b15a2157c23e83a100162b44114908888fb0f0435981df00162b4423e8ad88d67002c2928ad0845308a441a465f84d208aa2e3c4bf13ed002e0058c1f197a2b92114cb0315b1002e60f8ae50b8e15640058ae30d4a2b7c202822915b119263158ced0b5d18de34d8c768c63153c6058bfc8c2304dc0b5460b8a6a239a2ffc1731159178e16280ba8bbf0e8c30045d58a9e34822e3c5c700162b8c66885df15c9171e0058ae30b8e12c42c6851d0a7214d45728b5b12d9172e3108cf08b8f153425b8aae8017002c2decc1f15c9002e29c800b155e1ae42c5c5e315be2b642c1c6990b32264a2b5c6bf0c6d002e005856b15c9002e00585391e6515ae00584491e6515763528f9c8a7b152c661406d8a9a3e52005c06d099a2abc0058abb0aba3344572875515b1002e350806d099a14f42b581db14ce002c450456b94da01b62ae853d0ad619ac6688ae51e22204c3ea85830bca2b6456f859919ca2abc2d983e307da20bc55d84a500d9160e6688ae51e22204478d85590da60e8465a84ce8adb1aa46e4456b8c4a334457285591e5e1576668852915c901b629a854b00da165229ec5590d92187456c8aaf0a7a15ac572855d07d614742998abb180610144bf456b8c3a2abc56c856b0a3a1d5429a8aba8ad71b242aec6670b2914f60e78ad90d32187c2ac88a3158e15c427180d7040e2a8430086ad07420e8c38b8a910fd6150a08ac1151dd5142e515837517b9136e1fc83ff00a63d62267c4db140627cc1ba8aa08947128c5f7862f17e1128e314862b17d911ae250846a893707643e34499837606e421d4497811e3522114c5990b5e08a438344958c52133c67442f9885e0f3417c864c89272a9c32941078c56041a248c5510819122e159822a89130cbc1a6448793d63dc21c9c62b0725119e30c87f688c72a0440b81390161117611b87d50eba1c0a22dc52b07da409222ac597195212e221ec3ed0f3510c605785d887af2a8454883d3874642221e4c55303610f160b787c2872719543fc8f1b0da90e1e292855b1f610e066be84551af50d561aa8381141d0e0e1ed8f6c87030fa4506435f80ae1f621aac3ed14190cc68258ce8860b3c0c771841f1b3d0bee2ff8c93070d0bb619987c517cd061e086818685cf0f6c1c242e38aba317c2a142df897e12d45b842b59ada)))) (q (q (ReplayFast.packedGroup 6 0x1dc43b9874d02121c142db82c908ae180a3e3c13703f206c40d580470de605823e0c319060e03623d8c553086e139c4b2445380ce101a007c00f114a114c22c8d3680a7154c21b842d09ce13940294793826e154c0fd8535036216543bd81968b17162c43a42b7856e03ba029c3fd00a62592111c68d04451da6728828e8bef1a3434885f68e83074c4c240ed8aa6182c09b853503f6163c76981aa815303b40544005800a1e4a1c8c00507211b7e00286de8e530014394439f800a0e7a398c0050e61040600281008937001424d4631800a18c2389c00511c51b960028e7c878b00141e24689800a2e32176c00505d9084600282108cf700148064675800a312a077c00501dd189e0028b048bd300144d24547800a1f1a298c0051859144600287c0825f00140974337800a0cda0ccc005033111a60028a0488cb0014372445d800a11920fec00503f9078e00281e2887b00143e843fb800a1fb21c0c0051f110db6002876881b3001406c4031800a00c2125c0051e290626033899e82f70b943a0416f8d460ccc1c140d1814219ec0d7842b0a8d033e3518258817f169423440958aaa1c4a035c02b159101a6076832680cf00140b74065825600de0028626804718747a9402187ea124200fc2690fe1003e1c08d34800b003c3fb80051cba003a009c4151d45003e0098fbd001e19d466f400f8042007c14488170042004c0bd851d1e22204c01b801f061a033c08c836d040e23dc007889511061174476400f90321bb440987a909ee0fb42a780370636222401186cb006e003c49a8619031224c2011c06b1a8e1a2449a401f817e004c067811902f614741b68cf910c1004e0328067006e007c00981f902c2046447e80d1012a008c28e881a803f034401185350009004e068803700d2019c032801f0026050c432816081a3008c28e80bf10ee008414483570bd204643d84023817e21dc0108289132a05ec08c824b0bd223f466f86f68043008c01b80bf10ee0c340348065051e004c010893d04a6034428e869900ce01941fd8161023204f421e88fc87f700dc05f88770636255c0ef82070fd5034601b80bf004621dc032831b01a201ac0bd870f0eb1008e03580650046004c22483fb0f8a05ec288853107fe328a1fdc449049705ec00241eb8c32079e2a68c08819f00dc0338065040e058205fc037019e081c0bd806500ce058405f826f102e33dc12583fb0b0e09bc03580650be21ef205fc88911ee07ac2a786cb017e187c0f340cf900a14ec067480586da19d63e2800484972224009802104963022309c27704ea3a1a125c2d9049d033e01b88b3136502fe13780cf017e01a4032801300420c941258665056907ae03480670ce9079e309826f01a2033c035806900ca186c16c864b056a338c2f640ad83d602b40f3480187da16645a147f78a7205ea1b6c53502f700dc0338065040e05a20b3c62b190d03361b683b6806f033401b816714b605ec60881190a3a3e7c3d8c8fd0def1a6c40d417b9822046417e8cf70a3a3e7c0bd852311dd05ee78888130faa1ea411689b51bb623b20b3c037019a1bdc52d8c110232019c0348363074201940b48f9f03be307c47e84df0a421ec42784037806e059c0328067019a22a40b481df0dee01a41b183a10a523c440bd881c82cf019401b8067019a1bdc1b8816903be059c034836307421084011801f0026296c0028fdf03f6252c0a1888d0fee1b4c80f855912ae3ccc1fe47f782f620f23d8c7b102f71cec1de403780ce01a4066836307421bdc28e8a5b1fbe0cec1b4803710020dc44a58535080a23f43fb88050f4e3e340bd8910900b137c54c48018a3a22a421d8561112d1fde03380650232047c0b081fb10a9033606780cd00d2019c1b184210c262fcc1db47ef8be615762ae85ee8fd7209428846f78dee01a4033852906c60e8421d856111851bde46c86a711b232f437b47e58d3210d23efce9f04ea35d23e2c13d15011ef63de88d11b0636323decd9b1dbe1054777471587c632c20cbc553085903c6078815f009a10b20cac71513d9064664f8195032e06446e344e98a9613a23dccee31de6104478146158c2a047c15f47b39bea3b9c22b8ece80ff01fc4b547a59e3e061a3cac1730cad0d9e0638c1b076d020e345836681031a6434d8ba280fb020403e80831bcd1e4e78a840a8eef1aa43b6c33306cd1d862718b2e8dbf022c24d85c387ba1f12286c6c90b21109e4ff8b2c8207040c28641cf8b2a073c2c642738b321eb436d86df0df616dc21382730b85129e3538fc281e703cc253899e8ebb3c5c5ef851f175d1d562af8bd2837b27ec6d141b58eaa06d40de8e2e8eab226c7164743993235340db8d40872302247dd411383a60e44089473f96c60fb45be472f8b3208d42db47298b5616b439841c59dca3aec2fc8ed8837706ec0e28e32834308dc0d041cb83ae072c1e087b283532e440d4470f81f61362370caeb1fd511fe23f8dd708f117ee411899a855b0ab42d68c688bef0e0c2f045178a4a138c2ad86728a0312ec32d4447894e111a27ec2ff076d0e7e11e824500610e5606e8c94871f25845554389946a2d541b78adc8687279c1b8899885bf2f6452a8bdc857f1cbc1a642a396a6409c56d41bf87460e220d3c6850cfa1a2c348839e82f7138c0bd4045867a0b147b680d70fea) (ReplayFast.packedGroup 6 0x176c74083e091cf0e0c2ee48e1830a14ec4d183b9068a08e4137837f0d6a1be42e488d3a08a0e6e6cf83951c0108e62e4818511a607cc1018207134614ec1df811112c63b34761884b1cd626b41cd8239162d234e0c285c907720d1402588d311c232d410c82f11122128c3228ec91d723694471c2750f1523861dc81850b92012c4d1853b1b3e0d1410c8eb704ea151c16689be91a717240c287de9193093c192802f018a31144cb46338f7a0b142e9863312551f7e14a86a31502076419984310d5204ac3ec86eb196a1f7c0b488f706ba007c0b785da8fbf0a5419986a303b21aa43ec8a81025605441b48269016205bc16c8d810f791bae4d1853b1dc6367c20f8f0311a6196624e870e8b93205c14485c88aef15dc1ab45c9830a17ca1c1c3db1ece0e0a0b7c3330d4605bc1ed8f66890f17244954185890e06146aa441984ea3aac20c8eb28c671ef416285c9127a24d22e4c2750fbe3ae42fc8eac895f09d475c44878096121a208cd5b1aba10446ac4215842a359a0c2c81712a61a947ce818507be2a020c2c3bf06b204e409589531192061405e80c506261a24058824f005e311437542159ac610446b2418592a61a947ce83bf06b205441a781850b9a0da20c2c2f111920c9412482d9048204441dc83bf06b2254c3528f9d02a20d3c08c9045045a0d14652836907620de40e985c91a0e1d943b1904f13f2061410a827d8a7e09f20c2c257058233443528f9d0a3a1a8c60487d90dbe1a4c26e81850e1e319423d84af0c6612dc25f88e08c67239c3fd8658895f23e43198938830b159c2ab84af08a212c447387470ff6238c37f8659030a37e470285f91bd51966314865891c7247413c88e291cf1f543d48c8509e22e844738b9491c7238c473895686b30d4c1ac816092af289c1f68a1492a723242f7495184ea004e009841f08323a82009c0131d4d252e6f1841f1bc125166b98da10bf236420f4c0e303d124766b78d850bf235ea039c37f0d6a1be40398395123924f637c86b506fd016602b805906ad23264648d54926b0e546fe841f1be1121e243815d06ad24c61ca8911083237f2495cd931aea17e46d2491d9bb210646ea4803897e200a460c8d31181212607d8848922f3c3476285f91e01244677c8ee90bf23af247ec5611781124e31484928d1f1a3c1f0463387da18cc67548f79286192c2c948ef852e29aa476c4b51711239e2af8802830b15840c248039006196a471ca1b047228ca324cb99174a157c32448d98f8a18dc5d648d18a4214945cc48c98512205a3fcc7f917322f5c4008bd091872f6c4838baa8ff312fc32d87f91e3642223f4c5b30cda31d22fec7d50fd233a452e85fc916704dc45948bd988e1a24313484d8b6619b427a484b9096213245cc1f7012d1d8626f8760916f0d041558750916707ec2a781b1013630bc305853519de065a458c4bf16e922be12582ab1a29019619a80648a5f1a7429746118a6a184234bc315115d07ae35d81ea803f16a400f4023899a008a040c69701011c7e272871e85db1a8c176439b87420e6a457c289102922a61418d8a821f25f408745e992fa17a21f3c3e70b3a16ca1ecca6507b1119604e805a87b30d1413786a90666099c1b483d90772205c54089cb17c2054414485290a8d0f6619986a904ce0d941b481d707b20bf412a43d98d52099c199836507b20d9e064836687b32a0411f83330d52099c1b2836903ae3fd419f87ed1f5a1ffc23286890f4a0f6439584fd0bc1151e761878b1d6d0cde19b854684cb099445448ad826e154c0d544038806325a2a3c547005600da032c065182122a6155822a9143228412548a582d6042c0b448a185562282325c4a10c9507462af8854834b07440d28160914722f448b8dcd1cad07262b081c883a7044c0e9884d909a0d4a450c2651a29226e3108844912f0fa45c048958d121762449c3ad0701223e1e081f30701222e02381b08a2314440d8458d8b22056c2c643fb8d92081c1e0858f07f61652060c0d301820c92444cc45115d22163988cca901b134c265880c876b052c1da836291070ec441541ef876207ba105c0c501aa082a3bdc54b0d4204dc0fd853501da065c2ca819b0ef606c2067c6bd019d21de68a800490e70eec2bd4871805e006c1274865802e029a0bcc17902e1218681d8fe110ab15845d8484f959a0dcc5134847824a10220b2c16502d2012479e41d58a6a081c0ea404d82c20134205483f8666205c40a836483df07bc1e0483d84961a4a41ccc15106920be0aa83689057052c1b1482587660ed406c440d8aa2208c21b840d07ea1cc2411c55109ca092c39883f7085920762d4868d0b4e1cc421b45878d92161c335481b8c3a3bda407cc0f086d0ade09b82b68c2307ec308410d821a062a1d2c33b07560e9458a48099fea2e3a218c26b0861201627185610bfd1ffe3548267067e1a8c3f682ec828b1584271836506d20e840a28b7688631aa417882f308610cfe19f8c828fef09ac19247f1982e27543db42bf89be047c15f84f08fdb091c62b47eb86662a041b68f7086e32d3c1b88ad68fa313340e147b18ab201b2029c05301421ec23b9c29108a918c631487fe8bab080464d86310ba903462aa80d08ee3153c0fd81ab0de60592301c54d19f50af6320864301b1089e11382bc88af1a6464742c98b36)) (q (ReplayFast.packedGroup 6 0x3435c81690396007c02489a300c2216c32784ad0b25018635c89a300e61f8c03040739a962fd2030c1850cf6244420d892a80930d14088401f86c20d7400f86630091007e2ec8687003d012606f8758803f176c00f8382801b000c82283c1062a01cc0a880490cba01f441886250d46001c58f807f0a3a0e8402a83b9068a1ef4706800d181215fc0de8fcf00c10126351800300e6001c18a8b1f00fe01f402a85870b221f3c024407f899a199c6c08a67001901f60018007062a01cc58f834f00aa1a8c03e807f01ba037e16287f50ba600341ed40dd80060c54039800700aa2c7c351807d009101fe2ed85870b2212a4127802f1ed901f633386631b02176c162800c80e714ec0038d5480c3106403980351536371428a8df6809300b43de40078006001c007c04b06ae012418d8fd6800f000c18d88171502000c18a8055005a1a5c33486610cca056c0bb82c5001a302482282c508f600341a7812b00aa046400183150616242432883b90d460d144418c371096001c0a8814d07820e841b083db02de3d8427489a300c203744a2800f03762d92030cd691d4a107c7574007858a01f41dc836906c61aa41df835102d2121429d8573000e0374030874303a6037c0ec8d431a9a355c070807e81bf1d0c6988d2f1a5a34e4073807e81bb09d43c583770d6a1be41ca8de5083e37a2003c0071aa634cc6a28d4f01be040a003c1b51296001c739841f1ce9001e06e803503d21cd439c90070d82079c29f81931c76390472280071c7d079e72f8e6118b213120bbc0550006056c0bb85f083b3037c7fc41d385c20ba46bb41778cd20c54354802d02f604520adc8171f561abc0bd83150005038e41883e0800705dc0014063809615da001c00319a232d410383590232038c0c281d28007038c001808111a23ef43568bad0e4e2f7202cc26f07720d141bb86b50df2234a001c0031aa9004e00982148007205c144800300c6056c02c881683a73ef45d684df11b1056e65a82f107620c94062857101ed0166071805900062a0408c815b01c6074c00188d100c61aa419981d907720d14058883f06d204460888d9e83a717cc02cc00300b106ee53f890716f1018e40b80630006016407185f3003a05ac08c829502b6180c1fc81b3030b14a42908bac82b719142f988d11e16128c78888130f5206cc1f184f70c922eaa031c00300b217cc00e87de80b3157435c4003902e018c02c8003005b2dfc1ff40038006018c1fc802d0a760a54301402d830a000e031805901c61a8c2f785f307fe00bc016824f02b6062c19983ff07a214e435287d9045e38240018b07053d018e224822d01c6018c5d682a517d1018e031818581c614e466283cb0d0a0d4c08c83df07421fe44614063830a018c2f985ef0d4a05ee5408333102a05441b4415b8d4a092435186bd1f4a306c19a812b07be1a2434983ad074e227a031c5f30bde14e4352824904820b041a280e307722a04199837902a2056c1ef87650ec60da465281d319b6413c4fc85cd0b9e0bd482282d900c609f41174063950204ac071879d0dbe018c23d855680c7018c38184d50e1e11442428f67078610e443181bb0e8635c40bd8d9483771bfc6f684151be506ce7718d9f1946107c3f18f0281c7038c0bbc04b102d038e071881682233dd41ae823a81c7038c35583b9068a06140bb8203040e268c29d801d04de091c12180a307361e1c37c401d840e14ec4d18d9f040607cc1dc83bf0222258c7668ec3109639ac0d9832505de3adc13a801c836714ec14a86a304920b6437586cb07fe0fe423883cf0eb105de0718185068a06cc0bb852904de0ee413d83071122151a0bbc1b30486091c07183d904de061414a86ab07720d1429d8cb5208a3dd40bb83f91c1a261c0f3854d08e616444a1892b06ee1ad437c893082ef0c1c18c83d904de1aac29d8cb506b205440c283b9068a0ec432281770f7a0ddc16286b512561be449a417786ee1ad437c87450e6a15cc2c0867b122e06ec0bb41b381c6061414a86a3036605a40b588a5069e015411c8cb505e20d843ec8299049e0c940178f6101f613a45fa4299830a0a54120816f0a52328a11cc1b302d6015407181850d560ee41a289a31b3e08e47a280b104773b0c4718eb6847305ac07181850d56268c02a834f052a1a8c1668ec30dd60ffc3ec8e0d079e3bfc35485f90eb2216c78541b381c60614355853b196a0bc41ac8055025606cc1278325016200bc07d88c907fe07161c287bc83671aac29d8185052a1a8c120860305b2360465a82f1112206140d9821907f219143de82c5090e0d540e241b387f20a54354816f0f79061635585eb07b217ca071c0e3102d05de48e892a81c717240c283b90d4608e41378247047e090c4708319196a081c0518307009609ec1ac8f75069e04ac0718169089a0d8447b88530366128c7418e071b4a05dc73641b384763f2c2d388e681c70ee41038cb506b215cc1a2826f06fe1d1439a85c9030a05440d984a30c8a3a0c7298da501c60a620d9c207196a0d6409583190146172411d85c9036508ee7b38f6d1132176a0d9c295060e15cc13783b90d460d142d388e703660fe41e781e70a9a176c23989430b2106ce341802906fe1ad437c87450e6a18cc47c864b058a08ec49581b3123b0e540f48ddc91c3012c47048f98b4e) (q (ReplayFast.packedGroup 6 0x14ec1a88efd1de2123c21c802d06f50356088833511e2044440b823f1502299419a82b90222307c5328817048e08b454083351836018430c8065000e16ac4bb82f90472128406a80a3030e11ec1cc83e3074204d2098c2af0ea104467d687c50222299460f80611502046440b8247010208bc4d188291f6e1eac3dd813103e6079a117c61d05d107ce37b815a8223205c1168c1f0222128c32280030bd63494251830510521d346e781f28223018430c8a65150204ac09c8111195608ec19b41f3963a26d458b41e7936225344e041d3929a2ee20adcb9319fa2e72098cafd129a2c3a030cfad00c1019e25b88b080c3018419a8c1102b61a9c17e823f199a0ae460d8065195a091c0338cd10d7a1a8c1ed882d1f5613540ae815106d209fc3de4067983604c4125806717e5056e030833518221d4414882fd199a04641168c1f02b602040de83830cee2a0c08482c682b73e7c03041359eca072c5f288fd07250456202829880c301847d5881700c22a0419986a702a209ec1b440618006307c0308817045a04d408a86990dd21f841f58b851fee2e1a09ac1150d32074a08ace1706550186540881700c21a9c59280718d4e0ccc1b481511f55018640b827b0d461aec0018c1f14ca1f1440b822d03ce08fc040822f1502185c038849b02b6091c0958067088a0fe408686cb0aae04d41d380610c4a18f41ab81150b12134c33d814b03e607721d3c22d03ce382c39e4135983e020408c851d037a04d2117c8bf11b6177c48941e781021ba433b822f106a1b6c70889b503cd0e6e2b0877881e703cc5c443838d5a19dc38586db0b6e19b42cc84f517510a5e14b8be886ff2ea428f8bd880132374462800883a73d8c0e9430596be2d541828b5886ef2a2c5888a82863b09fc40b42e98a9a14b418e82e886db0da40a7828e86c3084425c435f82aa0d8a1acc3e907da26821abc03b0ae210f4415434f8c56195205cc0b908f10ce625885fc82df18640b7432b97d22e0c5f284c317810c9e5ae89d10dc22f7215cc72b0572061a189c54b111a203c3be42b981a60ae40ce430586562d7217ac80516890bce2d4826485df10dc3418bc285d313347a98e0d08fd0b8641887e30cd501c62008071005e056a166ce0d1eb104462d68110852f2c5c14b8a82837706ec20542a18e5a1202088c0670222022403042998b3216fc36b85b485132eb44778afc850b1a44347427d8cee1e6c63a86db09d9090e2d5823b8542040a11cc0c3018a1932088c64500ce181c30280c9022108be3748f65106a079a10ac04718f1056e2d5815a83d30bcc1934115822a0a2c0f441f38742020463141eb8a422e8a0f4c7b903d23b7c20b8ed483d310742098eee83973d945f541bd837a072c5d141e7962e2fac5aa843f17c907660de8f6483a726d40ba8bec83970fa41f68b82837b0fac1f68b6683771a34655824a836b157c5ec41478d76051a0c9c59902f71a64823407180e2207c20080d7108d05de2f289270e0e18e4602416f8d7621120adc61706720f3209ac79b13622e4c4028afc822316ac0308f670c99040e221880a81e70fcc5d740e7986a3c32070c619001d037e44b8ba081bb0fac1f68b60816317cc14a407f80fe09dc13a8e8480ff35741388d6680fb035c062832480e72304651400d81e61e62001c003001a012c1ab4003826a000a031c3ed147901762a9855507f1003600181f9026a003202cc639017d000e3e2800280ab254420840498aa21202001c8170096000a003c08b08860cda001c817000e0c6c024800700aa0174001820713460162001c00700ba22940b483070632090c11f87ed00060f040eb844d0a0a018c0f5807d17ea164c364806100e619042b8407d89ae128433d80cb08a5018e003805d02d60d3c35180030d7605a41e0836106be08fc3f688a502de015402489a3194501760038055000614ec69181eb196a00341fc834f02a20c1c13d8319048608fc3f6844d11060da42108fd90a0a1a04655833701b211141f08831080d01566aa80498512001a016c6b70f2d001e0318817000e2a0409581390006185c016820303e60c5400f8211004e093a016c007005a2a0409581390006185c18a83c1003e18ec331863906a20174024805480bb0224449874880ab1f0c2d6824e809338343de402d8006001c40b8a8100aa04ac30b83150cc2007e7a28060800f001c40b401d84e235aa007c05d0971001e00380031a1630da003c007001e355400e4007803e003c6aa80030e9205ac02a88a5000e02c4016824f004e00bc2d6804900fa2fdc02e806080fb18641fd84d513460c12003c74900aa186c12083030626001c039c0611e8601742d58f66800f015430d8061069e1aec35180070c8217441428758803f003c6aa853b001a04ac02a8749000607ac35183f9003e01cc1278849005e0712039c3f90a761aec30d8d8100c220c43de4061897210240458066803f003402a87490b4a007c058824f005e0126354885e803f0d3c35d86a30c36345c0038d810ba21ef2007c6a31e9a23a43f785f30e92000c35d86a30d5e00342f7834f0b4a1a4c0bd80078b4a186c3f3836d07ba10ba001c003001e205c0018a810636001a006c3590781001e0018055000e053418a800d18da0d8a006c3bf000f0d3c0958055000e000c1dc86a3062a0f047ba831f0616) (ReplayFast.packedGroup 6 0x147421683e300d232b42504069983e0c5c2b38007186a2c0c03487fb15ce2b542808ab0842b001c60f8699093e32b461a8b03106a085456a8aa31f520eec84442158d3232b433b86db071a08dc4da8215095b0fac5c244a1886a0e3410a8ae0893f0c5c0038567186a2c0c3e5806915ce2b547d18ab080d30e3411b83e31d3601a42f54493846e0e34594817c891f099c7ec448b871a002a09fc2070b1e04fc5fa448783aa14f429a813f893e081c2b88883029604fa242c23702f9120e5428a2314f503ee07d80d909960c92123c441108d05860fc844d02c2091a0bec69914bd05862a981f9026e06ac13d81330e3e1dfc0b086f3075608fc0be447385d6242a238c02b01dd043e13d8319014d03be09b871f03f204cc2a981ab01de098c4418a4b186e043c0be4463800e118a22fc7d50f5240920f3c8bd0d12079a17bc00b0c32109215ec61d0aa21a8429a84cd00421f4479981cf040a11fc252880904b10a2e147828b00ee1ebc419888685170a3c0a7807710660d8a0e1c535081a098c19e80210aa21a843548449024620747ec82ff0296058c0cc843705ee086c14581c302d6081415e8767076d070e29a814d03850bde3678263067a1aa417b82e985d220ca15bc4051d29016638382c500b10ace09b871f0d52099c2f2822318f60cfc2d482b6807304dc29a81fb0c16184420681970d1a01dc3b8887f007201bc159880a857b0af46284227826e1c7c35086a900d2099c1fb833f01de1a24234823b0dba0da44eb814b05ee01bc11342f784760bdc14083b688a7179429343c98a9607ec09b888b0c2108562a981370bca099c147821505dd01a613386a9026e19c40cb868d0d221394443882f05fe01a41e443d18a9a02321adc6bb07a10b3e3f38def043202ba14ac199210e3d4a044cd1d1a361b2a026c1f901121a846cc827b026e109c2a9809b059e08ec12580050efe013442183fd052a22f4359835b1b95112e16b827a84af095c53744498a9a1aa429a8021103a217c134840c888b091404f44438d1619f46e9409f80ea027a21cc6bb0c36170c44042dd8d76170c38341ad9faa0da2044c087011202140d682dc8537009c00a8250851b1aa47ec83650bc2052c27e41f388720a34050845104de0b0429d829b1ba630fc0f98c18887318842aa86a1026e30bc0f683110bd610dc365417f84ce10bc21b8c3b0d421aa419f807502fe0cec45088bc82ff10bc09b805302ae057c7ec817f115910de3458ff50db910be2a9813702961d041b144278aa604dc45c41a7901a1652069c0d30296069c1b443b58c361f9c15e842484cb2224740847a82d30ed40a58363104e05a20c1c5350042154413386a9067e1a8440e839f02460bfc0c186bd06760994411869283070edc413814b03050bfe06b82ff20ad060e1338fd902d201d4234412384ce1b74443833d1109027e04f813b07ee016a071c3f512ee110c0714057824607ec3bd8c9d0c32155460981830266015c33e8679082e0264606821080af18642aa8f590906015c43f441d84a6086c3c843918c323d641e6880b01320e4219cc6290f42124c19c88348307060c09481aa883319fc50f441792ee31441598030882b01f47a1413382662d2a209c6410c860af40f18099149604a46c7405780ae110c1ff43fb805e2bba11fc3fb0a610806100823f1495104634c82371e5110262cc852e81ff1aec07f44078e42206a1fdc2b30bd10cd618d8e1281ab304406a83350ea10f863d187c887bf157c7bf420b8a46285a0fec20b03f90f7640e85e50bba088c18943d98cda17fa1e8c5a50c4d0eb61d18772874f0a4442e43938b321d343a985c113690e0e2cb82bb8c360aea1bdc3eb0e7d08e610381d50a6a05940a5823886a31894212434589c617fa1a1c59908bd0d061388354866f0cbc15f42f3847a0bca195c5ad091509962d48264847716a411d41038b56040a010c4e500410c7634c8a4c834b25cc288411182221e3a0d1c1a3034909961a08264859308dc16443058686109a078c15901e10bf6205805b10ed0be630d82af133e067415e800e81ef0ca401dc03b01ed0ba60628c450bed0aee6648a7305731894680428184c6122a13fc46900620acc3c0413f850205a200bc553002e04fc4b2427b8aa6237a123c5530f8d08fe432838a840308042a78cdc84770cf432f42278d52141c15d844b044e035c2fb42398a7a40840ea421582ba0852087c3ab0566043c1b1422f986e2c54638816306c507ce69d839483cf09a432f8fd9110e075e0a58af2839713342c640598c2e01620c3c36902a22a0209ac0bd01920ca2088c0070d461e7a085c44101b103560038d0a80e304ac09c803080cb2c3c28f8afc806f138c663401f84b6007a003c6a3183e001c03286bd18360cd453286a904ce3f645408817120a042c0eb822d047e091c1d083b3006e1a240a68f9f1f5a1b7c0a883db05721c1c28185e10102189432083571f6e19dc78d86ed00e230d436a40718b2612c40cc8653037a072a032c00700061a8c19986a904ce3f647dc814b06ce3fd41db87ff01ae0bfc2fb406199fa2d12016c5331f55001e0038a811aaa0c7403880078222018435180d50db204445328817047e2a0419a82b901aa01840888c1b00ca25dc31d83c3102e091c00380cf02de268c2fa8451183e09bc1a28567186a))))) (q (q (q (ReplayFast.packedGroup 6 0x135434c85eb0ace30d40348f051c561664787817b06962b9a022c01b002e001c60f86990d52099c072833f186a19dc37680530172016c03b8c1f186a0114207405b81ca099c0038c1f048a01d402d8301008a05ac0b481fc808b1a64356871b0cee1474022863113a62d7c8458bde8173307c07283e3000e2c445c3800b203614045f8407789ca0acc1cf88ae80a7099c354801b0c3610943128c1f01ca1a6461a8778808b2e1c847800b1982406a021c13b0d420fd427d84690202123a019c22d0089006e00d8017000e307c0198053195a18742b38111023204ec07f810f008601dc024c55101720122087c6991f6e3c6c414875f186a043c028848908ee1de2088cc1f00a632b400d8017006630d42b3861d0aa2001c34c80ff1f6e1ab478d871b05be04440218127121a11e428e8a40824f32b4003807682231a647db8f1b094208fc6888050821718741b082110562042c1e640ff80a603fc00d410f8d323edc11f8f1b046e0142029c01b183e005c019800700a6046425380ef8d3201147db822d1e36131453e8a8d14462a1a029cc1f002e006c019800701de14dc48687af081a0f8c5888f6504c61a440038699045a075c195903900a503be2b38699186a17ac07586771c560f8c36d890d0a3a02bc4da89cd17b2422c5ac40af845a0d2c2628a4680a7002c11b8483151100ce350800701ca00cc2f28223015e014c38f857d0e2231ea019c6a904ce0cfc0728c35000e1a840198119027603bc35e833b120a22f417483a10d121a647db8f1b021e105a077c6991f6e3c6c11f848500a100ce0728c3500661c7c00386991f6e3c6c33b86db056608fc0288b410af9039629b850281b32dec57a89a719fa2dca066cb1109160dda00dc4a70035011634c86770db626d40be8ae08037005c60f8007008a006c05780ab81d602ac25640af825a04ec35080070bca1a241118c7b005e094c029401b808a307c00b800700361a6403480ab8d3219dc36d80eb136a03bc1f58a6080d301a45ec407787c603aa00dc0070d421aa413385e5067e088c2938c3500a60f8407e86c30d9e04441848971003631ec28980af02960332029cc350ace001c34c8fb71e361aa4133833f04de0a3c03a807708621a2444a8c7b18a612ac3eb80d9031608fc028814b046e104471c8e870f0a396a022c017183e001c022811900a617ac07586990cee1bb436d84d50ace30d40e48f0501de3c3c0be8ae680a704b409d80070d3230d40298253067a0852029c0070d42014c35e833b117a139427c86cb04fe188a022c4d5002e307c003869901ca08b41f080ab0ace30d433b86db008a17ac2dc8f051c0626d422c8b84808b1a647db8f1b0cee1b6c61a86a904ce011419d89051fbe0e840b180fd0d921d9c212810f8c4a1b5207ec699093e102a022c2670d5208b435080f50816103c3618111003616d435085970d2602dc0228fc681eb139415940e5983e001c34c80e50cee1bb426281c881d71a640758435150d039660f801701c903be11b85b119ca2ac2072c007186a014c019c0331209014e34c8fb70f763c6c61a856709aa08fc02882371d2e3c3c4e98bdf164633f45e6405195aa2a8c1e98a9280671a647cc4017802e0c3400b80410065011e09b853716021034029823d05562aca020c1370aa61a8461781ed014206bc31086cb0832110c7fa86f48067005c019823d048a04dc116855318e60012019c317002e154c3508c1f0ace30d401983110bd6023425186451e1900ce61a8567084e04dc2a986a1000e1aa4133817f067e10bc14f83b50d960b4416d896505fa06bc0d8833b072e0f8c0b681df0742010437880331699010632b8aca80672cb45ae80f51689005e003801704f600cc02084711f99010609b80330e3e005c13d809d08d2307c13783b906fa1d9414e831b062e063c2b38c3501de03f40a4848f0bd63a6c0208e2a8067005c13d803300a2043a019c0170aa604dc0fc81ab04f6011c0d18c1f04de0ee41be8765053a0c6c18b818f09d60c640538c6b006619c46248567186a272c2f58e9b1c560d2c0934069978e2e1425a8386802f01a409b8007183e1a6400b8227050201bc072812f032e07c428e8a59034a29f2140c22d0d3208fc63981f0847f296453a85df149d089e60f86990502130a0d2c55f14ea2774300401780d21a842338016825f04dc38f855307ee08fc20e83b3088211b40d24017983e01a4097822709ce1a443418007026e154c38a8197002e098c443882f172206aa159c6910d1a1a0c1338f210dba0bfc63040179f9a005c1254227845a04dc639857c825f04dc38f82b308d2089c037812f04c60caa113c2b3044e075c12542b3826e01d41fb846483af098c68a888703ae1082113c22705660a0400381370afa0f8c07542278502001c11384c4850314dc580840d0d1a1a441318d15085e221c579828100dd13162b38c350bd63a6c11b8ae715aa171c57044a196ba0f4c59041c994fa29842808a8c81d71a641c6843515c101a609b8553183e1a642508069098614dc0f88b010a060f8c26e80eb02da1a647db84350f7629c40e485428987296453a8a7d0c023edc1d083a30f76293c849833b11e9128634c822d094230d40bd8f650b320f8c338849f0959128600383e103e1127e34882159f321b72034c1370aa6001c60f8699042a) (ReplayFast.packedGroup 6 0x1c9c56a40fd801a01246568c1f1676307c5ce89a3014b1a64219405b846e05ea024c05b0092003407e83ed014a2e5c086c3430ea61ff41a740a58d320b0c05240fd80920fb407e41078f9620d405c40fd801a03f2080cb9714c6101411b862b053103f634c8b39013e2e6a07ac4df131e1bda077c62b1921038e4d1853b173a2ea420284bf03663bcc2688f0280b73ddc024800d183e03841f6805a80a72e7425f805280d30e7c03440e187da2eba024c04901b314842a440d38a5611f205cc55f10e64222057c699086a2b3c53c8237054902ae34c88290f5619dc36d85b30cda07fa03ac2c50b7a1202034c28f00ea1a2444a885f0bba11ac1e785e280930034024806901562e5c79d87d50ff60d3a055c699097e041c052cb35013f149421940698fca2e9a024cf770092003460f805b001a1a6433b86db13461fa202dcb9d097e2e7434c8053870e2e4a028c405130e3bca024cc1f17be00345d7852b000e2b9c022c6990f360d2c13e40438d322fea01dc4b5147900e629584df13c500ce0de80e50a76268c76d40179eca064c1bd400d801a152c29a813f001a005c3bd803306220af2019c0170622307c00680170066099c0214033808614d42a586a907b9005e0068c1f002e00cc2228535004211a420680b904c608f466881830c8a128c2f583851df23c2c14780e71996053c2878e528067307c00680170066334429a854b0d3217ac01c813b00761cc4125888d07c60f5435686e9086a2c4438487fb170a2fbc15d8bec807700bc11e87a3155201da01cc5350a96001c665842d09ca0f8c4c383fd00b6388403a8e29083634fa019ccd10a9614d440e82670d521a64180830f006604ec08780f50cee223418986db0dda0f8c62985e11042189467481690caa0ed45f84033861e0c0466880070a9614d440e8267199610b41778691110e03d41f1882105f20e84588816b00162d740ef86f0802f003460f803b002e070c6688535081a098c01c8119000e17ac019828a8077307c006803b00873344028403b807204ec096868904ce14d4354803b106607a444383130bc100e629a8ccb002e334401c840d038617ac131828b0842221c10d814b02c6332c348868d05e2095407087668073334429a854b085a0f8c00380eb1996139434686830a6a152c216826702460ff417f80751e8e05aa00bc03907910036006831b001a0c3400b401b855630da00bc01b183e003400b8049008a010c08c84a700a5010e096813b094e1a2402183af04ce1aa404f86c700d1027e00383e3019901a613285e1058a196423d404384ce1b742b488870d16054402184908093006c0068017183e011425381190d320124029c00701dd012630c86bb0276129c35089cb0086090c0248c351f6e11a41ad842b1e361eec36e84dd0a820e848448bb880a3001c055401b801a0c6c006830d183e003425380510036014c2f586450946027a029c4a70aa21a644e58c350cee1b6c029822d0b720f8c07e40538d321aa4133833f0e3e40cc11d8031093e083a00dc051001a307c25380e509aa006c07f4051801a0c6c006830d001a129c60f805104de0ee41be86b50df2005c00380530bd6159c61a8e2b015e3a6c03482871b4501a61ca90451c05014e30c86a904ce220c21286410f810146006830d008b003425384d5183e039400d85eb186a159c782401b84de0ee41be876310fa16ec13389cb186a159c758825f0b0a09747658ebf041a1412006c01b00d232b40228051001a014c2a880170d42001c60f85cb020101de09d873108d2098c1b6406980360114028800d00a604ec00b8c1f01a614dc3538021081a11a4131836906ca052c45b825480a71ca402984e501c5003602880450036005c60f800d00ee307c65686991f6e3c6c61a806914aa036203bccad014a01da006cc1f002e006c0228051001a129c07fc64509aa17ac2518f0901cb3c3c4768bde801b04b409d872901ca0cec4b3800d03110396253807680a704b409d8731073e11a4156405180360c440728c1f002e01140968051003604ec344810f000e1a640b78fb71e36099c02980ff0042054409383630c520e848448bde80a3006c1888017183e006c022813b025a1a2408780510219043e35486a10d7a0cec179883c821b039460f8699000e19dc36d80ff1ede043a028c69902220144052c33b0261014607280070c36099c7db8f1b10521d7c61a86a9084a19041ab86430c4a1aec096813b02321a8408680f500a20d6c45e832d069a08b40528609050a0734147876902b2053c57681dc824f30d40a88aed06c5044635084ff0119043e5bd89a715ea2dcc2ad834482031a6461a810101fe3edc78d8a5481ff002c80d89d116ba2f2c07f8b20820327345ec8b59163a2f1c07fc1e10a4a138c0b982e281b3160c5c3404580360c4402240778d3201a47db87bb0b060362022c01b183e011438f805300ee034c29b890d0f5e10341fb80e7847a098c45781d681a719142f584a31a52226a04fc56701cd01de00d80450e3e014c04f83f700ee11a429b840d017308f4156409f8e3e15442be869109ce0e7c04f82ad037501de60f801b008a1c7c02985eb000e0f8c2b38c351c56016e34c8f65086a0d2c57040538aa21a843548267067e0e7c2e5809f01ea1a24018835b0c4e08ec0698436808b01140038c1f094e)) (q (ReplayFast.packedGroup 6 0x374336809510b22e2c2ff89a882f3152450a41779f56147434c812082eb2ad41b78b3082d72af41b78b3882c71a9c66a415f8c560e4c3fe865482b331d4336845682a70fb467084bf0f12334c21441218abe1a54610903a815702ac3538f9d06661a9c2318186822b11540bd40ab8156045425381531f361a9c7ce851d001a04840af80a5054a064c59a412182b202940904153801a1a9c7ce815302b2057e0af836f054a2ad20afc2a5166105661528a1482a714740528043054a2ce208ac6a7094e04547ce41418742095a090c5491401046e15084d481571a9c0068fab0a3a3f0c001811b03f231fc22683a1024205047cd813f054a1a6457b8b97156a2e2c197859910b202aa0a0c3a10006093403e870f027e152457b8b9b14c629445cc809507f2037467f8b60827f1a647f041219f56000c3538fc3022b147400681148237046c2268fab0d4e3f0c28e81210a921a644d48af7100a2e2a090cb03106a2db41e04115822a08cc11a8549147d045608a85490241046e0068fab02aa04fc0af8003049a050414983bf01af3e6c44780d7023505067d5800303be14740ca86990d2904fe0068d550bde0efc097cfab02aa080c3fb8362824308dc4ec411b8d4e1a7c0bc8362822b15244f4401384e2004a088c6131abd033673782751aa100261fc895b00120d0445140c59aaa00342f740ab89c619ca02dca7512f6201452740518b36423c36940498c32031422084c708fd00de30c81ef1f0e0c1c3e0819908820e447c140118a4a3eca006c011001a307c668839d117e1a6463e8913100a215a008c00d073a003405e80cb006e32b426c8c1f0022022c0428029002a001c024805107fe11ec02d8043100223aa021c4bf0085016e479892106f602aa028c4a7006d012634c88a7124a252445d8599065e145c4874037801a307c008894f000e22ac1ce88bf065e00dc48940119eee00442f2892904ce1aa406580291eda14946e58145122500464ac89290d3212fc1c38912801b004418d8c1f001a0124008826f07720df43b2805b061a334460f800700a2014e5d48baf0c56014a02dc6a904ce220c103844d061a3344003805b019a153409f81038a3a1522066c6a904ce3344103830d000e06f408180cd0b4a19042f0842509521274286410391061f02037c1bd1961016e34c8abf11f623fc5358677046e344436d838d02f605f45d683e7037a0fc42cf86190c1e109408d84131361014e5d48abf022a29aa008c053062201246688011001a001c60f81530292058c57340578c42153419d82af12ce067408183b3104a066422084db0175014e008804919a200340038c1f008b05ac5d4805b157d00f6266805700dd004601e8311002200f448283a1009233440068c1f0d32210434c8baf18c618943148141175900f60248cd1001a001c60f803d022201b40de8053008a2ac42908aac808b1a6433b8829008a1b6c3d5818502ea0d2c09040538d322afc5358bad0cee08dc323403d802224141d086a904ce0124668800d000e307c02981490079048626f84f4807b3344003803d15cd014e5d78abf14d608dc09785090c4a2eb421286190241004660f800d00920044029815902ee334434c8b3b17522bf41d1858316ce3224203415980a6056460f804902ef3344003816b87da05a634c843502762b820b1c10d15c105660248cd1001a307c0a9cba9021a2eba029c0110622307c006804900220364029414987da04ee34c8f6510520d2c3a687ab1099014e66882670d521a645d78ad3027606f4310854d0672014c631413b82762eb419887a08277186c2128625025d0046008804919a200340038c1f027605240288abe8293307c0068049002204ec0a48cd107da137c1c69059150e293c20487a6829333445d4805b94d6166402d413b99a2001c03681bd02762afc29089b680db1794133881b0c7e1b940a581f506c6076c036413b82ee179409d83ed02ee001c066413b967629ac57e8289175a0e8c197859b05f61edc31282c910362d9a090c1bd16ce12dc2b14011809233440068007183e00445518ae7157e2a4c1d1803d15c218ac097403d800e3344354826709be148409784ef0c4a18a417b8ab08023307c0248cd1001a001c008805116762ea45d78a6b15fa0e8c0d04011983e00340248cd10d52099c09d801107da14842308b0880230cbc60f804919a2137c2b9800704de0fb4290831d09de11842ce859f02a6137c11b88690fa61f6c3ee8f1b20aa1c2c39d87231f8213cc090811d00220e8c36983bd0596159401e401186fa235c008413b975e29ac57e8ad3046e29445d6812f0c4a109430c81bd16ce12dc2a2412f954e1952075c33b0756290c226405187da03aa024c05106360122096c1f90265049e26f903682470fb4022405180920c3402840af897e08a2029c3511759014660f800d000e014c02880e307da02ba071c3ed0155014600380511f5614740714115846e0452071c69901c62ae455a82c31579038e071869902461664161805b14d1048e34c8ba7020312fc54a40e382022e6a028c53b134617ac5d78ba900a2038a029c00d183e1a647bb88410d32014c5d7403389aa0fe401940fd907211ba024c04907da03f2087c555014207cc03a8ef28093003402480fd195a001c60f810e82231aa41338452821f268c34c80450d5a) (q (ReplayFast.packedGroup 6 0x14665b8cb904b1006e028800d00aa307c00d8061067611d434c855f1f6e40ec3dd83a107322b145654061983e0154028800d08ea006c5518a93074604fa00dc00d00aa014423a801b00c202ac34c8fb681570cec02a800d183e3c6c3dd908907420e640b690931169018660f8055001a11d434c855f00c20dbc63789fc80c3003402a8c1f099e0314505401b80a2015400680ab183e006c19d8c0712ce05b41d086571169006e028800d00aa11d400d8c1f0d3201841b789fd020e0cbc41a876f10ba0a444938a370b32201c2718a2480c3014402a800d183e0184505823500aa014460f80b7054a2cea05bc6bb01560f5c00d406180a2003402a80ab08ea307c34c85fb00c20cec05b84cf154a08d41a58a0b0dc207840b6839907421bc205bc33b12ce0e8409f4061801a01540288475183e17ec00d80ab0c3e1a6403084cf154a1ac4116823506960d1c38e8737141627f4316836b10b9018660f800d00aa006c02880ab016e17ec30f84750d321ba435886ad02fa05ec41a87370e2e0d24079836f00c22bc205bc4750bf61a6411a8a0b13fa07841d1878c8157003402a801b183e02dc05540e58d3205ec79487790b2e2daa05bcc1f001a015402880d3148a006c55284cf0c2e2c0c41a8aa5099e05ec2cb80b70c4a12e4148841081a727941b78a5880a3006c02a800d183e014418a80ab93ea291c1198ad50d322a94356817b00161c5c336859915c21c1c2158cd71595014600d8055001a307c05581f918fe07bc18a844d06160c7c1d08381148a03440698b0302f620d402840d38c2e0844423844103b1034618a81608157006c02a800d183e0c5405540af823e1212055c0d3011b29141268aa5186a159c74d85f10d52010e02c8b2113a22f2c34c83d902f5006e02a8c1f00362b540218ae6809b112c2f9804c803702ac00d808d0676015400680af046a2c0c5528835099e186c4b382af07420452057c0af00aa003460f8149143902be02a800d183e0a9c34c8152811b015400d800d015e02ac60f808d0d321ba435886ad106a1cdc38b80e5154a05f40bd8f65099e04641a4866d07c6186c079836f16760fcc18280d1168903ce50589fd075a2172072c2a7046a038a046c01b015602bc02a800d0aa61a8460f82a708ea1a642af808d13c2133a00dc0ab015e006c60f805503f200340728a3b046a3d940be8fed01e5039660f800d00aa07e407182351eca05f408c8c2f0379038e34c8a1d0dd204ec3fd83e307e6162c508401b83f209ec4568d9901360394125801b01c5039609b8055001a307c49185f30f46039426a8cd91c4e0d2c74c40e39e3e3122057c0af026a003402a8475183e1a640718677105208d436d87ab01f904d60068055015e11d460f82a701561a6409a81538d7a11d444d86e9060a1fec2804135983e003402a81350bf505164fe836f15e104d602a8c1f0d321ba441a813506de0bd4578413580aa003460f810794160f4c4fe40fd88b62872057c0ab00aa003460f80fd0d322a94581817b0d5a20d42cb866d0e2e048c0698c35020e02ba091c9c113a226e405b861b05723c4a083cc351856040e58785ff177103f602a800d183e1a6411a8a3b12de19dc38280fd13fa30dc68f8291161a28e207ec6990d5a1c5c11a8a2d19fa2892071c17d1c2a21441b7811f12dd03763fd8747058e196c165803f083e1c040c68278815700341918c1f00aa003405589f515ce0ee41bc876302be21f452382330d321ba47b28bfb1e521d1c20f826104f1034e1d5822f0d520e92055cc1f00aa003412680aa815f2c8c4e985ff179902ae52285f30ace30d474d405f8d52016202ac6a71f3a015402f80030d4e2a040a883670ed9015602f800d053602ac02a87f306410156055800d026a017a009c66900260152055ccd101b9017e66886a7001a017c540881700f602ac7ce8a810f8a1a9c28e81510eda0e842a486990c022e2a03dc6a71f363e740a8807a81571a9c7ce805f1502046435381510eda0e8428e80030f8a3eb405580af0abe027c49689ae815f038c42c8802815702bc4838b38814b01ec0a885ef0751027e48383bb128d01ee19981ad0ed9018e1f9813a80bf02ac353800d094e017c7cd8f9d0a3a018c18a807b013e0fb40528acf20b2101413940a587da0dbc5a4872f203a416204fc801145101ee0ba8a1480c70294069809f00be1a9c7ce851d1f36018c82c87a70f523e3401c8107153d018e3538f9d0a3a3e6c1f6845f106a1f2c1b7823520b21eb436d872f0b6e01ec467866f0abe03f403190890c2a15ec2468472814b034c04f805f094e02ac3538f9d0a3a040c0528a968207157c3538f9d0a3a3e6c34f800d046a0dbc59a840502061af419d82e71c122cbc5528e93028a2cdc7ea8966820716643538f9d0a3a1a64574832f0ec219ca069c05f062a02aa062c2351549027e05584a700be3e6c3538f9d0a3a0c5404f800d07da048c06989f0813f00340528a0080bf129c00680c501ba017c04f80d902e9027e06c8a1480bf16ec04f81030a56054c1f684df20b22cf4393806301fa157c3d387a9107613042598f8d020e422428c88d505d615ac02f41538a56054a081c09f008605aa04fc0e3001a1a6404f8a0081bb129c353800d1f561474075817702f203740818faa81bb1a6455a8af7046a2a947b2817b1732) (ReplayFast.packedGroup 6 0x20c06b404f9386319c4e24049819a09c413b8d528087058c6aa82830d4e01241d0800b1f86010a024cfab06be0f02021c00d10c1007608886130039007e00f826c807b00240c889ab13420d6401d401f80d605c200dc9ef12d2289c7ab8a16802f27bc5188b27145d003634d869d156d002e60f800d00aa002c00b8027002a205c116824f003e1f9c00d401f801a005c0138055183e253c0058015102e093c116887902be256418a8367059e006e5528954802f0154005801b002e307c00f8a81027a01bc40b401f950204f440b86a307a208b45528bad030a152200bc0170d52006c0058333001a000c024887104b6007c540846309363f641b2821f043605340a58151004620341db82090b29008e35482fe803f000c19140178016006c024822d003e2a0409e803d0046005c5408fad0a9a411402d402380aa307c005800d0036012400f803d150204f42f6822d0046086432284a3095e012c6d2403d950204f411686a307a2005a00fc049045a00f40058fad00360154351800d00a204e409e801f0646010c061804f00a6005c02dc4cd039618740e340538a9a005a021c323002e1874021401f9e8a096c43886bb0646185c12c83c5088e007a022c5f100f20ad2021cbf916ae17c4659402394723ed450e401b8016006c40b822d150204640118055007a307c02f87eb027a0b745528bad16ba027c5ee401b801a0124438822d00aa00f460f800b1f5a008c34c8aa50036010c608849b0232086c10e892702da0c9a021c6a900aa307c0068b03106a0164029401b80aa002c7d68c1f001a00f40118049008608b4022801b182101165528045160605ec7b288350b323d5402981b50c3a0392022ca5912f629f4535905d149d010e1168fad1f3e01143548c35154a010a022cb0302f620d42cc8b5917b20f4c58e402380163eb402a800b007a0ccc351800d183e016c5408119102e08b4124824100be1aa409587eb027a1a2401186bd01aa1d4436f867507b60b5416982a91812155c23d864b1431008e4ba8c350d3201145528b031f6e20a441a87bb0f56048c01181d309c2040a02fc00b102e08b45408055183e04f400dc1190035016e01e800d0645014e250850b16b90146540800a8093205c0054045961e01942198af0807b000c00540239362056c57e401b8d3205ec414866d0b321eac5d4837f09e1002e02a800d183e002c0438015004a021443c88ab053608d41b788db162a22fc00d8c9b040e215c0c881190286122429e875b122615643dd81731ba1006e60f800d00aa002c455887906de236c14d88ab10f208d400d8087019603240638085004607e413d89a303c624040de815880470c544558087162a023200dc929019602f44ac85f309b212fc74c400b807a307c02a802300361a640248aa3008a014455f83ed1622002c358845702d21cdc3378213124e0e9c5494051807a011402a8c1f0036008c0248aa30d321a842a5819b15260e8c3008aca808b015460f800d0036008c4fa86990be62b9c0af8ae103022ac4224804480931174022c0d9157d00f660f8055001a008c4fa801b148e08cc022804906461dec01e40498036153c0fd818f183e015400689f5148e08cc126857307722ff42ea844d06f207bc1d7853515261d1401a8a510e6a002c0568c8d0441011660f8055001a008c4fa8a470466093400d86991316011424b8ab10646014c01e4045983e0154011800d13ea291c119801b047200f61528abe8047006c028800d00aa012402d877b007a008c1828c1f001a015403189028047187c3bd81fb0142133409982cd004500f660f800d00aa0124028801b00b61dec481803d00c60c1201ec01b0092014402d877b007a307c006805501a63444022805f099d016e60f800d00aa0124028801b064622cc0494051983e003402a80490126014402d861f0036307c0068055009217ec34c86a10a9633c445a88050289016e0288c1f001a015402482a70be6016c049c1491205016e00d8055001a307c02d823506de057c5ac8449207a0c1202dc01b00aa003434c805b060a12dc1f586ad0cee125422b87090dda0e0c267405b80aa003460f8449021a28da028cc1f001a015402480d30bf6014460f800d00aa0124069801b0a9614d424940538a6a152c350861d099a1f442068f33039e08140788713003200ac19e82930be2028c34481e70216071a028c0af1205012600d8055001a307c103844d00920c5422e83c1076201442f9805b00a60b5c1c5405b862a08d40718a3a80a3006c103804907820ec402a8c1f001a0c0c22e83150be6014402983fb208a0b6414a81d880a732dc65c8f2500c1014611a834b143a137c29086368093006c103844d077215cc02a800d183e0934522804917fa07bc07682f101f6339c01a8651063e0e0421e84a50716080438c809d0efe114430e83ff05261c3419a8125078632bc65d8ca70b760b9457f4035831e17cc03e83251ce2018472880db013202b42288d611bbe1ccc01a80928093006c02a800d183e0124522824d040e113411c80510d52016402d4049801a307c02a8a4500360934103844d0472014c354804900b72a940554049948a17cc030854d0d32012412186191eda02fc312805b16060e343fd865501c1014e0a480528157061459089d1066e2eb2028c5f100a201860de83f91d21)))) (q (q (ReplayFast.packedGroup 6 0x1f34482856d0e9e100c57c401f80160074253806105460194005806b0abe3f14016401d8042000400f81fb185e04a408c86210a9a028403a81330016334418688b3006a0c3c137801d0d52099c34485e10c4a00dc2918018806f002c66880f907362f02010c00b003e334401080351f7a2b744e48127174500d629481ea803b002c151806d0c5610142f5854d0002188400e86bd00ae19147858d271df2360420089870175007600580350032137c00e403595ba2d545d18b1709be00e2010c001003e0c340c18001003e14d4206823d04c60cf4010844500160c3466882a301f217ac14780e7199601dc0a7868106c608ac1d082ab006a0dc429489ce803f0004005801f061a00dc5e9893712662b6c15180471eee01645d040378016000400f830d0c4215540508075006e019429281f3008214ec03786a904ce177419f85a700d101be00580650a4a1884087840500db0dc45f240418082000201bc001003e0c340238f770d3e09bc0058037159a2e545e78b470a42137c01c86cd161500e6202862b087e0e8c41a88370ede1d3c3a981bf0f6e146c3c28116806f000400f830d008e3ddc015c00b001a149401c401f8016018400f8065054612fc01b853b005601ae25f85250abe08a47e28062805714942f5802b1e0610143f18ef2806f1544350800b00c2007c03280f90002157c2e5816f006e00d2032cafb17a9007e0058061094e3ddc00f8bd317422b6c4e38525024d007e005801e80572e7c0328b4e803f007c0158bce803f157c25f8525003e013c5cf80659386079456b4061861a000202cc04917c500de7e2852920be2f4201ac9c9162e20145e0402d97062f9425d855f13ed00762948f1110223e3440c86fb080a273c315851b02821712000cc1f005a1aa4000801d006e0934005806515ba2a0c51a8231040e113458b803500b22fa414b806117fa0e843f840618016081c2268b17065e08e44e48ba30a420afa01ac00b040e113458b832f146a2a0c11883b90ae617cc060843100fa394407d8d6103aa3a642118ba3006a0afc4e4402d800200740168037801633441c4402d80020074126800b005a019456e8a83146a17c4118823900c100b600e802d049a002c30e806515ba2a0c51a85f117ca08c417082b6805b002c2f78d550bde093456e8a83146a2f945f582310c56105474e401d801600040168037001a019456e800b1746137c290801d00d62f9403681bd18e901ae0fd8ba30a42137c7db8c751f1a06f43d88f38803b002c5418beb001624ec49f801c80c7002c031403780021e4c016c00b005a32b456e89c9006e2e8c2908126806f002c656803715ba272454180f916aa00042a58535057a2e0c04786b10e3a01ac0cf834b092d01ae0ef83bb1626163a016c00b005a00340328add127e24ec5418beb003a2e8a032ccd1000100b60058037000200b407c8beb00ca070c03540658002002c01680370a6a2fac07c8be50bd61014032806b83022e0a032c26f004210341c282631d560a2c1439045043636346fb8ebd0dc60e5201bc00119a209bc1dc837d0eca002c07c8add127e24ec356870b090e2e8c29084df01ea3df437b9037078e06f41f7811d1392183c01b85a317d1018e1d089051c2d000660f800080bf285c1b98ab680b7383c1ba837315390146519837315b50006000800b17aa00040058add0a4a014202ac29717d216843178c8a80a71c9c356405180021a74090800b08662d5200cca531665005e55b836f1665000600c8001001600fc00080170032129c02840498a560122028c6a70016010c7cd8f9d0a3a003401cc433009d006e55b8ad70e4e006c01c404f953a231c4658b4f166601262af87270072346441d87b50e9e1304259846f21121ea43e68635129a15ec08f8d04808741ac56d4017803200040058017007f2b344de8b46802f002c2538016807b10cc599402b8c561d2c55a869d01dd007e2bc891f0b5d00660058001195a129c0068019159a2f4c48a891914ee2e5400ec52109be40dc63a867701ea1bdc1f783e5021204741a582c70596085c30686fd007e2fea00cccad001614947bb801917c62d4c3aa8ba10e4e3ce400dc83b0e9e1f3405c40198016005e292800d0201000600580011f561a9c7e1800d1eee3e6c2dd851d002e063c63f83a100322e545e98195144e29dc26f86e90d6231d439180dc803300347f040179f561a9c00580011f86003428e8009002e0e847f040179f363ddc09783c080132e54566812713750006000856f049900067d5851d1aaa1a9c34f800b008632b400481ef1f8603ac0fc8c7f07020c7c18586650cd219841d08e090002006419f80170efe05740d440178036014c00b4019967e007c00c887b0d86029c368401b9152006c0298a268003070404a812d000201e41128561053d006e45488470856129400d804900fe15d400e401b942e0d543628a2080131a9c0218cad1f5635540058fc3003601441e083b10cd20e04054802b02ba055c62183690226002401e8191137500ae704802a8037010c00586a71f8600347d580eb195a355430e805107820e841d783b10cd219841c08247009e002c1d0801b1c122924015906d02ba310c0c88271114500ae00583a10036014c59f835d003200ac4374053809201fc00e857510a901460218cad1f56055405a8cad0d4e) (q (ReplayFast.packedGroup 5 0x2c5408119027a004400b801986ea148c599401780022a0409e808100162f940778bea8023082c51a400f94ae277c1ba8a82801b1f140004009800200240038a8100f6205a004c0010d4e001c54080a5102d00160018001801600046688019000a016c1c44005803200041038cd108ba002c00883c107422c642b08bc115860dcc5104001800a002400c80010016003c02d803f07123e6c2538017003600341f4803a8037137c01f8043097e149431080a10aaa157c51e857907c61f2c43a87a9023613c40fb8119012d003e002800900320004005801b003a14ec4d1802103f20c542f9800f1dc6007c019802b01bd007e31080a10aaa30bc43a807502ca053c039401d80161a7c7cd8fab0a3a07bc63f81f90742007400f8b951bfe2dd200fd089045220d403387a9170230c45d0401d8c4202842aa8bfe8037001400480190002129c068804c801b2cac507836f1555001600c800b000a016c01f83890a4a129c00b804f00360dbc4358867009228ba002c009031e006400082c100160ee400685f103f2001429d89a3002239fc00781b31dc61dfc1f78e01012212640db81b901d22f52007c3f900ba1884044400580320004004800d0be20c546cc827b000a13543bf802f0f460712002c00b003200240fc8001115a09ec3bf898d0a3a04dc373809b084e154c6cc831504a2001401883d506061c9416d826d001e011407f8a271466007c507400d9aaa0c542f740098032002c004801d00b60e243538f9b094e3e7428e8017007e013c00d836f0019007600e80088043213c5ea401180be2e8a004c0190016002442786bf00a10026004800b17aa157c5f580f9002100365038969023e027a004c00b0032002401f8525094e00340104017802e285a010c053007900263538fab1f8614740058009001a048200fcf1110321bb4280401980020c4400c401d862a000200cc001003e0c346688021003a002c00c84df006a00b478886ef071d00b65098b828043007c000801d0016334418682a30a6a03e40108529170600b425b816700d9008600580f9004225b4016c00b01f2018c3008bc080430a8c2f5806d080a18ac77988311e15007e00e800b003e00840168bd3126e2e045f5875d17423c4426f87550f0610ec4098f7f09921efc175848d0f5212f424c8105202d00b6010801f003a00b200cc019174500b600589a300663c4440987a900562dd46188b948057019c1ef4021803a002c00f802d0016007400f800d00422dd45ca8c3310510086000830d003e007401585e70a061474010402b80020c3400f802a805b2f4c5c080df00762e82010c00b0abe019c11485790742) (ReplayFast.packedGroup 4 0x3c017826909d23f641b28151029a008c0d3400f801600040038005001200347cd813d1f5a0464008801d066601c440b801910e10036000801b0256002409c86890d520ccc00386a3001a1fac00780171fb2053c2f980b11411005e0008007003604f40028119001e00740958139001200343f5868904d603dc40b804b04d6001c7d6813d0232007435483330d4617cc05883db0ed6175c3de8d810c36192a007c001003600243548333000e1a8c0078fd902a23d341d4400f8012000400d812b027200343f58689000a1aa41e5881704d6002c6688fad027a00bc08c86a906661a8c2e68439001e1af45f987570ed6170c26e87a505aa0b4c05983a11f3a1474678855708f612c400b84f10f4e3c6c0e886d2802f08a45ca400f8d523e74135800702a21ddc5608328801b00040038005064500260008fad00020ccc003800b000a002400b800d001e2a0408c801d0022006600c801f810227244ba8bc10ac2007c067813117063cd45f4401f9c2e1e5458b400f801a00040048005000e002c00d8119002200640058001000e0024006801b0232005c002801d001e020435189c917ca007c11684971706033c2a6814700a9007e40b8000803b002c00e801916aa2e8c04f8bd4803b281c513809f142d006e5408000802f00040048005000e))) (q (ReplayFast.packedGroup 3 0x32c06480c7017a00a400a800b113a21b414d869d06e625043538cbd1aaa3eac253891b0a3a0ffc03c8f6d00123e6c0808938801333cc00985ee800b00040028f77001603e43ba8940800b0004002800b183e2502002c001019602f404580850052009400a802700161a9c65e84a7195a246c4978d0d07fe24e426c84bf080a11ec3d988e4800300040038005001200347cd8333001e1af434386c306a6046409e801d00223f641468151029a113c2c74011801600040038005001200347cd8fad06660d4c09e8119003a118c60f801e801f00340048001000e00147cd86a90666006c08c8139025604f400e868905da) (q (ReplayFast.packedGroup 1 0x1400380c9017a3e6c194400d8002032c063800500060d9c1998007019202f40058cf306ca1a9c003800990da23341ba89408007000c002c0050002) (ReplayFast.packedGroup 0 0xa002c00080070006002400680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35264 : (runProg 6 (evenMask 217) (s35264,get4 s35264 0) p35264).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h43 h46 h52 h54 h63 h64 h76 h88 h91 h94 h100 h107 h109 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35264 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z800,Z5117,Z800,Z800⟩,⟨(R (R Z1764 u100 100) u114 114),Z5950,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7032 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 Z1002 88),(R Z5300 u114 114),(R u88 Z1002 88),(R u88 Z1002 88)⟩,⟨Z1975,Z6272,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z7487,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u88 Z1209 88),(R (R Z5560 u109 109) u114 114),(R u88 Z1209 88),(R u88 Z1209 88)⟩,⟨Z2183,Z6644,Z2183,Z2183⟩,⟨Z3375,(R Z7840 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z628,(R Z4944 u109 109),Z628,Z628⟩,⟨Z1447,(R Z5740 u114 114),Z1447,Z1447⟩,⟨Z2485,Z6860,Z2485,Z2485⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z5166 u109 109) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),Z6028,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2818 126),(R Z7156 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z293,Z4295,Z293,Z293⟩,⟨Z1046,Z5348,Z1046,Z1046⟩,⟨(R u71 Z2013 71),(R Z6344 u52 52),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7605,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z460,Z4656,Z460,Z460⟩,⟨(R u88 Z1229 88),Z5582,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u43 (R u36 Z2244 36) 43),(R Z6704 u52 52),(R u43 (R u36 Z2244 36) 43),(R u43 (R u36 Z2244 36) 43)⟩,Z3441⟩,⟨⟨Z679,(R Z5006 u114 114),Z679,Z679⟩,⟨Z1553,(R Z5776 u114 114),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6880,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z895,(R Z5200 u109 109),Z895,Z895⟩,⟨Z1900,Z6092,Z1900,Z1900⟩,⟨Z2863,Z7222,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z320 71),Z4430,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5390 u109 109),Z1076,Z1076⟩,⟨(R u36 Z2048 36),Z6416,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 Z3197 126),Z7682,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z485,(R Z4688 u114 114),Z485,Z485⟩,⟨(R u121 Z1279 121),(R Z5627 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6748,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u7 Z720 7),Z5040,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5826 u109 109) u114 114),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2635 u52 52) u59 59),(R Z6899 u52 52),(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4150,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z943 u27 27),Z5266,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6188,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u88 Z2911 88),Z7327,(R u88 Z2911 88),(R u88 Z2911 88)⟩⟩,⟨⟨(R u7 Z338 7),Z4528,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5410,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),Z6492,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,Z7811,Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4908,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u91 Z1386 91),Z5710,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z6804 u52 52),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3570⟩,⟨⟨Z774,Z5068,Z774,Z774⟩,⟨Z1706,(R Z5853 u114 114),Z1706,Z1706⟩,⟨Z2665,Z6963,Z2665,Z2665⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z804,Z5123,Z804,Z804⟩,⟨(R Z1814 u100 100),Z5972,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2761,Z7054,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4224 u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u88 Z1009 88),Z5307,(R u88 Z1009 88),(R u88 Z1009 88)⟩,⟨(R u7 Z1984 7),(R Z6288 u52 52),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),(R Z7499 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4633 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u88 Z1215 88),(R Z5564 u109 109),(R u88 Z1215 88),(R u88 Z1215 88)⟩,⟨Z2188,Z6660,Z2188,Z2188⟩,⟨Z3385,(R Z7848 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R Z649 u109 109),Z4948,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5750,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2495,Z6865,Z2495,Z2495⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),Z5173,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6036,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u63 Z2827 63),(R Z7168 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z297,Z4306,Z297,Z297⟩,⟨Z1051,Z5366,Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6356,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7615,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u76 Z467 76),Z4668,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u88 Z1233 88),Z5601,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u43 (R u36 Z2250 36) 43),(R Z6712 u52 52),(R u43 (R u36 Z2250 36) 43),(R u43 (R u36 Z2250 36) 43)⟩,Z3449⟩,⟨⟨(R Z699 u94 94),Z5014,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1574 u27 27),Z5781,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4068,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z5227 u109 109),Z907,Z907⟩,⟨Z1920,Z6112,Z1920,Z1920⟩,⟨Z2874,Z7265,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z325 71),(R Z4446 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5394 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2059,Z6432,Z2059,Z2059⟩,⟨(R u126 Z3207 126),(R Z7687 u52 52),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),Z4700,(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u28 Z1291 28),Z5633,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2321 u61 61),Z6761,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3517⟩,⟨⟨(R u71 Z733 71),(R Z5045 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5832 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z6919,Z2643,Z2643⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4166 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z958 91),Z5274,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1954,Z6212,Z1954,Z1954⟩,⟨(R u88 Z2923 88),Z7392,(R u88 Z2923 88),(R u88 Z2923 88)⟩⟩,⟨⟨(R u71 Z361 71),Z4562,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1148 7),Z5511,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2131 u107 107) u109 109),Z6584,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3331,(R Z7821 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4915 u114 114),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R u91 Z1391 91) u92 92),(R Z5725 u109 109),(R (R u91 Z1391 91) u92 92),(R (R u91 Z1391 91) u92 92)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6814,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3585⟩,⟨⟨(R Z783 u12 12),Z5078,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1723 36),(R Z5858 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2710,Z6977,Z2710,Z2710⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z5146,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1819 36),Z5996,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2769,Z7069,Z2769,Z2769⟩⟩,⟨⟨Z268,Z4258,Z268,Z268⟩,⟨Z1023,Z5336,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6300,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7544 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4642 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u88 Z1221 88),(R Z5572 u114 114),(R u88 Z1221 88),(R u88 Z1221 88)⟩,⟨(R u43 Z2200 43),Z6672,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3412⟩,⟨⟨Z653,Z4975,Z653,Z653⟩,⟨Z1485,(R Z5765 u109 109),Z1485,Z1485⟩,⟨(R Z2504 u128 128),Z6870,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z875,(R Z5179 u114 114),Z875,Z875⟩,⟨Z1879,Z6052,Z1879,Z1879⟩,⟨(R u63 Z2839 63),Z7195,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z306 7),Z4394,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,Z5371,Z1064,Z1064⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨(R Z3118 u128 128),Z7624,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z476,(R Z4678 u114 114),Z476,Z476⟩,⟨(R u57 Z1254 57),Z5610,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u36 Z2259 36),Z6716,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3469⟩,⟨⟨(R Z704 u94 94),Z5019,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u91 Z1585 91),(R (R Z5817 u109 109) u114 114),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2570,Z6889,Z2570,Z2570⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z914 u114 114),Z5237,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1924,Z6148,Z1924,Z1924⟩,⟨Z2878,Z7287,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),Z4450,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u88 Z1106 88),Z5399,(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2072,Z6460,Z2072,Z2072⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z7799,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z576 76),Z4713,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5639 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u126 Z2391 126),Z6779,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3527⟩,⟨⟨(R u71 Z742 71),Z5052,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5839 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z6933,Z2651,Z2651⟩,Z3763⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4172,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u28 Z972 28),(R Z5287 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1961,Z6232,Z1961,Z1961⟩,⟨(R u57 Z2947 57),(R Z7409 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4571,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u88 (R u71 Z1163 71) 88),Z5519,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R Z2159 u46 46),Z6600,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3341,Z7827,Z3341,Z3341⟩⟩,⟨⟨Z606,Z4921,Z606,Z606⟩,⟨(R u28 Z1407 28),(R Z5729 u109 109),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6823,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3593⟩,⟨⟨Z788,Z5083,Z788,Z788⟩,⟨(R u36 Z1728 36),Z5869,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2716 u100 100) u114 114),(R Z7014 u52 52),(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5153,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1825 36),Z6014,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2806 126),Z7115,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z288,Z4286,Z288,Z288⟩,⟨Z1034,(R Z5344 u109 109),Z1034,Z1034⟩,⟨(R u7 Z1997 7),Z6324,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7559 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z440,(R Z4651 u114 114),Z440,Z440⟩,⟨(R u88 Z1225 88),Z5577,(R u88 Z1225 88),(R u88 Z1225 88)⟩,⟨(R (R u43 Z2212 43) u59 59),Z6688,(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,Z3424⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4987,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1496 u94 94),Z5770,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2509 57),Z6875,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z884,Z5188,Z884,Z884⟩,⟨Z1894,Z6076,Z1894,Z1894⟩,⟨Z2852,Z7212,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z316 7),Z4408,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1072,Z5377,Z1072,Z1072⟩,⟨(R u36 Z2043 36),(R Z6396 u52 52),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7632 u52 52),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z480 76),(R Z4684 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u121 Z1271 121),Z5614,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2287 76),Z6726,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3475⟩,⟨⟨(R u7 Z713 7),(R Z5034 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1606,(R Z5821 u109 109),Z1606,Z1606⟩,⟨(R (R Z2586 u52 52) u54 54),Z6895,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4121,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u27 27),Z5245,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1937,Z6172,Z1937,Z1937⟩,⟨(R (R (R Z2903 u24 24) u52 52) u64 64),Z7299,(R (R (R Z2903 u24 24) u52 52) u64 64),(R (R (R Z2903 u24 24) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),Z4462,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u88 Z1115 88),(R Z5404 u114 114),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R Z2081 u100 100),Z6476,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3318,(R Z7806 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z583 76),Z4724,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u91 Z1379 91),Z5645,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2401,Z6798,Z2401,Z2401⟩,Z3534⟩,⟨⟨(R u71 Z749 71),Z5063,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5845,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2661,Z6941,Z2661,Z2661⟩,Z3780⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4184,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z993 u24 24) u52 52),Z5293,(R (R Z993 u24 24) u52 52),(R (R Z993 u24 24) u52 52)⟩,⟨Z1971,Z6248,Z1971,Z1971⟩,⟨(R u121 Z2951 121),Z7471,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4580,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1171 71),(R Z5545 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2169,Z6628,Z2169,Z2169⟩,⟨Z3355,(R Z7832 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z620,Z4933,Z620,Z620⟩,⟨(R u28 (R (R Z1417 u12 12) u27 27) 28),Z5734,(R u28 (R (R Z1417 u12 12) u27 27) 28),(R u28 (R (R Z1417 u12 12) u27 27) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6856,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3608⟩,⟨⟨(R u76 Z796 76),Z5108,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5918,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2735,Z7024,Z2735,Z2735⟩,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z801 76),(R Z5119 u109 109),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1765,Z5956,Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7034 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4214,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u88 Z1003 88),(R Z5301 u114 114),(R u88 Z1003 88),(R u88 Z1003 88)⟩,⟨Z1976,Z6276,Z1976,Z1976⟩,⟨(R u121 Z2956 121),(R Z7488 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4624 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u88 Z1210 88),(R Z5561 u109 109),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2185,(R Z6648 u52 52),Z2185,Z2185⟩,⟨Z3378,(R Z7844 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z631,Z4945,Z631,Z631⟩,⟨Z1461,(R Z5741 u114 114),Z1461,Z1461⟩,⟨Z2487,(R Z6861 u52 52),Z2487,Z2487⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z5168 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1836 36),Z6029,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2821 u114 114),Z7160,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z294,Z4300,Z294,Z294⟩,⟨Z1047,Z5350,Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z6348,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7607,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4662,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u88 Z1230 88),Z5584,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R u43 Z2245 43),Z6708,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3443⟩,⟨⟨Z680,Z5007,Z680,Z680⟩,⟨(R u63 Z1557 63),(R Z5777 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2525 57),(R Z6881 u52 52),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4050,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z901,Z5201,Z901,Z901⟩,⟨Z1903,Z6100,Z1903,Z1903⟩,⟨Z2864,(R Z7225 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z321 71),(R Z4438 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R (R Z5391 u109 109) u114 114),Z1082,Z1082⟩,⟨Z2050,Z6420,Z2050,Z2050⟩,⟨(R u126 Z3198 126),(R Z7683 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z491,Z4695,Z491,Z491⟩,⟨(R u121 Z1280 121),(R Z5628 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6749,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u7 Z722 7),(R Z5042 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,(R Z5828 u109 109),Z1659,Z1659⟩,⟨(R (R Z2637 u52 52) u59 59),Z6900,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4160 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z945 91),Z5270,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1951,Z6200,Z1951,Z1951⟩,⟨(R u88 Z2914 88),Z7340,(R u88 Z2914 88),(R u88 Z2914 88)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4530 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5412,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6572,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3324,(R Z7813 u52 52),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z594 76),Z4910,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R (R u91 Z1388 91) u92 92),Z5712,(R (R u91 Z1388 91) u92 92),(R (R u91 Z1388 91) u92 92)⟩,⟨(R u63 Z2417 63),Z6810,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3581⟩,⟨⟨(R Z779 u12 12),Z5069,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,(R Z5854 u114 114),Z1712,Z1712⟩,⟨Z2697,Z6966,Z2697,Z2697⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3839,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,Z5125,Z808,Z808⟩,⟨(R (R Z1815 u100 100) u107 107),Z5976,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2764,Z7055,Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4232 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1012,Z5308,Z1012,Z1012⟩,⟨(R u7 Z1986 7),Z6292,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z7539,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4634 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u88 Z1217 88),(R Z5566 u114 114),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u43 Z2194 43),Z6661,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3386,(R Z7851 u52 52),Z3386,Z3386⟩⟩,⟨⟨(R Z650 u109 109),Z4950,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5761 u109 109),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2498,Z6866,Z2498,Z2498⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z5174,Z859,Z859⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R u63 Z2830 63),(R Z7170 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z298,Z4308,Z298,Z298⟩,⟨Z1054,(R Z5367 u114 114),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z6368,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z7616 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z469 76),(R Z4674 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u88 Z1234 88),(R Z5602 u114 114),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨(R u36 Z2253 36),Z6713,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3452⟩,⟨⟨(R Z701 u94 94),(R Z5015 u114 114),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u91 Z1580 91),Z5783,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2550 121),Z6886,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4092 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,(R Z5229 u114 114),Z911,Z911⟩,⟨(R Z1921 u109 109),Z6124,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R Z2875 u127 127),Z7273,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4447 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z5395 u109 109),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2064,Z6440,Z2064,Z2064⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7788,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z4702,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u28 Z1302 28),Z5634,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2386 126),(R Z6762 u52 52),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3519⟩,⟨⟨(R u71 Z736 71),Z5047,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1677 1),(R Z5833 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4167 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z961 91),Z5275,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1955,Z6216,Z1955,Z1955⟩,⟨(R Z2925 u128 128),(R Z7393 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4564,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1149 7),(R Z5513 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6588,Z2136,Z2136⟩,⟨Z3333,Z7823,Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4917,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R u91 Z1392 91) u92 92),(R (R Z5726 u109 109) u114 114),(R (R u91 Z1392 91) u92 92),(R (R u91 Z1392 91) u92 92)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6815,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3586⟩,⟨⟨(R Z784 u12 12),(R Z5080 u109 109),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1724 36),(R Z5860 u114 114),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6979,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),(R Z5149 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1820 36),Z6004,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2770,Z7074,Z2770,Z2770⟩⟩,⟨⟨Z269,Z4262,Z269,Z269⟩,⟨Z1025,Z5338,Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z6304,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z7549,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4644 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u88 Z1222 88),(R Z5573 u114 114),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u43 Z2202 43),Z6673,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3413⟩,⟨⟨Z654,(R Z4983 u109 109),Z654,Z654⟩,⟨Z1487,(R Z5766 u109 109),Z1487,Z1487⟩,⟨(R Z2505 u128 128),(R Z6872 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3665⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨Z877,(R Z5180 u114 114),Z877,Z877⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u63 Z2840 63),(R Z7200 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u7 Z309 7),Z4396,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1067,(R Z5374 u109 109),Z1067,Z1067⟩,⟨(R u36 Z2035 36),Z6384,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7625 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4681 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5611 u114 114),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2280,Z6718,Z2280,Z2280⟩,Z3470⟩,⟨⟨Z705,(R (R Z5030 u109 109) u114 114),Z705,Z705⟩,⟨(R u91 Z1590 91),(R Z5818 u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6892,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z915 u114 114),(R Z5239 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,Z6158,Z1925,Z1925⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7292 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4458,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5400,Z1108,Z1108⟩,⟨Z2076,Z6464,Z2076,Z2076⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z7800,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),Z4715,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5640 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u126 Z2393 126),Z6780,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3528⟩,⟨⟨(R u71 Z745 71),Z5054,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5840 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2656,Z6938,Z2656,Z2656⟩,Z3775⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4176,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z973,(R Z5288 u109 109),Z973,Z973⟩,⟨Z1962,Z6236,Z1962,Z1962⟩,⟨(R (R (R u57 Z2948 57) u59 59) u61 61),Z7415,(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R u57 Z2948 57) u59 59) u61 61)⟩⟩,⟨⟨(R u88 (R u71 Z366 71) 88),Z4572,(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨(R u88 (R u71 Z1165 71) 88),Z5538,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨Z2160,Z6604,Z2160,Z2160⟩,⟨Z3351,(R Z7828 u52 52),Z3351,Z3351⟩⟩,⟨⟨Z609,Z4924,Z609,Z609⟩,⟨(R u28 Z1409 28),(R Z5730 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2454,Z6825,Z2454,Z2454⟩,Z3594⟩,⟨⟨(R u76 Z790 76),Z5084,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1729,Z5878,Z1729,Z1729⟩,⟨(R (R Z2718 u100 100) u114 114),Z7016,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z5154,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1827 36),Z6016,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2807 126),Z7145,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z290,(R Z4290 u114 114),Z290,Z290⟩,⟨Z1038,Z5345,Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z6328,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7564 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z446,(R Z4652 u114 114),Z446,Z446⟩,⟨(R u88 Z1226 88),Z5578,(R u88 Z1226 88),(R u88 Z1226 88)⟩,⟨(R (R u43 Z2213 43) u59 59),(R Z6694 u52 52),(R (R u43 Z2213 43) u59 59),(R (R u43 Z2213 43) u59 59)⟩,Z3425⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4989,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1497 u94 94),Z5771,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u57 Z2512 57),(R Z6876 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z885,Z5190,Z885,Z885⟩,⟨Z1895,Z6080,Z1895,Z1895⟩,⟨Z2854,Z7215,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z317 7),Z4412,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1073,Z5378,Z1073,Z1073⟩,⟨Z2044,Z6398,Z2044,Z2044⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7665 u52 52),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4685 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5615,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6740,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3488⟩,⟨⟨(R u7 Z714 7),(R Z5036 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 Z1612 28),(R (R Z5823 u109 109) u114 114),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,Z3733⟩⟩,⟨⟨⟨Z87,Z4122,Z87,Z87⟩,⟨Z940,(R Z5260 u109 109),Z940,Z940⟩,⟨(R (R Z1945 u46 46) u54 54),Z6176,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z7317,(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,Z4464,Z334,Z334⟩,⟨(R u88 Z1118 88),(R Z5405 u114 114),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨(R Z2082 u100 100),Z6480,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z585 76),Z4904,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u91 Z1381 91),Z5647,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u43 Z2402 43),Z6799,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3563⟩,⟨⟨(R u71 Z751 71),(R Z5065 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5847,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2662,Z6943,Z2662,Z2662⟩,Z3782⟩⟩,⟨⟨⟨Z194,Z4189,Z194,Z194⟩,⟨(R u88 Z997 88),Z5294,(R u88 Z997 88),(R u88 Z997 88)⟩,⟨Z1972,Z6260,Z1972,Z1972⟩,⟨(R u121 Z2952 121),Z7480,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u88 (R u71 Z370 71) 88),Z4581,(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R u71 Z1172 71),Z5547,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z6632,Z2171,Z2171⟩,⟨Z3357,Z7834,Z3357,Z3357⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z5736,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6857,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3609⟩,⟨⟨(R u76 Z797 76),Z5111,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1760 u100 100),Z5926,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2738,Z7028,Z2738,Z2738⟩,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z802 76),Z5120,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z5964,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩,⟨Z2746,Z7035,Z2746,Z2746⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4221 u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1006,Z5303,Z1006,Z1006⟩,⟨Z1977,Z6280,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z7496,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4630 u109 109),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u88 Z1212 88),(R Z5562 u109 109),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2186,Z6652,Z2186,Z2186⟩,⟨Z3382,(R Z7846 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z646,(R Z4946 u114 114),Z646,Z646⟩,⟨Z1464,Z5745,Z1464,Z1464⟩,⟨Z2489,Z6862,Z2489,Z2489⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z5170 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6030,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2825,Z7164,Z2825,Z2825⟩⟩,⟨⟨Z295,Z4302,Z295,Z295⟩,⟨Z1049,Z5363,Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z6352,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7608,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z462 u12 12),Z4664,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u88 Z1231 88),Z5598,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u43 (R u36 Z2247 36) 43),(R Z6709 u52 52),(R u43 (R u36 Z2247 36) 43),(R u43 (R u36 Z2247 36) 43)⟩,Z3445⟩,⟨⟨Z683,Z5008,Z683,Z683⟩,⟨(R u63 Z1563 63),Z5779,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2544 121),(R Z6883 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z902,Z5204,Z902,Z902⟩,⟨Z1909,Z6104,Z1909,Z1909⟩,⟨(R Z2872 u127 127),Z7226,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4442,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z5392 u109 109),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2054,Z6424,Z2054,Z2054⟩,⟨(R u126 Z3204 126),(R Z7685 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z493,Z4698,Z493,Z493⟩,⟨Z1288,(R Z5630 u109 109),Z1288,Z1288⟩,⟨(R (R Z2319 u46 46) u61 61),Z6751,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3505⟩,⟨⟨(R u7 Z723 7),(R Z5043 u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5829 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2638 u52 52) u59 59),(R Z6915 u52 52),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,Z3741⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4162,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z947,(R Z5271 u114 114),Z947,Z947⟩,⟨Z1952,Z6204,Z1952,Z1952⟩,⟨(R u88 Z2917 88),Z7385,(R u88 Z2917 88),(R u88 Z2917 88)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4532 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5413,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),Z6576,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,(R Z7817 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4913 u109 109),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R u91 Z1389 91) u92 92),Z5713,(R (R u91 Z1389 91) u92 92),(R (R u91 Z1389 91) u92 92)⟩,⟨(R u63 (R u43 Z2420 43) 63),Z6811,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,Z3582⟩,⟨⟨(R Z780 u12 12),Z5071,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1714 36),(R Z5855 u114 114),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2699,Z6974,Z2699,Z2699⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z5138,Z811,Z811⟩,⟨(R (R Z1816 u100 100) u107 107),Z5980,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2766,Z7060,Z2766,Z2766⟩⟩,⟨⟨Z247,Z4235,Z247,Z247⟩,⟨(R u88 Z1015 88),Z5310,(R u88 Z1015 88),(R u88 Z1015 88)⟩,⟨(R u7 Z1987 7),Z6294,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7541,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4636 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u88 Z1219 88),Z5568,(R u88 Z1219 88),(R u88 Z1219 88)⟩,⟨(R u43 Z2196 43),Z6664,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3388,(R Z7852 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R Z651 u109 109),(R Z4971 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5762 u109 109) u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2501 u128 128),(R Z6867 u52 52),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,Z5176,Z864,Z864⟩,⟨Z1873,Z6044,Z1873,Z1873⟩,⟨(R u63 Z2834 63),Z7175,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4392 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1056,Z5368,Z1056,Z1056⟩,⟨(R u71 Z2023 71),Z6376,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3092 u52 52) u59 59) u64 64),(R Z7621 u52 52),(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z3092 u52 52) u59 59) u64 64)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4675 u114 114),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,Z5606,Z1235,Z1235⟩,⟨Z2254,Z6714,Z2254,Z2254⟩,Z3454⟩,⟨⟨(R Z702 u94 94),Z5017,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1582,Z5784,Z1582,Z1582⟩,⟨(R u121 Z2551 121),Z6887,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4103,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z912 u114 114),Z5231,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R Z1922 u109 109),Z6136,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R Z2876 u127 127),Z7274,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4448 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u88 Z1103 88),(R Z5397 u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨Z2070,(R Z6444 u52 52),Z2070,Z2070⟩,⟨(R u63 Z3231 63),(R Z7792 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z573 76),Z4703,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1313 u30 30),Z5636,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u126 Z2388 126),Z6764,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3521⟩,⟨⟨(R u71 Z739 71),Z5049,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),(R Z5835 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2646,Z6924,Z2646,Z2646⟩,Z3760⟩⟩,⟨⟨⟨Z141,(R Z4168 u114 114),Z141,Z141⟩,⟨Z966,(R Z5285 u109 109),Z966,Z966⟩,⟨Z1957,Z6224,Z1957,Z1957⟩,⟨(R u57 Z2945 57),(R Z7397 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R Z4566 u114 114),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R Z5515 u114 114),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨Z2145,Z6592,Z2145,Z2145⟩,⟨Z3335,Z7824,Z3335,Z3335⟩⟩,⟨⟨Z599,Z4918,Z599,Z599⟩,⟨(R u91 Z1393 91),(R Z5727 u109 109),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6816 u52 52),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3589⟩,⟨⟨(R u76 Z785 76),Z5081,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u36 Z1726 36),Z5864,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2714 u114 114),Z7010,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z828 1),Z5150,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1822 36),Z6008,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2771,Z7087,Z2771,Z2771⟩⟩,⟨⟨Z270,Z4274,Z270,Z270⟩,⟨Z1027,Z5341,Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z6316,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2965,(R Z7550 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z431 65),(R Z4649 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u88 Z1223 88),(R Z5574 u114 114),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u43 Z2207 43),Z6680,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3415⟩,⟨⟨Z657,(R Z4985 u114 114),Z657,Z657⟩,⟨Z1490,(R Z5768 u114 114),Z1490,Z1490⟩,⟨(R Z2506 u128 128),Z6873,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z879,(R Z5181 u114 114),Z879,Z879⟩,⟨Z1888,Z6068,Z1888,Z1888⟩,⟨(R u63 Z2843 63),Z7207,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z312 7),Z4405,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1070,Z5375,Z1070,Z1070⟩,⟨(R u36 Z2041 36),Z6392,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7627,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4682 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1268 121),Z5612,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u76 Z2281 76),Z6723,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3471⟩,⟨⟨(R u7 Z707 7),(R Z5031 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 Z1591 91),(R Z5819 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6893,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z916 u114 114),Z5240,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1928,Z6160,Z1928,Z1928⟩,⟨(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),Z7293,(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4459,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1109,Z5401,Z1109,Z1109⟩,⟨(R Z2077 u100 100),Z6468,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7801 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4716,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1339 u94 94),(R Z5641 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2394 126),Z6787,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3530⟩,⟨⟨(R u71 Z746 71),Z5057,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5841 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6939,Z2658,Z2658⟩,Z3776⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4178,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u28 Z978 28),(R Z5290 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1963,Z6240,Z1963,Z1963⟩,⟨(R u121 Z2949 121),Z7418,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4573,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1167 71),Z5540,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2161 u46 46),Z6616,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3352,(R Z7830 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z615,(R Z4929 u109 109),Z615,Z615⟩,⟨(R u28 Z1412 28),(R Z5732 u114 114),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2463,(R Z6827 u52 52),Z2463,Z2463⟩,Z3595⟩,⟨⟨(R u76 Z791 76),Z5086,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1743,Z5890,Z1743,Z1743⟩,⟨Z2719,Z7017,Z2719,Z2719⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),Z5155,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1829 36),Z6020,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2812 126),Z7149,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z291,(R Z4292 u114 114),Z291,Z291⟩,⟨Z1041,(R Z5346 u114 114),Z1041,Z1041⟩,⟨(R u71 Z2010 71),Z6332,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7566 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z450,Z4654,Z450,Z450⟩,⟨(R u88 Z1227 88),Z5579,(R u88 Z1227 88),(R u88 Z1227 88)⟩,⟨Z2242,(R Z6696 u52 52),Z2242,Z2242⟩,Z3427⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5004 u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1498 u94 94),Z5772,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u57 Z2515 57),Z6878,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z891,Z5194,Z891,Z891⟩,⟨Z1897,Z6084,Z1897,Z1897⟩,⟨Z2855,Z7220,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z318 71),Z4414,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1074,Z5379,Z1074,Z1074⟩,⟨Z2045,Z6400,Z2045,Z2045⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7671 u52 52),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4686 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5625 u109 109),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2310,Z6741,Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u7 Z716 7),Z5037,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R Z5824 u109 109) u114 114),(R (R (R Z1630 u24 24) u30 30) u64 64),(R (R (R Z1630 u24 24) u30 30) u64 64)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4123,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u27 27),Z5263,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1946 u46 46),Z6180,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u88 Z2908 88),Z7324,(R u88 Z2908 88),(R u88 Z2908 88)⟩⟩,⟨⟨(R u7 Z335 7),Z4514,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u94 94),(R Z5406 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,Z6484,Z2083,Z2083⟩,⟨Z3320,Z7809,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z587 76),Z4905,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u91 Z1384 91),Z5648,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u63 Z2404 63),Z6801,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3564⟩,⟨⟨Z754,Z5066,Z754,Z754⟩,⟨(R u65 Z1703 65),Z5848,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2663,(R Z6944 u52 52),Z2663,Z2663⟩,Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4190,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z999,Z5296,Z999,Z999⟩,⟨Z1973,Z6264,Z1973,Z1973⟩,⟨(R u121 Z2953 121),Z7483,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,Z4582,Z387,Z387⟩,⟨(R u71 Z1174 71),Z5549,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2177,Z6636,Z2177,Z2177⟩,⟨Z3372,Z7837,Z3372,Z3372⟩⟩,⟨⟨Z623,Z4941,Z623,Z623⟩,⟨(R u28 (R (R Z1419 u12 12) u27 27) 28),(R Z5738 u114 114),(R u28 (R (R Z1419 u12 12) u27 27) 28),(R u28 (R (R Z1419 u12 12) u27 27) 28)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6858,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3610⟩,⟨⟨Z798,Z5113,Z798,Z798⟩,⟨(R (R Z1761 u100 100) u114 114),Z5934,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7029 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z803 76),(R Z5121 u114 114),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5968,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2758,(R Z7036 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4222 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u88 Z1008 88),Z5305,(R u88 Z1008 88),(R u88 Z1008 88)⟩,⟨(R u7 Z1981 7),Z6284,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),Z7498,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4631 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u88 Z1213 88),(R Z5563 u109 109),(R u88 Z1213 88),(R u88 Z1213 88)⟩,⟨Z2187,Z6656,Z2187,Z2187⟩,⟨Z3384,Z7847,Z3384,Z3384⟩⟩,⟨⟨(R Z647 u109 109),Z4947,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5748,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2491,Z6864,Z2491,Z2491⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R Z5172 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6032,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2826,(R Z7165 u52 52),Z2826,Z2826⟩⟩,⟨⟨Z296,Z4304,Z296,Z296⟩,⟨Z1050,(R Z5365 u109 109),Z1050,Z1050⟩,⟨(R u71 Z2019 71),Z6354,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7613,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R Z466 u12 12),Z4666,(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u88 Z1232 88),(R Z5600 u109 109),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u43 Z2248 43),(R Z6710 u52 52),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3446⟩,⟨⟨Z689,Z5010,Z689,Z689⟩,⟨(R u63 Z1568 63),Z5780,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,Z5206,Z904,Z904⟩,⟨(R Z1919 u109 109),Z6108,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2873 u127 127),Z7231,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4445 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z5393 u109 109),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨Z2058,Z6428,Z2058,Z2058⟩,⟨(R u126 Z3205 126),Z7686,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z4699,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1290 28),(R Z5632 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6757,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3509⟩,⟨⟨(R u7 Z725 7),(R Z5044 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1669 1),(R Z5830 u109 109),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2642,Z6918,Z2642,Z2642⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4165 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z952 91),Z5272,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1953,Z6208,Z1953,Z1953⟩,⟨(R u88 Z2920 88),Z7389,(R u88 Z2920 88),(R u88 Z2920 88)⟩⟩,⟨⟨(R u7 Z343 7),Z4535,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5415,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),Z6580,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7818,Z3326,Z3326⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4914,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R u91 Z1390 91) u92 92),Z5715,(R (R u91 Z1390 91) u92 92),(R (R u91 Z1390 91) u92 92)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6813,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3583⟩,⟨⟨(R Z781 u12 12),Z5077,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1715 36),(R Z5857 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2701,Z6976,Z2701,Z2701⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z5142 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1817 u107 107),Z5984,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2767,Z7068,Z2767,Z2767⟩⟩,⟨⟨Z267,Z4240,Z267,Z267⟩,⟨(R Z1020 u92 92),(R Z5334 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u7 Z1990 7),Z6296,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7543,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4640 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u88 Z1220 88),Z5570,(R u88 Z1220 88),(R u88 Z1220 88)⟩,⟨(R u43 Z2198 43),(R Z6668 u52 52),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3390⟩,⟨⟨Z652,(R Z4973 u114 114),Z652,Z652⟩,⟨Z1484,(R Z5764 u109 109),Z1484,Z1484⟩,⟨(R Z2503 u128 128),Z6869,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,(R Z5178 u114 114),Z873,Z873⟩,⟨Z1876,Z6048,Z1876,Z1876⟩,⟨(R u63 Z2836 63),Z7189,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z305 7),Z4393,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1058,Z5369,Z1058,Z1058⟩,⟨Z2024,Z6378,Z2024,Z2024⟩,⟨Z3105,Z7623,Z3105,Z3105⟩⟩,⟨⟨Z473,(R Z4676 u114 114),Z473,Z473⟩,⟨(R u57 Z1242 57),(R Z5609 u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2256 36),Z6715,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3458⟩,⟨⟨(R Z703 u94 94),Z5018,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u91 Z1584 91),Z5786,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2556 u114 114),Z6888,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4104,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z913 u114 114),Z5233,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R Z1923 u109 109),Z6144,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2877 u127 127),Z7275,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4449,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u88 Z1105 88),Z5398,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2071,Z6448,Z2071,Z2071⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z7798,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z574 76),Z4704,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1322,(R Z5638 u114 114),Z1322,Z1322⟩,⟨(R u126 Z2390 126),Z6766,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨(R u71 Z740 71),Z5051,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5838 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z6932,Z2649,Z2649⟩,Z3762⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4170,(R u36 Z157 36),(R u36 Z157 36)⟩,⟨Z970,(R (R Z5286 u109 109) u114 114),Z970,Z970⟩,⟨Z1959,(R Z6228 u52 52),Z1959,Z1959⟩,⟨(R u57 Z2946 57),Z7398,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4570,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u88 (R u71 Z1161 71) 88),Z5517,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R Z2157 u46 46),(R Z6596 u52 52),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,(R Z7825 u52 52),Z3337,Z3337⟩⟩,⟨⟨Z605,Z4919,Z605,Z605⟩,⟨(R u28 Z1405 28),(R Z5728 u109 109),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6821,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3591⟩,⟨⟨Z787,(R Z5082 u114 114),Z787,Z787⟩,⟨(R u36 Z1727 36),Z5866,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R Z2715 u100 100) u114 114),Z7012,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R Z5151 u114 114),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1823 36),Z6012,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2800 126),Z7088,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z287,(R Z4282 u109 109),Z287,Z287⟩,⟨Z1032,Z5342,Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6320,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7558,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z436,(R Z4650 u114 114),Z436,Z436⟩,⟨(R u88 Z1224 88),(R Z5575 u114 114),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R (R u43 Z2210 43) u59 59),(R Z6684 u52 52),(R (R u43 Z2210 43) u59 59),(R (R u43 Z2210 43) u59 59)⟩,Z3422⟩,⟨⟨Z663,Z4986,Z663,Z663⟩,⟨(R Z1495 u94 94),Z5769,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2507,Z6874,Z2507,Z2507⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z5185,Z882,Z882⟩,⟨Z1893,Z6072,Z1893,Z1893⟩,⟨Z2848,Z7208,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z314 7),Z4407,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1071,(R Z5376 u114 114),Z1071,Z1071⟩,⟨(R u36 Z2042 36),(R Z6394 u52 52),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z3121 u92 92),(R Z7628 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4683 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1270 121),Z5613,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2284 76),Z6725,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3472⟩,⟨⟨(R u7 Z710 7),(R Z5032 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u127 127),(R Z5820 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2585 u54 54),Z6894,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z5241 u114 114),Z917,Z917⟩,⟨Z1931,Z6168,Z1931,Z1931⟩,⟨(R (R (R Z2902 u24 24) u54 54) u64 64),Z7294,(R (R (R Z2902 u24 24) u54 54) u64 64),(R (R (R Z2902 u24 24) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4461,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u88 Z1114 88),(R Z5403 u114 114),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R Z2079 u100 100),Z6472,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3317,Z7804,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z581 76),Z4722,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5643,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2396 u109 109),Z6788,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3531⟩,⟨⟨(R u71 Z748 71),Z5059,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5843,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2660,Z6940,Z2660,Z2660⟩,Z3778⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4182,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u28 Z984 28),(R Z5292 u114 114),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1966,Z6244,Z1966,Z1966⟩,⟨(R u121 Z2950 121),Z7465,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u88 (R u71 Z368 71) 88),Z4578,(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R u71 Z1169 71),Z5544,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u46 46),Z6620,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3353,Z7831,Z3353,Z3353⟩⟩,⟨⟨Z618,(R Z4931 u114 114),Z618,Z618⟩,⟨(R u28 (R (R Z1415 u12 12) u27 27) 28),Z5733,(R u28 (R (R Z1415 u12 12) u27 27) 28),(R u28 (R (R Z1415 u12 12) u27 27) 28)⟩,⟨Z2472,Z6828,Z2472,Z2472⟩,Z3596⟩,⟨⟨(R u76 Z795 76),(R Z5107 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1756,Z5898,Z1756,Z1756⟩,⟨Z2731,(R Z7020 u52 52),Z2731,Z2731⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z5165 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1831 36),(R Z6024 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2813 126),Z7155,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z292,Z4294,Z292,Z292⟩,⟨Z1044,Z5347,Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z6340,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7576 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z459,Z4655,Z459,Z459⟩,⟨(R u88 Z1228 88),Z5581,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u43 Z2243 43),Z6700,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3428⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5005,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1499,(R Z5774 u114 114),Z1499,Z1499⟩,⟨(R u57 Z2516 57),(R Z6879 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3918,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z892,Z5198,Z892,Z892⟩,⟨Z1898,Z6086,Z1898,Z1898⟩,⟨Z2857,Z7221,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z319 71),Z4416,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1075,Z5380,Z1075,Z1075⟩,⟨(R u36 Z2047 36),Z6404,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7679,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z484,(R Z4687 u114 114),Z484,Z484⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5626 u109 109) u114 114),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2313,(R Z6746 u52 52),Z2313,Z2313⟩,Z3500⟩,⟨⟨(R u7 Z719 7),Z5038,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u88 Z1640 88),(R (R Z5825 u109 109) u114 114),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6898,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4124,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u27 27),Z5264,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6184,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2910,Z7326,Z2910,Z2910⟩⟩,⟨⟨(R u7 Z336 7),(R Z4524 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,Z5408,Z1129,Z1129⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6488 u52 52),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3321,(R Z7810 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z590 76),Z4907,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u91 Z1385 91),Z5650,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z6803,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3566⟩,⟨⟨Z758,(R Z5067 u114 114),Z758,Z758⟩,⟨(R u65 Z1704 65),Z5850,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2664,(R Z6957 u52 52),Z2664,Z2664⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4192,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1000,(R Z5298 u114 114),Z1000,Z1000⟩,⟨Z1974,Z6268,Z1974,Z1974⟩,⟨(R u121 Z2954 121),(R Z7484 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4583,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1175 71),(R Z5559 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,Z6640,Z2180,Z2180⟩,⟨Z3373,(R Z7838 u52 52),Z3373,Z3373⟩⟩,⟨⟨Z625,Z4942,Z625,Z625⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5739 u114 114),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2481,Z6859,Z2481,Z2481⟩,Z3613⟩,⟨⟨Z799,Z5116,Z799,Z799⟩,⟨(R (R Z1762 u100 100) u114 114),Z5942,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7031,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3829⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35264 ok35264)
