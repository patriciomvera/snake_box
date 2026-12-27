import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s17770 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 137998775959574) (lf 286739) (lf 286739)) (lf 4362592289) (lf 2056371) (lf 837764095804915756)) (node (node (lf 1220629) (lf 1130522267014070342) (lf 1220629) (lf 1220629)) (lf 1495239061920055308) (lf 3244331) (lf 1008905279691817012)) (node (node (lf 990879889489035404) (lf 1044949475913236548) (lf 990879889489035404) (lf 990879889489035404)) (lf 1108007568621060246) (lf 3473785) (lf 918836586618650682)) (node (lf 1974441) (lf 15504007331) (lf 6715425583125804515368) (lf 1080980466318475348))) (node (node (node (lf 10000343173) (lf 137999044952090) (lf 10000343173) (lf 10000343173)) (lf 8338874188302428700867) (lf 974903) (lf 1008900881645305900)) (node (node (lf 1237015) (lf 1044925282630533128) (lf 1237015) (lf 1237015)) (lf 7449747535) (lf 3522881) (lf 837769594302578742)) (node (lf 123158188531868) (lf 50033349713947) (lf 837769590141796359) (lf 102262635315258)) (node (lf 12550824083) (lf 132506789404841) (lf 819747498272145448) (lf 123153356193888))) (node (node (node (lf 106507) (lf 16844832806) (lf 106507) (lf 106507)) (lf 15436669122) (lf 7986733119) (lf 819754095341912116)) (node (node (lf 972865490509791368) (lf 127553281245204) (lf 972865490509791368) (lf 972865490509791368)) (lf 1728595) (lf 3490139) (lf 918834387595395126)) (node (lf 99517145063557) (lf 14832853149) (lf 7822230220953321111580) (lf 981890278997311552)) (node (lf 16510279858) (lf 7584211051) (lf 918826689671823400) (lf 137999716098084))) (node (node (node (lf 9961593097067841011718) (lf 16845226026) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 99739700883462732043010058) (lf 3211535) (lf 7822338320538517733428)) (node (node (lf 981886983818403986) (lf 114354578505770) (lf 981886983818403986) (lf 981886983818403986)) (lf 9003002018649834406084) (lf 3441003) (lf 1035927976699265078)) (node (lf 15637749897) (lf 1585320401457315872) (lf 918820093944234012) (lf 954875278302806092)) (node (lf 1531963) (lf 974899) (lf 92367030665256) (lf 1130491476795719692)))) (node (node (node (node (lf 1204357) (lf 1130517865746268182) (lf 1204357) (lf 1204357)) (lf 5033746499) (lf 2007157) (lf 864785694508711980)) (node (node (lf 14295408787) (lf 1130517869235929162) (lf 14295408787) (lf 14295408787)) (lf 112713566560397) (lf 3391789) (lf 1080962874132430900)) (node (node (lf 4228112411) (lf 127556637278278) (lf 4228112411) (lf 4228112411)) (lf 1777753) (lf 3375485) (lf 954865383637680186)) (node (lf 16174817453) (lf 13134604253569890156580) (lf 8043591156435308150824) (lf 1080980466318524500))) (node (node (node (lf 11074117765) (lf 1130512368859136032) (lf 11074117765) (lf 11074117765)) (lf 6778691653) (lf 8121147481) (lf 1080958476085919788)) (node (node (lf 1252030385236402182) (lf 936823494652968968) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 6375989319) (lf 3195211) (lf 8265006136212335362102)) (node (lf 3422904355) (lf 1558295504352788506) (lf 7084306414808068325404) (lf 918839884214009920)) (node (lf 11363716796102272647188) (lf 131957033582760) (lf 8264979106917989695528) (lf 123153356243040))) (node (node (node (lf 1155085) (lf 138003205521446) (lf 1155085) (lf 1155085)) (lf 5973352519) (lf 210014640521278) (lf 837768493448773684)) (node (node (lf 1269787) (lf 1044949473094664218) (lf 1269787) (lf 1269787)) (lf 14295916739) (lf 3440993) (lf 8486457137089800208438)) (node (lf 810742502202318980) (lf 14832804045) (lf 7084369465202851627036) (lf 1008911877701107776)) (node (lf 135252212596886) (lf 1974385) (lf 954855486690852904) (lf 1130488177992351752))) (node (node (node (lf 2214731785) (lf 138002668585022) (lf 2214731785) (lf 2214731785)) (lf 119860459299010) (lf 3227927) (lf 918833288083767348)) (node (node (lf 18143888187405) (lf 936856480001851454) (lf 18143888187405) (lf 18143888187405)) (lf 9003002018649834291348) (lf 3408241) (lf 1035927976967716918)) (node (lf 10994736881380117200906) (lf 123710025179297) (lf 981870487788011548) (lf 1008918474770874444)) (node (lf 1414164371814629418) (lf 13651122103079349665842) (lf 7527082324569524437036) (lf 1130514566540247052)))) (node (node (node (node (lf 1597587) (lf 137999044362266) (lf 1597587) (lf 1597587)) (lf 13624713411) (lf 958517) (lf 8265096202707324796972)) (node (node (lf 12147990677) (lf 138002266177610) (lf 12147990677) (lf 12147990677)) (lf 8117504253868195217548) (lf 3506485) (lf 1080962874669400116)) (node (node (lf 1318945) (lf 127557308366928) (lf 1318945) (lf 1318945)) (lf 8120967257) (lf 3473789) (lf 8855446063959214129210)) (node (lf 3959857203) (lf 61029808136231) (lf 8855247895680004816936) (lf 119854821310554))) (node (node (node (lf 13221798021) (lf 137999447605280) (lf 13221798021) (lf 13221798021)) (lf 116561924366530) (lf 3113076) (lf 1080958476622889004)) (node (node (lf 10134659209) (lf 1044943974328483848) (lf 10134659209) (lf 10134659209)) (lf 6510223437) (lf 3424597) (lf 8855301946572114755638)) (node (lf 29140078370853) (lf 9224371956933029675210) (lf 6715389547731715719196) (lf 8265096213702441074752)) (node (lf 1098977826827436180) (lf 1630363545429098570) (lf 7822284270745919422504) (lf 126451891093604))) (node (node (node (lf 81000834017446539126980612) (lf 7852245034) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 5436383241) (lf 3260675) (lf 7822284277342989189172)) (node (node (lf 85231410240267290920763402) (lf 127554354987044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 14698569923) (lf 3391845) (lf 981884781036519478)) (node (lf 1384489) (lf 1826911) (lf 819740901202378780) (lf 105561170149440)) (node (lf 4362526761) (lf 24696987728) (lf 1008898682219397160) (lf 1130511267736879112))) (node (node (node (lf 1812111379) (lf 16845226046) (lf 1812111379) (lf 1812111379)) (lf 14631395522) (lf 3244315) (lf 8486457135990288580660)) (node (node (lf 88521223397525) (lf 936857579513495614) (lf 88521223397525) (lf 88521223397525)) (lf 14967054487) (lf 3539313) (lf 7822284280641524072506)) (node (lf 164929764409356) (lf 1013431976714764448) (lf 85769021325340) (lf 112158239965260)) (node (lf 16778748082) (lf 2007251) (lf 810742498040643628) (lf 137998105427980)))) (node (node (node (node (lf 872488965) (lf 1130512368456482842) (lf 872488965) (lf 872488965)) (lf 14161600707) (lf 991351) (lf 954857687056285740)) (node (node (lf 14295670933) (lf 138004280361054) (lf 14295670933) (lf 14295670933)) (lf 8707854109071898083468) (lf 3391803) (lf 8264979114614571089974)) (node (lf 12953329821) (lf 15101272277) (lf 3383707) (lf 1035930175990972474)) (node (lf 12148170915) (lf 127558852821190) (lf 7822239234749645635624) (lf 1080983764853407834))) (node (node (node (lf 1122313) (lf 137999715647524) (lf 1122313) (lf 1122313)) (lf 116561924366468) (lf 1941725) (lf 8043600170231632674868)) (node (node (lf 14563942549) (lf 8191075021639542636556) (lf 14563942549) (lf 14563942549)) (lf 131956429430988) (lf 3359067) (lf 918834386253217846)) (node (lf 55528894275589) (lf 9224371956382669815962) (lf 774704904928591900) (lf 8855392024062220468288)) (node (lf 4228309015) (lf 16175177901) (lf 8855301938875533361192) (lf 126451891126374))) (node (node (node (lf 112160656171140) (lf 138002265882666) (lf 112160656171140) (lf 112160656171140)) (lf 1663051) (lf 3178761) (lf 8486367063997741006900)) (node (node (lf 120409073885339) (lf 107756703432742) (lf 120409073885339) (lf 120409073885339)) (lf 12544308436063486623764) (lf 3539301) (lf 1008906378800791606)) (node (lf 2751766537) (lf 1843297) (lf 837755300651417628) (lf 1080969471202246720)) (node (lf 8120705077) (lf 132506990739664) (lf 92367030616104) (lf 1130525561388253192))) (node (node (node (lf 10403094675) (lf 1130525565414785092) (lf 10403094675) (lf 10403094675)) (lf 44535388872717) (lf 3227943) (lf 8265123228703135580212)) (node (node (lf 88521223348365) (lf 114356591919166) (lf 88521223348365) (lf 88521223348365)) (lf 14966907031) (lf 3375481) (lf 8486367067296275890234)) (node (lf 1417385) (lf 6913040483) (lf 85769960898588) (lf 1008922871475208276)) (node (lf 4362592315) (lf 2023635) (lf 8264961094718503436332) (lf 137998641905684))))) (node (node (node (node (node (lf 548883) (lf 137998776123414) (lf 548883) (lf 548883)) (lf 175926223028256) (lf 1859763) (lf 7822284272944942678060)) (node (node (lf 29139004465157) (lf 1130525565549002822) (lf 29139004465157) (lf 29139004465157)) (lf 114912724082885) (lf 3260715) (lf 8855446060660679245876)) (node (node (lf 2214846491) (lf 1044953873959813188) (lf 2214846491) (lf 2214846491)) (lf 1108004269683425430) (lf 3506553) (lf 8265096210403906191418)) (node (lf 1974465) (lf 55531981545509) (lf 7084360464600666636328) (lf 116556286427220))) (node (node (node (lf 11074084997) (lf 137999447015456) (lf 11074084997) (lf 11074084997)) (lf 1613893) (lf 2023655) (lf 8855446056262632734764)) (node (node (lf 10256632915856606773254) (lf 127552475938824) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5302214727) (lf 3547567) (lf 7527136373262611120182)) (node (lf 2617548835) (lf 1558297154224275530) (lf 102261695397895) (lf 1080966173204283450)) (node (lf 1482805) (lf 16108036326) (lf 8855256902879259574312) (lf 8855473106447699329120))) (node (node (node (lf 221195) (lf 138001997414438) (lf 221195) (lf 221195)) (lf 5436399685) (lf 7449862207) (lf 8855256909476329340980)) (node (node (lf 118757994446996) (lf 127553415462934) (lf 118757994446996) (lf 118757994446996)) (lf 6107603027) (lf 3539291) (lf 8043735279319965663286)) (node (lf 99517413499013) (lf 15101305045) (lf 810733701544968220) (lf 981890279936835648)) (node (lf 135252212596886) (lf 7584211047) (lf 8855355982071061905448) (lf 16845283370))) (node (node (node (lf 1140957193) (lf 138001863180350) (lf 1140957193) (lf 1140957193)) (lf 99740291179273090748661770) (lf 3244303) (lf 8265060178308352278580)) (node (node (lf 119859250946194) (lf 15569764394) (lf 119859250946194) (lf 119859250946194)) (lf 9003002018649834406036) (lf 3457387) (lf 100062672486454)) (node (lf 58827831877675) (lf 1585320401457250336) (lf 954848889621086236) (lf 954875279242330188)) (node (lf 34638576115739) (lf 811091) (lf 1080956277599633448) (lf 137998104870924)))) (node (node (node (node (lf 1335429) (lf 1130525562327777302) (lf 1335429) (lf 1335429)) (lf 5570650179) (lf 991349) (lf 7822338316140471222316)) (node (node (lf 99516339626131) (lf 1130522267282505802) (lf 99516339626131) (lf 99516339626131)) (lf 130306155323589) (lf 3457325) (lf 98964100382772)) (node (node (lf 6375596059) (lf 1044949476315889738) (lf 6375596059) (lf 6375596059)) (lf 6510288981) (lf 3391869) (lf 8265123232001670463546)) (node (lf 16174817449) (lf 1603345245796859940) (lf 8264952085320225423400) (lf 116556286476372))) (node (node (node (lf 13221601413) (lf 1130514567882424352) (lf 13221601413) (lf 13221601413)) (lf 55531042086981) (lf 1693419988264583256) (lf 94566053871660)) (node (node (lf 10256632915856606773254) (lf 127552476135432) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 7449731143) (lf 3457357) (lf 864791190724673590)) (node (lf 6644129827) (lf 122610379350171) (lf 8264898035527627112476) (lf 8855355995265201438784)) (node (lf 99517816152213) (lf 16108036264) (lf 837761896781660200) (lf 1080987063925211232))) (node (node (node (lf 24740152582149) (lf 138003608223782) (lf 24740152582149) (lf 24740152582149)) (lf 5436399625) (lf 210014103650366) (lf 837768493851426868)) (node (node (lf 50029725442067) (lf 127554086551584) (lf 50029725442067) (lf 50029725442067)) (lf 14295916691) (lf 3490145) (lf 954863183674900534)) (node (lf 10846928731713944436742) (lf 14832803997) (lf 7527091322972686172188) (lf 1035933474257403968)) (node (lf 4362526773) (lf 202317723713616) (lf 954855488033030184) (lf 137997836402696))) (node (node (node (lf 5435957257) (lf 138003205521470) (lf 5435957257) (lf 5435957257)) (lf 13691871426) (lf 3277079) (lf 8043735278220454035508)) (node (node (lf 1279039888305635348) (lf 972885277557686334) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 14564352199) (lf 3441009) (lf 1035927977907241014)) (node (lf 1417261) (lf 123710025113761) (lf 1008892085552283676) (lf 112157300392012)) (node (lf 1414164371814629402) (lf 2023669) (lf 7822230229749414133804) (lf 1130517865075179532)))) (node (node (node (node (lf 1597603) (lf 137999044395034) (lf 1597603) (lf 1597603)) (lf 14161584323) (lf 2007253) (lf 954857685714108460)) (node (node (lf 14295474325) (lf 1130525566220091472) (lf 14295474325) (lf 14295474325)) (lf 8707800064226900869260) (lf 3522869) (lf 7527109351664846848054)) (node (lf 53330676293661) (lf 15101272277) (lf 3506557) (lf 1008908579166224442)) (node (lf 3959873587) (lf 13208400242012121219110) (lf 810740299956912168) (lf 1035947768177016922))) (node (node (node (lf 73735) (lf 137999715450916) (lf 73735) (lf 73735)) (lf 954875284410613892) (lf 2056429) (lf 7084369478396991160372)) (node (node (lf 14563860629) (lf 1044949471886704648) (lf 14563860629) (lf 14563860629)) (lf 7583965261) (lf 3473749) (lf 864791192066850870)) (node (lf 55528357437477) (lf 9224371956933029675162) (lf 7527046286976412385308) (lf 954868680830386240)) (node (lf 134152566636692) (lf 1630363545429098538) (lf 8043645199630836695080) (lf 131948912394340))) (node (node (node (lf 112710479093893) (lf 16442179626) (lf 112710479093893) (lf 112710479093893)) (lf 5973254153) (lf 3416479) (lf 8043645206227906461748)) (node (node (lf 85232590957989897477251082) (lf 882795691482005540) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 48933972369477) (lf 3424613) (lf 8486484158687564480566)) (node (lf 2751782949) (lf 6510338139) (lf 819740902141902876) (lf 1035933474525855808)) (node (lf 8120705079) (lf 132507057856721) (lf 1008898682622050344) (lf 1130512367248523272))) (node (node (node (lf 1812127763) (lf 1130512371275055172) (lf 1812127763) (lf 1812127763)) (lf 1679437) (lf 3490077) (lf 954862084163272756)) (node (node (lf 88521223397517) (lf 108859033698366) (lf 88521223397517) (lf 88521223397517)) (lf 16577667271) (lf 3359091) (lf 8043645209526441345082)) (node (lf 164929764360204) (lf 1013431976714698912) (lf 85769960849436) (lf 1080976068808933452)) (node (lf 16778748058) (lf 2007219) (lf 810742498980167724) (lf 1130485979774369812)))) (node (node (node (node (lf 2483101701) (lf 1130514567479771162) (lf 2483101701) (lf 2483101701)) (lf 15235342531) (lf 8121147495) (lf 8486484153190006341676)) (node (node (lf 99516339626117) (lf 138003608354910) (lf 99516339626117) (lf 99516339626117)) (lf 5436465227) (lf 3473723) (lf 837769592960401462)) (node (lf 15100813469) (lf 1794139) (lf 3408255) (lf 8855473085556978401338)) (node (lf 12148170899) (lf 1108013067185963206) (lf 8043600163634562908200) (lf 119854821359706))) (node (node (node (lf 2751602697) (lf 1130512369127571492) (lf 2751602697) (lf 2751602697)) (lf 1630279) (lf 137455329968348) (lf 8264961099116549947444)) (node (node (lf 14563844233) (lf 127552744374284) (lf 14563844233) (lf 14563844233)) (lf 15034097868) (lf 3391835) (lf 8486421108292781178934)) (node (lf 99517145063587) (lf 15101305051) (lf 774704905868115996) (lf 954868682172563520)) (node (lf 3691307031) (lf 15906480301) (lf 864783495485456424) (lf 1080990362460094566))) (node (node (node (lf 112161729912964) (lf 138002668585002) (lf 112161729912964) (lf 112161729912964)) (lf 58829979623499) (lf 3178765) (lf 864790091615698996)) (node (node (lf 102265051635858) (lf 15569764390) (lf 102265051635858) (lf 102265051635858)) (lf 12544308434414017740820) (lf 3359079) (lf 1008906379203444790)) (node (lf 11342749833) (lf 53332689952801) (lf 8265006121918684200988) (lf 105561170198592)) (node (lf 8120606761) (lf 974965) (lf 8855473075661373751336) (lf 138004279656456))) (node (node (node (lf 14161191059) (lf 138001863524420) (lf 14161191059) (lf 14161191059)) (lf 1495239061920104516) (lf 3260711) (lf 981883681524891700)) (node (node (lf 990879889489084564) (lf 127558247759934) (lf 990879889489084564) (lf 990879889489084564)) (lf 16577716375) (lf 3408249) (lf 864793390150582330)) (node (lf 1581229) (lf 7181475939) (lf 1080949680529866780) (lf 1008922871877861460)) (node (lf 4362592311) (lf 2023603) (lf 819749696892747820) (lf 1130488178931875862))))) (node (node (node (node (node (lf 548899) (lf 1130512368188047382) (lf 548899) (lf 548899)) (lf 1581216) (lf 1728691) (lf 8265006130714777223212)) (node (node (lf 46732801187861) (lf 138004280164422) (lf 46732801187861) (lf 46732801187861)) (lf 114912724082829) (lf 3309867) (lf 1008905280631341108)) (node (node (lf 4228128799) (lf 1044949476047454278) (lf 4228128799) (lf 4228128799)) (lf 1108007568620961942) (lf 3187075) (lf 954865382295502906)) (node (lf 12953428137) (lf 1603345245797105732) (lf 7527082322370501181480) (lf 1035944469642133588))) (node (node (node (lf 13221568645) (lf 137999447048224) (lf 13221568645) (lf 13221568645)) (lf 5704884293) (lf 16577781943) (lf 1008900882584829996)) (node (node (lf 1252017190627065862) (lf 882780298319216648) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 6375989323) (lf 3227975) (lf 7822284278442500816950)) (node (lf 2885984291) (lf 1558297154224275482) (lf 105561169854471) (lf 7822338327135587500096)) (node (lf 3557187621) (lf 131957033582760) (lf 819747499211669544) (lf 1035951067651424352))) (node (node (node (lf 352267) (lf 138002265882662) (lf 352267) (lf 352267)) (lf 5973270597) (lf 210014640652382) (lf 819754096281436212)) (node (node (lf 118757994446984) (lf 127553415659542) (lf 118757994446984) (lf 118757994446984)) (lf 1745107) (lf 3318163) (lf 8265096208204882935862)) (node (lf 810742502202319010) (lf 15101305037) (lf 810733701947621404) (lf 1008911876358930496)) (node (lf 135252212596886) (lf 7449960551) (lf 918826691014000680) (lf 16845283390))) (node (node (node (lf 2214731789) (lf 138001997414462) (lf 2214731789) (lf 2214731789)) (lf 99740291233317385788735498) (lf 3260687) (lf 918833286741590068)) (node (node (lf 1286173) (lf 7382482986) (lf 1286173) (lf 1286173)) (lf 9002984002601856041108) (lf 3285391) (lf 1080963973644058678)) (node (lf 10994520700901422022666) (lf 1585320401054597152) (lf 954848890023739420) (lf 981896877006602316)) (node (lf 34638576050203) (lf 811059) (lf 6715425585324827770924) (lf 137998105034764)))) (node (node (node (node (lf 1597573) (lf 137998776516630) (lf 1597573) (lf 1597573)) (lf 6644392003) (lf 958565) (lf 918828889097732140)) (node (node (lf 117110136283283) (lf 1130525565817438282) (lf 117110136283283) (lf 117110136283283)) (lf 130306155323533) (lf 3522861) (lf 1035926878395613236)) (node (node (lf 4228112407) (lf 1044953874765119568) (lf 4228112407) (lf 4228112407)) (lf 66526963769429) (lf 3416479) (lf 8486484160886587736122)) (node (lf 1466419) (lf 1892455) (lf 810740298614734888) (lf 1080980466855444564))) (node (node (node (lf 11074183301) (lf 1130517866417356832) (lf 11074183301) (lf 11074183301)) (lf 117111747289283) (lf 2056411) (lf 1035922480349102124)) (node (node (lf 1499287) (lf 74774173171720) (lf 1499287) (lf 1499287)) (lf 7449862223) (lf 3490125) (lf 8486367065097252634678)) (node (lf 15235063971) (lf 121510733373595) (lf 756690506419077148) (lf 918839885153534016)) (node (lf 134152566751396) (lf 61030076801099) (lf 837761897721184296) (lf 126450951569508))) (node (node (node (lf 42334217805837) (lf 16846225446) (lf 42334217805837) (lf 42334217805837)) (lf 5973270537) (lf 3195139) (lf 837768494790950964)) (node (node (lf 50031738724379) (lf 127554086748192) (lf 50031738724379) (lf 50031738724379)) (lf 1794259) (lf 3514795) (lf 8855392018564662329398)) (node (lf 10847144904496058220550) (lf 14832738461) (lf 7822239228152575868956) (lf 105560230625344)) (node (lf 3691421737) (lf 24696987758) (lf 981877084857778216) (lf 137997836435464))) (node (node (node (lf 1204243) (lf 138003608223806) (lf 1204243) (lf 1204243)) (lf 14631403723) (lf 3293463) (lf 8265096207105371308084)) (node (node (lf 1279039888305635340) (lf 127556502716478) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 14967054535) (lf 3457393) (lf 100063612059702)) (node (lf 24741897609229) (lf 123709890961617) (lf 8855446047466539712540) (lf 112158239916108)) (node (lf 1414164371814563866) (lf 2056437) (lf 8264952087519248678956) (lf 999876090942701580)))) (node (node (node (node (lf 106663500726404) (lf 137999044558874) (lf 106663500726404) (lf 106663500726404)) (lf 15235326147) (lf 2007221) (lf 954857686116761644)) (node (node (lf 12147925125) (lf 138002668830800) (lf 12147925125) (lf 12147925125)) (lf 8707854109071898132620) (lf 3178809) (lf 7822257256844736544822)) (node (lf 10625756950164884652048) (lf 1777877) (lf 3539325) (lf 1080966172667314234)) (node (lf 12282405043) (lf 1108013067185963206) (lf 7084369471799921393704) (lf 8855473103149164445786))) (node (node (node (lf 188423) (lf 137999715483684) (lf 188423) (lf 188423)) (lf 112163408068740) (lf 2056413) (lf 7527091336166825705524)) (node (node (lf 10805764233) (lf 1044953869933281288) (lf 10805764233) (lf 10805764233)) (lf 7584096337) (lf 3490133) (lf 7822338321638029361206)) (node (lf 55528894308389) (lf 9224371956933029609626) (lf 7822194192156302082076) (lf 8486457142587358347328)) (node (lf 1499191) (lf 1630361895557480490) (lf 864783494143279144) (lf 8053932132))) (node (node (node (lf 112711552966797) (lf 16844832810) (lf 112711552966797) (lf 112711552966797)) (lf 5973352457) (lf 3482023) (lf 8265006135112823734324)) (node (node (lf 85232590957989897410068490) (lf 127554355183652) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 46734814781461) (lf 3457381) (lf 981884781439172662)) (node (lf 22542605918217) (lf 15101321435) (lf 8043618171436002656284) (lf 8855473088855513284672)) (node (lf 8120623145) (lf 16175177937) (lf 8855446054063609479208) (lf 1130514566271811592))) (node (node (node (lf 3422773267) (lf 1130517868833275972) (lf 3422773267) (lf 3422773267)) (lf 44535388921925) (lf 3522845) (lf 8855392017465150701620)) (node (node (lf 86322065875085) (lf 127556905418814) (lf 86322065875085) (lf 86322065875085)) (lf 14564253847) (lf 3424627) (lf 8265006138411358617658)) (node (lf 11611185293) (lf 1013431976446263456) (lf 1035913683316555804) (lf 981901274113589332)) (node (lf 137451504287898) (lf 2056439) (lf 7527091331768779194412) (lf 1130488178797658132)))) (node (node (node (node (lf 4630585349) (lf 1130525562596212762) (lf 4630585349) (lf 4630585349)) (lf 14161633475) (lf 8121147447) (lf 981879284820557868)) (node (node (lf 117110136348821) (lf 16443572334) (lf 117110136348821) (lf 117110136348821)) (lf 5436465223) (lf 3522875) (lf 8486340043499488362550)) (node (lf 123708011454621) (lf 52232909905995) (lf 3473791) (lf 1035930176930496570)) (node (lf 12550856883) (lf 135255501365446) (lf 8264961092519480180776) (lf 1080983765390327898))) (node (node (node (lf 9740061023700435124228) (lf 134705745002532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12027736546106338197510) (lf 7986864223) (lf 819754094939258932)) (node (node (lf 14563942537) (lf 882782497342472204) (lf 14563942537) (lf 14563942537)) (lf 16107839692) (lf 3440987) (lf 918834386655871030)) (node (lf 99517413499043) (lf 14832853205) (lf 6715425576528734748700) (lf 8265123235300205346880)) (node (lf 34638307581975) (lf 131957301805228) (lf 7822338313941447966760) (lf 131949449314410))) (node (node (node (lf 112161730035853) (lf 138003205521450) (lf 112161730035853) (lf 112161730035853)) (lf 58829979639883) (lf 3293453) (lf 8855301945472603127860)) (node (node (lf 119857237680274) (lf 127557845057574) (lf 119857237680274) (lf 119857237680274)) (lf 12544308436063486509076) (lf 3359083) (lf 8855446061760190873654)) (node (lf 15637749925) (lf 53332287299617) (lf 864776898415689756) (lf 1080969471739166784)) (node (lf 8120705065) (lf 974947) (lf 1035920281325846568) (lf 137997836992520))) (node (node (node (lf 10403111059) (lf 1130514570432561222) (lf 10403111059) (lf 10403111059)) (lf 1495239061920104460) (lf 3309863) (lf 981883682867068980)) (node (node (lf 990879889489084556) (lf 15570157630) (lf 990879889489084556) (lf 990879889489084556)) (lf 1108007568621060294) (lf 3424633) (lf 864793391090106426)) (node (lf 1974445) (lf 7181492323) (lf 8264916056523206393896) (lf 1008922872817385556)) (node (lf 4228341815) (lf 2056419) (lf 819749697295401004) (lf 1130491477466808342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1130514567211335702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1597507) (lf 9224480056518695862450) (lf 864785693166534700)) (node (node (lf 12147925139) (lf 138001997742150) (lf 12147925139) (lf 12147925139)) (lf 130305886871749) (lf 3375405) (lf 98963160858676)) (node (node (lf 2080595991) (lf 1044953874094030918) (lf 2080595991) (lf 2080595991)) (lf 1108007568218308758) (lf 3219847) (lf 8855392020763685584954)) (node (lf 16174653609) (lf 1603345245797105700) (lf 7822230227550390878248) (lf 1035944470581657684))) (node (node (node (lf 10000375941) (lf 137999447212064) (lf 10000375941) (lf 10000375941)) (lf 6778626117) (lf 2023607) (lf 94565114347564)) (node (node (lf 1252030384766599174) (lf 891787497708175368) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 7449731147) (lf 3408201) (lf 8043645207327418089526)) (node (lf 2886000675) (lf 1558297154224209946) (lf 6715371533333206204444) (lf 918839883811356736)) (node (lf 3557072917) (lf 15638249640) (lf 8043618178033072422952) (lf 1080987063388291168))) (node (node (node (lf 614411) (lf 138002668584998) (lf 614411) (lf 614411)) (lf 4765294601) (lf 210014640652350) (lf 8264979113515059462196)) (node (node (lf 118757994430600) (lf 1044953870872805398) (lf 118757994430600) (lf 118757994430600)) (lf 14698586323) (lf 3408225) (lf 954863183272247350)) (node (lf 774711505958748292) (lf 15101304989) (lf 810733702887145500) (lf 1008911876761583680)) (node (lf 16510279830) (lf 7449960527) (lf 8265096200508301541416) (lf 16845283438))) (node (node (node (lf 5435957261) (lf 138002265882686) (lf 5435957261) (lf 5435957261)) (lf 120410282221763) (lf 3162391) (lf 918833287144243252)) (node (node (lf 18143888236557) (lf 891820483057057854) (lf 18143888236557) (lf 18143888236557)) (lf 9003002017000365523092) (lf 3375473) (lf 100063612010550)) (node (lf 10994736881380184383498) (lf 123710025179345) (lf 954848890963263516) (lf 1008918473831350348)) (node (lf 32439015923739) (lf 679987) (lf 7084360466799689891884) (lf 1130512367516958732)))) (node (node (node (node (lf 1335443) (lf 1130493676758532122) (lf 1335443) (lf 1335443)) (lf 13356277955) (lf 958549) (lf 918828890037256236)) (node (node (lf 10537312389) (lf 138004280197194) (lf 10537312389) (lf 10537312389)) (lf 8707854109071898132676) (lf 3424565) (lf 98964100431924)) (node (node (lf 6375858207) (lf 1044957173300052048) (lf 6375858207) (lf 6375858207)) (lf 8120901717) (lf 3441021) (lf 981886980462428218)) (node (lf 3691421747) (lf 56631493189671) (lf 810740299017388072) (lf 1008926170412744794))) (node (node (node (lf 13221666949) (lf 1130525562998865952) (lf 13221666949) (lf 13221666949)) (lf 117111747289221) (lf 2056379) (lf 94566053920812)) (node (node (lf 10805764245) (lf 1044942874816839688) (lf 10805764245) (lf 10805764245)) (lf 1712209) (lf 3391829) (lf 864791191127326774)) (node (lf 1351717) (lf 122610245001371) (lf 756690507358601244) (lf 8043735284817523802176)) (node (lf 134152566751380) (lf 61030076604459) (lf 7527136365566029725736) (lf 1080990361923141732))) (node (node (node (lf 81000833945388945089052676) (lf 16845226022) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 5973352517) (lf 3252619) (lf 7527136372163099492404)) (node (node (lf 50031738740763) (lf 8191237162221244547104) (lf 50031738740763) (lf 50031738740763)) (lf 1728707) (lf 3375461) (lf 954863184614424630)) (node (lf 10847144912192639614982) (lf 8265136760400524181660) (lf 819740900799725596) (lf 1080969471202197568)) (node (lf 8120623157) (lf 202317723713616) (lf 981877085797302312) (lf 137997836599304))) (node (node (node (lf 1543675923) (lf 16846225470) (lf 1543675923) (lf 1543675923)) (lf 119860459299010) (lf 3195163) (lf 954862083760619572)) (node (node (lf 1279038238836817932) (lf 107759522054206) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 16577716441) (lf 3482023) (lf 1080963974181027894)) (node (lf 164929764409380) (lf 1013431976714764496) (lf 1008892086491807772) (lf 1035940072535146572)) (node (lf 1414162721943142426) (lf 2007267) (lf 810742497637990444) (lf 1130525561656688652)))) (node (node (node (node (lf 1089541) (lf 1130511268944838682) (lf 1089541) (lf 1089541)) (lf 13624729795) (lf 2023543) (lf 8855392013067104190508)) (node (node (lf 14295408773) (lf 138003205701720) (lf 14295408773) (lf 14295408773)) (lf 8707854107422429315212) (lf 3359035) (lf 8043618185729653817398)) (node (lf 10625756967207516225552) (lf 1843417) (lf 3359103) (lf 102262635266106)) (node (lf 12550840499) (lf 135255501365474) (lf 7527091329569755938856) (lf 1035947769116541018))) (node (node (node (lf 319495) (lf 134701180764196) (lf 319495) (lf 319495)) (lf 116561454579844) (lf 2007261) (lf 7822239241346715402292)) (node (node (lf 14563942551) (lf 127552476528648) (lf 14563942551) (lf 14563942551)) (lf 132506252353741) (lf 3539285) (lf 8265060179407863906358)) (node (lf 55528894341157) (lf 9224362949183415074970) (lf 774704904525938716) (lf 954868681233039424)) (node (lf 4228309031) (lf 16175177933) (lf 864783494545932328) (lf 131949449314404))) (node (node (node (lf 94568470126724) (lf 138001997414442) (lf 94568470126724) (lf 94568470126724)) (lf 1477229061658411016) (lf 3383707) (lf 864790091213045812)) (node (node (lf 102814874558611) (lf 1044949473765752868) (lf 102814874558611) (lf 102814874558611)) (lf 12544308436063486623812) (lf 3506533) (lf 981884782378696758)) (node (lf 2751782921) (lf 15034212570) (lf 8855274910680699322396) (lf 1035933475465379904)) (node (lf 4362510377) (lf 16175145169) (lf 1008898683561574440) (lf 1130517864806744072))) (node (node (node (lf 5570256915) (lf 1130522266879852612) (lf 5570256915) (lf 5570256915)) (lf 44535388921869) (lf 3178785) (lf 954862085102796852)) (node (node (lf 121506572230805) (lf 127557308121150) (lf 121506572230805) (lf 121506572230805)) (lf 16577716423) (lf 3252619) (lf 864793389747929146)) (node (lf 129753983254668) (lf 1013430876934635680) (lf 1035913684256079900) (lf 981901275053113428)) (node (lf 35738356244535) (lf 2023651) (lf 7822239236948668891180) (lf 137998641709076)))) (node (node (node (node (lf 9463472261) (lf 138004279803930) (lf 9463472261) (lf 9463472261)) (lf 15235375299) (lf 974951) (lf 1008900881242652716)) (node (node (lf 117110136283269) (lf 16846225518) (lf 117110136283269) (lf 117110136283269)) (lf 6376005711) (lf 3408193) (lf 837769593363054646)) (node (lf 15101075617) (lf 52232909840411) (lf 3506559) (lf 1080966172667363386)) (node (lf 12550824099) (lf 135255434215622) (lf 819747497869492264) (lf 1080987063388242016))) (node (node (node (lf 11275411588) (lf 16844668966) (lf 11275411588) (lf 11275411588)) (lf 15503777987) (lf 7986864191) (lf 8486322028001467220020)) (node (node (lf 87970997764232) (lf 7969903243938975268876) (lf 87970997764232) (lf 87970997764232)) (lf 16107962577) (lf 3473755) (lf 8855355989767643299894)) (node (lf 99517413531813) (lf 14832853197) (lf 7527082315773431414812) (lf 981890278594658368)) (node (lf 12282380438) (lf 62129856929895) (lf 8265060171711282511912) (lf 137998105485324))) (node (node (node (lf 918828892453707908) (lf 138003608223786) (lf 918828892453707908) (lf 918828892453707908)) (lf 58829979607107) (lf 3162383) (lf 864790092555223092)) (node (node (lf 119859250954395) (lf 107756703432746) (lf 119859250954395) (lf 119859250954395)) (lf 119311307415701) (lf 3391851) (lf 1008906380142968886)) (node (lf 128104447385737) (lf 1585320401457315920) (lf 918820093004709916) (lf 8265096220299510841420)) (node (lf 1405158271735988264) (lf 974931) (lf 1080956277062713384) (lf 1130488178260787212))) (node (node (node (lf 12013756563) (lf 1130517868967493702) (lf 12013756563) (lf 12013756563)) (lf 1495237412451287052) (lf 3195179) (lf 1008905279289163828)) (node (node (lf 990878240020267148) (lf 1044943978355015748) (lf 990878240020267148) (lf 990878240020267148)) (lf 999917878626533526) (lf 3449251) (lf 7822338323837052616762)) (node (lf 1581225) (lf 15504007363) (lf 774711502937882664) (lf 116555346903124)) (node (lf 1581121) (lf 2056403) (lf 819749698234925100) (lf 137998775926806))))))
set_option maxRecDepth 524288 in
private def p17770 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21ee01980a4903711f440d882084cb0ebc132487988862242437c44310bd205e03980a490230794001800501aa097c0b4480f929622323fdc98b110e0a8c44847f583ca1c2a379c94b10c9192e123887a841b2614446420b848e205a0f3c3af0e1e09940f3843d04160834492415583f6192a01ec42d085e1a9c0fe86f2803700cc0aa801b00791fce13888830422091c43c42ad875e2232152c2ad0549192e216842f03f21a5a038c99300c101be038806f102205143ff4601808a05922c7c96700f20402262c43302ed126628d84858a1a126223ec0a108020fd40e0445d890a131422e417588320d4c26440f982ea266206fc1110409028606f80a103fa03e20d6c995060d037e07c847d035a10b421786d50b1e046408f80df0db60d4c1ab881c8b1f163c07c40e18012007c08080e08b1f11f410281ac814303e423e81ad0b1e18043fd80a1015e0812300c9a7014310bc1f68401014206bc32540a1885e1a7c0e680a08b1f10bc34f81b901f3163c07c86af085a10bc4d788148b1f0fb42168401085e20543fa80a103aa073434744bb8a36070e28684ba81f302840ee81d10dd902861f6842d080210bc07c86010b6e203c0718079014216840e581af0b1d02863f980a108020fd40e1480f81f210bc2d586010b6e07e440a4601901e20544c08600901f1fcc050842f01f216ac20083f503fa203a27ec4ff09f91fce07c886f0b1e10041f681af0102180405787f2936320540a2880290df180421780f90b5610b443787fb01be04642db81f9100521be07c85e1039e02b42d04601885e03e42d5860103f221ba3f9c7fb134e1fca257c50d095d180607c860110df08142db481f832207aa300c815028a03e4300480f83861682300c40107ea070c2d081d30bc111f60ff842f0c02207a0d6c42f0c021bea07cc0f902f206b440a847d08020fd40fe81c10bf918060fe81f90d5d06b60a2842d085e26bc20083f5038611f40d686af03fa180440141ad88fa07e420083f50386200c30081ad02ba21ba0d6c3ed080206b432081d90dd918060dd884088fb10bc0bc860081f303e423e880e903f07ec34f480f902a10bc407817f0df5203e20083f5085e07ec0e0869e88fb10041fa842f028a070c34f847d0df6074c390447d885e10b44d7446d87861eca07cc0f9102a259c07c880f102a0514401803510aa21044b7847d098a11b403680a6901f03e44078841028a06ec401481390ce0a9c438480f902a03e60fe80f9085a10041fa842f03f2204c0a289b08feb06bc3efc07901c503e64d981fd03f203e40ae881e81f305ac1f6840107ea203c0b687df035a07043578641040a069c07c87f4936707f40fc8145085a10041fa842f1363070c35789af840a046406f49ad82da056c41c49ab832607f40f549a9893a128c2618324892f07ac22bc457092d206e40983af10351f6616189248f931f643e449a780f2259a027c42d10b2252c42b4019885a09b44d082730032013a4d2c42d054e0aac422894b1085268e28c8496910b0e4444249a1885a252c13687e7050a21fa3aac75307861d52492c3e908622494279499f8a2e11224aec40b12b9267643f82f91125266e49f83868a1f143c21849998052015a4cbc227128125764ae851788ae145a4cac0b705f9264e22f850508b5264600f8056931f10bc1e0871892f310d405a8978931b10d400f802101fd262e15382ab10f926261ab82fc829b049c0a649878722261a4b8c42d12e1125624a847a930f082411e49859296220a227c035089d260e011803e930304644ba4945928a01823aac759078a1d524a2c46909ee118a24ac94501450aa60218045102503e607c82a883bf00d40d381df014612542828466889f0184231844f08d202aa4bfc4e7079925f6079897492f70d5c1804979816203ea4bbc01f007d25d6217842d01bd25ce0308463089e11a40524971850a09b226fc51b0293143426f4145885e10b44b6400b828a002c0a4496f824e052a4b6c07d01c50aa60138056854b10b415482a512d7221c4a5889089db0f3422ac45509d925a6012803e92cf10bc21680e292cb1064184842a89930c4415a84c892c7104c21d4961862210aa0e2c0ad0389257e20d842a92bb1064224495b8856102c22984fa8a17024420a850a88af115c284c5090861254e4ac835e8a1706540d7436388620d8c4a9850a92b3131c229c4530a1610c24abc41908552556210844892a71434263493d88260b1418a834b01260b8a247c431127a123a4a8c413032e02640d744f589ea0fa2258c4ff096112e628c84b889f312e428c84f8929f13fc247494d888a0f2c28b851909cd1326215835f09fa13fc2644269842e09a24a5c21704e1252620a81ac83eb10bc0fa4947849222c24a2c4e508d5250e0cb81ac928310341c5893f8862134c49ec4ff0a1d0bfe211824105fd24ee1a2829492730d4c1b14937868a0a6249ac15b007d0fe609e8014860b0c141fc82fe8fb31f5418f87d892670c0417f8423126124be108892e9263083c120436b86d60d5a497c28304d124b61a6843a9257096c494c323124f10c425c89258a321422491c4fb09a31434268492182de10c424584ef0a21247e1a2843a923b096c194491b8a32145a48cc2c90596005248bc19303ee07a248ac1d303ba168a215c40b0855244e15982b50ed1) (ReplayFast.packedGroup 6 0x252c43381e710a9006e4388841085a0ff41fa842f04760e441cf87930e1a0f043ca885502fa058c30d400580060064216840107ea0424002801b06ae0d6403a807712960be40e4899502aa02944d281bd078e1b52052c42d112a1efc1b58467106214142ab4077885a0d5c3fd887f125e0d9c4398253110101d6216835704760aac3fd8895125e032a00dc42d054a226c15582a7101e2662002c1090006010c019800500c2118c27b84a508d201d4094885d000a000c084804300660064030846309ee129423480750252117c282847708b210b41ab835906a210041fa816709020dac00d82f903921ff40aa8116803720a408a801b01ca039c41d80f90fcd01d62168357112a192c3df400586d20424021803300c20064216842f000a08ec4a5807510de0794156870e80eb0424021803300c2118428384a908fe11bc00c886112d60794093881104c2034c0b28273009a03940b5805d0fe1001600c842d07fa0fd4217839f133200141c8870d03ca21ba002c4610a0e11bc0848019008610b4217889b0f8e21840f280d50e1a110403b8075071e2492001c0a5000a000c02180330496116a002c005014b0a74150829b12d5001608480030032010c019842d00c21184231850709ee11bc23f84a908d2092c00287bf10ba252c17c8167136e1c7a002c24b1086059c40282f10545000e00c8043006610b412580b7000a21b4432810b1296219c438806108c2118c28384f7095211a4132800304aa21ac17a80a5100502de216829f05360832002c24b13320da4216894b00860424019806108c2141c254801904aa00144c285df0212010c00c84610a0e11bc0a689bb016e225a002c043021200cc030846309ee11e4103800504820e340db814e84cb099442a45df84ca26ca1b4c84b0886213a0a6c2af086a0dcc00c842d085e226c418886106b61fd200cc14d00320da4034806b02d1155e23b811686d30da400c842d10ca155c4a588128bb70c5c181455786d2053400c80430066116e43282f9100601cc0838972889b0c5c1bb436980320534021803310e20aac1258129094a13dc2318061020605a6413842d06d621a2094c42d06ae05a410382090252098e216827082d30aac2168357006608f412683910fe5013e2ed83c50bbd0076217898f0e3500660a6842d08020fd4217801900d2018c035812b03ca00744d0804f06d620ac414882305f207243fe8831037a0ebc34f404f86a210041fa842f111226742408847039206f434f83af112900760a6801900d2018c0358169025607942168357009e25c4136882d05120da400e4169885a1fac1b587e0809f08ec21683fd07ea10bc1cf804f06d620ac4188823075e2702027c889112a0ebc027412b885a216c1b58824800311bc23f84a90001013e11d83fd07ea10bc4e188468033013c0f2812b003205a4216814d06ae10b4136894b04b2032421a83fd07ea10bc4b5839f0542268443f804906d60adc4dc80fd137e155a0b4c019029a04ac14e842d04e208440b4835681970d9c00ec24d048e21da00cc42d029a04ac1ab827104220424021803300c2118c27b846904c62174095842d029a09c4108894b06ae081c0278043021200cc030845f0a0a098c439801d08c2141c226845b024e059c003880501960bc400c82a384aa2202131c24b02d30934123887706ce21d2095c04f03ca04240a68043006604ac151826310fa0be44038073014a11ac2728483108a049c0b483c71121098e0a6804f02560a8c0f282a704ba10bc20083f50ff6098c42782f9037a072434f42a3885a0d5c15181288257013c084814d008600cc030846108c6141c27b846f08fe12a4234812b0f82000443e82f9102e201a3e0c12b00860424019806108c613dc234814d0f7f00cc40b8262890326744044263910e0be440641678212010c240412b809e010c084803300c2118428384a908fe11bc0a6842d10be00041ab8129849a092c4458367111100060f2810900860c8440883af04c605a40b3827300020494095812902d610fc06880e5009a24943df87c10052017a42fc14d085a092c1ab88950c970d9c1268896809f053442f82590c96013a42fc86110be0aac4c9464b885a0d5c126824b0c95217e430871f02992176019884305f2205c3ff4849871a09023f9c84906ce211a38fc043021200cc030846309ee129442c883f0fe6215c17c871e8fe700cc4c3471f89022002325c85b06ce2172240c073037a113a0a6c64b029a10b43f9414d8c96226c021888d10f221b442f83af03ca10bc42f806b1126226c425812702d2120427b8479029a0f0c38f83d711310536019803b0299220e425889b07fa0fd4217888313870e7c4e0c3910e3121e6325888d10da192c44d82a700860424019806108c2141c23f884b10be0ebc0f2812702d10eb61d689248c9721e4325842d04e208444e0898a8c9710b432549c1848e218a4dfc3c10786263c06685748c97252c13882110886192c4434879863e219c18f88788fe7252c3f9487b80e621ea4dec9b3112126ee406887100e6079406a49b9910e20a43fd82a101ce26824dbc803100e204413242ad88860ab24dac98510a926ce221888c935f226c18f896a9333221c2218882932b203415388069327013c153886092d710b44b5498b885a2194436894b063e219a4c2c86f10c1)) (q (ReplayFast.packedGroup 6 0x32e2668472817b13bc27140b789de12aa055c4ef09a901de28c80768153146426e40a78a32136a052c5150861028e289843081431444218407789e60fa203ac415036101ce20982e280e310b4199406f885a0cd2036c42d066d01ae216833080d3104c174406588260b92031c41305c1018620982e6809710540d74045882a06ca021c42f03e500f621781f0807710b419c403784b2000201ac4151285000e00187d68067000c3ea401980061f4a00bc0030fa1001e277848a800300040a280c900060fb420083f5039200644be897501e200d400389b10f9e21043f287f910aa056c4d681af107213140dd8036800f10b421780e300da25d4078897d019202840a2843507da10cc1ff803b1302005c1b580bd05c600cc14b8007137900ce0088009046d005e00b8032806f069c2f240358002051420083f5039210b421780e300120324050803f007500ce01a843508660a5400388591122201c44487e9008a043405182a100ce251200cc0010032219c064814508020fd40e480a110aa0ebc43840198002051420083f50392010c01e816102b605444d3888f028a00d406480a1003204340dc8037015211ac272847b12de00ca01ec001028a10041fa81c9008600f401f404780f2005201ec021086a10b421780e0800f00f400c825b000e06f441f83af109d00de0dc810d10461fdc419806f0402077a003c0070d45008e0118934806b00d401b87fe80870324050803b80061f543ee83af0f99007600187da80371084492400783f210b4217869f0d2e096c349400580e20142000c3fd07ea10bc000881b0212041c002886710822154438880305f20ebc1cf886501960e44067871880030aa420083f50002072440d801b000e219c420887110060ebc0dd8073006e000c3e7842d085e1a7c36a80cd0aa22634055846b09ca11ec4b78151007d001e20083f5039210bc0f28007108a201c4488037024e01cc0de869f078a12540a7400788020fd40e48007002f06dc00e400783ca10b421785210d2e1a7c12e8019075e097c039884f024e059c055846b08d2139427b8451090611c4003816501a2005c025816b01ca010a00ec1b90ffd006e40d840107ea00040e48003085a1f3442a8859107e2004430803700e606f4153801b10de059c055846b09ca11ec00e836b104a01943f1801f007e24d40a88033906a048c0a5401d885a0bb41ab80030f9a10d41fe83f50866216c1bb80670fc6007c00e828f126200fc0b08396803b007c08d8058803721843e1842d07fa0fd42178857073e01dc34e86d30dd2078c190843f07590006019881b008e02d4019881b00360be411d8047085a00044338827131621c41d78979007615a407387e480030be411d881b0552007403a81e505f210b421782a7075e148c387831f000220bc283846100c2019401d87ee803b079417c823b085a10bc41889af12f200ec2aa80e70fe1006e02380b507ea0ff41cf8047085e0074433884110ca21c400d8391075e029200ec3f507fa0e7c21781e500c6211443e8891072200740c186f903f602b434e406383ca0fd41fe839f086a10b4217806906ae0bc41bb8063113e0ebc38c8885109901a60f28069075e110c441406987ea0ff41cf843511360c7c034806306e601ac44a40a58e3203344bc857480d710b421781e508861c2c1ad883080d3110c44f406382c20f5c1d24047800610b41fe83f5085e1f2c3e787d50fba07941d7870f0f920be41cf89c10fa500ce00187cd016a216443082a7107e00dc00187cd05522094019806100ca1f8c01dc01f12f200fc0bc899080672184153883f006e118c27b84a5136a0be442b820900ee08f200cc0d31019000e001847d085a10bc00c881510e2038c0088033075e09c4433403390aa0066001842d085e0064019894b04e2206400880e280670064001847d006610b421780d5028a038c008806d00c600ec1d7884510fa201c09381bd008e029a01dc14510b22004086803a80c700cc4068861109e221c08681bd024e02dc023c46b09ca11ec424814e807710b421780e300da0514001847d0066011c15383af107e20040de80a308d61394232806100d2018c412897d0fc50066001842d003209c4008821112ce082a00cc42d00320d5c11d83f507fe03540a285da8033000c216801904e200444b3803a803308ec001847d0ff601ac4c28045055a10b421780e300da05140018019101a213c0de844f00d2018c05240d58006206a03ac44300e902de019880d016e213a069c3af100102de0de80a2814b20c44be87f080ef21841c8883e80d7000c01dc8210886207200cc10d021e202c0a2881c800702dc00c800300c601ac03b8069085a02943f2887112e2219c1d7803b0b9a06040bf87990e82080c25084a309e20f42065c84110e210b41fe83f5073e21941c88792814b10b42178019016e079420083f5007602942d340b790aa000c034806b02562612052c17f038200f203bc42d07fa0fd42178869112a216c0f2870f075e0f14444870d12960e7a01dc03b000500f60aa803c80eb10b4106404380ae1fc2002c109021621b2001c019085a0014001881300361bca001c003000a0064021803300ea21b40b4810300360184432846305f213dc401846910f501d600287c50032010c019842d085e042c438806108c2141c254801b10ca) (ReplayFast.packedGroup 6 0xa8a407c40b081a1a2a406c0af01720c12405c1dd0b0d20260ec81cf0d491b4e0ec86d2900f1d3c0e986e4900b073c3534803815e0c12400c2cf002919660e986588fff10840fd84468ffb19dc3fdc65103a618da3ccc7990cad1fae3f586548ff3074c31c47f7844612a23fac42305f91fce1148128897f0d1415b84be8fe3034426b47ef87ce049a3f5c1d30c751fa618b82fc8fcf0b9c18482fc8fcb0c3417347e38fba1e6a3f0c37908c51f7649387d28fb713a41e547d7856a0f2a3c2c78907861e123eac7d503ae072c2d147d58b72073435847a387820f143d147d38586123227cc2c3091a0c3427c47d183aa18ea27cc41909f11f3e3d483530f351f360ec87368f9707542db44f989f210aa3e4c10b09551f1e15b8208820f041c10147c58f06076439947c38ea2072c373461b83b2186a3e0c75b03961bb23dfc0bd0a3a111a3ccc1d30c791c3e38787368af715ec042878c8f2b047c1b947938816103c33b474187860fd238fc1cf0db11c6e3d481cf0db51c6608984f08e1f07643c5470d84520fa2385c11301d51bce0e7854e8da7073c3554697839e1b2a32ec65d0c86074c34844998932111a349c40d0c970dec16b446b881e0214235461b839e1aba173c45305cd132e21784ca88670c5421944e3855e138a1e9c3c107a514ce19e85328c0307ec4aa42a186820a822f2c26d04d60b1c10880608bbf08d403145db80b6003413545c988720a822dec0710b4f10140fa457586320dba2b4c3170aaf047c1b84555823a1292299c0d90a0909f613e80a0838306740e04523819e089c13f452186f2128a28cc1330216089c08b451586f6128a289c403073513be11583e889cb0d0c03944e3849613ba0a6c4e31166053445a44e389ca138a288c1170a1b12241e645078a6614dc11585348a0b0b1c038438187020052280c30d12b50cbe1978356806f0d1c01b439588460e5227fc02b00ad13de1a6810089eb0d2403044f38586048a278c95906c90db61b6843a89df23fc128890489d70f0c0fd83f489cb0934125890c8867109c2194037877210ea019c0370065138e4828255120d0e7620a892c87330e741fb839889bb0d2415644db826e045a26ac33f0555134e0ce81f4899b0d0408044cb80ae24b402d44c581e6015a260c2cf043e101a25fc31706dd12d605080bd076112be217843a895b0b2411a44ab845212a61bd8114894b0d1c1b944a3844e04521e9c35307a60f8c1ef83b109be11121e9c35307a61232250c30b04520b8216ac3e305aa052a24ec43901fa03ec013c02700b5126e06784d6892f013424ac0a1016e0a02249c42705f90cce1e0837b06660ec2246c3530645122e015805e8913042c275447f881e064c23f448384562502240c2b3079511fe0fe81ae88fb0f8c0228081025111ee115811488f304bc4a0447781a2048a23ac40b08a613ec4b044738452048a238c0cd08af115c052446f86860c4c156446b814a038407744698586049a1dac37b02c6096c1da4467817a126a232c4ed0141118e05080ab0229118628b844688bf028422a83ce88b70dec0874459883a256a22bc103135511461a98324889f0b34036444382320812220c2c3053b0a7428742f985f2048a21fc2d90446250221ac5c9044e16f2219c0ad058a018c498830288630f14229851b07e906be0b181ae87ff0cfc1b443fd812a01121fac41f088d0fb6114894085430b3415043e986f6052a1ebc3cd08aa1402092c12502da18021eac37f084a101a1e9c0d30a3e12fc05e83c107620f7422243c782c60f0447243ad833a00f21d2c34d00aa04021c7c11f04090e361bc810e8717035428f43898122012a1c3c09900950e161a1843a86d70d0c0314369859a01c21b3c07901b50ce61e08446866f0b1c0314335842e0902199c11502161382194c40f06510cc6207830b06530be40954321825e252211cc02f046908c6118800d04710c0615a82ff814211541e842f981a2028a13ec0b704f90bc61a9836085d30cf4163807285cf13ec4ab42e5825e0112171c19703e90b8625784d1022a0f8c09142dd832e01d216dc19700950b66162806485af028405e83b4855b0b1403941c5884e0712155c41508750aa6184836e854f047410242a586820a82151c22300c50a8606c8070853f0d4c193429d8962049a14bc0e10149099627d842a84c30b1c035425f813a01d212ec5090322268c0f7423d856209f211dc197007908ce04e8044842b044c076420d85860ca2105c33f00d908261368271042224da103c347020101f603e80da83e70b3419d835500d507c600581470332012a0f3c34912c5079610d8219080d078e162806283bf043425e8322839306544a441c78326125a0dfc48f028906f61ea843a83670edc21d41b182aa08da0d7c45703d106a60c881e8834f0d24039416987a610ea0b3c20f0465041e08380a482cb24fc0a54161841e08da0aac2150426101a020c1bf07f6071a002c0410009053e17f8300829b09544a3414b881a0e22028c04100a1051620881a88257103c16e4129881e0b6a093c40f05b1048e20782d6822f10341c54115881a0e12087c40d070d043627f84f4821713fc26941098a1a1222083c4a30941040e251849c81e3128c24940e789461232070c4a308e9035626684ca81a7133426040d1899a12d2067c4cd0959))) (q (q (ReplayFast.packedGroup 6 0x19dc19683270882194410e83b7068a0dcc2f484c4843b0dec106832d064e110433b879304b209bc330821d108619c43fe83d5086e0dbc1848227109d0c9e106866d065a19ac1a9879304b22094051819d01a60c9c0fa45e9841a061c40544df90f2137c27c44d78452048a23bc47709ad0836196820d076e09b2154c13712810836154820d0bd20cb42208839094a15e22f4c20d065a096430588390bd21ea2305c79b10aa1e3a2fcc22b05f111ce18584728beb10bc4964541888215542a045658a7621ec2b944cb90f61822106c17d041a0cb42af8345056e0dcc262c2710412003426584c507e607d2252c11b094913e61e2841f088910f616182f8841b103c196825902fa13e441c856506f617d416189270fa60c8c10680c909a612d428486df087a063c03b45f5881e21ec30e45eb839e17e22c6c22b05c113e6207825909f21a2c33e868506f60b0c3e984bd075a19142108563021913e63f382590cf613e433f45358b1a075431e41238a6a12cc09145e9881e1f722b1c18d0079110615b826c85531104196817d10ae02142078259107218bc3da879b0ac60b0c28787e30ee212c43d48127068a0aa22e4c0c9008512fe18686d8888320e42af84bf010a103c19685c9068a0adc1b783090f92103c22087908b93103c3e482590acb103c3d087dd0f21157e196826c8a8309c400680570f8d12fe3f384be8a470d1441d44bf865a09b420782590a1212e433d87d3097e19fa196c55f065a0edc1dc85c90a4615043b085650c2a01343bf81370822028400381728a831504291832d0abe1e0c3f283b90c311506291855f065a10442a0887b07720edc2a0837b0822141c3054541875a14fa291c32d07720edc2e4855f0bd619842a0804d0cde10341db866104b2148a2afc32d076e20d41dc82590b9217a42af83b7077210e420785f510ce02143068137021f028428780ab129e05141f2810e8c1b183431745f58ed61a1c43486268bd309642fa88710c960cb42e4887d0bd21bcc2b9487d90e217a42fa832d076e10e4026846b019201c410e826a90e317a42fa832d076e21f43b681cf075a1ae2425c84b09ad17d6438886f065a0ee41db85e9075a17d40e7860e90e30cb41dc85e9075a17ec0e7862a8bd30cb41db85c904b217a4438864b076e20e433448718cca150c026840f10e117a619683b9076e17bc43785e8910707642a9477986221de2440c41105cd0cb6196833f095e21fe1f9803c8c230c44308487786220b9a17cc40f05f11c3620780a101561c32379c3ad0de5213642684aa8fdf1fbc0a24865845204aa430c2b706e5216e09b870c85530adc154485790721a3a41dc2b706dd20e6207885a87b30adc1ec465786120b9a24dc27f0936052a2b1c04d10c114d605584a88a63074c32b432d854205f419685310a8214d42b185650fcb104443d453986f604dc087453182fa0cb429886150ec2013433982590efe1044291c523014514c6196817d0a6219dc208861910f61e0a298c40b0a6214e41d6887b0a7f073c3634539875a073c2fb453188161984337837b0a0f20ec287432d854205f4196853f0a7205f4150832d0a7e0964298853f04b2141c42b864b0ae514de0c7801a8a0f103c29b850710e914c61508531075a20e432586f28a630a841d685308a7f151429f886f0a85192e115840f0146143c32580cf021609fc0b684ee865b05f41968865106a096443b840f04b218bc3f2877090c3103c115886090ef0214207860d10ee013405180cf039e09fc11583ad0dc521de3b583ad10d51836042840f0c1a189c11580a3039e03442fe812b02520c24160849290cb103c12c88648fcb013443843f1814202f443c432d87e205f419645bd839a062c2bf432d881e096405180cf065a16f442b804d0fc9215e207887b0ed916f6307886f0c550cb62de832d008516f60e7887710fa0eb435c85bd009a215a43ec40f10f704dc4104877881e073c1d685fb10ee17d243cc37d078a0ec243bc22b10eb0dec23143f187e205f420782590146033c34586690be608ac439c04d04fd21c605180cf0fcb089413f43f187e20cec3f3840f0fca19fa1f8c83507e121be115837b081e118a436c10b02291f9e20787c98f92143a1f8c4af07e20fac20787e68ae3042c277455f8a8a14e629c855f0ae204dc2414531839e14c2435c60d0d7a04dc0c781be884b063c0a241c1884a0702434c04d10ae0da2433c40f10cb17c4343866704560134430c0a3019e09fa417c7fb101319dc417873a8ff720243fd485f89ae136407880d110b321640a2482d83b220b242ec1cb0dbd216e18782e690b30f9c0944857819211aa42ac30d081e0b9a427c115109b248c4ab484b81a204aa424c27f025e211e0248176908b1094056830690870f1425a470f8e1e19ca420c72d107f072c360458383aa160a41dc10b094520e60e7854a89e30ac427843d5885e06741ea4835842e09aa419c68b0d261a3a418c1cb03b21b3a417c1cb0d9d20b60e585529057072c36b48298b260744322482785ce1cea193c0c9064d209633586510c6e19b433b835303f62572411c353133d20861bd899a903b0b9c32f44b586f612d240dc3490506018c16482c704e1206620984ae902f073c0ed85a29027076c2d047c38da61f0a023c06300e6084402348118e8a074c36c42a38612) (ReplayFast.packedGroup 6 0x72c22886ed0ec3032426946f38e8a17a4135840d0a12028405584b903ea0324228885b0cf9160e379872c84d718cc057c34101b210141fd806d034209ac41a800d0b06016c07e80b9015d1a4e1e0869289770d4c22884bb12a91d1630c85e90cee1f943c543d587aa1a12329c65303b21fe2329c8050ca51c6630484df0be51c3e3e0868e8de720fc33446c9865a19f2335c22b0ae219ac09546978b1a13ea349c40d08c91a1e0e987368ae310342b8445b8856248c22d4667876e17d232bc7f107d113de206865709690526286845a82130dec28d851d09a204240a4845507d205cc1d88667079d014e02984f683430d0406c8267034119ce1a8899e89b7089c26d467184b6192a335c081025e01d22e4c40f0a1212e42e484508caf096420680a501ce05cc024816f014202ac1f483af0446195c22f46678092088c12c86568cc3103443a43b38f7e0dec1d940af815e0c0a0d0c1a1011e014c07f4657855e0a4232ac2b509421f6a328c30b024708a416181228c6703640fa4627845210f22b8c5710a1d135e18584d68c2b1034410460d81b20b8a2f4c1970711049e28784b10bd2049a305c9270b2917c625c83248bd3020402545e78b0600ac07f427f82da09fa222c3c1084211122dec4530a36112a2cac2c30649160e02d80fe8b030b0c48e4451858611422bec57d03a6160a2bec58103ba18ca2bac41d08361b222b2c30b0dbd157e0e7859c8a8b02bc499454186221cc2299c5330d0a0c2c33b453386220c3c33644cb861e1b1224dc49306bb0d740e581cd0b75124e0ec81db039e16521bec37d077e0eca22ec09d00950f4e414865e81af035c0fa41a1833e068400a435d8b4a075c359427b8a1212e448e426d84b60f4a106c2c100c506ce1ea81cf03b21aa2077c48907a1011e136820d08260cf407782c700e210bc0d98046843b0c2417440ef841a0cf41638071019214cc028841304b2087425783b904f6151433385f1101e03ba13dc411067a0b1c0388413095e0ee4064853304b2117413d87710af203bc317427b8a6609ec0e783ad0aa109ee208833d058e01c420984af077220d4064825911020c2417480630102088c24980a30196033c075835d04f5124e208876b092621aa246c3b9095d11763b3856b01de1882139c13704e5110609b81350af90146028826d843a09b221bc6d703f61d0a1eac85d0e910cb64158742864f07ec4cf42a383ea0fec1cf427d839e076c2cf426f924610aa10ec20d024b104c1db8349095d0146106841304b20b1c19e853300e2032425783b9076e0874028880f0a8e19a407785f280a3087410682c7067a104c25783b90a661044028853b0ae604dc1bd850f04de063c1d6855280a308741068051024a104c19e84af07720eb42de85fe824b083410e87e5024909ce287826f929e042c0a2832d02950496208833d082612bc1db83b90c561db4026876d04b2049418c87a1056209f210ec20d067a104c25783b70881049619e82c7086d020e026821480a308342998327058e0cf403882a3091a104410e826f0aca10442658259067a0b1c03883d504e603240f080510fca1892028c4110a1e028c349810b019608543858081010601cc030830904461c641f48067026e049422e805084df08741068533064e0b1c19e807105461234208826f0ac214ec09b850f0216089c1f4426f841a0b1c19e853300e208741bd83270546123412c826f0e5a126c304426f841a0b1c19e853300e2011c10e837b064e0a8c246825904de18943b4849b826e0134113849a84df0b1c19e8071019209ba26fc1cb0bfd08761068533064e0b1c19e807105461234208862b09be0f543a885330ae61044163833d00e2032410e87a089bf1d442b980c9008e1db41b787a0891b032412c880f0be612341ea85470d16197c40786850a1e028c41981130216032c07580ed010205b4030822307d112362a3865f0192011c334868506df013405180cb04290a8e106836f091a076426f840b067a0b1c151453988160b9a26fc33d098a0f543a244c5881621da246c20d08830b1c19e8399086f018c174821104710e66205865681df028c02680cb019e03ba1b7c40b041a0b1c19e853306de150c151c37b0a1e13f4085841908560a8c08a436f864e0834163833d00e20dbc1cc843707aa195221bc40b062220721ccc40b067a143c27e810b073210dc19e82c712ca1fdc03144378cfe0f5615b85748733102c05180cb058e0cf403880c907a90dbe20580c904b2011c05180cb019e0e641b783d58e16020432b807286df193c1b785e6808f09ac009800d0632011a1ccc5ed0cc60dbe02680ef84fe03bc196c22301020182193c3b9041a0cf440c426f8822087605180cb0e16020418a8072841b083410e855f076e19cc208832d0eea09643c5826f064e15043bd80a301a60a7c06484d30d2d0c9e106821d0e1d09be106821d0f16083410e867303121f3210ec183064e0cb4220820d043a09bc1cc83d5068a0dbc1848411104d0f56392837b0822141a1ccc26f043a0e64208820d014205f405585390c310e660ec821c864f083410e832d04b20c9c397873b0e620d4c26f8735041a0cb44a581db0b620e841cc43278822252c12c81d90eee1df41a984df014614243c380d31236123430082c1108a1b3a137c20d0f8a0876106866f041a)) (q (ReplayFast.packedGroup 6 0x10b449780328f8b0c6c06e47c188760a2c0de82bc8f7f04443c78319018d1e761a1831906ed1e4e00487928f33064c0f54793802208d23c7c17f12d1193e32786a303b218d2327c1d3039e193a3bbc511002a021c025437f86fe08fc1cd4195832a07122b6c40d12b60f744cd456b81320112286c3c30a1a0e32295c55b0a5615bc205818b0ada114c27483cd078215aa3bac9a303d5135621684d48ecf1bac3ab81cb0d19141619e85048b4f03642d341a186820682333c33b0ccd0cde19e8336852710444074291852610e41484765881a114a398c13f12911a7e066869e8e3704bc08b471986321392387c13f0069155e18c855686c3044c1b04703861e0c443bd46d386a6255233dc1b30fd5132e16181288913132c244466f859e088212ec16304b919ae0b1816e8ccf0d541b446578622162a319c3e10891189e0fc81ea8b1f10ec2c780fc8c37058c0f445eb919a23dc1ad88fa8b930c4418787028b6715042f9426384c600022bec4050095132e18884ca8acb10443c944f78b960c2c2eb435d86ba13da2aac20f0a21150632681630d1d14de04580148a2306640cd801489f31894185861889ef1bf40fe86b289a31c841e2871c81c7038c07f43f588960fd43cb83530f4901060568040893b024402244938a6611340ec81cb09131594367444d886e1cec1858748886f0c3c2a043d782360dd21e9c1f903d10e7637881fd0d490d760fd81f90d410cb61a0806a863b0acc17f42d784120b5a173c1fb09750b5e1ae83d28413124c2be40f381e60a9c057414987822532079c3ad00360c24057834702920edc15b866706ee0fcc31981f501e6082414a4149927a17a40a4801b04e70c3c3fd41498bd21c64387837b015e0d1c16b814905ce063c162827285cf1a4c37742d78e1e0dec20680af068e047440482d7026e0cb4161850f0ec213dc37742d78cbe1a4432283c109f10a86211839683430364036401b927a006a093c3470875048e31681370d19042609b81350afd03d607a81d303b2190207ac61b0cb5006e173801a81af0a944a4404987820f5c4ab401b8092006c0c1842f015e0d1c1f9843b0cce06740cb840d024e202406b87c106f6042416180f50a6e17fa084c61d05421d9207ac137021208ac420401b8036012206bc6690d1e17cc338867c803706740c680af023a068400d80d7015e047409180f4803710343c586cf0f1a1ddc1bd801b0782103422984b50a360c7422241a1815e04740ce819710120684313832c83431a3c0a4c6930d21049e05780d902361272024c0af0092047409381490f360b0c0d04149824e01240a442a1826e15c20a4c0af023a189c0a4427f877a10ea0a4c40d0c3a1d942878571096204dc335867c824f012405786190ec61e2c08e877704b60dec206822701420b5c05580b704fe0fa208ec35505410126319804901ae1e2a024c5e9009218cc0578127023a0adc091814882e718c409b869082930eb407a411d815e04741a3844c824f103430c887b0ced03d63ce86d70782049c15780f4824f15541a8844509a2146a024c6330b92012406bc6270f35012631985c901ae02bc1db842f073a16cc31380488213195c27940498092187433e813704520fa426c80e702e5035e2e48633021218cc2e480d70c4e1724319867d0f3a04dc1e082290a21035e06b81098246187206bc0d7055e189c3ce83c101eb12ac24483ce81af103408480d70586049a06bc427082a035c0578347085e1e741e081490b9e012c4a481f5054a03d426081550521042605783470c4e10dc36b879d084204222e4c633015e1e2c2e482b70d261e322e4c0af068e17242f5878d06ee16cc07981f48bd71a4c3c545c9862e02ba0a4c13302910c862f8850882130f042238321021116ce1db82b70a2f082449d44f7878213da27cc5170ffd06863c585f90ee102be05781a10f4213e40cb819d0e3e19fa27cc0af03421e841c4867f039e0eb436c41a1927a17ac0ce819709f202bc2d985eb033a065c27c80af0b9213e42f582a106a2255c202834101b201b428180d506c204440d080fc8bd724f41d6863309f202bc1c485b28b930c342f545b38b6617242f5c53f0cdd16ce3688443839e19ea135c6d30f3102be2218197033a16cc057871b0d0102be49e80af0fca110c057826b0b6606742f540af84d60dec2d98443033a065c0c6840d0c7619b420e80af0fb219e2057c0af088506860d085da8d2f1a5c4ab4273881a09ca221c93d08851176211840707030dfc1c04443888609ac22e85b303b220e4398445d927a0e242d9866d10721172106c22304191d16116806088bb16cc22e86848e1b00c411a86f38026051a22ec45d04d516ce27c83110b650c961f383248b6713e4173c40d05cd134626884aa89f324f413544df89be1822152c13b02820052151c5b303a6166a135c26b0f421e0c20786f3080a0fcc201819d08a6146c15185c90f210a8e37387b501b20d04152806d06a213e422287b10f6e199c41a82a28de709ac3d08783081e028c06986330de61e42135c26b0c4a17a434281370f521c343a24761831e1084086426b888609aa379c451019207d2135c745081a09ac37986090c3a0d4c22985090a3612e430084510ec217fa379c26b0e8a17a4379819d0b921b22379c40d0e8a17a428484b904d61bcc347875b0f36) (q (ReplayFast.packedGroup 6 0x7be0c98163019a07ba046c08d05d1079e1dd81e68b57181c3a6860b0ded13c620586ab0a9e1b64188811309e21ae418a84dc87f30fe4244452d8ba616ac29683250b9900de20a83890122127420080368fa70c3c399471b861e1b1a298c1cf0a611c5623f87148ca7007c08043f1885e21021b3c25b07e108be19d843a828f004c0068146813f0c6408f871a811b0cf41b34089813e0232034c34900d201cc031822d011101a61a482c912320224117806887b30edc1ec43138fa601ca14dc653062608d414d485d82362172046c08d0029219619c874c8f330b6c0cb89490276050420a842f0da701ec043845c8c6714cc0e78488859f0b3c22e4545877e0282192c1fd0da60d4c0668324806711bc189829b010200ca227c319089d03ae162834301d513b6189829a81d711bc1898544806700cc07544e5876e135207bc2b701ed00de08d8207006e20ec01444ad81920d041b4446387820ece0b183b2882707f448d89a312aa0d443cc80c90a090fe60e9844c877f0f0427640c3868e046c07d896d0185097e20684628037104c00d830904bd0b2e111808105b10186030863305960b240a183f884bf0d2c04e825f077e139401884ac81c70154071401b806e006a2c6c12f0c2911de41a803a84e30f744ad41178456045c1ee83df08ee0452132c58d04c9019e28b806704e2015a420c415107509c600682708a7b107428044d98a7a13622d3c30909e506862d381a0904f0c5417447c7810e035a29bc09b0a6d1c66188856c8e17021443246338c6601d212fc09d04be10140394633880a018230fc09d0afa1f1a155c3b9055506e60dc81b711850a5e14b88da8b6b10343f043cb806207c21cdc84f11f9056e18a815a870f0eac1cd415b813201141c3840500ca00c42aa807306921c641e585b50572056c261861e82b70ae401881f102ba056c0a6461f8756008c0a645b58062062c0c4814689c716d42718827116116d64598901048e24121e5c199070d0efe1a5806887630efc1d883ca8a9323f447a83af11c51106220861e8a7b039c33545299206241c121890c8a4f103420787828a3f147c373859f03ba1aaa28fc51f0bb207443a8451f83aa074c2da44ff89fe147c2a481d50ab9147e0e881dd0aa513fe293852f03a614a2261c13f00890ec613a83b0852f06ec4624295852e1c2a147c22b109611ea033c29509fe0a3a002c0670009034e26180d30206147c319436b819a0b0c4d4879884ef220c29e400584ee001214dc2c506d5001614d8004903f07e4284899f13460f8431346338c66189a3eec1f70f311f6639a83c50e6d0e2e1c58600829f0d540a7452386aa148a2c1c64f0b05053e166836900fa053a31dc1f9103d036e188863a80db036c0364761856a125a044c089012e0052105c26704151d161a487448d930c543ee437f88460dfa130c33d04c1194e16287d8865710443b042898ca61b2207bc34506ed00ae0158211051208d203cc07901ee0caa08bc22b061a045a251c099055910f6205850f12b6042c1ee84a286470b0c051843d01a621041914861855e0f42347c5f5015d0e2e1c583608beb0eec2fa4681819a1142320c6410a721a3a32dc41b12b51906320868106221a3a320c6410d1d0a76207829c8c83010432081d3071e196a42ec093018d216e1dd84ae8a8b15141b54507881a0de428345578686155a42bc31906e121561a288608d2f0c3c34b46b1810a03aa32ec65d10aa1ac40ec86ee90ab072c0e7875c909f213c3dd83c50f79213e1e083c30f710c0e211830290870d2403145458a8a0dc22e0c12f093912161148328864b146c24281c3064a07aa21ac8430b82089421a4845805e06c2421c2290869210613a895286fb058c1be4801921a240c12888b480f701ec400444f86860264039840505920b2c152807486cf0d9c227467b80f203721eac67b07a920fe0ac815702a62282004c00f0012051a41dc3b7123d13d611784f48f9b0f7c14e471b86860dda12ec41104b91be6163841905d20184184822304dd0ab618a82ac8c17058c3e645db84461c6a223c40f0c150a1614285da85330a441dd894b067e0a62195c32b01b90fd6223841907e91a7620386ab03fa1bda203c1fb03f21a6a179c6f903f607e434e42eb85e60bac20348338e761574042865e90570d3414748298312061c0e2415991a20564451407f80fe036a413c24b048622ba412c085025112d620684b48a270fec289481d859a00ea40cc13f0939082e00882d101b6082a137c26f095105de14c829504460964199405980b205da407c40b08c9202e11584a8901319dc11586688b0f18dc0ea85868fa3076c3e848058622171a0e2c3f3082a071416b461f8b1619fc09985ec8883110430f81310ba11ff60ed85988ff707340e785ca8ff30e7c1d1456f8ade02143be47f78f060c2c3d04779861e1de23f8c119018d0a861d582a08fd710840fe84608fcb103449f42e186ce082a08bc2e104c903be0ac80ef022d1f8e19f806a8fbb0b1421380ad0605007e00f805a805300a402d47db89560c3c13747d988de0d0c18987d3805e018a3e6c1fd032607a2013c285004d1f1e1a580608df31be40fe86ac8f83103c22947bf8bb2164c09b857e8f1f04c4099868a870b104c1c2403382221efc3c7834305be0ddc019834305be0ddc20987c08067) (ReplayFast.packedGroup 6 0x1aac28f82710dc210c411d8406800f001c07b8063005218540978035093a1984205850913460dec4a4818d00fe199c07d817d05a610a403b40fb8d4a153434a86c3019a189a07bc063105e09ac20c87da80c7001c32c826b000e198411184ec800f03ec205800708a6143c27d810b01ee12ac07d80070052102c22984fb0d4a07740318489085505f630a895b025e0f7c02280810539001e07d80bd000d03ee07d882f0c2e213413540fb84d6001c3308067844601f2031c0290b3209c42ba400780ce102c28784fd000e018c07bc0290a3e03dc138895f0dc1018e0338029000e018c0ee8615025e011404084890052256c1b483db04e21662003c40b0052019c003850f09fa028c065809912a203ec0be81ef0a9e1b6435c851f0bf61a6c13880830dc203344af821d0da107be30a812f0ad505f620580a101561a8c28a86aa81f70264261856b0b1a147a031c6a90d461aac08b86a4800f019c014840b0122018c050800703ba127416d812f0c2a1a6c2cf84c30cd617ea07bc4bf0d8d018e35180630d55019e20580a10156193c28a826a80c71aa408b893d0d4900a60e980290e9a03dc0f7806702fa02f439b80fb04c61bec3e0851b03aa16dc13880630ea61d640fe874084c7102c0cb850f03aa042c4a485b7025e09c41c6875281f703dc03381ef068a03cc08d809101f6032401486fb0816115a0bec02902f907be014872900ce10740be81ef0e6e0c3c13241ef8052113c3e5417d883a11d43a340f783a600a4033840b01ee1bec0ea85b704e2061c3aa87ea81ef00a4033870f0f95030608a83e30251019e07a802983a600a2031c3b700cd00a6060802900c602f420e80f703de05f413181d504e61f6c3a787c10a361aea139c5b104e21734233837c84c70d1418b8415076e0adc291843b0a2e0ba4131417d805207bc07b8063032e0b6c01a812f03ea19ec0f9826709f2185428f40f78182018c04881ef062e046c10382850bd2030a060c063081605f4060874f0a3e1c3c1e087eb0ded03060318029017a05f4060841d0e72184428e833903aa1a1c1ce40c1883a1f6a05ec3490945018e031865d0d2614c203ec315058a210a031c17d00520edc03e806300cf0c5c1a282b70a46019a031c0bd083a0c54162834900c6088c060407d805224f403e80bd883a02f2060c3d50a620c4413740bd87aa1404417407d862e03da014c1d300fa00a421b82730cb2102c05080ab03aa156c2d7827107620d9c34987268053074c21b831704e602f40148603025e102c05286150206149a014c31702360d1c048820701f6007c060828512da00a416e4285862e07cc1aa828507ad01f60e9840b086e09cc32c80370a1e042c20e81d512b60c5c03e85af04e20c3c1d8436790161cfc1b3874a87631ccc2d587d9096901f619d835500fa0cec0f98355106a0dc440182da817b074c1398459083a102c4ad84530a1e02840ea84e90a36042c05e85af04e21c3c0c387310ab6063435d837b0cc22494169872507621cd22d7c51f0b62202c2d7460386760d5401a807c8ab71ce43a7880b0e5509ce2c18459083a14c4139860288b310dc27682230cb21984298443783a607be22c844d0c7e10dc22c83110ab6181420580a507aa040c04c8951104e07ba21bc1d308b224f421b463f83a618fc22c844d0612026426182d90446198428f46878e1e16c231fc45906220f5230bc3d5061a20ba07bc11b01ed12061e084808c230efc39c420d86f604541068076833f067c33d81f48c07089c13744f589ea012a155c42d06760aaa2e4c5c9046517de288894889d71ecc27587ac8b571c9412d872e86fb180c39c873506fa1bc2293c23b0b5507be39e81ef0de913d620284f489f3065c31f43198632217208bc30d022d12a6205852685930b243a243db87b61f320ecc1d90ecd118e27c830f0c210e161dc838484e305e413843d98846100c231851084e30654138818b0f3209c41d085f7089e0f6429c840b014202ac18786170e3612a435a4617881614244d187068bef17dc1fcc3f90a7117de04c8423062a0b1441382d90ad6012c0a085db8aaa2622278c2290d6912a634b822709521b2a1d9c229044e1bfa138c19504e20e3c138815b076613c22e4c5db0c3d09c61d9840b0f3209c420c850912b6268c18785c889e31e642058509134610642e4850109e109c61d9831501320b6432c8045044604bc4a0827106221e7a2e4c6170d9913c631187a70dba182c388427184e2102c4cd8806876706541d94463847e0e7a1d9c4f10a720e3c32c8799061e10641d9871b0d2a17dc36586a503f2118a1d9c68708320f042e481d30de2180c1ce83b28b93074c3e944f18f3213c420584530a3614e42e484890e06106435644f1862a24f40ad8099008a0b64097822312822044278831108b1022604482a5008913d60cc808909ea1442383c1d30b991aee34e8864801f144400740d783aa035a356c1fd0671035e40b8642801f1ddc00780d68cb3026423746178f12185c30587068c7f1f1c16d45f982820ff220dc6dd061a1b321b4c3df083a106c2ba86bb0bf21b820ecc1d9039e19620ecc6ad03b218fa03ec2cd06d201ac03e88350609181e04d8141027614da04dc949008a026c28845378a2214dc02545cd8c061bc4305873685d3003402b414b87c6052a075c35501d5))))) (q (q (q (ReplayFast.packedGroup 6 0xc0448007002a1964254835d002e1964254850f0962042c003835d068a00c4097861504e6082c18b814e806312a402289490102063401880b88113000c044869d002a19642548007002d02561ae830f010d022600a865900061034003850f0962042c1ae81ad08f2103402289490102063406080b8810f0e740fc81fb0d29013e4a081d3035900c611480c0805f103c42880f70efd005e38b86e70f6a064c05f4015805e050409d812f0006022404a835d002a005c1058776802f12a400b401580060224017812f012a0d74254850f021600c40a0813b002a1dda018c4a90062013c3da4031835a0e341f487b8802b00541d0837e802b000c01780890952050409d812f012a0d7400e816102da012c0438015002f005c30a803082db12a4287810b06ba06340cd81ab0171058611882b9122623a4470821d035a06bc07b4095800602241fc402f805e25240cc818d008a0254043808100060224254816106ba02e40b68015002e02fc24280a508c6122418581030c161c4a0b6c23100be06bc46988bd11d605b446f41af844a08a43b641ad844e08a43b141ab802a005c255803082db05b4231416180060fe2031c47f0f6900be1848949033206340228095010e0204001808909520e641ae802f00c502fe38b81af0c5502e60b0861880c702240018045129210141cc835d095202ec0c680810462029408180630172032405f82bb048d02fe1768476817307ac3898559052a1bf2031c9490006011405d808900c610041cc835d046212a428784b108a6146c1848081082a0d3c00b81bd048e09a405c83a10a9102e61fa83c5017d018e04480450102021c04a894903320e64001835d061206342548063005f00541398031005e1f240b04063808a02e405d83091292066404a808104620ae412382ed00c608fc3bb406385720e8c2f5806281130264025819b07f610142b581410276022403683150bb609c2036c2c9067a179403641618f1606bc384415b800e0d720a3c42d045d04b634e82f30fca0de408a852104520ecc35a81f70e4903e6206899a81bb03740fa401584160052031c77d0ed21e8403187a4817f1e5c2348786803b18c43de87230dde11fc3c640038006008c0018045004205fc01f400380060a9c00e8189003a000c08c815b01220a1440c80bf074a0eac17a82648137026c09e81430a6d00b62608291077900760c18003071200740bf82bf03560f2c20182dd05420902004c62900121b9200ec49d0005003e3bf82250ed500263c087150f65000e1c7818300120074004840100962524016842d001e0004108894b057e000a00ec3ab003900260ca8008809f10c43d840318ae61e4438b84710dcd006610284f6802f1bb43e781ee8013060c00b8263057e0024022804b01f2100c0cd80190522085c19a82a505410026131815b002e0afc0048335006203e40168161052100c60bf83a9129220fc00c82bf04a6051a004c01702b6098c20a8423047e0afc01882d301f200b40d5800903620a62004c1ab005a03e415f8415001206ec22e8291059a252a018c0170846056c20a80311292211409d814102ba086c12a4031802e08fc2fc8510802f060c096817f0752005c02780310359051e29c8146809f005c0ad812d02fe0ea40278237035908161878804828f178c2e585d70bb2213c32a404f82f6051a00bc12d02fe098c01a8045129210141fd8095016614441058351075220fc15f8017109e013c110841909921e8a00bc909002e22da0d6c2bf09c504b6131812d076e13541028357035904b6211817f05be0944025802d05d604b41c3425182fe0942139c2730dd90bae20a81ab0da50b7e128894884c705fc131421b882a0bac10d8776816702cc18342d392920254288426385be060c0ad82d304c605ec12042638462098a169c3a9107e0b4a16fc18308460b7c025840305d30eac1cb42df82b6060c15c83ab04620b4c41f802d0356021c16e8183057210540a6838105d50b761d584e285a70ae41188435051e2402059c0b305f909d611f851284a30eac2894241828e09020d6c80d009610141fd81ac82cf108c1c0839e803300642aa414d829a059c12a424785a609d4123825111e10b4e47488a50496239a131c3a704c50956400825384aa094c12788b284ab22bc12a8900851f0a3c15882b50b850a3e2ea82b30b7d045e04e8116850b02443f8427986960d341184275914e090c45442738f6a15e4390879b081a11c2138c57d00c9099611882638572138a116c4f10d71088629685a0843b1e2c112877083df15e43c5872106d61e6a0ddc6f3046d03d60dd88c6805f186407a862a803300bc0188044802f092c48840038006005c121801882fb0b7c08bc22d09e903ee201822081ef1c140b1861281eb08a442584aa8107058c30c407785621dca031c379051d00a613a8279117d001e003802900c601dc35781dd0b42113c07a407780ee00a400386af0db6018c05e86cb061a07742d082710cb61ba203bc00700521af403f85510db61abc20586e3022e1b2c031809900ee17f41628315104e019436a8223014a2504070812f01060b7434f40778d7a1b6c08b86cb0132130c03b407f8052001c03f80630cb203d641c86ca80ff00a400386db127a1b2c18686e300c617042b6407783ba1682031c0f5000f03dc014840b000e) (ReplayFast.packedGroup 6 0x140436540cf891214e2062c02d0a720c24105833f029d022e0c1800680f7103409b8920809f0b040d3402d800e000c03d804f018a073c016812f0e321ada03dc0c50c9e01ec02780c5039e1afc016812f0eca13a4067808b07ca03e2067c861013d022e0e7802d025e102c04581be80f703140c5807a809f031432780c5071e18d420e802d025e1904027845a818b00b40978996818308ac094402d808200b205fc31b04d1022e2a580850d6900b6003808b011200b405f81c903b619940628688817f02240e4808b005a06241d681db0cca150c2f7804d0816192405280e702e2058c320402d805a022c1c784c50ba1022e1c780890392022c0ed80bf009e14e205fc0c1071e02240e4808b03b602fc34180c588160c72060c311087902fe262802d0116076c04481c9071e062422086150c81022e262838f005a022c20585d5051e0bfa045c18901120e3c01681c9098a110430a85d280f701ec0ed81cf0b2d0226016838f000601e429c4083810200a2016c08b0832256c1888309071e020c01680090cfe073c04486d881170e3c041802d001214e4188867f039e022c36c408983820222041c1850a720c4404181cf071e02fc02086b6817f102c229850f09d2042c1c7818b0106136c31184810c41020e0c58539062200241c7840b0146033c0a881ff0cc614ac2f68683009a198c1138082805b02fc1c7802c817f0e3c29c840b0142028c06880c101560e3c29c80bf02a207fc0628311015614543bd40c5861a08ac23d852b07c62092060c30f06221d7a016c02d0a7102fe1c780090a6614e205dc27d0a6901ee03d8584817304dc4cb401b87e2006a059c34d01c502b619e86f8812b0f0440740898d92022441a808c811710cc19e8089858a0c5421380ad12f5021e3fe863681070acc140407381ae01ca03fc7d10abe162a03cc07f03b6073c03c407f8cae075406d407b83aa18d203cc3110b3901ce2d181cf0b21018e33a86830a7a190a02fc3110db9015e1888682809f0c443314037862219e2018c641039e0c4436d4029862a0b6200ac1d10dd5004e3be822b0ed10046206816480130654004400f86f20e4a006c22b0fc100260098009006e00340cb8389002500360068013000601fc1ae8030801b004c20a800d085e065c01a82db0c0e050404582ce801b004c1c484230012004c202800d03e60d5430382170fd1003604883170185002600985e90026181c00481870006004c006807f06ba003c111820f0426004400a84a9009e020c47e401584f20274039817d0096179c0c680c900be23f2007c00300fe187c1ae804f00f20dfc014807a801b00240018013082a0e84006881900fe00541a6800f0446045c108820f0952013c000816900c6015c041c4d100f61f8431687b908fe1baa007c009002a0edc009834d1032000c03f800d0742105430f804f00f201ec114886302d220ac10b88e7001e0e4446c407b8f160f143c3407991de23941148082802b004c0048819000601fc00683a1082a0054108820f046209e4000809d046605a402585e702be0634064805700bf017c3d883c50f69017e26885c90eea133a02bc8f311f2092c456401580fe187c254804f035a1f84007c6610f710036001815a8013000c009800f001a05e403c805f0446045c02b801511fa114c28d80870011017e009800d00be0222004c07b00110226001807f0061021e2e0894081071e2c041870880f70f043a684eb0dc501e600683a280bf000c009869d001a187c043822900af1a7420687e105e500462898388801b08fc006801102cd003e03d805f041e01e4009861f00ae022447688fd0a92003c11487848113000c096407b847e017a03cc05f047e0e8a02fc01300be000403c841500f501e602f801300f20e2203dc27904620274261827e80f3101407d405f8026084410f800300fe0d7415c805f109e23cc47c824311dd018e0af849c80bf0e5421187f880af085c303404f8e2e1b9c31580630f0500be050832905f202ac16a4029845223b200ac40d005d004e00a8197085e105427c801303ca086402b80290022037419f82f700d500b63bc87f68027015c00a84f90022065c04a80150bf20b6c27c8057005202044a8870f000600b41fb84170cde12a41118013017602c41828351009e1224193844c809f001c19480888027000c2fc80150e1e13e4014802d05b6004c03d80570022065c02f80dd067e01ac17d804e80bf015c00a84f90bf21c3c014802d05b6004c03d8011032e0bbc3f180dc80af00a400a84f90022065c13380dc805b0b6c009807b032e10bc20a8155016607d403c843b00ae0edc15f802c805300a400a84f90022017c10b8197012b07cc06e405f830200544a8823100520b6c04a870f082a017c15e80458a520114480824911fd017e21780bb09c60ef41b64029830200a2027c121018901161278245120900a615c801509f2004c0cb804512a21c3c2fc805f006a04bc16d842f0006025411880b9029a02c40148489089a013c0e987f6805308c4294890d1206237419a802901ea08b205cc0bb0436138a04ac045074502263be85670e760e2c36740458f32005200bc3c10f19005600a8187002a1cc400185f9027e15ac2618081002e001c1ec803187460e6a00bc69d06ba021c04a8229025612cc06880ab0a0610ac1ee8114802b)) (q (ReplayFast.packedGroup 6 0xb0c26b86ec83530c5c0b08315034f026c0a8802d0d1619dc0a0c6510c8101fe020807f0dbd026e0d381d50136000c0a041a780821b5c020809b03b6000c31c409b8082069c35381dd0135069e0ea81d10e8505be0c2816e834b01040ed81cf0b35066e15a8364833300b42d24095812a164a0b7c5cf028301040a086d682ab0104350864d039a16b207cc04101f101ce09d815500e501363348547009a17ca090c40d01490276004813a8057012c07583bb09da027401582830a2d0276025800103cd012e025809902f203d2032c20f0471012e23782c5062a209c0148121018e0094032820f06ae0bf43fa83fb009602cc04e8507021f043c0b7868a824311bc49e8120832b06240c283aa82fb00540208037013905961a985bc81ef059407b859082cb178c0b280030b7105de02082768137075c04d4171808213fa0b7c0410f8503de02087d4805b00b407b416d8082126a09dc13b0d2105a6020828882cf010424940738bc601cc2dc816580822452039c00300e6178a0abc8ab02ae236a0b1c04107a9058634281610cfd01fe020807e82c3010401b83d482bf1044051415580820734377414f8eba04cc0d180090136178a0a6c041029a191c0aa814f0b51053634c814d02ab1a640048647039e1c4a0a7c0030dea074434c414d839a16a2018c0310bfd05261d78640820f01042f081070c8105060e6867c827f0d0c42b40f981f21712083c1cd0dd9039e08a864481c7010437640b38082160a04dc1d1003501b6216833f076e21fc21d403181c61b9a00dc0410dce010432281490bfe006c3508035025e050200dc0030082103400d86ef01420efc376401b80821acc00d855303c2103401886c10a12268c04d86cf013215ac0258143080a06340cd85110c4e01b406686d6813708ac09f403183c201041ae86b30036154c20a80310dbe0aac073883a8063103408981068037103402080910712026c16d840503361a8400d80b3069a0154018826701fe1acc19680c906a2207a00dc0410d82006c37641498082038c0a0c6150dd904fe20689410146097c09780d108f901ce020807282771a24091c1230267010432e40db8efa010436281cf03aa19b400485c681771a1406d85d6805b010401680ba82470104016407b87be208a00ac07b0082076400a80090bb9005603d80150ead01ee03d80030d1a010409186ea825b10841a981488247061409940cf884207f4411407b80821bac03d8577071e1e940678123025a1dbc092871d02761a3420883250a12104c3cb413b819e048c096876f024a1c741c787a500f615dc02086eb09ca0c943cb412d825a1ec41c787a505621044113862d00f6125c2bb40cf819e04b2091c7bb0f621a4c3dc40cf8f6201ec06780410dd6063c0d18787081e048c0df4033819600ca099c1cd0bb901ee153862d0f7202bc38e812d00f61ec207dc42101f500560208014825b000c346412b8452132a08cc0410a3d045e020882e822b154c04286ce821f0104135410b83720a5a084c6ef005a1b92053c7bf014e1e3c08485f2814f17643c7862a801f0f0c210891b014e1d040db800e81f7182c0fe849881f319a40e686c081ef010410440f580820b5a077c5bb03f216b2054c041006e001a04ec04103b101861bd891d10da12f200dc86f0d9e006c2ff834b013a018411182e506f6004200dc0e300361b3c27784cf097202a407786d70b020ed406482e30d41006e00485a500361464270401b82d603bc36b83b50d261a84377842f003602ba077c60d0d4203bc00186b281df03bc0b186ec81df07e407a80ef0dcd03d624389a3035207a4322818d071103be071816e81cf25d436b80cd1029038e09b81330c8a00242d240dd826e13641f440db839a1b7a06bc3c10c81034e0fc83530d02033406940ad815a15e2067c787010a15da062c13500a502b6042878a812b02142e5408d8c32021429d407b82c601ea043c1350c2901e6185822909420ad425380ef04ad00be206802e801b10340064065834e08d4032407786f201da033c22900cd01de09b80f880cf103428784b1014202ac08a83e308e5018e48980770f55017e08a83dd133d015e09b8053881a043a024c3430236024c3298318806f000c01640318012024408c849d00620e940f8402d806e24f40164037806e0a9c01640378c6614e2018c08f00a500b6003800300be00b401b812500c600c40e78641071e025402b403780c600c4024838f03fe073c0ea840d006d018e01881cf0c82017c20c8067005900c61c7802d00be0d2420c840d0a1e14244ad810b0612036c018840d0c2a06941064037806e0c4429584710c8d017e02f80630006073c20c80ad010d018e001805f0832021c3ed808c80bf002429c838f0c6501260038003005a017c031817f071e049403980790091019e033826e80c7018c0c1800300e6021c1c7807f061a01260248641039e0232043c087039e161a056c7db0c810236409864080c700240c5808d00c6073c29980090c820124004864108321f6c33a408d805a0cfc045c3550ad1017e003800300bd018e20c840d0a72028420d83bf01ad017e045802d067e031402f81cf0c82018c16380ad05c214e418483371036015c143802b02ed018e0e786410d26018a02fc08b019e14e4184808d066e017c12c822306220ccc36d40d78db6) (ReplayFast.packedGroup 6 0x56003801481df001c0774179800e16ca046c007011905d6003857a82e7001c4044013800e004a031c00700c50076003801c82df001c419416d800e15020b4c0070a490596003874882bf001c3ae415d800e1d8a0acc0070d81055e003860e82ab001c3344153800e1cb20a8c0070ee5052e00387688293001c2974147800e15820a1c0070cbd0506003864c827b001c3224135800e19da099c0070eb5049e00386ec824b001c3594123800e1b3a08ec0070bad046e00386188233001c3124115800e1822087c0070dbd042e00387008213001c3504107800e1c22080c0070bfd03f600386ee81f3001c2ae40f7800e16b2079c0070b8903c600385f281c7001c2bf40d7800e151a063c0070b75031600385a48187001c2f040c1800e154a05ac0070b9502b6003878c8003001c0618001030a041a000c00700821bb406180b50e4218bc320808b026e00040568579082211c401fc03f00b902b60038579032210443d480a50a1203c402081450dda02b419280c48003001c00080e3036a0302000c0070186000432040c1800e1bb421080b50182030c32084110e42267c22b8351095a1f3a05ac007016a0e3c3d440b58082001c05a8007018e0d6405780ad000e1bb40c784110c5e143c4a780d6818f001c376818f08220d6405785790c5e07342f080a501e2062c3de80c70102035e0a281370115031e00383150052137411187610ee102d605a86408187001c05ac0090042178204ec007090a022a049c463045204dc42c408f81ae04ea003c041000d021e1a480b480d701ac02e4077813a03da02dc6ef0dda09b43604037854e00040bc816c804f010426f40018002022c18b81a3003f009c08d8207018e03cc00f4027804e047402e4027854e024c08b8081081a143c258812a80030c5c08d834706ee0dc402d800b006e01dc06180270001016e08d834706aa021c061828d011e016a062c41300b9022e062808b0d150316062875100821b9c0e6817f0bb103ae1db80368117002404540e986a6208c28483df0be10396208850881bf0c540f140c583fe0464004810e81831bb40fe87208017002c0a340bd80161a3a05ac00b10b5022600585f480ff002c41d40778016163a039c00b024d01a6005848c806f002c21d4033867e0172003c0070a7200cc034803700e60c44075871e80d300cc29c803f00d100ce01b803300e614e4187853e8067002c01b808900ee047c3ce834900fe01cc276828b095e073c02e854f0d36057c066803280ef022401b805d000601dc03f8073016a1c7c0e78175021102d6092803700ba073c2fd854f0d36033412e86e28113022403fc93d0a720a9c0344077800601fa039c003006e18f420e895b06220e3c0b0405d80ba01040398077006e1b4203bc0770012010401b844280ef00840d280030b11017602e807702de05a203bc05d0cfa01dc3c840a9801610bc41d407380e605a2053c22b0296030203bc61d026e18543cd407380e60176004805c80e7000c020800900420a8a02ec0210b9d005e0918172801f005c3c5400b801e002c1f783eb02fe060c174400f838a06040e2804107e61054007807302ba00f4003835d00ba20dc4298031039616ca039c00b07de0fac1cb400f82f20712005c00b074602a420a80a7002a002c007813307862272007c073082a0614007813b00ee18c2007c041078614341e68031001e139a039c021008210540398199001e0f0c4bf40a9814e002c3db80150786102423240a78016227420a80a7015205f43d640a981520f043d740a9882a05f2053c3c5015211b2005c829082a02d40c5800b074e20f4016c02d014d02d60c081c4813707e41a980a51252208c0b2810307c205240f44069861e01a2045c0210bb1021e07e87df020101fe0c2802c80f300842d88009022d01a618880da80bb1d741ae86fd0c120f1c3ad403f8676022a01cc0230bee04f43bb402382860ff2010c08702a20eac03c802102a606dc46a802302ad008601f817b004200e40a881590016000c01fc021007201e40ea81d100d201040ab865f04760d72010c151004203d403c810b0042228c03c81d5008202c416d835d11b500860018151114625dc45d807900d201740ea8983007e01fc01088cb099a23040748546810f021c001808702a2026c04c856b017a012c3868028813701e40ea81d10ea21cec3f3875a810f01e403481d503a2197c0c480690c8201e40ea868b05260544053882080ff20fc03c80b5021501e603c8151008201a4016864480f301040d18003000e006a034c1db039a010437380870dd9017603c81cd03aa01742a3893d054e058433b809b02821a2a02ec1a900f207540e6809b02a2039402e807f09ba01a41c78161033e0c940aa407f871e01e40e681a702c101761c7815100f2075407c81cd02c20ac404d80e506a601fc026805d018a0d5c3f640c586a6037c1b1407f856207540e68151031204ec096810680f306a40a881ad00fe0544020802d0dce006c09a80c5021201e436781ab05962502062c0410dce006c0628553127a1b3c0c48229055217fa062c01b00821b9c09a80e5018a020421f8114818b006c02080c50dcd06b60a8802d0082006c15386e7026a06b423780e7035506b604081ab805a006c02080530dcd06a60a881a9039a0c5c03f81db0136010437383150d9e))) (q (q (ReplayFast.packedGroup 6 0x88c482824d116602c418185b50029003600680bf062a24144868045049a084411a802511650036045890b00e2025c0018099006a128c03a82750019025e48588d70116010404b8183009605fc04f80d70001025e12d800080e30c5405b893d11ae022c21c807105b2240404c8097044e01640c14071927a0a6c3c987c511920c7c038890e8157050c0568673009d01be0808131018901ae0a28021031e031200bc08b002e04ec21280fc80a30144078401f801603c428489a300d6022c0268347003e0504000816d0ce2192c0f6825900dd017e04580a10156017a035c06b009e07e400f81408177032406c87dd0281016e0bb80f88027004c1a58347017602f40668565022e016c0b140cd80260d340594013869a002409980bb068e0d2c05e801301a600240fc80cc81a701e40b2840f019e142c0924013817a02ec057834b069a042c083840f01f6004a066c013081e030a009c99f07be004a05ec34701760d4c05e8009024d02f61a380bd0175004e4958000801b0054009801501b60434069800d0199034e08680db001200840a480f3018e0d241a280b501a60472066c40d001200840778149016a03341a180e902390436004809b018600cc0048133001a005206dc0090349004e05d834d068e0d2c06d80130b69036e06d80fb8a16056a06dc41f081a208a05ec35302c500ae0d1802a815f00f400f80ae816f0b1418985de803f17a4045803d062e007a056c13d03f6050a030c30b0269016e0b38322807b00f4030805a81130cac0ac4061832e00dc005405b80b60364021405b8086016c0648089127a022c0a5801301b60b0c030800080b70434064808b081a010405b800b00020dec05e800106a6016c210818f015a09b4222851b038624f42ca815c815b054412d81df058624f405640b780820434064808906a6000402d81110a36070c2ca80fb016d04461a98601088a000c0af410d81920624044810d0296054c0d781fb097602da086c08b081a000449380fb84b60a7c2c0893d01b503b60cf815281af05440a5812d02b102de49e815c80df032403740958452022a03bc095029101ae1c78142809b013c0a1804d068a15a2026c00b00d601340aa804f02860abc24a855700ed01ae0278143001601ac05b83450f2901460478050816f155c026815501e2035c09a8225023e0dd41b98309010e13cc25984b7016e038443980ed063e22e424588ce80d7002c07880d7022201ac0aa808b01f60dcc1ba808706860c2409a817309e612cc05b887304b6190207dc08b001601ac0268155055e089c24a407782aa089409a406b82220d1442a8373055e028422a83d10275013e03b800b0a1e12c4027808b00d601340aa8111027e089c09a8495055e0dcc1ba85a7010d01de027808b001603c4035815501ae048405080b701c21d9428d804d01da0324020813d0c02089c4398259063e021c037406b809e01ac09d88550222022c3b2849f008204f40fd820280d70f24284891b011e1ffc0da404f83fe035c0b0811301f60504086817d08a6142414a84c709720204010818100ee01ac1a982f108a20c84184804f026901ae019804700f601aa0bec0d702c2002c078836f02a90436064810d02fa00cc0c6c07b00b905f60be816083030c040b0417d88a6146c1a981798c0206d2086c00b01ae05840898453014202dc26380c902aa013408682b1127104360b0807b0076096411e40fb801607840528103008204f40bc891680e30c6c1ab405d80e20172037c06f00b900ee01d805c81b3036402e40cb85a2017205dc34100b9026e19e805c810f0cec02e407b859a0172039c4110a1d00ae02080ba8017021c09d800b02820004015805d052614244d180a1016e114c28d808b06f601ec03982930a1e04340c981b480f7021c09d8189028607e406583b901160f7c1f3844903d60f4c1a880c9075e0ffc282815502e621240be402b810e04ec0c48293014202ac0a181f90056058403d809a8057021c09d8189011600ac25581348197021c09d818902860a4c04580cb00ba03ec0a0800103f2114c2848461096a146c4d183e108960c7c31340fb810e002c09d40cb8002021c09d818902860a4c045800b028207e42298509096a118428d89a304b2112c1f08351030207aa043c00105261512039c421036901b6222813c80a300040a080fb0369002e000807303120a4c04580a30196114c28d850f01ae0dec0a183b9008600f4064818d033a04f421081fb0c0204341a88051010e0174130806d001605f40b0812f108e0852043c42f10460b0c0b08385026901ce0c48143077210bc0398161010e04d40db81a100ba010c01e80c9033a0b9c09e41b7885e0ee40398047065e010a0dac041027906c602b808a835f01040ac41ad891e05540c781a68357063c0d4c4110a1e253c0d3c145026e022a0bbc1cb02ed069601080f6833f072c0ac41998cc200020c8c02701e1061641680f88307055409b81568303032440e417f8312012a0bec08b016615c408b4133804203ca093c0210239030e01080b4810f021c0ff804a800301040938001026600840e580c300121902003c0070add016e003805a801f001c0074037800e00da013c007004d022e003808a809b001c02640e7800e039a04ac007012900c60038030829f001c0a7401b800e006a05dc0070175) (ReplayFast.packedGroup 5 0x103405180d5014a0384005802500520d840898351004e045a014c40d0a1e12c43858078804f011c35880c9007500961858116802f021c0344015808208ec00a80c901160004002842f0016003400b807f03660d4c2238116802f0dec206850f002e0b0c08b401784f6022200ac00d007a022c17184d30016103428784b1002a04ac08b4005801a01040a7808b0002103401e816b0142143c0528455129e12c407083c1096a08ec0058185002e158c04281450272009402180c90d6211ac082820102d200141e74025881a11841ef87f2802f20c403c4015804a039a003c0af000d004600480c2800f001c00b80a90116010400a81a3001a009c076802901ce048c018822b006a0f940084029831e072c0d1811502de01e409b8034804f0e3c00bc007008200540068017004e00a4045802b007e02e408d403f8456120c09b808d0662046201ac22b028a217c24880d1014d00ae0d18411006a06b40ab4029802a00342178041000e005c01380eb006600a40c5802b0ff60b0c185829c8053068c0e6818b00ed009e0d180e700e6253c0c58028802f003400a81a30082005c07381230822022c01880a30a1e03444a780930fdd005e00a81a3001a005c012c1cb02dd005e00a802703560052003c007002a0104006817503461044287894f002d001e0208015000e009c00680150346001c01280e7036100a6037806a804b10440d1850f129e00340c781cb02de069a003c025000e00a2012c007002a003408d8101031e1084022803f0049011608d82c30822028c287892501a2253c26581450706022a003c007000100d60ae8085028d001e00a800d071e001c1e0841108a613a43eb40298ac606a400a402588c6027200ac23b004a00540c5800d026a022c01683ec802b00a400681350aca028c06a803502c20114185801506bd01162b280a108aa04ec1ad808f079d00d600685650276009401f803506a2013201ac5650a12246c09a8035088d00a6012838f005100d606484d300da0002014c161001a159405180d50276066c0068060804b00342b28143009e0d4409a87c10a3605e2006c00d025e022c30a8000802b058415a813a801b022c0cc8015001a088c276807d00c500562b58035002900360068099004a00a2006c035001a011415c801582fe022c00a8223044e05540ab808300ad0116045840d00820e3c0258045027a108402480aa808b012c2768223011600dc20680b3004e125c02d400d801a00d6012807c801b003401280290102026401a8195009500d60458035044e066201ac18300a60552012c223002b0664045400d81160b14006809b062a0ab406f890d00ca)) (q (ReplayFast.packedGroup 4 0x117a000c3390001005e0108019002e062c00240198032001400b8189002602d4045802d012a00ba00cc005071e006200bc017002b00540034017800a05ec020801c8027000c0024009871e00160028009029d0046033808a801300041e08009081e1192004c011022d00160048565004a006c002816108a6142428d89a3003e004c0578141008204f406786010176005a00fc565009e0d440bc40058012001400f80230322009c045401f8012061c07a401b8012045c01280230012159400d8029028207e400f8155056e05040fc805f06a21294027401f803e0d4402f40298016001a013c0dd0001006e0128005004600242b281f9006e039405189a301a218ec064801b0252132c16083df010e19cc02e4005804a072c0208109000a001a012c08b0012050c01180f51282022c09b81870229008e04a8009022d006e042805a802f0d440c6400980120084063801701c602d420781a3003607ec05281030046001c07b40238326186c00040178012008405a840f0346006c06381fb084200141dc803901ee022c00b802302e2267c0e3847106a2032401980cb00b9008e1a68055012203fc06481c6802f002401180f304562504097849d00b100560bd80058476005403d8005002a005c0068163007a002c01280f903960eb406040258116) (q (ReplayFast.packedGroup 1 0x140008003001500060008015001205340088106800300141c78411001e0104229851b002e043c21081fd0001003e0458411002e0f2415a8067001e) (ReplayFast.packedGroup 0 0x1a004c00080170792000c00380508007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17770 : (runProg 6 (evenMask 217) (s17770,get4 s17770 0) p17770).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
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
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h87 h88 h94 h100 h107 h114 h117 h124 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u85 := (R u88 (R u87 (R u71 Z1158 71) 87) 88)
  have u83 := (R u88 (R u87 (R u71 Z1161 71) 87) 88)
  have u95 := (R u88 (R u87 (R u71 Z1163 71) 87) 88)
  have u119 := (R u88 (R u87 (R u71 Z1165 71) 87) 88)
  have u24 := (R u88 Z1182 88)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17770 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6188 u85 85),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u28 Z1612 28),(R u121 Z2960 121),(R Z5231 u117 117)⟩,⟨⟨Z440,Z6640,Z440,Z440⟩,(R (R Z1950 u46 46) u54 54),Z3521,(R Z5399 u117 117)⟩,⟨⟨(R Z704 u94 94),(R Z7810 u52 52),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u107 Z2238 107),Z3862,(R Z5540 u124 124)⟩,⟨(R u88 (R u87 Z1215 87) 88),(R u121 Z2548 121),Z5073,(R Z5776 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6292 u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1706,(R u63 (R u57 Z3031 57) 63),(R Z5294 u117 117)⟩,⟨⟨Z493,(R Z6804 u52 52),Z493,Z493⟩,(R u7 Z1987 7),Z3619,(R Z5429 u124 124)⟩,⟨(R (R Z808 u72 72) u79 79),Z2313,Z4313,(R (R Z5582 u117 117) u124 124)⟩,⟨(R u121 Z1280 121),Z2699,(R Z5098 u117 117),(R (R Z5841 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6416 u83 83) u95 95),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u63 Z3230 63),(R Z5323 u117 117)⟩,⟨⟨(R u76 Z594 76),(R (R Z7105 u52 52) u83 83),(R u76 Z594 76),(R u76 Z594 76)⟩,Z2083,Z3739,(R Z5462 u124 124)⟩,⟨Z904,(R u126 Z2384 126),Z4942,(R Z5628 u117 117)⟩,⟨(R (R (R Z1389 u83 83) u92 92) u95 95),(R u63 Z2827 63),(R Z5142 u114 114),Z5898⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z6492 u85 85) u119 119),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1893,Z3384,Z5363⟩,⟨⟨(R Z650 u69 69),(R (R Z7655 u85 85) u95 95),(R Z650 u69 69),(R Z650 u69 69)⟩,Z2183,Z3805,(R Z5494 u114 114)⟩,⟨(R u88 Z1015 88),(R (R Z2477 u46 46) u64 64),(R Z5010 u124 124),(R Z5713 u117 117)⟩,⟨Z1447,(R u57 Z2941 57),(R (R Z5188 u117 117) u124 124),Z6044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6216,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z1672 1),Z2965,(R Z5245 u124 124)⟩,⟨⟨(R u76 Z470 76),Z6656,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1957,Z3528,(R Z5405 u114 114)⟩,⟨⟨(R u7 Z719 7),(R (R Z7832 u52 52) u119 119),(R u7 Z719 7),(R u7 Z719 7)⟩,Z2242,Z3873,(R Z5549 u124 124)⟩,⟨(R u88 Z1223 88),(R Z2585 u54 54),Z5080,(R Z5783 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6324,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u36 Z1726 36),(R u28 Z3081 28),(R Z5300 u114 114)⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z6851 u95 95),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,(R u7 Z1995 7),Z3663,Z5436⟩,⟨(R u1 Z828 1),(R (R Z2320 u46 46) u61 61),Z4908,(R Z5604 u117 117)⟩,⟨(R Z1313 u30 30),(R (R Z2717 u100 100) u124 124),Z5108,(R (R Z5848 u117 117) u124 124)⟩⟩,⟨⟨⟨Z247,(R Z6436 u83 83),Z247,Z247⟩,(R u36 Z1823 36),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z5334 u114 114)⟩,⟨⟨Z599,(R Z7390 u52 52),Z599,Z599⟩,(R u121 Z2117 121),Z3760,Z5468⟩,⟨(R Z916 u114 114),(R u126 Z2391 126),Z4953,(R Z5636 u124 124)⟩,⟨(R (R Z1393 u83 83) u95 95),Z2878,(R Z5151 u114 114),Z5968⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6584 u95 95),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1919 u69 69) u103 103),Z3425,(R Z5371 u124 124)⟩,⟨⟨Z663,(R Z7771 u95 95),Z663,Z663⟩,Z2188,Z3827,(R Z5499 u117 117)⟩,⟨(R Z1049 u23 23),Z2487,(R Z5032 u117 117),(R Z5736 u124 124)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R u57 Z2948 57) u61 61),Z5197,Z6080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6244 u83 83),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z1692 65),(R u62 (R u57 Z2972 57) 62),Z5270⟩,⟨⟨(R u76 Z478 76),(R Z6672 u119 119),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1972,Z3569,(R Z5415 u124 124)⟩,⟨⟨Z758,(R (R Z7848 u52 52) u119 119),Z758,Z758⟩,(R u36 Z2259 36),Z3877,Z5569⟩,⟨(R u57 Z1242 57),Z2632,Z5085,(R (R Z5826 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6348 u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1759 u100 100) u114 114),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z5310 u124 124)⟩,⟨⟨(R u76 Z574 76),(R Z6867 u52 52),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u36 Z2041 36),Z3710,Z5440⟩,⟨Z875,Z2342,Z4922,Z5610⟩,⟨(R Z1339 u94 94),(R (R Z2740 u54 54) u61 61),Z5117,(R (R Z5855 u114 114) u124 124)⟩⟩,⟨⟨⟨Z270,(R (R Z6457 u85 85) u95 95),Z270,Z270⟩,(R u36 Z1831 36),Z3323,Z5342⟩,⟨⟨Z620,(R (R Z7499 u52 52) u83 83),Z620,Z620⟩,(R u121 Z2126 121),Z3776,(R Z5482 u114 114)⟩,⟨Z970,Z2401,(R Z4962 u117 117),(R (R Z5641 u114 114) u124 124)⟩,⟨(R u28 Z1399 28),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),(R Z5172 u114 114),Z6000⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z6600 u95 95) u119 119),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3445,Z5377⟩,⟨⟨Z679,(R Z7777 u95 95),Z679,Z679⟩,(R u107 Z2222 107),Z3832,Z5511⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),(R Z2503 u128 128),(R (R Z5043 u114 114) u117 117),(R (R Z5748 u117 117) u124 124)⟩,⟨(R (R (R Z1495 u85 85) u94 94) u95 95),(R u121 Z2952 121),(R Z5204 u117 117),(R Z6100 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6268,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z1700 65),(R u63 (R u57 Z3019 57) 63),(R Z5275 u124 124)⟩,⟨⟨(R u76 Z482 76),(R Z6704 u52 52),(R u76 Z482 76),(R u76 Z482 76)⟩,Z1976,Z3591,Z5424⟩,⟨(R u76 Z796 76),(R u76 Z2281 76),Z3881,(R Z5577 u117 117)⟩,⟨(R u121 Z1270 121),(R (R Z2662 u83 83) u119 119),Z5092,(R Z5832 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z6368 u95 95),Z141,Z141⟩,(R (R Z1764 u100 100) u114 114),(R u126 Z3207 126),Z5319⟩,⟨⟨(R u76 Z585 76),Z6943,(R u76 Z585 76),(R u76 Z585 76)⟩,(R (R Z2077 u100 100) u103 103),Z3733,(R Z5458 u114 114)⟩,⟨Z884,Z2347,(R Z4933 u117 117),Z5614⟩,⟨(R u28 Z1347 28),(R u126 Z2813 126),Z5124,(R (R Z5864 u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z6472 u85 85),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1871,Z3351,Z5347⟩,⟨⟨Z635,(R (R Z7597 u83 83) u95 95),Z635,Z635⟩,(R Z2159 u46 46),Z3783,(R Z5488 u114 114)⟩,⟨(R u28 Z984 28),Z2454,(R Z4977 u124 124),(R Z5647 u117 117)⟩,⟨(R u28 Z1407 28),(R (R Z2925 u119 119) u128 128),(R (R Z5181 u114 114) u124 124),Z6020⟩⟩,⟨⟨⟨(R u65 Z418 65),Z6620,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1937,Z3501,Z5390⟩,⟨⟨Z689,(R (R Z7790 u95 95) u119 119),Z689,Z689⟩,(R u107 Z2233 107),Z3858,Z5516⟩,⟨(R u88 (R u87 Z1209 87) 88),(R u57 Z2509 57),(R (R Z5052 u117 117) u124 124),(R Z5768 u114 114)⟩,⟨(R u63 Z1557 63),(R u121 Z2956 121),Z5215,(R Z6136 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6200 u95 95),(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1630 u24 24) u30 30) u64 64),(R u121 Z2962 121),Z5237⟩,⟨⟨Z457,Z6644,Z457,Z457⟩,Z1951,Z3522,Z5400⟩,⟨⟨(R u7 Z707 7),(R Z7813 u52 52),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u107 Z2239 107),Z3863,Z5544⟩,⟨(R u88 (R u87 Z1217 87) 88),Z2570,Z5075,(R (R Z5777 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6300 u83 83),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1712,(R u121 (R u107 Z3058 107) 121),Z5295⟩,⟨⟨(R Z514 u12 12),(R (R Z6816 u52 52) u83 83),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u7 Z1990 7),Z3620,Z5432⟩,⟨(R u1 Z814 1),(R (R Z2316 u46 46) u61 61),(R Z4405 u117 117),(R Z5584 u124 124)⟩,⟨Z1288,(R (R (R Z2713 u100 100) u114 114) u124 124),Z5099,Z5844⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6424 u83 83),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u36 Z1819 36),(R u63 Z3231 63),Z5324⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z7225 u52 52) u83 83),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u57 Z2089 57),Z3741,Z5465⟩,⟨Z907,(R u126 Z2386 126),(R Z4946 u114 114),(R Z5630 u124 124)⟩,⟨(R (R Z1390 u92 92) u95 95),(R u63 Z2830 63),Z5145,(R Z5906 u85 85)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6572 u95 95),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1894,Z3385,Z5366⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R (R Z7658 u52 52) u85 85) u95 95),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,Z2185,Z3806,(R (R Z5495 u114 114) u117 117)⟩,⟨Z1032,(R (R Z2478 u46 46) u64 64),(R Z5015 u114 114),(R Z5715 u124 124)⟩,⟨Z1459,(R u57 Z2945 57),(R Z5190 u124 124),(R Z6056 u85 85)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6224,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z1677 1),(R u62 (R u57 Z2966 57) 62),Z5258⟩,⟨⟨Z472,Z6660,Z472,Z472⟩,Z1962,Z3531,(R (R Z5406 u114 114) u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z7835 u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u36 Z2253 36),Z3874,Z5559⟩,⟨(R u88 Z1226 88),(R (R Z2586 u52 52) u54 54),Z5081,(R (R Z5784 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6328,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1729,(R (R Z3092 u52 52) u64 64),(R (R Z5301 u114 114) u124 124)⟩,⟨⟨(R Z519 u43 43),(R (R Z6854 u52 52) u95 95),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u7 Z1996 7),Z3675,(R Z5437 u114 114)⟩,⟨(R u1 Z830 1),Z2325,Z4914,Z5605⟩,⟨Z1322,(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z5111 u117 117),(R Z5850 u124 124)⟩⟩,⟨⟨⟨Z259,(R Z6440 u83 83),Z259,Z259⟩,(R u36 Z1825 36),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z5336 u117 117)⟩,⟨⟨Z606,(R (R Z7421 u52 52) u83 83),Z606,Z606⟩,(R u121 Z2119 121),Z3762,(R Z5469 u117 117)⟩,⟨(R Z938 u23 23),(R u126 Z2393 126),Z4955,(R Z5638 u114 114)⟩,⟨(R u28 Z1395 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5155 u124 124),(R Z5980 u83 83)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6588 u95 95),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),Z3427,Z5374⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7772 u95 95),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u107 Z2217 107),Z3828,(R Z5501 u124 124)⟩,⟨Z1076,Z2489,(R Z5038 u117 117),(R (R Z5739 u114 114) u117 117)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u121 Z2949 121),Z5198,Z6084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6248 u85 85),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z1694 65),(R u126 (R u121 Z2997 121) 126),(R Z5271 u114 114)⟩,⟨⟨(R u76 Z479 76),Z6680,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1973,Z3570,Z5420⟩,⟨Z774,(R u107 Z2269 107),Z3878,(R Z5570 u124 124)⟩,⟨(R u57 Z1248 57),(R Z2635 u52 52),(R Z5086 u124 124),(R Z5828 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6352 u83 83),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1760 u100 100),(R u126 Z3197 126),Z5314⟩,⟨⟨(R u76 Z576 76),(R Z6876 u52 52),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u36 Z2042 36),Z3712,(R Z5441 u124 124)⟩,⟨Z877,Z2344,Z4926,(R Z5611 u114 114)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z2741 u54 54) u61 61),Z5119,(R (R Z5857 u114 114) u117 117)⟩⟩,⟨⟨⟨Z291,(R (R Z6458 u85 85) u95 95),Z291,Z291⟩,(R u36 Z1833 36),Z3331,Z5344⟩,⟨⟨Z623,(R Z7531 u95 95),Z623,Z623⟩,Z2138,Z3778,Z5483⟩,⟨(R u28 Z972 28),(R u63 Z2404 63),(R Z4964 u124 124),(R Z5643 u117 117)⟩,⟨(R u28 Z1401 28),Z2916,(R Z5174 u117 117),Z6004⟩⟩,⟨⟨⟨(R u1 Z398 1),Z6604,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1924,Z3456,(R Z5378 u117 117)⟩,⟨⟨Z680,(R (R Z7781 u95 95) u119 119),Z680,Z680⟩,(R u107 Z2223 107),Z3833,Z5513⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z2504 u128 128),(R (R Z5045 u114 114) u124 124),(R Z5750 u124 124)⟩,⟨(R (R (R Z1497 u85 85) u94 94) u95 95),(R u121 Z2953 121),(R Z5206 u124 124),Z6104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6272,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z1701 65),(R u57 Z3020 57),Z5287⟩,⟨⟨Z483,(R Z6708 u119 119),Z483,Z483⟩,(R u7 Z1981 7),Z3594,(R Z5425 u114 114)⟩,⟨(R u76 Z797 76),Z2295,Z3882,Z5578⟩,⟨(R u121 Z1271 121),(R Z2663 u83 83),Z5094,(R (R Z5833 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z6376,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1765,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z5320⟩,⟨⟨(R u76 Z587 76),(R (R Z6969 u52 52) u83 83),(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3735,Z5459⟩,⟨Z892,(R u126 Z2377 126),(R Z4935 u124 124),(R Z5615 u124 124)⟩,⟨(R u28 Z1349 28),(R u126 Z2818 126),(R Z5125 u124 124),(R Z5866 u124 124)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z6476 u85 85),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1879,Z3372,(R Z5348 u117 117)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z7603 u52 52) u83 83) u95 95),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R Z2161 u46 46),Z3784,(R Z5490 u117 117)⟩,⟨(R u88 Z1008 88),Z2463,Z4984,(R (R Z5648 u117 117) u124 124)⟩,⟨(R u28 Z1409 28),(R u57 Z2933 57),Z5184,(R Z6024 u52 52)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z6628 u119 119),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1945 u46 46) u54 54),Z3503,(R Z5391 u114 114)⟩,⟨⟨(R Z701 u94 94),(R (R Z7794 u52 52) u95 95),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u107 Z2234 107),Z3859,(R Z5517 u117 117)⟩,⟨(R u88 (R u87 Z1210 87) 88),(R u57 Z2512 57),(R Z5054 u124 124),(R Z5770 u117 117)⟩,⟨(R u63 Z1560 63),(R u121 Z2957 121),(R Z5216 u114 114),Z6172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z6208,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R u121 Z2963 121),Z5240⟩,⟨⟨Z459,(R Z6648 u52 52),Z459,Z459⟩,Z1954,Z3524,(R Z5401 u124 124)⟩,⟨⟨(R u7 Z713 7),(R Z7825 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u107 Z2240 107),Z3866,(R Z5545 u114 114)⟩,⟨(R u88 Z1219 88),(R (R Z2581 u52 52) u54 54),Z5077,(R Z5779 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6304 u85 85),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u36 Z1723 36),(R u121 Z3059 121),(R Z5296 u124 124)⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z6848 u95 95),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u7 Z1992 7),Z3645,Z5433⟩,⟨(R u1 Z817 1),(R (R Z2318 u46 46) u61 61),(R Z4461 u124 124),Z5598⟩,⟨(R u28 Z1290 28),(R (R Z2715 u100 100) u114 114),(R Z5100 u124 124),(R Z5845 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6428 u83 83),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u36 Z1820 36),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5325 u124 124)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z7263 u52 52) u95 95),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u121 (R u107 Z2112 107) 121),Z3756,Z5466⟩,⟨(R Z912 u114 114),(R u126 Z2388 126),(R Z4948 u117 117),(R Z5632 u114 114)⟩,⟨(R (R Z1391 u83 83) u92 92),(R u63 Z2836 63),(R Z5146 u124 124),(R Z5918 u95 95)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6576 u95 95),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1897,Z3386,(R Z5367 u114 114)⟩,⟨⟨Z652,(R (R (R Z7659 u85 85) u95 95) u119 119),Z652,Z652⟩,Z2186,Z3823,(R Z5496 u114 114)⟩,⟨(R Z1044 u23 23),(R (R Z2480 u46 46) u64 64),(R Z5017 u117 117),(R Z5730 u124 124)⟩,⟨Z1461,(R u57 Z2946 57),Z5193,(R Z6068 u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6232 u119 119),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z1678 1),(R u62 (R u57 Z2970 57) 62),(R Z5264 u117 117)⟩,⟨⟨Z476,Z6664,Z476,Z476⟩,Z1966,Z3534,(R Z5410 u124 124)⟩,⟨⟨(R u7 Z722 7),(R Z7844 u52 52),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2254,Z3875,Z5561⟩,⟨Z1235,Z2613,(R Z5082 u114 114),(R Z5786 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6332,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1743,(R u126 (R u121 Z3156 121) 126),(R Z5305 u124 124)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R Z6855 u95 95) u119 119),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,(R u7 Z1997 7),Z3677,Z5438⟩,⟨(R u65 Z847 65),Z2330,(R Z4917 u117 117),(R Z5606 u124 124)⟩,⟨(R (R Z1336 u92 92) u94 94),Z2731,(R Z5113 u124 124),(R (R Z5853 u114 114) u117 117)⟩⟩,⟨⟨⟨Z267,(R (R Z6444 u52 52) u83 83),Z267,Z267⟩,(R u36 Z1827 36),Z3319,(R Z5338 u124 124)⟩,⟨⟨Z609,(R (R Z7459 u52 52) u95 95),Z609,Z609⟩,(R u121 (R u107 Z2121 107) 121),Z3763,Z5470⟩,⟨(R Z940 u23 23),(R u126 Z2394 126),Z4956,(R (R Z5639 u114 114) u117 117)⟩,⟨(R u28 Z1396 28),(R (R (R (R Z2900 u24 24) u52 52) u54 54) u64 64),(R Z5168 u117 117),(R Z5984 u85 85)⟩⟩,⟨⟨⟨Z387,(R Z6592 u95 95),Z387,Z387⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),Z3428,Z5375⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z7774 u52 52) u95 95),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u107 Z2220 107),Z3829,(R (R Z5504 u117 117) u124 124)⟩,⟨Z1082,Z2491,Z5039,(R (R Z5741 u114 114) u124 124)⟩,⟨(R (R Z1471 u30 30) u61 61),(R u121 Z2950 121),Z5201,Z6089⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6260 u95 95),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u65 Z1695 65),(R u126 (R u121 Z2998 121) 126),(R Z5273 u117 117)⟩,⟨⟨(R u76 Z480 76),(R Z6688 u119 119),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1974,Z3581,Z5421⟩,⟨(R Z780 u12 12),(R u107 (R u76 Z2272 76) 107),Z3879,(R Z5574 u114 114)⟩,⟨(R u121 Z1265 121),(R Z2660 u119 119),Z5089,Z5829⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6356 u85 85),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1761 u100 100) u114 114),(R u126 Z3198 126),Z5316⟩,⟨⟨(R u76 Z577 76),(R Z6879 u52 52),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u36 Z2047 36),Z3713,Z5454⟩,⟨Z879,Z2345,Z4927,Z5612⟩,⟨Z1341,(R (R Z2744 u54 54) u61 61),(R Z5121 u114 114),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩⟩,⟨⟨⟨Z293,(R (R Z6460 u85 85) u95 95),Z293,Z293⟩,(R u36 Z1836 36),Z3335,Z5345⟩,⟨⟨Z625,(R (R Z7537 u52 52) u95 95),Z625,Z625⟩,Z2145,Z3780,(R Z5484 u117 117)⟩,⟨Z973,(R u107 Z2428 107),Z4971,Z5644⟩,⟨(R u28 Z1403 28),(R u88 Z2920 88),Z5175,Z6008⟩⟩,⟨⟨⟨(R u1 Z404 1),Z6612,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1925,Z3458,Z5379⟩,⟨⟨Z683,(R (R Z7785 u52 52) u95 95),Z683,Z683⟩,(R u107 Z2224 107),Z3837,Z5514⟩,⟨(R u88 Z1114 88),(R Z2505 u128 128),(R Z5047 u117 117),(R Z5764 u117 117)⟩,⟨(R (R Z1498 u85 85) u94 94),(R u121 Z2954 121),Z5211,Z6108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6284,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z1703 65),(R u57 Z3022 57),(R Z5290 u124 124)⟩,⟨⟨Z485,(R (R Z6710 u52 52) u119 119),Z485,Z485⟩,(R u7 Z1984 7),Z3596,Z5426⟩,⟨Z800,Z2306,Z3884,(R Z5579 u124 124)⟩,⟨(R u121 Z1274 121),(R (R Z2664 u83 83) u119 119),Z5095,(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z6394 u52 52),(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1791 u43 43),(R u63 Z3228 63),(R Z5321 u114 114)⟩,⟨⟨(R u76 Z590 76),(R Z7001 u95 95),(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),Z3737,(R Z5460 u117 117)⟩,⟨Z895,(R u126 Z2380 126),Z4937,Z5625⟩,⟨Z1358,(R (R Z2821 u114 114) u117 117),Z5138,(R (R Z5869 u117 117) u124 124)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R Z6480 u85 85),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1885,Z3378,Z5349⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z7628 u52 52) u83 83),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,(R Z2162 u46 46),Z3801,Z5491⟩,⟨(R u88 Z1009 88),Z2472,(R Z4989 u124 124),(R Z5650 u124 124)⟩,⟨(R u28 Z1412 28),(R u57 Z2939 57),(R Z5185 u124 124),(R Z6028 u119 119)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z6632,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1948 u46 46) u54 54),Z3505,(R Z5395 u124 124)⟩,⟨⟨(R Z702 u94 94),(R (R (R Z7796 u52 52) u95 95) u119 119),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u107 Z2236 107),Z3860,(R Z5519 u124 124)⟩,⟨(R u88 (R u87 Z1212 87) 88),(R u57 Z2518 57),Z5066,(R Z5772 u124 124)⟩,⟨(R u63 Z1566 63),(R u121 Z2958 121),(R Z5218 u117 117),Z6176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6212,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1659,(R u121 Z2964 121),(R Z5241 u114 114)⟩,⟨⟨(R u76 Z469 76),(R Z6652 u119 119),(R u76 Z469 76),(R u76 Z469 76)⟩,Z1956,Z3527,(R (R Z5404 u114 114) u117 117)⟩,⟨⟨(R u7 Z716 7),(R Z7828 u52 52),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u107 Z2241 107),Z3868,Z5548⟩,⟨(R u88 Z1221 88),(R (R Z2582 u52 52) u54 54),Z5078,(R Z5781 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6316 u95 95),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u36 Z1724 36),(R u121 (R u107 Z3060 107) 121),(R (R Z5299 u114 114) u117 117)⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z6849 u95 95),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,(R u7 Z1993 7),Z3653,Z5435⟩,⟨(R u1 Z823 1),(R (R Z2319 u46 46) u61 61),Z4906,(R Z5602 u114 114)⟩,⟨(R u28 Z1302 28),(R (R (R Z2716 u100 100) u114 114) u124 124),Z5107,(R Z5847 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6432 u83 83),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u36 Z1822 36),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5333⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z7288 u52 52),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u121 Z2115 121),Z3759,(R Z5467 u114 114)⟩,⟨(R Z913 u114 114),(R u126 Z2390 126),(R Z4950 u124 124),(R Z5634 u117 117)⟩,⟨(R (R (R Z1392 u83 83) u92 92) u95 95),(R u63 Z2839 63),Z5150,(R Z5950 u119 119)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6580 u95 95),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1902,Z3422,(R Z5369 u117 117)⟩,⟨⟨Z654,(R Z7769 u95 95),Z654,Z654⟩,Z2187,Z3826,(R (R Z5497 u114 114) u124 124)⟩,⟨(R Z1047 u23 23),Z2485,(R Z5019 u124 124),(R Z5734 u117 117)⟩,⟨Z1464,(R u57 Z2947 57),Z5195,Z6076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6240,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z1689 65),(R u62 (R u57 Z2971 57) 62),(R Z5266 u124 124)⟩,⟨⟨(R u76 Z477 76),(R Z6668 u52 52),(R u76 Z477 76),(R u76 Z477 76)⟩,Z1971,Z3566,(R (R Z5413 u117 117) u124 124)⟩,⟨⟨(R u7 Z725 7),(R Z7846 u52 52),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u36 Z2256 36),Z3876,(R Z5562 u117 117)⟩,⟨(R u57 Z1239 57),Z2629,(R Z5084 u117 117),(R Z5819 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6340,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1756,(R u126 (R u121 Z3157 121) 126),(R (R Z5308 u117 117) u124 124)⟩,⟨⟨(R u76 Z573 76),(R Z6861 u52 52),(R u76 Z573 76),(R u76 Z573 76)⟩,Z2030,Z3708,(R Z5439 u117 117)⟩,⟨Z864,Z2336,(R Z4919 u124 124),Z5609⟩,⟨(R (R Z1337 u92 92) u94 94),Z2735,Z5116,(R Z5854 u114 114)⟩⟩,⟨⟨⟨Z269,(R (R Z6448 u83 83) u119 119),Z269,Z269⟩,(R u36 Z1829 36),Z3322,Z5341⟩,⟨⟨Z615,Z7465,Z615,Z615⟩,(R u121 (R u107 Z2123 107) 121),Z3775,(R Z5471 u124 124)⟩,⟨(R Z943 u23 23),Z2396,(R Z4960 u114 114),(R Z5640 u114 114)⟩,⟨(R u28 Z1398 28),(R (R (R Z2902 u24 24) u54 54) u64 64),(R Z5170 u124 124),(R Z5996 u95 95)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z6596 u52 52) u95 95),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1922 u69 69) u117 117),Z3443,(R Z5376 u114 114)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7775 u95 95) u119 119),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u107 Z2221 107),Z3830,(R Z5506 u124 124)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z2501 u128 128),(R Z5040 u124 124),(R Z5745 u124 124)⟩,⟨(R (R Z1472 u30 30) u61 61),(R u121 Z2951 121),(R Z5202 u114 114),Z6092⟩⟩⟩,⟨⟨⟨⟨Z35,Z6264,Z35,Z35⟩,(R u65 Z1698 65),Z3018,Z5274⟩,⟨⟨(R u76 Z481 76),(R Z6700 u119 119),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1975,Z3589,Z5423⟩,⟨(R Z783 u12 12),(R u107 (R u76 Z2275 76) 107),Z3880,(R (R Z5575 u114 114) u124 124)⟩,⟨(R u121 Z1268 121),(R (R Z2661 u83 83) u119 119),Z5091,(R Z5830 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6366 u95 95),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1762 u100 100) u114 114),(R u126 Z3205 126),Z5317⟩,⟨⟨(R u76 Z579 76),(R (R Z6883 u52 52) u119 119),(R u76 Z579 76),(R u76 Z579 76)⟩,Z2070,Z3715,Z5457⟩,⟨Z882,Z2346,(R Z4931 u114 114),(R Z5613 u117 117)⟩,⟨(R u28 Z1346 28),(R u126 Z2812 126),(R Z5123 u117 117),(R (R Z5860 u114 114) u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6468 u85 85),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,(R (R u36 Z1844 36) u52 52),Z3341,(R Z5346 u114 114)⟩,⟨⟨Z631,(R Z7559 u52 52),Z631,Z631⟩,(R Z2157 u46 46),Z3782,(R Z5486 u124 124)⟩,⟨(R u28 Z978 28),(R (R (R Z2451 u79 79) u103 103) u127 127),Z4976,(R Z5645 u124 124)⟩,⟨(R u28 Z1405 28),(R u88 Z2923 88),(R Z5176 u124 124),Z6012⟩⟩,⟨⟨⟨(R u1 Z405 1),Z6616,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1928,Z3469,(R Z5380 u124 124)⟩,⟨⟨Z685,(R (R Z7789 u52 52) u95 95),Z685,Z685⟩,(R u107 Z2232 107),Z3854,(R Z5515 u114 114)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z2506 u128 128),(R Z5049 u124 124),(R Z5766 u124 124)⟩,⟨Z1554,(R u121 Z2955 121),Z5212,(R Z6120 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z6288 u52 52),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u65 Z1704 65),(R u63 (R u57 Z3029 57) 63),(R Z5292 u114 114)⟩,⟨⟨Z486,(R (R Z6712 u52 52) u119 119),Z486,Z486⟩,(R u7 Z1986 7),Z3615,(R Z5427 u117 117)⟩,⟨(R u76 Z803 76),Z2310,Z3885,(R Z5581 u117 117)⟩,⟨(R u121 Z1279 121),(R (R Z2665 u83 83) u119 119),(R Z5096 u114 114),(R Z5840 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z6404 u83 83) u85 85),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,(R u107 Z1805 107),(R u63 Z3229 63),Z5322⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z7023,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3738,Z5461⟩,⟨Z901,(R u126 Z2382 126),Z4941,(R Z5626 u114 114)⟩,⟨(R (R (R Z1388 u83 83) u92 92) u95 95),Z2826,Z5141,Z5878⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6484 u85 85),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1888,Z3382,(R Z5350 u124 124)⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z7652 u85 85) u95 95),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,Z2177,Z3803,(R Z5492 u124 124)⟩,⟨Z1012,(R (R Z2475 u46 46) u64 64),(R Z5008 u117 117),Z5710⟩,⟨(R u28 (R Z1415 u12 12) 28),(R u57 Z2940 57),(R Z5187 u117 117),Z6040⟩⟩,⟨⟨⟨(R u65 Z430 65),Z6636,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1949 u46 46) u54 54),Z3519,(R Z5397 u114 114)⟩,⟨⟨(R Z703 u94 94),(R Z7801 u52 52),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u107 Z2237 107),Z3861,Z5532⟩,⟨(R u88 (R u87 Z1213 87) 88),(R u121 Z2547 121),(R Z5071 u124 124),(R (R Z5775 u114 114) u117 117)⟩,⟨Z1606,(R u121 Z2959 121),(R Z5220 u124 124),(R Z6184 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17770 ok17770)
