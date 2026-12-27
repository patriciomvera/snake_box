import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s22431 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138003205521430) (lf 155653) (lf 155653)) (lf 3154468903) (lf 136904298930391) (lf 3342703)) (node (node (lf 1140957193) (lf 1130522266477199422) (lf 1140957193) (lf 1140957193)) (lf 1414164371881738282) (lf 61029942616135) (lf 117658213859356)) (node (node (lf 48929945346057) (lf 7231817308207136849932) (lf 48929945346057) (lf 48929945346057)) (lf 126458200121538) (lf 16175177961) (lf 1884262)) (node (node (lf 87046201075363972919820312) (lf 8781695118660283990078) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 131955221430416) (lf 3211535) (lf 136353669906516))) (node (node (node (lf 2483134469) (lf 1130534358689366042) (lf 2483134469) (lf 2483134469)) (lf 132504104607889) (lf 15101305045) (lf 3473789)) (node (node (lf 10403094675) (lf 1130531064717836382) (lf 10403094675) (lf 10403094675)) (lf 11732417495893667069982) (lf 9076843046387410583718) (lf 116558702215196)) (node (node (lf 118757524668552) (lf 7231817312605183361044) (lf 118757524668552) (lf 118757524668552)) (lf 5167996995) (lf 1126035161941164210) (lf 136350985551916)) (node (lf 15235113123) (lf 119311307530437) (lf 3195173) (lf 1130488177992351752))) (node (node (node (lf 9664798852) (lf 1130507971080994852) (lf 9664798852) (lf 9664798852)) (lf 3557072917) (lf 123160269340830) (lf 131951596797976)) (node (node (lf 117108525670547) (lf 7305766411889671651336) (lf 117108525670547) (lf 117108525670547)) (lf 12953567408) (lf 893005) (lf 131953475846196)) (node (node (lf 18143888187405) (lf 972881979022753814) (lf 18143888187405) (lf 18143888187405)) (lf 14832738501) (lf 2039929) (lf 9150593966940080570422)) (node (lf 10847144912193109418018) (lf 52232641372183) (lf 3547567) (lf 1130488178260787212))) (node (node (node (lf 918820095555379332) (lf 1130511270018580522) (lf 918820095555379332) (lf 918820095555379332)) (lf 135252682399922) (lf 1892579) (lf 8265096191712208519192)) (node (node (lf 7822230220957683957892) (lf 666609712812425228) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 117111747289283) (lf 7449927759) (lf 1572928)) (node (node (lf 4228112411) (lf 7305766428382346068006) (lf 4228112411) (lf 4228112411)) (lf 1958095) (lf 3252619) (lf 117661435084876)) (node (lf 26941055131661) (lf 48934106603545) (lf 3359063) (lf 1130494775867523092)))) (node (node (node (node (lf 1204357) (lf 137999044313114) (lf 1204357) (lf 1204357)) (lf 7449468967) (lf 123709622493337) (lf 3506545)) (node (node (lf 3288473609) (lf 1130512371275055172) (lf 3288473609) (lf 3288473609)) (lf 499757) (lf 108203214782563847118569510) (lf 7084324429206577840156)) (node (node (lf 1677893641) (lf 747674506507845644) (lf 1677893641) (lf 1677893641)) (lf 7047012421) (lf 974931) (lf 8855247897879028072492)) (node (node (lf 1335331) (lf 8560262135479863541828) (lf 1335331) (lf 1335331)) (lf 5839167571) (lf 3326223) (lf 131955757547606))) (node (node (node (lf 11074084997) (lf 138000520839200) (lf 11074084997) (lf 11074084997)) (lf 131954281685136) (lf 14832803997) (lf 6346382606463792283672)) (node (node (lf 14161240211) (lf 630578716770140168) (lf 14161240211) (lf 14161240211)) (lf 12886466718) (lf 7584161895) (lf 100067101294636)) (node (node (lf 221203) (lf 747678904554356756) (lf 221203) (lf 221203)) (lf 113263389532354) (lf 2023543) (lf 105565196386356)) (node (lf 1315075282931302404) (lf 121510599237829) (lf 3260711) (lf 1130496974085505032))) (node (node (node (lf 42334217805837) (lf 1130534359360454692) (lf 42334217805837) (lf 42334217805837)) (lf 12148162708) (lf 1843297) (lf 7895981166252251250712)) (node (node (lf 117108525703317) (lf 7305793433487435923464) (lf 117108525703317) (lf 117108525703317)) (lf 5033746499) (lf 7315497005) (lf 116560447045686)) (node (node (lf 121506572181645) (lf 747682203089240090) (lf 121506572181645) (lf 121506572181645)) (lf 121509793800333) (lf 16712122600) (lf 8265096213702441074752)) (node (lf 126456052375714) (lf 122610110881991) (lf 3342663) (lf 1130496974353940492))) (node (node (node (lf 253969) (lf 1130525563669954602) (lf 253969) (lf 253969)) (lf 4362526773) (lf 15504007331) (lf 9150548914451132366872)) (node (node (lf 10256777031044749778962) (lf 6493920523659648335884) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 117111747289221) (lf 16108085478) (lf 1671244)) (node (node (lf 6375858207) (lf 8560262118987189125158) (lf 6375858207) (lf 6375858207)) (lf 14966972615) (lf 3383707) (lf 131955086458956)) (node (lf 95119232770189) (lf 5973401625) (lf 3440987) (lf 1130514567077117972)))) (node (node (node (node (lf 1597587) (lf 1130500273828397082) (lf 1597587) (lf 1597587)) (lf 62126769446957) (lf 1008925627905638552) (lf 3449251)) (node (node (lf 1187981) (lf 1130531063107223622) (lf 1187981) (lf 1187981)) (lf 4362575901) (lf 135805324288167) (lf 9150395794262824747036)) (node (node (lf 5972959257) (lf 972854491231813644) (lf 5972959257) (lf 5972959257)) (lf 7047012361) (lf 2023635) (lf 9150449846254446313516)) (node (node (lf 11208532131) (lf 8781623065464292442182) (lf 11208532131) (lf 11208532131)) (lf 14295916739) (lf 3293463) (lf 131956428636256))) (node (node (node (lf 13221601413) (lf 138002265882656) (lf 13221601413) (lf 13221601413)) (lf 12282405043) (lf 6510338135) (lf 98966247473176)) (node (node (lf 46731190542357) (lf 7969660047360073564168) (lf 46731190542357) (lf 46731190542357)) (lf 4362592305) (lf 16712016103) (lf 136350985551916)) (node (node (lf 10470252690) (lf 972858889278324756) (lf 10470252690) (lf 10470252690)) (lf 13826089154) (lf 7986667575) (lf 117659824472116)) (node (lf 11611185285) (lf 990910679573217476) (lf 3244337) (lf 1130512367248523272))) (node (node (node (lf 95118293082253) (lf 1130511269750145062) (lf 95118293082253) (lf 95118293082253)) (lf 4228309031) (lf 193520556818464) (lf 100065759117336)) (node (node (lf 99516339626117) (lf 7969885227341442498568) (lf 99516339626117) (lf 99516339626117)) (lf 15235326147) (lf 1941709) (lf 136351656640566)) (node (node (lf 990878240020267148) (lf 972862187813208090) (lf 990878240020267148) (lf 990878240020267148)) (lf 6375989323) (lf 208914994790460) (lf 117660629778496)) (node (lf 3154485291) (lf 1108007568621101266) (lf 3440973) (lf 1130512367516958732))) (node (node (node (lf 647199) (lf 1130512369932877872) (lf 647199) (lf 647199)) (lf 8120705079) (lf 15637979301) (lf 126454038577176)) (node (node (lf 1253401) (lf 7453151215494289850380) (lf 1253401) (lf 1253401)) (lf 1630279) (lf 16040902862) (lf 136353669906516)) (node (node (lf 122058542669978) (lf 7969849220534656024624) (lf 122058542669978) (lf 122058542669978)) (lf 16174932173) (lf 3260681) (lf 117661971955796)) (node (lf 1062946280693907620) (lf 5973385241) (lf 3408225) (lf 137999715434518)))) (node (node (node (node (lf 872488965) (lf 1130514567479771162) (lf 872488965) (lf 872488965)) (lf 91882494649641645491191824) (lf 6375956507) (lf 3375485)) (node (node (lf 1204243) (lf 1130531063375659082) (lf 1204243) (lf 1204243)) (lf 1564735) (lf 135805189808295) (lf 9150449837458353291292)) (node (node (lf 118757524668552) (lf 855765297221779476) (lf 118757524668552) (lf 118757524668552)) (lf 7047159817) (lf 2056371) (lf 116559775957036)) (node (lf 11476983971) (lf 963886882651390098) (lf 3211553) (lf 136355548954736))) (node (node (node (lf 1122313) (lf 138004682096672) (lf 1122313) (lf 1122313)) (lf 12282388627) (lf 123710025162959) (lf 116558433779736)) (node (node (lf 86321931657363) (lf 693629111553441800) (lf 86321931657363) (lf 86321931657363)) (lf 11806208975238779502624) (lf 7449698347) (lf 116560312827956)) (node (node (lf 18143888236557) (lf 104457765650454) (lf 18143888236557) (lf 18143888236557)) (lf 1495254455082844172) (lf 16577781975) (lf 136351522422836)) (node (lf 1324087980348203042) (lf 990910679573102740) (lf 3359035) (lf 1130531058946473992))) (node (node (node (lf 112710479093893) (lf 1130525563401519142) (lf 112710479093893) (lf 112710479093893)) (lf 105015642841255) (lf 15101321433) (lf 105563317338136)) (node (node (lf 6641530511650192507012) (lf 8560262102494514708488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8338874188302428700867) (lf 7584211047) (lf 123158187999296)) (node (node (lf 2214846487) (lf 972881979022753824) (lf 2214846487) (lf 2214846487)) (lf 7449862223) (lf 16779149532) (lf 131954281152576)) (node (lf 11544125602) (lf 1777753) (lf 3424597) (lf 1130534357749841932))) (node (node (node (lf 1695889) (lf 1130534360165761072) (lf 1695889) (lf 1695889)) (lf 8120606745) (lf 127558517031076) (lf 100066027552796)) (node (node (lf 18143619768329) (lf 8781316788803793485836) (lf 18143619768329) (lf 18143619768329)) (lf 127008023044291) (lf 1657386792527921200) (lf 136354475212896)) (node (node (lf 53330676293661) (lf 8781532989073698357310) (lf 53330676293661) (lf 53330676293661)) (lf 16174915729) (lf 3244301) (lf 9150621005030519259220)) (node (lf 3288719403) (lf 8120901657) (lf 3514795) (lf 138001460477974))))) (node (node (node (node (node (lf 286725) (lf 138003608223766) (lf 286725) (lf 286725)) (lf 4228243499) (lf 123709622509721) (lf 3408241)) (node (node (lf 2214731789) (lf 1130525565012131902) (lf 2214731789) (lf 2214731789)) (lf 1414163271698956314) (lf 61029942616103) (lf 131951865233436)) (node (node (lf 5972893719) (lf 7305604284502109274124) (lf 5972893719) (lf 5972893719)) (lf 126458200178887) (lf 16175177905) (lf 136355548954736)) (node (node (lf 87046201075363972919820304) (lf 7969885260326791331908) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 131956429406352) (lf 3244303) (lf 9150593984532266614870))) (node (node (node (lf 4630618117) (lf 137999715434528) (lf 4630618117) (lf 4630618117)) (lf 105564995944592) (lf 15101305037) (lf 3506557)) (node (node (lf 12013707411) (lf 1130534363252768862) (lf 12013707411) (lf 12013707411)) (lf 106115691372703) (lf 9076870068535266164902) (lf 123155772080156)) (node (node (lf 1269787) (lf 7305604288900155785236) (lf 1269787) (lf 1269787)) (lf 630859) (lf 991349) (lf 8855256909476329340980)) (node (lf 8338730055520019054755) (lf 119311307530389) (lf 3309861) (lf 137997836353544))) (node (node (node (lf 10201727113) (lf 1130512369127571492) (lf 10201727113) (lf 10201727113)) (lf 93091568025196665124454420) (lf 123160269275294) (lf 136349643374616)) (node (node (lf 117110136283283) (lf 7969849198544423469064) (lf 117110136283283) (lf 117110136283283)) (lf 1581232) (lf 892973) (lf 136351522422836)) (node (node (lf 33537319477261) (lf 972886377069330454) (lf 33537319477261) (lf 33537319477261)) (lf 15906480325) (lf 8121032793) (lf 126456051843126)) (node (lf 127005875298467) (lf 103367511432038939215151174) (lf 3162439) (lf 137998104789004))) (node (node (node (lf 918828891648401540) (lf 1130512369530224682) (lf 918828891648401540) (lf 918828891648401540)) (lf 135252212596902) (lf 1859779) (lf 9150539907251877609496)) (node (node (lf 7822230220957885309060) (lf 6051198665889813790732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 13758931139) (lf 13503521126143398363182) (lf 117661435084876)) (node (node (lf 6375596059) (lf 7969849215037097885734) (lf 6375596059) (lf 6375596059)) (lf 13893198023) (lf 3318163) (lf 9150593979034708475980)) (node (lf 97318390292645) (lf 6510288983) (lf 3424599) (lf 1130496974890811412)))) (node (node (node (node (lf 1335429) (lf 1130493676758532122) (lf 1335429) (lf 1335429)) (lf 7449600047) (lf 136903762026649) (lf 3252619)) (node (node (lf 3288604689) (lf 1130525565414785092) (lf 3288604689) (lf 3288604689)) (lf 499741) (lf 128108608643239) (lf 8855211860285916020764)) (node (node (lf 5972893717) (lf 855760899175350284) (lf 5972893717) (lf 5972893717)) (lf 4765294601) (lf 974899) (lf 98967589650476)) (node (node (lf 2617548835) (lf 8781623064364780814404) (lf 2617548835) (lf 2617548835)) (lf 696403) (lf 3162391) (lf 136353804124246))) (node (node (node (lf 13221568645) (lf 138001460477984) (lf 13221568645) (lf 13221568645)) (lf 3691421747) (lf 14832738461) (lf 7895909108658213191704)) (node (node (lf 945853788618653843) (lf 666607513118081032) (lf 945853788618653843) (lf 945853788618653843)) (lf 105565935550622) (lf 8121032807) (lf 105564659515436)) (node (node (lf 87421711769747) (lf 855765297221861396) (lf 87421711769747) (lf 87421711769747)) (lf 113263389532354) (lf 8121147495) (lf 112162266251316)) (node (lf 11611185315) (lf 121510599237781) (lf 3309863) (lf 1130500272620437512))) (node (node (node (lf 9887652997286160605188) (lf 1130496976098770982) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 99517749035156) (lf 53332690018337) (lf 8855211858086892765208)) (node (node (lf 99516071190661) (lf 7969876220142187741192) (lf 99516071190661) (lf 99516071190661)) (lf 13356277955) (lf 1974509) (lf 117659958689846)) (node (node (lf 86321998758028) (lf 855768595756744730) (lf 86321998758028) (lf 86321998758028)) (lf 8707854107422429315212) (lf 16712122584) (lf 8486457142587358347328)) (node (lf 15436529831) (lf 135804250415303) (lf 3408201) (lf 1130500272888872972))) (node (node (node (lf 385041) (lf 1130531061228175402) (lf 385041) (lf 385041)) (lf 3691421721) (lf 15638225093) (lf 117657945423896)) (node (node (lf 10256777044238889312274) (lf 7010429357724455305228) (lf 10256777044238889312274) (lf 10256777044238889312274)) (lf 13758931077) (lf 131957436235982) (lf 117661971955796)) (node (node (lf 12819095707) (lf 7969849217236121141290) (lf 12819095707) (lf 12819095707)) (lf 16040714439) (lf 3178761) (lf 136353133035596)) (node (lf 97318390243469) (lf 66526426882073) (lf 3490139) (lf 1130534358286712852)))) (node (node (node (node (lf 1597603) (lf 1130507970409906202) (lf 1597603) (lf 1597603)) (lf 62125695672337) (lf 1117012018962530456) (lf 3506553)) (node (node (lf 11879456905) (lf 1130534361642156102) (lf 11879456905) (lf 11879456905)) (lf 4094074925) (lf 128108608413863) (lf 98966515908636)) (node (node (lf 5972893705) (lf 7969849200743446724620) (lf 5972893705) (lf 5972893705)) (lf 7047159877) (lf 2023603) (lf 105564659515436)) (node (node (lf 11476967587) (lf 8560289168072744091736) (lf 11476967587) (lf 11476967587)) (lf 14295916691) (lf 3326231) (lf 136354475212896))) (node (node (node (lf 11074183301) (lf 138003205521440) (lf 11074183301) (lf 11074183301)) (lf 12148170915) (lf 6510338127) (lf 100065759117336)) (node (node (lf 46732801155093) (lf 74768938352648) (lf 46732801155093) (lf 46732801155093)) (lf 4362592289) (lf 136905372803303) (lf 1409068)) (node (node (lf 10604470418) (lf 7969885233938512265236) (lf 10604470418) (lf 10604470418)) (lf 1679437) (lf 16712130791) (lf 9150593965840568942644)) (node (lf 12148056197) (lf 990910679573217428) (lf 3309873) (lf 1130514566271811592))) (node (node (node (lf 112710479126669) (lf 1130512369261789222) (lf 112710479126669) (lf 112710479126669)) (lf 4228309015) (lf 193520556769312) (lf 7822284261949826400280)) (node (node (lf 117108525670533) (lf 8560181037701221892104) (lf 117108525670533) (lf 117108525670533)) (lf 13624729795) (lf 1941677) (lf 1490998)) (node (node (lf 120956816359564) (lf 7969849208440028119066) (lf 120956816359564) (lf 120956816359564)) (lf 7449731147) (lf 2056429) (lf 9150593972437638709312)) (node (lf 368683) (lf 1108004270019068102) (lf 3457357) (lf 1130514566540247052))) (node (node (node (lf 647215) (lf 1130514568956166192) (lf 647215) (lf 647215)) (lf 8120623129) (lf 15906414757) (lf 136349643374616)) (node (node (lf 18143619768341) (lf 7969660049559096819724) (lf 18143619768341) (lf 18143619768341)) (lf 6912925767) (lf 1974385) (lf 1736788)) (node (node (lf 53328528793629) (lf 8781695110963702595632) (lf 53328528793629) (lf 53328528793629)) (lf 16175079631) (lf 3293449) (lf 8486511196778003169364)) (node (lf 1062946280693907596) (lf 66526426865689) (lf 3440993) (lf 137999849668630)))) (node (node (node (node (lf 1409359877) (lf 1130522264061280282) (lf 1409359877) (lf 1409359877)) (lf 11216124835161333678096) (lf 190221820510282) (lf 3391869)) (node (node (lf 1543675923) (lf 1130534361910591562) (lf 1543675923) (lf 1543675923)) (lf 4362592311) (lf 9076870068535266394310) (lf 105563585773596)) (node (node (lf 14496768148) (lf 6051225691885624573972) (lf 14496768148) (lf 14496768148)) (lf 1477237858288320580) (lf 1859795) (lf 123156845821996)) (node (lf 12013854883) (lf 12544308436063486623812) (lf 3244321) (lf 1130480481410842632))) (node (node (node (lf 1188963496839159812) (lf 1130494776941264932) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 819754100241744018) (lf 123710025162911) (lf 117657945423896)) (node (node (lf 99516071190675) (lf 855758700152094728) (lf 99516071190675) (lf 99516071190675)) (lf 12953567408) (lf 1630363545496207434) (lf 117659824472116)) (node (node (lf 33537319477275) (lf 108856349032470) (lf 33537319477275) (lf 33537319477275)) (lf 13758980293) (lf 16577781943) (lf 105565330604086)) (node (lf 1324114368627269666) (lf 1761367) (lf 3309887) (lf 1130534357481406472))) (node (node (node (lf 112711552835717) (lf 1130534359494672422) (lf 112711552835717) (lf 112711552835717)) (lf 135802505322663) (lf 15101305049) (lf 7896125281440327368728)) (node (node (lf 7822122132367603810436) (lf 8781623031379431981064) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1613893) (lf 7584211023) (lf 126456722931776)) (node (node (lf 4228128799) (lf 999917870841004064) (lf 4228128799) (lf 4228128799)) (lf 1695947) (lf 3187075) (lf 136352327729216)) (node (lf 1400994) (lf 53332287348821) (lf 3473749) (lf 137998641578004))) (node (node (node (lf 1695903) (lf 1130511271360757822) (lf 1695903) (lf 1695903)) (lf 8120705049) (lf 129757540286628) (lf 105563585773596)) (node (node (lf 2214797335) (lf 6051225687487578062860) (lf 2214797335) (lf 2214797335)) (lf 127008023109831) (lf 16175194345) (lf 1835104)) (node (node (lf 53330676293657) (lf 7969885257028256448574) (lf 53330676293657) (lf 53330676293657)) (lf 16175079569) (lf 3260685) (lf 126458065109076)) (node (lf 3288719399) (lf 123709622509781) (lf 3457383) (lf 138001863180310))))) (node (node (node (node (node (lf 286739) (lf 138004279394326) (lf 286739) (lf 286739)) (lf 7449468971) (lf 136903762043033) (lf 3457393)) (node (node (lf 3288473613) (lf 1130531062570352702) (lf 3288473613) (lf 3288473613)) (lf 532541) (lf 57731273252903) (lf 136349911810076)) (node (node (lf 18143619751945) (lf 7969687071156861091852) (lf 18143619751945) (lf 18143619751945)) (lf 1035945575865442498) (lf 16175145137) (lf 1966192)) (node (node (lf 87046201075363972919787536) (lf 8560181070686570725444) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 131956429389968) (lf 3260687) (lf 123159664394326))) (node (node (node (lf 9463472261) (lf 137999849668640) (lf 9463472261) (lf 9463472261)) (lf 131954281685164) (lf 15101304989) (lf 3383707)) (node (node (lf 14161191059) (lf 5460866824533992112136) (lf 14161191059) (lf 14161191059)) (lf 105565935550622) (lf 9076870067985174806694) (lf 126454307012636)) (node (node (lf 1946378259) (lf 7969687075554907602964) (lf 1946378259) (lf 1946378259)) (lf 647243) (lf 958549) (lf 100067638165556)) (node (lf 1351717) (lf 121510330785989) (lf 3162407) (lf 1130493675550572552))) (node (node (node (lf 1155085) (lf 1130514568150859812) (lf 1155085) (lf 1155085)) (lf 99517816152213) (lf 1008928926440472734) (lf 1245208)) (node (node (lf 86321931657349) (lf 8560145008904202862600) (lf 86321931657349) (lf 86321931657349)) (lf 1597507) (lf 7584194637) (lf 1474612)) (node (node (lf 10478020867438799962132) (lf 1044953867785797654) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 13758931085) (lf 13872496543863466164312) (lf 136351656640566)) (node (lf 12215181474) (lf 103367511405016791359471638) (lf 3227975) (lf 1130493675819008012))) (node (node (node (lf 918828892453732493) (lf 1130514568553513002) (lf 918828892453732493) (lf 918828892453732493)) (lf 135252682399910) (lf 1859747) (lf 116558433779736)) (node (node (lf 47832447000599) (lf 6124985642184786214924) (lf 47832447000599) (lf 47832447000599)) (lf 14295802051) (lf 132507192058063) (lf 131955086458956)) (node (node (lf 4228112407) (lf 8560145025396877279270) (lf 4228112407) (lf 4228112407)) (lf 14966972619) (lf 3482023) (lf 123158993305676)) (node (lf 97318390292621) (lf 66526963769431) (lf 3359067) (lf 1130500273425743892)))) (node (node (node (node (lf 1597573) (lf 1130494776270176282) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 136904298930329) (lf 3408249)) (node (node (lf 9731940489) (lf 1130514570432561222) (lf 9731940489) (lf 9731940489)) (lf 4362575925) (lf 131407277777095) (lf 9150359765465805717532)) (node (node (lf 2214797321) (lf 882782497342226444) (lf 2214797321) (lf 2214797321)) (lf 7047159879) (lf 2056439) (lf 8855256905078282829868)) (node (node (lf 2885984291) (lf 8191327255104513048646) (lf 2885984291) (lf 2885984291)) (lf 712787) (lf 3227927) (lf 126458870415456))) (node (node (node (lf 10000375941) (lf 138001863180320) (lf 10000375941) (lf 10000375941)) (lf 434227) (lf 1008927826794610844) (lf 9150287705672744402968)) (node (node (lf 1220629) (lf 5682263782215928414216) (lf 1220629) (lf 1220629)) (lf 12819284126) (lf 8121098345) (lf 117659287601196)) (node (node (lf 86871888846994) (lf 882786895388737556) (lf 86871888846994) (lf 86871888846994)) (lf 13826097355) (lf 8121147479) (lf 9150539922645040398388)) (node (lf 12148056227) (lf 119311307415701) (lf 3326247) (lf 1130507969201946632))) (node (node (node (lf 9887797112474236461060) (lf 1130500274633703462) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12148048020) (lf 193520556818520) (lf 9150395792063801491480)) (node (node (lf 117108257235077) (lf 8560172030501967134728) (lf 117108257235077) (lf 117108257235077)) (lf 13624713411) (lf 16175177933) (lf 123157516910646)) (node (node (lf 120956816408724) (lf 882790193923620890) (lf 120956816408724) (lf 120956816408724)) (lf 1695823) (lf 136905708339416) (lf 9150539929242110165056)) (node (lf 126456052375714) (lf 9076798002144061571270) (lf 3457353) (lf 1130507969470382092))) (node (node (node (lf 647185) (lf 1130534359763107882) (lf 647185) (lf 647185)) (lf 8120623157) (lf 15235326117) (lf 9150593950447406153752)) (node (node (lf 10256777044239291973655) (lf 7231790286609372577804) (lf 10256777044239291973655) (lf 10256777044239291973655)) (lf 14295801989) (lf 16108085454) (lf 126458065109076)) (node (node (lf 14966579355) (lf 7453367404769078444074) (lf 14966579355) (lf 14966579355)) (lf 16040845519) (lf 3211529) (lf 8265105231896812109908)) (node (lf 130304007577741) (lf 6510288981) (lf 3318163) (lf 137999044263958)))) (node (node (node (node (lf 106663500726404) (lf 1130511268944838682) (lf 106663500726404) (lf 106663500726404)) (lf 11215908654132681342992) (lf 1117015867454570648) (lf 3187075)) (node (node (lf 1187977) (lf 1130522267282505802) (lf 1187977) (lf 1187977)) (lf 4094074909) (lf 127008828350631) (lf 8855256896282189807644)) (node (node (lf 119307280490633) (lf 8560262104693537964044) (lf 119307280490633) (lf 119307280490633)) (lf 5973254153) (lf 2056419) (lf 8855355984270085161004)) (node (node (lf 12013838499) (lf 8781695132953935151192) (lf 12013838499) (lf 12013838499)) (lf 14430134467) (lf 3490077) (lf 131956831289446))) (node (node (node (lf 13221666949) (lf 138003608223776) (lf 13221666949) (lf 13221666949)) (lf 12148170899) (lf 53332690001999) (lf 105563317338136)) (node (node (lf 29139004465157) (lf 855758700152012808) (lf 29139004465157) (lf 29139004465157)) (lf 35738356162593) (lf 16712081641) (lf 100067638165556)) (node (node (lf 1286173) (lf 8191327227616722354196) (lf 1286173) (lf 1286173)) (lf 1495254455082893380) (lf 16712130775) (lf 123157382692916)) (node (lf 810742502000967812) (lf 972894631594852500) (lf 3522869) (lf 1130522262853320712))) (node (node (node (lf 112711552868493) (lf 1130514568285077542) (lf 112711552868493) (lf 112711552868493)) (lf 3691307031) (lf 123710025212121) (lf 7896071238244798824472)) (node (node (lf 117110136348821) (lf 8781541966586139164680) (lf 117110136348821) (lf 117110136348821)) (lf 14161600707) (lf 15906480301) (lf 116561118134336)) (node (node (lf 1302559) (lf 855775192826560544) (lf 1302559) (lf 1302559)) (lf 6375989319) (lf 2056413) (lf 123158187999296)) (node (lf 385067) (lf 1108007568621101254) (lf 3375445) (lf 1130525561656688652))) (node (node (node (lf 1216014783430770704) (lf 1130525564072607792) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 4362510361) (lf 129757943185604) (lf 94568469331996)) (node (node (lf 13745439023113) (lf 8191020978444014092300) (lf 13745439023113) (lf 13745439023113)) (lf 12027736550504854511682) (lf 62129856913457) (lf 136353804124246)) (node (node (lf 35736342732825) (lf 7305793463174249873470) (lf 35736342732825) (lf 35736342732825)) (lf 16175079629) (lf 3178765) (lf 9150593983432754987092)) (node (lf 1062944631225090188) (lf 8120967257) (lf 3473761) (lf 138000118136854)))) (node (node (node (node (lf 2483101701) (lf 1130525562596212762) (lf 2483101701) (lf 2483101701)) (lf 106114751766673) (lf 190221820444698) (lf 3416479)) (node (node (lf 1812111379) (lf 1130525566756962392) (lf 1812111379) (lf 1812111379)) (lf 4362592303) (lf 9076870068535266394278) (lf 8486457122796149047324)) (node (node (lf 118757524668552) (lf 6125012668180596998164) (lf 118757524668552) (lf 118757524668552)) (lf 1477237858288320520) (lf 1859763) (lf 126455380754476)) (node (lf 15235080355) (lf 12544308436063486623764) (lf 3277089) (lf 1130484879457419272))) (node (node (node (lf 83572548509828) (lf 1130496975964553252) (lf 83572548509828) (lf 83572548509828)) (lf 1482805) (lf 123160269340878) (lf 123155503644696)) (node (node (lf 117108257235091) (lf 972852292208558088) (lf 117108257235091) (lf 117108257235091)) (lf 12953567408) (lf 1630362445313294378) (lf 123157382692916)) (node (node (lf 15944730714125) (lf 118753161642006) (lf 15944730714125) (lf 15944730714125)) (lf 13758980237) (lf 16577650871) (lf 112162400469046)) (node (lf 1324114369164140578) (lf 52232775720983) (lf 3350935) (lf 1130484879725854732))) (node (node (node (lf 112711552966797) (lf 1130500274902138922) (lf 112711552966797) (lf 112711552966797)) (lf 104465887019174) (lf 123709958095064) (lf 112160387203096)) (node (node (lf 7822230220957885309074) (lf 666609712141336588) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 5704884293) (lf 7584210991) (lf 131954281152576)) (node (node (lf 6375612447) (lf 1044953867785797664) (lf 6375612447) (lf 6375612447)) (lf 1695943) (lf 3195139) (lf 9150539935839179931724)) (node (lf 1417261) (lf 5973401685) (lf 3490133) (lf 137998641659924))) (node (node (node (lf 13825720464) (lf 1130512370872401982) (lf 13825720464) (lf 13825720464)) (lf 1405189058061565976) (lf 129757942939812) (lf 112160655638556)) (node (node (lf 48930482233367) (lf 6125012663782550487052) (lf 48930482233367) (lf 48930482233367)) (lf 117661570228418) (lf 132507192074417) (lf 131956831289446)) (node (node (lf 87045020344130017658339344) (lf 8560181067388035842110) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 131956429406412) (lf 3293453) (lf 9150666041026793046100)) (node (lf 4228259887) (lf 136903762043093) (lf 3457387) (lf 138001997414422))))) (node (node (node (node (node (lf 1161964990027153412) (lf 138004682096662) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 4228243495) (lf 136904298930389) (lf 3482023)) (node (node (lf 2214731785) (lf 1130534361105285182) (lf 2214731785) (lf 2214731785)) (lf 499765) (lf 61029808136231) (lf 1277980)) (node (node (lf 2214797333) (lf 738667307118886924) (lf 2214797333) (lf 2214797333)) (lf 5973270597) (lf 1085498367919587504) (lf 2031736)) (node (node (lf 87046201075363972785569808) (lf 8781541999571487998020) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 1728595) (lf 3293455) (lf 126458199326806))) (node (node (node (lf 10000343173) (lf 138000118136864) (lf 10000343173) (lf 10000343173)) (lf 131953275011216) (lf 14832804045) (lf 85772107743256)) (node (node (lf 12013756563) (lf 5682227753418909384712) (lf 12013756563) (lf 12013756563)) (lf 12886466742) (lf 1908841) (lf 98967589650476)) (node (node (lf 237595) (lf 738671705165398036) (lf 237595) (lf 237595)) (lf 113813212455107) (lf 958517) (lf 7822284277342989189172)) (node (lf 10773132750418740527108) (lf 117112149942421) (lf 3227943) (lf 1130494775062216712))) (node (node (node (lf 42333143965709) (lf 1130525563267301412) (lf 42333143965709) (lf 42333143965709)) (lf 12148162724) (lf 122609909481630) (lf 7822194189957278826520)) (node (node (lf 99516339658901) (lf 8781505937789120135176) (lf 99516339658901) (lf 99516339658901)) (lf 4765294659) (lf 7584194605) (lf 105565330604086)) (node (node (lf 86322065875085) (lf 738675003700281370) (lf 86322065875085) (lf 86322065875085)) (lf 15906480269) (lf 136905775456473) (lf 7896161332227578953792)) (node (lf 15436406946) (lf 119311441748167) (lf 3260743) (lf 1130494775330652172))) (node (node (node (lf 918828892453707908) (lf 1130522265135022122) (lf 918828892453707908) (lf 918828892453707908)) (lf 1107989974220161190) (lf 15504007363) (lf 8265105198911463276568)) (node (node (lf 10256632915856673923090) (lf 6272559594774731063308) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 14295867589) (lf 131957436235982) (lf 136353133035596)) (node (node (lf 6375596055) (lf 7969885243834116915238) (lf 6375596055) (lf 6375596055)) (lf 16040714443) (lf 3514795) (lf 126457528238156)) (node (lf 130304007577771) (lf 8120901719) (lf 3391835) (lf 1130507970007253012)))) (node (node (node (node (lf 1335443) (lf 1130496975293464602) (lf 1335443) (lf 1335443)) (lf 62125695688749) (lf 1117015867454570708) (lf 3424633)) (node (node (lf 11879456909) (lf 1130525565549002822) (lf 11879456909) (lf 11879456909)) (lf 4362575917) (lf 131407277777063) (lf 8855247889082935050268)) (node (node (lf 48930482233353) (lf 891789696731185164) (lf 48930482233353) (lf 48930482233353)) (lf 5973270537) (lf 2023651) (lf 7822284272944942678060)) (node (node (lf 2886000675) (lf 8560262136579375169606) (lf 2886000675) (lf 2886000675)) (lf 14430150867) (lf 3277079) (lf 9150666047623862812768))) (node (node (node (lf 11074117765) (lf 138001997414432) (lf 11074117765) (lf 11074117765)) (lf 450611) (lf 1826911) (lf 85772107743256)) (node (node (lf 29139004497941) (lf 666607513789169672) (lf 29139004497941) (lf 29139004497941)) (lf 1581121) (lf 16175145191) (lf 131952938975276)) (node (node (lf 10604478619) (lf 891794094777696276) (lf 10604478619) (lf 10604478619)) (lf 13691871426) (lf 7986798679) (lf 116560312827956)) (node (lf 12148121765) (lf 121510330671253) (lf 3178801) (lf 1130511267736879112))) (node (node (node (lf 9887797121270329483268) (lf 1130507971215212582) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1499191) (lf 1585320401457315872) (lf 98966247473176)) (node (node (lf 117110136316053) (lf 8781532959386884407304) (lf 117110136316053) (lf 117110136316053)) (lf 14161584323) (lf 16175177901) (lf 131953610063926)) (node (node (lf 120956816408716) (lf 891797393312579610) (lf 120956816408716) (lf 120956816408716)) (lf 5302214727) (lf 16712007896) (lf 9150548936441364922432)) (node (lf 1400875) (lf 999917878962176198) (lf 3375437) (lf 1130511268005314572))) (node (node (node (lf 385055) (lf 1130507971886301232) (lf 385055) (lf 385055)) (lf 4362526745) (lf 15906709701) (lf 123155503644696)) (node (node (lf 10256777044239291965458) (lf 7305577262904345001996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 954875284410613892) (lf 131957436235982) (lf 131955623329876)) (node (node (lf 14966841503) (lf 8560262121186212380714) (lf 14966841503) (lf 14966841503)) (lf 15101190349) (lf 3227913) (lf 9150548947436481200212)) (node (lf 130303739076749) (lf 8120901717) (lf 3375457) (lf 16844587030)))) (node (node (node (node (lf 1089541) (lf 1130512368456482842) (lf 1089541) (lf 1089541)) (lf 11216124826914795126800) (lf 1117015867454554264) (lf 3219847)) (node (node (lf 1450129) (lf 1130525565817438282) (lf 1450129) (lf 1450129)) (lf 4094009373) (lf 131407143297191) (lf 100066027552796)) (node (node (lf 10268868744) (lf 81366008119316) (lf 10268868744) (lf 10268868744)) (lf 7046995977) (lf 2056403) (lf 112161729380396)) (node (lf 15235063971) (lf 14430134419) (lf 3178785) (lf 136354877866086))) (node (node (node (lf 13221798021) (lf 138004279394336) (lf 13221798021) (lf 13221798021)) (lf 12282388643) (lf 53332690001951) (lf 112160387203096)) (node (node (lf 46732801187861) (lf 972852292208476168) (lf 46732801187861) (lf 46732801187861)) (lf 4362477601) (lf 136355549880550) (lf 105565196386356)) (node (node (lf 18143888236565) (lf 8560262109091584475156) (lf 18143888236565) (lf 18143888236565)) (lf 1495254455082893324) (lf 16712130743) (lf 131953475846196)) (node (lf 1368103) (lf 990909030104334484) (lf 3277113) (lf 1130525561388253192))) (node (node (node (lf 95118293049477) (lf 1130522264866586662) (lf 95118293049477) (lf 95118293049477)) (lf 34638307581975) (lf 15101321437) (lf 9150449835259330035736)) (node (node (lf 117110136283269) (lf 8191327221019652587528) (lf 117110136283269) (lf 117110136283269)) (lf 15235342531) (lf 1957999) (lf 117660629778496)) (node (node (lf 2214846491) (lf 972874282441244704) (lf 2214846491) (lf 2214846491)) (lf 7449731143) (lf 1941725) (lf 126456722931776)) (node (lf 1409195) (lf 1108007568553951430) (lf 3391829) (lf 1130531059214909452))) (node (node (node (lf 1302673) (lf 1130531061630828592) (lf 1302673) (lf 1302673)) (lf 8120705077) (lf 129757943185572) (lf 98966515908636)) (node (node (lf 1677910037) (lf 8559955859918876213260) (lf 1677910037) (lf 1677910037)) (lf 118211393151171) (lf 1657386792662171752) (lf 1753174)) (node (node (lf 53328528777241) (lf 7969876249829001691198) (lf 53328528777241) (lf 53328528777241)) (lf 15101173905) (lf 3195149) (lf 123159530176596)) (node (lf 1062946280693858444) (lf 6510288921) (lf 3490145) (lf 138000520839190)))) (node (node (node (node (lf 4630585349) (lf 1130531060154433562) (lf 4630585349) (lf 4630585349)) (lf 132504104607917) (lf 190221015138330) (lf 3441021)) (node (node (lf 1812127763) (lf 1130534362850115672) (lf 1812127763) (lf 1812127763)) (lf 35738356211759) (lf 8781695141208057757862) (lf 9150539909450900865052)) (node (node (lf 14496768136) (lf 7010456383720266088468) (lf 14496768136) (lf 14496768136)) (lf 1663051) (lf 1728691) (lf 9150666019036560490540)) (node (lf 12013887651) (lf 12544308436063486509076) (lf 3178789) (lf 137997836271624))) (node (node (node (lf 83572548509828) (lf 1130500274499485732) (lf 83572548509828) (lf 83572548509828)) (lf 4094074901) (lf 1008928926440472734) (lf 126454038577176)) (node (node (lf 99516339626131) (lf 7231979435594699227144) (lf 99516339626131) (lf 99516339626131)) (lf 1581246) (lf 925805) (lf 126455917625396)) (node (node (lf 33537051025421) (lf 972868784883023894) (lf 33537051025421) (lf 33537051025421)) (lf 112713566560397) (lf 1117028512710705334) (lf 117659958689846)) (node (lf 1324114369164197927) (lf 48934106488855) (lf 3375425) (lf 137998104707084))) (node (node (node (lf 774704907479523460) (lf 1130507971483648042) (lf 774704907479523460) (lf 774704907479523460)) (lf 1107989974220161190) (lf 1859683) (lf 7896161310237346398232)) (node (node (lf 7822230218758660702340) (lf 5682263784414951669772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5704818693) (lf 62129856897071) (lf 136352327729216)) (node (node (lf 2080595991) (lf 7969849213937586257956) (lf 2080595991) (lf 2080595991)) (lf 1827023) (lf 3219847) (lf 116561923440716)) (node (lf 26941055131685) (lf 66526426882133) (lf 3539285) (lf 1130493676355878932))) (node (node (node (lf 1187857) (lf 1130514569895690302) (lf 1187857) (lf 1187857)) (lf 4228210715) (lf 1892455) (lf 116558702215196)) (node (node (lf 1677910025) (lf 7010456379322219577356) (lf 1677910025) (lf 1677910025)) (lf 126457663250626) (lf 16175194289) (lf 136354877866086)) (node (node (lf 87046200935750735069642768) (lf 8781541996272953114686) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 123159128408208) (lf 3162383) (lf 131955623329876)) (node (lf 7449485359) (lf 119311441764505) (lf 3285391) (lf 138002265882646))))))
set_option maxRecDepth 524288 in
private def p22431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20243d1809f011203fc4ecc9d900e9293e305858c908f0b0c0c68191005e071c4238a4f0926145c28683d70dc21bdc5288a5307820adc3f74a53856e20ba528c2b71069293e16185150a1a126c4eb86e1056e209c526c4b91061291e2c68a218c16160a4ecc585139e039a423c829102221743fb8875040a027c07d835901ce16342b0858300ea021c2d9c0410f5508662c382190ac7158c2d94823904620740b387ec9047057c0b188028fb31f6450247df8c2a162a3ecc553031a07c4079807702aa05bc0b589d9040a1f6441f87f11016208c423808b06b21f7c07d8a328fbf04d409b805f005a1f7a3ecc0f3031a2764102816f02aa01dc2a981f10a2a288441487f710ea0d6451d87ab004a1f640314a3b803a021c07c8a19807601d450c856a944303cc0c689d902d605bc0aa807b0aa607c40ef8a3b05860a9c1278a209477022c25c8a25106128861028a2110121fbc41a809f06b212e403a88310b06275c2b0882f0b1a0f040774a21856e1c4a4ecc16b02de055442e880f0fea21a441381ff013e0d6404580750b0615842c682c313b20a9a501c07714091f661a2847a83a30b0c15340f38aa607443ec8a1701e607c40c6c19903b503ce50b80f3055a01ec0b7816b038a228c4108013066228ea079c1d103ba03cc3ec884903ca21b40c6824f100e20e451080fb148e039c2c5855b0b3e29340d4801d1405293600b802d034e09043f54a4b88fe0bd2523c099013e28bc4104a17942e288441c4a178fb2212442d818b01e6285c0e88a4710f20794436820114962934156824f0372169c305858300fa0d3403a4a4d83a203cc0f2886d040205bc4518807142601d42c185610b4e095450f4a4b81e620e404387bb149300944da4a478fb2212442d818b03a207745238a31011620e2523ca17069a284c03e816f114528c60fd8075143a160c1578561054e169c12781b88fb303cc0e881dd03d207ac436887903f21f640aa816f114620e4509808b00ea160c2b085a71462216c50e8a1f148b0abc12782a694631f640aa80f303a207a443681eb10f207e40b788a31426201c41c808b00ea160c2b0858d02d6208404f8191038a276612780fb01cd1f6607981d103d628122afc15f01cd075630a85a481e71f640e88a431072020c2a98a4510da07d42af816f02d6228c40388210272075407880f901e627620eaca13144228c40ea80748abf074452188390fb2077415682a9049e0abc523855f026a04e409788208abf020c510817d0b2e16642ad855f0b1615dc025800101ce201a523c0f1020e04344ecc7eb0f7600cc4ec4a4583a2290c0f181db0016003c0098a2f10422914154807b02de0cc451d88a2948b28bc42481d103ba146415782470fb2008441c808314421554410814f0272012c33b85770482157c3f5859901b203c40be4a438aa629060f98a3f83ee28f60c981da942f074403b82a9043a0b0a4fec6150b85074635981d710da20e451089fd00ee05bc0b588a3100e208450980fb142e074404180870fb21eec0128063067a28ee20c889a83a328c40e880749463027c5184a39855201f4157834d02fa28d603a8a190b2d27f6156824f1072288440380fb05520abc16189fd01ce162c2ad8597146a05f403f8083010e1f643dd8a37804a010251ac135025e208450b8139011e1f62519c09f00ea28c62bf85830ab615842cb858d02fe10c40744a2f82d604ca516c58f145717fc2d44a2981ce00ec513c58b0c2a15aa512c33d065927f604c809f13f9288e2d580750ac6161a510c159100d287e0c781b8943b085450dc0750b5e286630a857e942f04d409b81390fd61f6450ac02d00bd284e1aa83511423224c4eb889a941f01dc1564a0d83220712505c3ad01bd18160c881c68acb15943024a098082281e03b8093140b0b0c1544a03936a1eea500c00d002606d24ffc02b136927f6099882093f7023402049f9838e064423d49f78a32143413149f5884e0ec24f9c3fd0a9506760cd819d0a41159e2b38612889f05dc2274145824e05124f8c0c713d527be29782f3078527ae118824888a3154422889eb0c35273629b854a8b7f273400a45698ad216fa4f6c535080a152a4f5c61d0be127a6064814c93cf0e3c1ff842901920eca2ecc6110bb112ce25989e58a6615222f2c6250bc9278e2ea85e18c4a17824f0c22100f917ce2158053029d0e162a2844d0c1e18442f9437d86fa01e41c249df88ea155c1d849dd8a4a0f741c4839a93b7002400882ee93b3024c01e49d786c60b4c19849d58b4a18542d749d385fe14e417e49d18b8e273e2ff858e939b06540cb852093970d8c17e49c986ca0cc24e3c36d00f9271605283989387143c28d83d0938314cc2a649bf80220b3c16880e1048a14824dec4d50ab10f560498040879f0f5428883ce93770d7c1c18077088526e63d984190f6d0ca61668328936f0d74220c2cb05fd10f6220807b087926d604a804093670d7417f49b1812a00fa194c33b06b60ca24d7c35d05f926b61ca83970a3e091c4d5c1b3035a00524d4c42b0ab1269e26a89a5884615624d1c323083d268624b899a933f0e441c98014933b130c35781af0d81137626d84dd00e908be117829b050a0a024cdc19903992666218838d08351b364cc82710d9a0f9436549998dae0f9436c499784e21b3a2a2c5230a89) (q (ReplayFast.packedGroup 6 0x1f820e6c07b039a170e1a8835906aa284c278849716162234448832d06760c5c44441cd961e05ac0e685c30c2a15ac589801d162a20ac04380f900752c5e105886c962b094c5874b0389722c0a589cb0f02d62c4412988409623093c5064a4b831a154c2798507092e218c438882f10fa080c04482c5856a086a0e6c24f161e05ac588825300f621fc4eb833110fa004c16283c114960732588c18d161e05ac58884b904a6217a588c24f161e05ac5888b1308fe295c58a849704a621f258ac253110d2c4e03d81cd09e206444244b11831a2c3c0b5815500f62c4c278818d08fe295c24b887d105e2c444314b13910e20e44368b11840628ea587c1050fe606343fa8b0d0ffe12e44028806961b01ec4eb83310ffa1fee166830b0ff50a8615982a0900b01ec278849716161ff41888804961701ec24784f094d3287c0dc8a690fe92c260438a8310512c1e50f81b914d2209a514ca5f0bda16ac0dc8005000628a252fc5730b22297a0dbc35914250416082816b0a3214340db82670da5288651081be96072b2441c4b019062275c4174aff8b3a163c0aa80f901ce03b404c8431026204d40bf4a9d8a0a089a400c15501f2039c0be809915fd041654e816b0fde1fe40438207020a2bf43f7816b0ff20ad40b688031602055450e81dd03ae074c3fa410582da200c580816b0ff2081c3f7808702aa01ec03a857f0c2a15d408287bf00322c0c40087db014204c409a804d00960ccc0ee832d03ae1ffc3fa84b9160b2b244034b03820a1efc00c816d10062c040b587f9040e1fbc0438155143104160b68803160205ac3fc82070fde021c0aa80750afe18542b58abf0fb6006c082803a96030d441aa87ff13ae1ff254ec16b04ae2b04415808701f200ec2b5856d0c2a185c2bf858b0aee2a740fd820110de217c0eb8af503b607743e6800f00962bfe09a8130953b05ac41580f9010e05b44418155153a1f9c04d80e9078221f44eb887f06a201d254ec16b1056021c0b6888302aa01ec0508131026a01d41a88355153a21fa57ec86f04ae1fda57dc201031e16142d48075038211fc27084f11426228a51ec4fd09d120fe41f8a3d10b92be657b882095af064c56b4af784fe21b22e4c5bd0b912bd60f281d695e70d34547885b09fa13b2539ca7300e92bc60c981b495df021c4124aed81361fca575c155025e2a0256bc1e303b1200607a8ad6821f043c4004ae9806606440da4ae780ee088a572c09f01cd20ce419807495bf139428a850d15bd2b8e2aa822300ee023c0978ae1826602840a94adf86ba126a56ec1db03e92b6e28c850d022e2aac1304ad9810e05640be80e7149e166a55ec13301422af43ed8ad7820a1fba56ac4b10a912b4e0b582a895a3009c1ea4acf89260c0a53cc08f03d629e2566c5510c1a187430d4acb801200940a98130906717fc2c2410f90661fbc087879e9067040407e87a29003200441980f90f692b2627f84ec8acf159c2ee45e78c3a179a307c6110c1d175e30e85d6958f031c12445b983b6217a2b4c5690b712b1643f8353110d2b0e0b582ac9583006400d87cd0fce2afe050814702612af607c80f50fb92aee1a280628c3318642a84ab986c213ec2764ab7901e12e440c49b993721e8255ac36100f92ace0fc81fb10952ac6435831110c52abe01389b0951b0d541a88a8c955b02345384aab814228ba50ac07714292aa641881590ffd2a0654087ed02ae1fba553c82702b21fd2552c02913612a8e22c83d2867b0d5c1a9834d067a29243e94aa190ca275c4314a31831e074c5184a9f83ae076c0ee818914612a76196833d06662a6e00c804c9533287c0df848710c52a5e3fa87e30f522a5607a80e69527182c2b74a918f66275c3d84a87950e039c074824f07760a9c1578185089210f42188858951f0d4c1ab8a8d90aa275c4294a8b80ea291c0774a878132027c5434a8987760f0422388588c4b18942dc4a87945e2032542c07b05590cf64eb832d067a1f42541c08b01121e8a540c15902be202253fc01b007529f642a8487111929ee30b85769437286c10b461f8c3e154253cc02f00bd29de12782ac944328842d34a7582ae04e403a804d14e715fc30a857494e3009402f41518aaa00940138150944b0d6c5124a6f86a60d5c44645618ac229b62c1807494d7182c2e24a698312076a532c18f037500fe078803e83a31464286826303a1295e16483c105e9294e0998a51801e076a3ecc35306ae21cc4eb8870810b1f6452181d701e6294404287c8908f1634073408590ba02140ff82c3104e0aa40aa816f02d61fd44348847101d294607987d9148615541028a5705860a9c154824f00ee05540b7816b029e29940f08a5106b202140f08a530fde1fb415b8a6894a320d440e8a5114d304e43444a53840a01d42c185610b1a294c0738a69013e2072529c0f101ee03ec3ee8a5b14a529a607380ed013e0f0425c8a67902e275c40c4a658f861efc3ea87c1011603ec1ac8a63813e2762530c0291369156e04480ff00ea15fc2c1855b0ac215ac2c68a5f807600040734a5d8052010210cc21900e9295e07987d914ae1f2a52dc027007929661ad807c94af081416188290552020c0aa816f02d61fdc43a8811108f03ec1ac813914651f663ec80f3140628140aa816f02d60b0c153824f108d2956523807494a7) (ReplayFast.packedGroup 6 0x16ac2f6857d053b0a7413f87f4853b04143f687ef010e075c57a81dd10921efa0e8c20702aa01ec53485ab0b4a17b430a85870b5e01d413f87f503b6075c00981dd066208543ff87f706a62c12087c1d1053a20040878299020a05c2546c0ff14512a1e1a983571601043e0878a8693ab01ec27884ed08fe13cc4ea81be950f04144044a2b8412022403a857f0b06185430585af0b4e086c26c81ba942b07ec03d84f109da11fc27981bb13ab275410d480183a220fc41a829d020a202412a8800907f05bc4154801813e200420c88309003055403d89d7066220bc00983c103b603bc413858f040228ac50f457b81fe2b92087c257040e055401c8801021e15ec5724801813e055422c843d077603bc2bdc58f0bfe16a458345778a0a08a214ec82503a304140aa807b010e03e414e857702de15ec4068859151a07443ee885b1002212c0ed80130662106442a4801840a01d42bf85830c2a182c2cb858d150d1f7603d8ac883a307442bb457b84aa03e4043810502aa211c41f8155108e03e4043809f15ca2b642c5858f027218542ff856b0b0a16a4579880101f2021c0aa87dd0f8a2b5c55f87c88aef0a7407c81050aee15ec409809f15b204d454d457b82aa15dc2bd80f9010e081c514457b8aee041414e80f9010e2034427809f0af62b643e38135026e1f8450a8afb04fe212a2bbc2550aed2bee0ee8af503d2213441d81fd15db007410a803b152616c22bdc105101a0a7407c808702aa04e40be859d04fe17fc425857b03ae077400c804a853b0abc14e824f054e2bb412b8afb153516e60c4818f0b712a6e0828171153621ec185831510fa22041e4845908792a6e0828813013e05c407c808702aa01ec03b8b0301d2162c30a85750b2e2c3c0bf844906fe0ccc1a28a9b0f992c3e03b813702721f9c3e6802d16130d140304b0380f60eec21e845911020efc57f887c95f7041412782a704ae204c04f817101f2021c0aa807b026a2bec0bf859b0c16163407483bb087a116444083bf062a21f443d8aff85960bf257dc555020a053c12782a704ae05c403d8077089210f457f8881079221f41858afa95ff112403d8077062a2bee1bf834510f52bbe0bf83bb089210f2576c2af053a093c153857784a6213a14ec0f9010e04140aa829d0aee2034572858b0b1e18542ff856b0b0a2bb403a8aef10762bce00e803a95df021c03b803b002e00643e38a7900be21340f48ab2909300644244aed80f614542868a8f151a216c42c84f102de213c15a8325109a215457989d7094115de07c8087020a05544238577107f204441f880b15ae203c55fc201145120fe07c8087020a055403d818b1452297c10485ed104216ac55f457782aa211c2bb80f9010e2b942c586150ad620fc3e58ac1803200ea423c0f9010e07ec514483f81f20554572858f0bfe16a42c586150ad6021c03d883f145200ec1048003003a211c55fc1bd08fe13c2424c1390095211e4368ad7109120fe07c815515ca163c2ff85a90b0a021c03d818f040201d40e0847f09e22bec270827f02de221a400c15500f620fc0c7820100ea07043ec847f09e221e214ec29d0aaa04140a7857781f205542bb8ae50b1618542b5858f0bfe16a43eec0f9010e055403d8a29007607ec10082090006007441f81bd15ea11fc278886c8aef03e4043810502aa28a40fd820110222bd4407429d8aaa04140a780f9010e05544068ae50b1e17fc2c2829d144a215214ec155083221640b7884f053a07361928074820b05540b5816d020a2c3c0e6857715de213c42c882514262c4c42581d703b607740078131026a1f7415a884d15fe2bd42ff87c70af6012a3eec0f914262bbc0be8ad90b3a2bb42ff87e10af62afc02587c68aef01ec58c85c30aed15e651288648aef06340e68b0f02d605542bb885f104e021c07c87dd00ea160c2bc860b0002211a3eec18d00f6082c0fe886d0b8f2b2442e4579961e063441380f9010e05ac42f8b19039a055403b857f0b06185430585750b2e1634073880101320abc15a813110ba04d411187dd03ba012a2bbcb0f01fe15e40e68b0f02d605542bb80011582039c1018a548aef15e458c81cd161e05ac0aa807b0aee04c4007801101320cc4073858f0bfe16142e38075040608140e3887f110e11fc24b8a5710f915e601c80871506020458188288aef00e42bc8b0902d615e458e81351632055403a87dd03a615da58ec20303f221ba2bccb1902d6055403d857916061f7403a8203040a2b2444347dd839a2c3c0aa85830b0a182c2ff858d01ce026c57f87c3157e1f72581c07b010e1f0c5128b03106115e609a816b0aee077415f8ae28aef020458c81cd161e05ac0aa807b009615e42bb860b0c2e16342c080ed00ea0eec1e08203040a21f44438b1b892e0c0a58cc18d039a2c3c0b6816b02aa220c41a8869010e080c58c80750afe160c30a860b0b2e16341598800963305b403d8b15112e275c198888f059a0c2c44541cd961e05b40b581cd04a6220a58ac07b069e0d4c44788a3053f125c27841cd961e04140b58155039a2bbc427882501f22a345098b131096075c0ed81dd001e04c409a829f0c2e15dc02587c715ea213415a81fd14390a7e2c0859900ea0a7c0be4b13820a284c5468b0f104a03e40b5884f15de05541018a189427006400d87c7157e))) (q (ReplayFast.packedGroup 6 0x22404087ca8ff7169c1858a6510a11f76188886a8b4b154c0eb81db00fa064c3ee4129824e04a42d28803020a1fec44182ad0552093c1578759106916961b0810509da16943e7c7cf065916962d284190252049c082820310fe0ab4154824f055e1d6441847fb820a154c13f886903ae076c0c983610ff51f3e1bc807c8b4b1064082855304fe16943ec81d703b6064c3e7888d06ba1fee276807d09fe1f7604881f68f9f076c00983670661171e23f81d08b4b09fc1aa82f108320d842c48865104e043c196808700320ccc53a81fd0b8d16261b085150a1a06342bcc4ed09e213ec250456f91460f04403417191061f3420c8ab0821f21a43e484190af104160828081010e043c0c688270f8628944188171097220e20b8c105010e01ec2d284ec820b043c082807b0f9e05c440b89d7053e292a14ec58900e9080e14e880282e31f3c087807b02e205bc10187dd0ff615bc4eb829f04fe2b123fec80706a61ffa2b7c16f0f9e043c0c6856e8ff70634431829f09b5080e3fd8203040a21f414f88868ff7063442f8863053e21823eec15500ea05c409387dd0b06182c2c6857f0c2a165c0b78155025209fc3fd47dd8b06182c2c6857f0c2a165c0b7810f031a217c43b88268adf218c13f887c89b72a841a9886c82e31f3c26d8105021e06340aa87d90ade05c43ee80f3040a01d42bf85830c2a182c2cb858d024e1ff4401883710691ff6093810f031a1f3c3ec810502e21f74079820509b615bc0aa84190ffa275c418883f0ffd1ff63e78155105e1ff441fc0f9146515be03d8ac9036e223c58a856e8fb329a455047cf94de049c3e788410fba043c0c6815502521f6403a883f02de217c1028886907f043c0c6810500f605c4079820510d210644328331059a20b23ecc7cf02aa15fc2c186150c16165c2c687d902de1fee41f87f901f22bbc44447d98b06182c2c6857f0c2a165c3e7810502aa05c43ec87fb106f03e40be8a4515c91fee03d880308321ffc3fd83308fb305543ec87ef078220da537c7dd020a01ec52584e189c20cc2533c3330659226607a80e8911303e407447cf821e063442081550fba218403a85830c1616342bf86150b2e1f3c5258a67104e222444c887694d310644344899821e063409a81370fc600b444c882c94cf1f743e7827f1497043c0c6810511432adc410489980ee2c2243bc105021e0634407815510ed2226087818d104e041440781550f9204e443bc7f501f22b9414d817c90c3080c58b47cf821e063403d832d0676289419987cf105b0c2c43047cf90820414101830b102a1f3c00c8a75105921063ee810f031a04141ab882110da03cc13f8886903f0c4440f47dd8fba136a41bc0ff01d11f6641f883489b7043c03d84db0fb221bc42080848fb3043c26d807b106e1f6443c884196160a7c43b831110e120de087818d09b62174101815500ea160c305858d020a136c408815510521fdc07c809f04a6039a26dc841021e01ec27884971616136c41b8311105d210626d810f010a20ac087818d09b6041440485c384fe209a2b7c9d7112d136e15b856f021e01ec27680850582170c420818d153604144448af902aa136a444c155110e136e26d8a1c90830844370475981f22b622e1c10f00f615bc276808505820adc3ac456f821e06342e18085153615ba41eca6f11260d3c44d456f821a13cc087818d0ade20f22d8c139056a1a6a2b7c01d007615bc30585b1042e0b140ef885e907b043c0c6810511122104405827f1079222608785190a1a20160c887d784c207122e1c5c3021e055403d84f11616125c40281dd14ce07e40f0810d0fae05bc45087d5111228942b588970c2a2c54448c57f00e91f5e4028a6703c207740878b0b00f613c424b84f302aa292c444889114d21f5c1a78a251131292e4028a6703c207e40878b0b00f613c427981550ad615bc30a860b0afe16c403a8a4b058a0d3c3e68ab1944a21fa444c077062e00ec1888889002e2aec3e84a67821e01ec27884971616063455848058aa6043c03d84f1092e170c279818d02aa1acc0f98a25100a21a4431886502de0d3c54d8a1a900b154c087818d0d6607cc512807b09e2125c2e184f3020a05540fc8abf02de201453382b5102e20641a78218957f043c03d84f1092e05544478897069e286a533c27f100b043c03d84f1092e2c2c442831110f9170e087807b0b8613cc087818d02aa20140428a66900b043c0c68155100a299e5338a9b963a07f442f48058a2e043c03d84f1092e143421783d7031a0b0c153824f100a07e43fa886307820adc36b4805821e05542ad880494d3063443581f914cf01d42bf86150b5e0adc10d4a2b901e21260c781d090030d441aa8a668b4b022427f88288afb15f4104820b109d15f642d8207110d1386166830b1029137642887c7003e04e402641d1944606ea087c10f03a2200c08287ed161a0a7620c87fe83a3043c0b787f90fde0acc08787f309ba04143f6816f0ff2081c3f7808702aa01ec0e881bb08fe138427887f7100e121c3fe89d70ffe0d4c03a857f0c2a15d414e44e189ba1fbc0438155142a201c2708a2a89bb06240c781db0fe90746087816f0ff204143f687f30fde021c0e8820702aa01ec2d585a50bda18542c385af0afa2bf410d84f309ba13b4403457d821e04143f6816f0ff2) (q (ReplayFast.packedGroup 6 0x163c2ff858500ea021c41348399046041409980a10132228c43181b70b1e17fc2c2883900e9158626c8704825304a42b04843820a04cc04c8823100e15bc42d8257151620e604388388ac304142b047d78aaa210a3e1c04d114104a6094883b031a1f0c0828133001e146428687d68f8f1fd43ac88268f8701340828821105a2ada094c04d06be041409487c7109204cc00781db0f8612e4416835d111921261ae8816825304144168823107615f408285190a1a04a40998267001e026405081db10b2021c3a18a4d10711d0e286851505e21294424874282530d340268821101a2adc57a81db0f820624040812890b30d3442c80750b06182c2c68863097221543ff88510fd1218e40387eb10a2216a42cc34d0072212c3fa825700ea291c54b485782ca201c3ff885389721fd2428c25715292126436848710951d0e42587f504ae1d0a422c3c11131210e0978133014201f4047815290770d84564482f809a04144098a5310bd208e0b2816910051ff61a685a48ff707640ee8a1a8fbb0d8427647d190ea0f043fb43218afa0c8450b47c786c20d7444947c386ba218a26bca2100e902761008a1e809b0414026809d065301fc0b8c35f00f9027608287c7140a1f1c26b818d065205c404e887d10de275c14f8a9b158a1f0a3e3c10502e2158226bc4d70f8b041428c850d04c60ab226bc7c709ae0ca404e887d0f8a275c56247c782e202743ec8ac90f8e1f2e0828a048f8f02740b8810515920ca443e886f13ae1694559887f064a1f0a3e2c57d0f870ca4026810502e2111c1dd809d10fa0f243fc8881013e057c08085c580ea291c07445798a2a14342bc44db88b22202194c2f1009a04140b88443088e143428b8aa2864307fc104884c813b02740438089010220a413f882715ea1f0a04ec27f0139080e1878459112905c61af804c821f29f4424409d809a02741b283310026076c1b2831f021e2a8204ec161009a04140b88203013a0d5c41e835309b606343fe8a8f04ae20c442385ab10e50276101820b02c2013408280750b06182c2c6809d031a0c8443183690fea111c04f83bb079203a40808866864306341af810f820a110c1878328813b080c1058161009a0c84087809d009a05841058075020a075c0ed81dd0312064c2e283690b4917162bf86150b3e210c00e81a8813b082c0b080750b06182c2d382f1013a215453e81bf04ae1ffa04ec075059217142c086170aba15fc30a859f0ad6075c0ed81dd0016003c0c4819310760074003803b034e0274078823d061e0c2c3f08857141621422e2c48703b604960c481d0821f01d4026810515ae2bd40eb81db03ba062409285ab021e22322d5c3690ac1043e2c086170aba15fc30a857510861f4400e810e824b01d42c086170aba15fc30a85750b56007409488550f8e0b2409245ab8b02185c2ae857f0c2a15d442287c505920064092c12500950c86105816100ea160c30585c5020a219442585ab10c60da419087f48b570414164848705ea0eec2c4c35f088d080e026817111360c94436818d10b60a642be8161020a080c4498369100e0c86223809f04ae0eec5454203820a0c3c44f835f08b2110a0b8c36d02e2063414f84f110c6123c3ee4171820a0db42238161040613740b883210792169442588670fea161e080857b84ae28a2190c3210b12218a190c2f1069e0c8226ec1fd040e21320b8c10504060db422383bb02c2169442581710fe90ca622c886686431624432420386da2b220b8c09f04ae2a2a094c48703a10136026812913ae223c1858329111504a60268129010e20d2094c129009a228c44b8353024604140b88883064221a410282ad049e20d4086882314c6080a190c105031a21640ed82ad0412062412781b90b5617b42c3882f00e905c6094804d114605c40c6832082e304a402688a302e20c8625c886882e3013442c812911460d4c0b0820b00ea05c408281db0b4a06241ae81d1090e223a0b8c5810c2e15742bf86150aea013457a81d703b61f540ee81890032043e087804b064204960928006809b04a4082857b009a137413f87cb010205c441680848f970134094857b09ba09fc3ec8205036e058c03a857f0c2a15d4443808510de05c40f0835b14ce043a26ec57b020a137441687ca89bb013409488770fb208142bd89d7036e058c03a857f0b0618543058575110e214c512832906b60cb419987fb090e1374412485390fa214c5188870910f21042bd487784fe0132420c105105b0d6c2b0c09700f90136082804d0ac2063442f82ad0552093c15787f5104e027c09387588ac31584420857a8fb303cc4434561809a15ec4eb8129036e058c436884b10be082443585610b4e082408282ad049e2a623e5ca250f9501362bd886b009a06343ec8329105921ae082807f14b101362bd804d1083076c009883f86b60cc2087c019009d013609481b702c60a642be80750afe18542ba857b024e043c1ad801914ce01323e9c27f10c915ee094841911361f4c4328205036e058c2bd8075106f021c418457b88321f4c4328163020a160c305858d04fe15ec43f47d3883220dc044808110e62bd43e9457b855a093c2bd8202906f04a420c889b036e058c082818d03b621540c4820900ea160c30585a70372093c156820304ae21fa3e7c7cf09d920be0ab88348f97) (ReplayFast.packedGroup 6 0x5842ae855b000e1e8c54182b51439157600387ab0ab7023455a418381ea060c13f84dd10ba212c41387f5056a022c12b89d483071f4c07a81bf04fe0d84221844909ba217441382b50116058409381830b3a0c9441944e78b0a01d20dfc27f14d103d607a883b1142076c0058007136a1e8207ac00709ce1eb407a81bf10bd03d6273883b01e9139e00384e70f6609fc43281bf837e076a273c83b0afa139c56b8af503b606fc00387bb0f461e943cd83530042020c1918a7489cf0c84273802507a9139e28c850d04ce15540a7827f10961f243fa882704ae04e434b4321800e09fc3d441cd812e07061ae807c837f024c082418f812e05c2094c007137104160058040809f29cc02740f590fe013625c87d8800f0414003804d05520ab4157824f01ea04a4540818f06ca1f5a07ac007020a0aa416181c1000e03d408282ad049e0aa4157818d0fae06fc0c7836d01e50706540804c837f013455384b91551063e0828133013204bc09a804d031e1d640b38834831f1fbc0ae880282cb13cc3ee404d800e04140df886b009a05940e6808482cb041441681be809b06fc0828841009a04cc0088331069a0d9c190818e809b06fc42089d7000e01344068817102207ec0b280f306ae121c54f8a2a837f001c08280f5031a0aa415682af049e070441b81bf025e04cc2ae8135013220ec3e384e1897203ca0e0c00701ea0414154818d03820b0c2708105026602640978135000e0ab412782a9055e1f1c102883b01e5138602687c3101e07e441d88108383001c07a810505521384161810502660264007812f026a001c3eb8abd00f20d3451c807503821fba270c00701ea0414156824f031a013440c87c30fda20ec408855b069a0d3c14f88168407098c56141bf810e0134404418f820a04cc04c812f026a001c15482ad055e093c55e80750afe160c30a860b0b2e16340be80e70fdd04a63e5800681eb1f14003c04d020a001c4098133002220bc02680070ff2204c082813301421f9c07a8099001e04a42ae818f109e063442f886709721f6410181bf038201d2101c34d069e0a7c43e418f800e1fe40c781bf82b220aa0c7c129000e21bc02687f91026041409980a10fce03d42ae8a7f0ad618542c5857f03f6026403a80e9069a0d441dd84471105001e00389d7009a04140c781bf102d07361b387ce831f04140c781bf8266004441f418f809a0d6c270416593ae01340828367066200441668133102a0c2c40b400782ca063c0c6885702ca063c0c687c3020a04cc0508099001e04a42ae810f10c2001c01c81bf142222343ff87e901ea070403a834d036e225c22382c1150e0f2415a81190cb107062c1860b0b1a21b407341bf82ca063c0c687c3020a04cc0508099001e04a42ae8861039a06342bc80390b06182c2c681bf097221b454b41bf8afe18542b5858f0fd5063e2c0812902ca15f40c78105026602842ae881f02ca15f40948007031e15740828133001e026405084e703820c940eb81050266028404c855d00ea15fc2c186150c1615ac2c68863040606fc50987f30fc203d401d41bf80ea160c30585a70afe18542d7857503ba085c26c81d1037e0c8c001818b04ae013c3f881e90f7d080e3fb87e510a221320e0c1050266028404c8011109207020c7c04d10421f0c4088819101a0d4c4388089009a01d42c1860b0b4e1fb412b84d7037213640c487fa800f05940948007031a157442b87c3020a2184178883d031e15bc101835f088515be0828133013221842bc80750b06182c2c6835f088e0eec55e80e8831f1f0c082813301420264178883d031e01d42c1860b0b1a15e42d284b90ade22643f545a58fc62114434457990a6201a0c7c7ff0fd2225c07a83c10b89043e439885d097221e2003c581025205942be818f020a04cc0508099001e14342ae82f10a2e139c00384471546110a003c1650afa04a40c7855d020a04cc00780990142139c178883d00ea160c305858d0fb60594094857d031e041409980990a321434133855d05e220f4003810f03ae07744218a1d090e0a6c26b410f95fa1fdc3e88a8a800f063c2ae81050266003c04c80a109ce0bc441e80070e86043c41c44e783b621620c7c2f1107a0134410880d10e2121c02688110112094426b4165809a04141b0857902ca0a7c40b812f026601f4050818e82cb04a41b0857902ca041409781330142139a2c3c25701dd139e082807d031f155443a416589ba01340828811102e2034044818f088e0f243f6881b02ca161a0c7c04d020a1694407818f10220224411881d1002171c27384f303a6286a2bcc361020a15542bc812f0266028403e88758122054a40fc8550ffe1fa412b80f5145116060b2815b0fdd157604380891051001e164834f09ba041409980a1013201d42bf85810b06185430b860b0ad615742c685a7103e001c3edc7f30fc22a2444c4007820a04cc0508099031e001c00d87db04ae287a40fc105026602843f1858f0fe915e61b0804d0af213c4247881e90e3056c404457985e215e2436c24f0389219e58e8a9b10b9163e07a8a7e82530134082883b0252204c3ec81330022163c25c882f907e21fa2c7c129105d0706403886d10b6224c0b28257031e218c2c785ff0b52070423f82fe9093041409980a101320d4c25c884b0fc61fd407a825701ce)))) (q (q (ReplayFast.packedGroup 6 0xd84275469789aa0d2a311c07909d904b6053812c8c43024c30ec02b0081186e23180148c2f024c021461581e2010a308c4d303e9182e21485588c0f0b5c16a85208c03095c0928a2d037117fe16882ee8bfb0e3c1d845fb8a1e15222fcc36b05fd17de118824682af10ac0ab4577812e15da2f6c25501cd17ae01380408bc7140c2ac408181022b022eec4270ab1174e0b7818e8b9b13344d445c782de271a2e1c0db01c6028c12345c1899a15622dcc03705dd166653d8598850316e414045bd84aa156a2ddc4270765140628085588b73189430c409d84aa0274516855a854b0abc15245b781222aea168c2d1059e14820f7c1ef0ab116d601d8a270ab509962a88595089900f6014803c84bb0974289826482c7058c51945b3810629d22d8c035137d16be0ac8a3a858b07f416245ab86a2295a2d3c159111116960ac88468487149c121439f8a4a0e7a1cec52507390e6e292839a8b4718442f1455f8c3a157a2d0c615112116762e085b48b2b17e42fb458f8bf217aa2c6c5f90bb9162e2fc85948b0f181c2fe45858c0e17ea2c1c6070ba5160630385cc8aff16f4300457d8bda168a2bcc5ff0b6d15be30b85a08aa3188c2a8455f8c3615422aec6210aa1156e04f855e89bb10a44f444db86ba2b3a225c53513e500fe18f803e800f001c548441985a6272a1b6c0070f750cf600387b6864b001c3da4321800e1eca15ac0070f610a7e00387ae84cf001c3d54219800e1ea210bc0070f49085600387a28407001c3cf41bf800e1e720dbc0070f35060e00387a082c3001c3d6415b800e1ee20abc4d10ab105460fe808b056a0852092c16104ae2b9207ac5ed0b75013e0448a8c808b0954514403f804214642868203004227dc50782ad007e076c005816f008204a201fc02113ee00fc0228025141e0102022c02113ee0ab40b7815500f601144068809103a203c45087c104022004278808302ad01164fb8021055a05bc20c883b008900fe00380f480430084092803f009e054403b804082a300fc0278555025e04cc05089fb02a5049628c850d04c20af400387ad0f561e7c1588150804300840c6803f0a3214342a982bf04c22b8c50681c503ea0494005808f00810496010818d000e1ecc07ac7a9107612e43dd4045808a21a2010c03f004221fc00387ad009e024c415884f0ff2146428682670aaa145c01e80f515ea076c0078133026205b40a98883057e0454440854b08ba0f4412a86cd08961d0207ac85f097220ec3ec4021807e00841ea804f804e1554565404d80520f52010c0070f4e1ecc3d1820702b620ec3dd835309721ea40eb8ad715ea07743d2879b01060084191804e807f00fc02680f50249054612986c6824b204c4048811056a0b0428c850d100a20440c6880f0aa6202c0f881df0d5503d6026803f031a20ec4504075891e28f2026c03f031a03d443f885f009a001c3d6807510fa0d8427684fb110a0c244ff887a81eb00fc07a812504fe0254160818d10ba209c15a8a37104e15540a7855b0f9104960c6832081eb20ec07a803f000e145428681250f66060c0a885050936071c0bfc00b1369049601f80f5107604940c1809302fe0616282815083070d7c04985550aa601040068025005616ac4d7834b08760dfa0bfc5150a1a126c0b2c105038d054604982bf045104960c6818881eb054401f818d0fa600fc0c681be80eb0dac14f403f807e203440c80f510261374408880902b60ad40458165114220841a980750afe18542d78a1d058a077426c812503b10596409832502ca022c0ad82b5043207740bf81d7101d05fe00387a103c229243e0415788fe28aa07ec02b136100fe01f884f01ea21bc0fd887f1056055c04580fd158a01d42bf86150b2e16bc0a882b7043613cc4dd844909b604440c2415190fe106444140fd90de20ac42782b70832220c2dc80070f5a02541b6808b03f6285408784f30116055c00387ad0886111c22484db07761fe404f80fd01d2162c30a85970b5e05fc10b81350272077453887cc821f0db4276403f81ea146428682c1007e21544398831056a099c2c787fe807f00fc03b80f50582060c28c850d04ce043c0eb81db02a2209441487ef04ae0ac439d415183ba13740b0855d056a022c1928a1c821f146428682670582043c2e182b50af22bdc25c858f1095011625c88a2807f03d4160818309ba0584003856f0f6621cc44d8831056a022c3e9803f112e15d402281510886160c2ce85ff0b0a0cf403a4151869a163201fc0070f6620c40b08555036e01d42bf81270c2a1a6c2cb8151029e05f4046803e8adf03d416081830ade15f42c085750b0e0ac441285190a1a099c3f7858f84ae1cea2c3c4dd02c2001c15a808b0b0e216c3d38a8f06be110c51a85828b0f022c15a81610b0e0d4c2c6c1d703ba28722c3c08b056a058400387bb06be110c22383bb0b06166c305858d100e027c2c3458388920234012803f0309160607a8581149204a22c0c2c10aaa053c2c084191069160615a84190ab61f522bec0070f5629242bac553147e075a2b7c1830312292407a81830582043c2aa814f04fe209c2d887c88ab704e434d4189800e1eec25c87a8830703d40c181db0312002c2ad80770aba010400387a70f462a0c15a8a148abb002c00385b28ab7154c0eb81db032607dc0ee87fd09ba) (q (ReplayFast.packedGroup 6 0x130c38b47ad88621eb44cc4a6384f21972146c28d05261c4a38ac4c1098612fc38a4a5787ea113238fc4c3097e1c7a4e0c4b113812956258854c94a703240a94a4d86c20e0a525c1c3148f128424e836b05f92916166832e947f168c2f44a3d8a561e82234c53b08d2148251dc02d011e017a51cc51b0a2228e2392c7250e5128e60e184a48f43148c3d047d788121f5a51bc4cb08c212bc23a4a358a561d9a519c5390a41117e22f84748c9f1ca413d864e94630e2c40b4a2b85ba205a510c28f0aa1287e058864e943b0d6c1964a1b878223d23d4c47d08ee0bac3d44a178a76098a50ac4050a6a1532438c4b510e1205e2928816942727841614a11805e0182507c50f08e9282e23084af08ed1f263e4839e940b0d6c1c149c780f2271a501c539094927ee03d82aa93ef01ec19847ad8bce1eb24f9c011001a037a4f4c2770dc127563ad82750ce527461ca8014939714342ac41a18342064c23b49c783b6004c19849bf8b2a114a1b3c36709d922262588888937317ec23a498f896227924c4c2690da5261605b80b30c5d260e1cb85208bdf17942f74283850e0a0a1edc0b707b52546175894f836211ea4a5c5230a4a1cb2443c2790c651c961388724908f1094423444187fe11023a1c1670e8518061038600809f07ec027414585160512442c885110d069e00e81a6927f025c54e42c581160b1248fc16d115d245e04982269223023c501490f82620044097807b066205ac01040a982da02a2456c48b1159242e12a88b0894703e42514905812201920a8c1df02a122c60c581b8912b00cc0704811912a20444a848ab821222dc07b88b08a5f10841d9410b8a5e14b43cb41038212040c08588aa920714f429d830091ff14ec230849a91a7148416888cd88d20052464c2cb135d17e624685f8917306640ec40a9815204ca459c10d010e00ea457c365088522b628785150a3622a60ce81c6914f003417e4853890e214a451c42b02a5228621383b691370e2c1cd47c587161f123ffc7ff08a510fe22c843e88b7116c2ac48998282012e041804a912f274417a43998732148244ac141026e2412448c167078203a2447c4290f65223623a888b8a360eda444c46108e9022604481fb0b4217142b5800100750c4e18683131191221e443898306322612443c315062e263a442c30b06220c3c4c444418a7a1102441c8d3060e2332440c03f064121fe5358a6c90fb118423b487b8a36143c1e9457b896e118423d44a3840e15ea24fc4a30a1e127a43cc8e102b2237243bc877129e04f44874877828204dc48147bf871e109c3df409f82be027a43ac875115e229409c88ac90eb21d4454813d117121d60a08137114d21ce265847490e314d42a4486f87120e6a435c103116521a607d88aa90cf22cc07b88ae8213043408480ff122d219629b854890c7078c111486189a606bc42fc7cb048d2176269847c90b711842504859871227bc22685e10bdd215e00581c490ab07ec0e8404581fe0112429c209037521460068013133e0ed2427c4930c09213603c84f08b2f0b34195417d8b2e05f2425c19d03892126176803308f5211e0a78741108b028409948438a561512420c53d0a4120f614b883c8f9f11dc23a80370f9d20f62648049067315742c18338907314f41e64837846a030c125483589aa01740f948338062019a418c4d3035e07d2417c40b0a9520ae28f82468bbf02c42ef42bd855a0af2414c2270585209e20087c6904b1474123482388420fec3d94815924e04e4471441b8646106a2efc38907c20e722cec59d0bbd13de2ae856509ed0a0614482809027204c40a4821855a0afa409c813125604f44854815902a252a40fc24d103b0134161481b92a6256409c89129033155c0a745678ace0e722ecc5d90c3d205e3e4839a902b247c0a088fe902704dc09c88ea902304f4488480f8332071a406c03100c511061c783b107a20f4c1b484408503130c0e98280833f067c0d0852090170b3c1c782ee813f027c2e24169840e05a453641a78316069a080c10101d920261b58302900f00443fd899f01b52016479810111b9200e01980de9003125c0e447ff8b2a154204dc09b013e237a3fec03700291fee23387f98a7614823fbc21d09aa01540f947db88f61344269806682cb01e40b2436386c61f6a3fac15914aa03b23f9c1ed0fe3023c03147c188561f023f7cac302991fb6206854e8faf10843eb47eb884a1f623f4c253127d0f6e1c483db07391f9e212845c8fcb10842ac47e388420ec2071c5370f450376071800901b91f860d782468fbb146c23a47db85a60bfa3ecc4d30ab11f5e22e87d58586174c15f47d38aba159427c47d18122018a19fc031067e1f3e16682ee8f9b12d42a747cb8a3a11ea3e4c58d0aa11f1e29a854a8f8b175c1cd47c3835e092a3e0c05d02a51efe17383b68f7714f41eb47b984621eba3dbc4770a2a156225ec55d0b0e12f23dac51b08ee11d401b82cf05dd1ece1c783b28f630b9c23d47af8a7a09823d6c5f108991eae29e83ff07a11ea623280148bb317641ce461b88ca186a3d3c4cb0ab11e9610f82c28f4712d42a442c1843e0b023d0cacd0a890a0e11682828f3f0d7c1bd807c8f3b0d4c2d0479b801206d22ccc5f300f9012e0be859900951d6601880608e870f042d589d101dd1d0621281528d9b) (ReplayFast.packedGroup 6 0x14640ec8ac70432105c19281d30c8d252e215806300ee2be20a4c80d0292244626585590a32091a0a4c14904992036265880d0852156428a894b0f62287409584cb08521564010851508f600c43d88910929704ac265880d08521564524802f0f4a0b0c0da8191144a2202406c12b0996252c4fb842b0f4a0b0c047880d156f141423e4aa1956e1cba51ec2790c8927de265894b0256156428a847b0f4a16da4a5c12b005e252c21587a51541252e017812b12961e943a4494b8256132c2ac802f12962874010891192221e94031494b8256132c2ac802f149201740da800f0026064442f894b023e2b124a5c519081e2b3415f82c3055a27dc440485f8026003c0998a2f00f6051e1988020825704ac0a38429150e03541db88418a3e09221f5c501152e2afa0a3c1470256132c1f5847b0a2a2c0a1f5c14707d600bc3a4444780ee111a3abc52712951d261ba87d0828f051c09584cb150e217c0178b188e8b071c566473b882e0c921b4c36905fd1c4e1e0809e8d930a6c3a24501846221020a3c01307d60034265812b08c611ec0da8475146e29240ec850114ea0e543e88147054e27c4118853d0c8e14840e98218828f1d240a386c90e261cea364c27107de1b220a3ca75149208c44f5853d028e148410c816104fe060a280c013001a06d452485010fa11c4e56385191351140625385010e261d6c3ab84c3051228f2280c42b164a27c420b83250a012c9e13d8644964b1c1c541c2710da5282e0c4832091a312e41b643eb82560cfe4308a8683df0c2446841e9872e02aa0b1c3350dcd04ae0188a4909960fac50584af164a10942db8051035607bc0b18adf05ca005403e80c10255058e19f8031099604d402e8051035e07a40f581ef05de276c28383210042086451782670596171c5628183150607e415a8203067a0854078834f02c52c9659285b6963326ac58a8b18964b0fac2658a0b00ba01440d58b25164d2cae29d8b29961e1482593c4af06fe0d7424f88ff03892c96272837e96470b2c58a4b218da60a6c3704b1f845a0a02538c3f514e12c7603b82a8963302fc1244a978a7a260a412c82508ed1c8654b8720962f11dc28e846308ca092c05f8014962b08cc11a8014961f08dc58743eb87d616de01885b68c8f191c53d4597867e0d6c2cb43eb87d62c4e0d78a86961f08e400a4a8d828e04821f5c05d148a00c41f58a8d05ca193c06a883695a70c942ac41a18342076a546c3eb0062017452484cb05de004c5468ad3038e22042ac4ad380620174177801315a52a360a4824d0c9d29ee5468a7b07ee1dd2569c1db03e10fae26583eb085203245698558825704ac0a64ad380422b4c0a643eb89960fac0f8803100ba29241778013038e22042ac8a49161b052408b43eb87d603245248116906f20dc125823300292c2e191876487d700c402e82ef0026076a19ac4c106690f861f583e0951314f41cb82390a41255e214899f002a03041d9427784ee1d4e25586da84ef09dc25586be8e73255c394c3ef1511193e394864f0e711ca632c875b04f21ca2327c2770c9d1d363dd840e8e931d243a683ed0ea51d261f7874892af1e041f6879285630ac415989569613191413a86c495670fb45594b07886219aa39dc6df0da209bc32146518ca209cc32246518e7609ec3284a878e0e27a64f486c48147028c0528520931309dc25686dc8edf1bc41ee86f48e9f10ac34b47478d8a262437046b78d6e1af232ac43b07ad194e295878687e71a9c54343f187e60fc41ee866a87e71dc41f4866487c30f843a643eb87d60f7c1f583f30ca90fae3a383eb0ca5195e3b783f1160d0f863a783e10cad191e1f783f90c8d197e1f783f90cbd19261f383f90c91127629c849c8edf1dbc1f48662960f0f743344b058a5a1e22581c4250ab1275603b82aa8e73275439c4b018a26152a57ec2cb06012bee29d849c95f301e4509444780f2111a57bc40d0a952bd61c5838d0edd0dde1bb836f00f92bbe21483b294df2aec5374ae58a721484466c46711992b8e234801495b30b841db4acf8daa09c43644a818d8a1c9613686d28d4f2a04392428d851a1a9a543ca870e712b3629e8262914709ac337405980b2228a551caa30f212b2e303830495930f441e9836908852b160a6814f005a037a54cca9908e928862618a20958301ec1bf4abf872a26aa304c60908992af651f899895770d94196477d872a14823bcc779095e1df255bc3350e55199e1ee83f10ccd2ace1f183f70cbd2ac606881b304952aa60568248954f15242a78535082118262ca8608954713643c64aa180c6023c1614a9f88c211e254ec4cb14152a6e265847c953300dc0da433587160c8c1f682dd07360cd42c185da952f12ac38e4a958016004c17747f988c21fe2376c4ab0dd92a4616e8764951f0b8c23d4a8d87e229ea1e6c9d707992a261fa87768e930fd43a44a878da209a436f4a8184ee09b43634103820622aa53dc66d07da198a53aca7b07da0fd453a4a7f895a190253dca7f07de29ea53fc76d07ce1dd253ec2fd093d29ee1ee878294eb0f8c3b74a738852032420583b30a2220ba20ec44d0bde107235bc4310e611a9e35b828f0d4d1b0625686c094e30fe41f3866694df275c1eb47ad86461eb241fc83f069529a630c85e51345165e173859694cf102c2a74a658982))) (q (ReplayFast.packedGroup 6 0x81c51181b88577094c47080fb02b20614472818b040e06e430085a911be273c07683bb07820ace47a816d16bd06165b0809511c20acc14c81a505b6215c55f8b73030a23a415d847b09a61aac45c8b6a96e70b6c0d2847896e329744714aed9162238a152c209012a2292104c4970411077e0fc81df054a2bb2485c7df1216093c46e80ff01d9242e4d0899b041323bc247831111ed02a6054816f055a1ef412c825b0c0e148424a836883770eec10481bb14c2242c47141bb8b52273c12a80ec800b00140dd41658926059417f448588fe121427784fd11ed2dbe049807c96db0d8421f47fd85a21ff200bc7bd15e600ec47180170322007c00a82d111d92d0e0fc81fb03fe239c4728b4311f12dae0ef88e6943701e402045c78b8e286a5b4c355166623d2184c30911d9215e42b804096cf03ec4704b65811623825b1c15d11c1013e02788dc96c327fc4764b5f86be10fa49ec487058e0d5c17a48bd93fe21ae269857a80a301440a943cb848e27ac01980da878f0f2c1e385208227044c45e80ff1279044e089886a8ccb1a4c3324b1b961e1eba519c53d07a1287e07c80ec93530dac58d4985801a0bfa4a3c03501c1219e08c864e8eab203c30281f48b5f0d642d74693930a287c349410982121d544334927881a101421e414582f20512491c38f1465247627688fe92370e241ef839c90232044491490789aa26a240ac815123504f64838947027a249a484c13d121121de43b891c8f5313443d44b5d89a211d25adc0bd07fe0472445c42705ce222c3d8494f89a60bb44a74b5983ea2d5e047806096ab11940d587b096a70a5c2af4aad83ca2ab25a8c3450eb11a7e01281208d231a7c0598690960f2c1c3374b4f894a212c12c8520833707140cd8246969b0f2420c4b4b89a606bc43e4b4989a611da5a3c42705ce0ec2046c08d002925361c783858a7a0f4a031c52d08620e12012c02500c524c60a382cd00411eae1c787aa9253208c21083fb006a0ec220dc38d08352496268847c921b10a41db48fd828204dc47e430386ba0c0a480c901027a04dc4864901920205044a6491d923a23ba45bc8b711c9248e4798925027224c248ec92f0272248a45bc91d027224a2088c0fb021a044445b4b4593fe047a49bc30f062224da5a1c199091e071a4fcc90f030521a603b807b07011d56083810910d108ee009801104751a8e04982c2847708ec168469b812a010a32cc199038905ee1188033049105d60ba87550cb205dc34d417582f61a8c0ba866e82f705ec0bc862e915b22b44fc4b4186b2113259fcb39161e2b3259ec1c303692cee58a80150176092259cc46705f212824c1c23113061d1259bc0d513d52cd628f851307a1272615182ba879b27241e646e5897e13043724b33812a05bc0b845cb8bae172a266c4cd0bb92cc605b839e8acf159c2a24b2f89a6222c23d4b2d892e071a027c255009d100629a84008e9f01743a7495189aa25423d8c4d10f6129f62698a7c912714dc57b40f3912603cc4eb8020900f004c4034b258b5215c401d800303752c7e1ba832a9633087403e454d806a276c06d44018802153257cc1af03ed2bc601a82ee8a5f10242974ae18812117246cc63904f21ae2465c07b09d907be44288cb03de236254bc3d306d20f4246bc993131a0c4446b408d961e2a5a031c08d00c525c623182e508e90ac61588971056e2562560c47d08ee118c1774abf8a3a143c1304aa182de0aa254cc53b094129f623281ab08ed29ee48885589007054c0a780a110051d6e01a80de8d931b243ad4a3d80f60cb401049f7872a0b623bec53d0ef9194e05c80aa8217042c329499593620c9238dc53b0386098a041c0830e0d1bb60d98b188107020c13d871b0dd9020e04186e09307064456647fb84621fea0ecc26703b206da4b6c2e507220eda4b4c539130511161af844492bb0cac23187ce928b12ac380449d893a29f248acae1029d1c8611883ea8e372c944f886448e1701dc56046ed81062a1a280c03708e9088e58e822283c32134111412b80f2088a041c12b0106109428040838256020c214850083b3075c35981e10431020e09580830a01064e0c981d88a03053c0a98aab057d065628e81951531020e3d287390105058e1618149809a047a041c42b0aaa0524095870b0e360afc161896d015a09144fb8163035a132c28287b50ff2071c04184750a1e098a041c4cb0f6a1fe45328523035a07640d989b1082e0b6c2368501087a13fc04187210dda0e7c2c682890aa1020e4ca896f12ba245446c8993128a25a4102815d010601124fbc2bf058610ac1108ac1055925b60a589eb15851c6e56380c7046a27da385c42b02921d5c3cd8a3d100603140da8af100260cbc17782bf05321c2c3bb871b16162a440e9896c947b05243cd812b13ef052c099894b82d60afa3cdc00f0f35052609584cb0292156428a847b1223053c0a9885f01422aac01a8021059a0052406c72914f51e0651e86c48293132c0a482c30a0a20923a4c32f08c60b3423d41498856132c0958149057e0a643ab86fb0e1729945508b1f0d65191e14482870e15058e3c081630f25052610f81f6825720340a4812b084a244401781af0e910526265842901aa156428b8519076e2ac412582e7035e1f42095c80d025629240a481ad035e00bc265894b0ab2) (q (ReplayFast.packedGroup 6 0x57c0dd80030402082c5b780451149082e0e6836111f1078e007827f03c5081e21f88f2839b027c477812311ca121c46e81cd04aa06f20e6c8dd0246239412a809f11de0d5c46e815f0376048c472848709ad06f604f88ef11ba0264001807f00fa0d7c1ad88f50e8623c2091c1bd0246027c477800f000607340e2824f047202ac1cb81d1069a0d5403e844711e9074646e815f037602645b389d8839b11fc04f88ef11ba0264007800300fe01f41af835b038a23d4478824f0e85029e12a88dc813f027c46e80a7013e093c00781c481df23e447b80eb84a6081a053c25511c9027e1ae8009013e26d4452409f839a23a400882fd072e0eec17f88dd013203ac1e488f502ce03bc4e780ff16ca11fc46e81bb0f7a2c9447281d1092e029c47c88df06b2027a075c1cd11d22d9400882ff08fe0bf41cb89d3037623cc1e8880501d6273c59288e509260c6447b40eb91ba02641dd83c9100a03aa0e6c0030399082647080f91451081e18c88f28403000c03f8ab483c7076c47341d1892a126429041bd801e071a0ddc1bb037a23e410288b8837b0d840dd800f0006076c47381f911d22dbc4528209038d06ee472820114a2239a0ccc15911c105b611b8a3908d105a604b8003156a23e431088ed14c2238c0b488e5031605b40bfc1cd11dd05b60aa88f510a616b42e488dd078224f20b4c003012e2ad447c815511ea0d64020800d14c2238c28289170922215c0b288bd049e23bc2a581bd11b905561af808a824b000c03e408b8006025403e408991c223740ac81ba805311e447140038052000c452807713fe297454d8003114a01dc020800d0012297401487a910d100a6470802911ca1ef409288e903f6022c044412580f601dc28282270706269c434408991c2022407d88dc8113049447a81690111049646e816d11be05bc475802911ca095c0928a2d02a905a61aa817f11dd055601488e5000622945308aec8113055427389cf11ba000c4528a6111c600a447281550112026c0b5860111d5022601488e502aa17b2001c02911ca0664475816b060a237446f8003139e16f2001c00311ee0664475816f11ea0c144708087011223bc0bf81550ae22bcc471816909cd05fe1ac835111f2074447841698052239410081fb02fd02260cc88eb02d6237c470808702de23d446e809b060a000c47b802911ca05541aa83c11122022438989cf11d208042b888e715e605a44714199833223720e8c2d30bf1066601488e5040e05544708087008905fe47388e902d3078c49f40038006021c470410589fe0e0a001c2a1060a00a4472810511ea05fc0aa8169062e2bcc01d88ed11c6000c4db847f03a2215410085ae82d300a4472856b15261f7c0b488eb02d623742de88de830b067c0ed417f80f601dc036810511ea0d541a888ef11e20b4c18b88ed06761c2c58f8380820b00a4472815502de237447584a311c103d603d8077070503a60ff84848053237407a88f900520414074402980ee00a430a8184805323dc2e3824f11c203d447c88dd02aa05fc01488e9011607fc27a80fb05760adc076821b0ac616420c2c5c701ea23e446e8101030a23ba080c17f0926071a074c8dd02aa229418288e1010e03a447983bd0202273c2b8803b06320c3c00e88f711de213c47140f5856601dc005804111c2229446e80f901d213ac47940e9914a021c07c820b11f20acc0c8819911c6239c00e803b0ad615cc3ef856301d223ac07a81510b5103a60aa816b054a026c074420b914a03e4043815504a604141058001003a276447181ff040a16be4748ad711cd082e1828155010e04142da8a1911be082c0b588ea877b22941dd88f3100a0ef41df88f511de05b42d789a911be238447b88f9010e213c08285b5003a238a15dc0770576196608d804285770eec03b865911de0f0447a816f11d60aec5b8465980f601dc45380408b8f01dc42b418586ae093c53088e3112e061447542b3838e123c59682b311dd16be0b788dd01ea2382159c8f7056623dc03b861d061113ae45281550322238c00e84eb11d605ac0b788e111ba026c47a8087077a00ec51380e889d723840cc88e7053222940c888e3003a021c01d85730ac6054447484eb11ee03d446e45a991ee13ac4744305821a2382129c35706b20d4c47788f5169a23c2082c24f00ee071432c819111ce238c1028253060a0414452425384a623aa275c07b09fa123c275447988e223b207ac8eb04a603d447c88a5010e055423c88e3003a16d401d88df0ad605b43ef88f5143e0eec1e089a911dd11e607a88f9114a16a4150c31111dd03d6452847911d6094c475808702aa297c07a82a08b530644596448589ea086a23cc07b094e22940358205041607fc47388eb11d206640b5816f11c2237446f809b11ea03e456b88e3003a00ec2da856b049e1f7c0e485a711220eec477849515fe11e2182c16f11c216bc47a42a5860a125c15285c711dd0c161dd8013060a23bc1e083bf11ea23cc0b78b6c860b0dac18242b386222292014c093038e0104014802b153d06f615d88eb11c203ec0ac8a2311ca06f42d489cf01da039c1dd83c10566026a0dec18b10a622c40de88f903f60d8424288e89447238407d8897812a23840ac89ff00822ccc476800b11ea0b1c0e383c108fe225c07648b9831a239a300c2530316) (ReplayFast.packedGroup 6 0x91c28987a282b32c041234151880e153a012c025022d05364c185f68287074c141413f87c610c4132413b85120a14344408986ca0222092c5250f91048e30382fc8227002c00780da8223053c016814c81df02944e8406384621fec57140478c3606bc00f402980521c1c2138029008e03bc2608687075610841ec840b07fa19ac3c28177022227ac0318730822319ac39f811104d61cc2088c24d154a0422077c76b07fa1d82023c427008e1ba2031c527052a1ffa023c3d908421a1c023802900c603bc21886fa81f3181c18040ef871a106c2f485e70b4617c44f7844f0f19018e1ec806301de102c3cb832308620e3455e89ee81df0eec5838671071a106c51f89ee808f00a41d484210aae0f6402387ad00c71e4c205866e808f0eec0788889082900a601484270646155c21083ab07522c2c023865d04e609e4088873c808f0f641ff876101de018a014c68707520eac21384210aae0f64023876501f212fc5328769005228dc077872b146a151430685e713321d841ff8a6281f30ea41d583d901f104464f5872a81f3109c291855701de03e42a887a10b1e1424093841e81f3109c14a82970e5600a438b40ef894e12ac23a84610ecd011e02384210df500a60d78028808f0ea42ab83d901de129c22f80ef095612b42608523008e0cdc2c1828b0ab9011e260804705161ffc2ae84bd02e604e42c3841d097610cc10284e30afe0a72077c4c10a4603bc19b80f90a1215143d08613028626fa07cc4c101f21ffc09c8a6881f3050c09f84530bde268a077c4c10a4617442e785830c1e17942fa855d0a8a114c09d8509134500a62ab80290f96092a076c29b045e15a415c40eb8a1a26f2074cb150495039e17488a0817305ec2fb40a988ce0be424d40a784622b3204fc23108c20fac54e409b89aa07da044c2cd066101fe2628a2a80e3004400680d880df10c43c4406d899e13541c0405f8222044a027c38f168d01161ff87b280530b9417683af106d007e269847a802f02e43e0400583a625ba001c09100bd000604488a50002013c47481ff000623e447783110245000e00081fd11d607e447381ff11f207ec472806f11ba00a403f80790112229404f87bd092e268412c825b159603fc1dd8017121615aa000c0450112007c47888e101ce23bc46e88a500062394000856b0fbe075420c8363077611fc00285a6803f2374044835306a201b2000c8e10006239446e8089114a03e4014804501ce23bc03f803b003e000447689b7119211fc1dd8b25139e169a001c089114a01c402280e711de000c4718191109e2004077400391ba022445280f9009e23a4038802900fe000c57985730ac6026c473815103be23aa04dc5730ac6013c4748071008a039c477802900fe266c4d0849311f223dc27a80e9058a0abc4ea88ea80e3011403888dd005201fc04488a5049e026c10488e48137093c07388ef00e22374014807f0112229407588e311c203e457980a714be15ac04d85630fbe03b41dd84db11ee02a44d488f8815300a404b88e911c2039c47784f506b20b1447a80a911d503ae07388ef109e23dc0c88089114a071c24b80eb11f1039e46e808906ae0d54036c8f900da23d2022c8dd0112229407f88dd0332011447288dd005201fc04488a51432000400e89d91622238a022c8dd005201fc04488a511c20564022401f8112229400f815e814f039c5138af2811706443fe404f812e00a643c802901162394044804e8117000c52c88f1014e022c47740a780060702045c003011605c447a408b805202244528311024623e45b181ff069e2d945368a6b02ca07fc5b28089114a1e742b5847f0c0a238c1828af2805323a404588f70a0a00a41ae87bd014d00a604588f70f7a00a428280a7844e0e0405389bc805323bc045812511ee02244528003031e0d6c47a88f102ce007c00e802882cf057c2b589fd02cb16ac46e415f8112229445988e082ab15f42b94125811604944728003024623e4243817e824b11fc04588f70c0a203c2828611044d022e04488a500060c440bf4089811223dc04588ef13fe0c22045c35d0115022604a865911ba055447a808911d2049447783c102d2141425b8617080a1bda044c15f094e048c47c88dd11c2025407d8041001a26bc0b2808882bf2d0c5b284a7024623e446e88e101f6055447a835902b223bc4da83c1001600ac43f88ed127a0b1c47282f508fe057c3fa412586ba05a44c283d481130224472412391ee048c27d862282470d84092404f809e2292053c38108460e0a039c097156901b6452834d000601b447280a708b21e7c03984ee814f0d34001844280e7125c247893711dd01b6036807100e6011204fc0030022027c477812311be029c1a68355069e23d4478832b06ee247a0afc24f0391029e05388f502be027c47788dd00060d7c470807d02b2025445280f902ce0eec1df820682cf23740dd80990b89057e0018328814f003c05388e510da029c47288dd02ce027c47783c103760264545800f037a11fc0e340a7814e027c477815f11f2121c46e8167078206ec04c81bd1515057e470820111ba059c04f88ef078206ec04c80fb0b89048e0f188eb02be23a4001812311ca027c47788dd039a2da445288e114ee16920e6c1e311d6000c53b815f11d22d940e8415f839a23e409188e511ba))))) (q (q (q (ReplayFast.packedGroup 6 0xb063d284cb094e15cc17182eb161e13ec2878477036a050412e82a3058115ce4928475032a15ae28784fa8ad326ac231872089cf065423b44cd8886150426584a7082e0b9c23a85150999110e04c85410996110c20784e68ac7143c0b3418f835a063a27dc1fb04c513d623a84ef8a1e126e28e85150a36059a248c0330241110e253897105ce0a0c23a846505350de61ff804e8573118c15c409981320b8c1758b0f007a132c253834f8e8a050456642c186f20dc403e4099894e132c23a851d124a065c3a2803d8a82020c26584a70a7628dc54e8461006e00f4160834f082a29c404c8971148e070c53083250975026601e85410996020c51b8a9d05820d3c5388415013200dc25387b513b626c419280630c9d0d3e01b84610a76129c1a78971148e2c3c0e184bb002a267c14d83c7921e02aa1a7c0370a760bbc2078a7514c20c942d8811c858300f42a08099146e2a7401b808305ce0b8c2078a75161e2984192843d0ff20b04251817512b50b0651b8a9d006e0b8c29d84a708c200f452381c3002a15041738a75081e086e5308189864a028c08e403d8a82026451b8a9d006e118429d84cb094e126c01e8189043625c41c78b2b12622c741bf4189894e14ec51b8a9d006e132c0c48971071e0ffc3d58b0f159205bc3d741898a8200f42538099146e2a7401b808309960bbc3da82f914c206643a68aa10f72022e1598116807b129c29d84610936026451b8a9d006e0b9c1718b0f0116105c406818912620c9458e803c8313118429d84f4811702640418a37153a118401b82e3161e0b9c19d89ff068a0de40c487f90e42022c1a7811883130c840ec84ff10c60622045c4610a76129c54483c70116216a04cca37153a00dc230853b08fe132c12784a7088612441608971148e070c53084bb002a10f45228adf0642026419e82fd056a1d0c10142c1892228dc54e80370a76132c25382ef0f6a276c2078a750596216c53083250ff2018c12c82c10329124651b8a9d05ce103c53a8a61064a0d043d34443946e2a7401b84610a76132c253849b09de110c10d8971071e2cac49882a313c201f404a809103b1086e17787b5082e086c24880a8888728dc54e80370a76132c2538b3f03862984221897116b60052221ca9d0a7628dc01b84a708c2126c26582ef0f6a0be43dd870b088513be253853b08c2126c51b8a9d006e0b8c27744f59512022c13144ef961e1ebc275c2a31425132616e84c9102d02de14a80b703c504ee145813a89cf046c08f80271369138e27f82c289b70a8c15f44d7822e18741db449b89ca0bec24d44cf960e09e435b44c180ee01e422143b38a4215541d944bd9102076225dc99f1655128e4e288ab160d1266006880688d3035c23442e1884e12641d983b105c20a6a24cc4270722267c14d82e90771125e29d8a4715320e4416587e2892b002402b814a8923125c0cc448583fe0eda23cc0a1026111a6061801488cf07ac4234243871202dc121839c88bf0e5457242a587f60a9222cc425057e1e94156816b06ea053c08887d088a30174215814e889f1f543f34447819e27aa21fc43108a110ce0f881f5011e08a2216c07d01221d02032c08f00c9107e1188122883b135402e81f488370b844fa43eb83862bea0c3c1af09a620920c0c4d1134901a60c3806903010f562168558832303540c8409b80ba026a1e8c0d5108224321e4c68b052a1c221e0c0cf049a0efe16183bd809a045a1b2c51d0a26146428f884b09410d6628282c2804b00940a9428389a20b9c213888c84830a541ac419188520ee20a0c465032211da09bc137102904f612086b6826f04f40a0813711f50676042802082030b2c4d980fd06ca0a0c015810114c2286c16583bd0932125c17e838f07fe0efc05e83c1033a00521e0c08512610efe1de87b30aae21f21dec2ef09a221f21b2c02b00820b2c481802b161e281c1304359966202dc121404b804604e402543558a7a0f4c43d85170a3e02363be808c84e31b2c36b82710de90d4e29d823104c10d4633c868504e219ea108c7030d62084436f434f814a225219bc3a713890cae44a894708f50ca629b882e86470d243ac412d82d604b215cc2b91385052e517814a862f025c1c1430987ba27742e5831a860b08e40554045871e01141ff822f05360b2c1d842d3887628ca163c3ef0d410b1634980af8cca1a84057872e8577004400680e085730da443d42b393b6251a152c38f0fc502c61528691016202bc39642a58cc618b405b864c854314942938726853b149429386b88487167412141858a26146428f8184853702f40668014805310a401441df8842077a082c097020903ae21180ea815314e405442838126215a12bc11514b5094e2138ad883b3290c0ec422f87fe253210dc5391671042e2a0810a84170e3c494420981222d42103c23904c5080629e865482f705ec32b41ff806616fa07cc50f0a3a145407c41fd896a17ec43941fb838e1814232847683f31184087849a8347070c0d141e38a4a17620efc4070765074623087b0839b278c1e241c188422b820dec4b110c906ee3cb84d90f3104161b08104833314e41e9418f9676032c4f5417f89922d4a0bdc3e70cbd05de55986670cc20fa43b641718f36225206fc035075a276c06f4169896a05920b3c8a904c50596265847682bf) (q (ReplayFast.packedGroup 6 0x1ad21a8c9970db907160e284ad0e0904661e48119052e1a3a138c6cf04da1b020e2c03d094e07141388b4b0d4d09c60e28271007a2b3a138c543038a1504041803d06a209c414b82910d5509c601e81c50a8228dc16d839304e20e242668816872700f454e83eb146e00dc16d839309ce11cc26186a887d7071401e86a6857b232424f41c58de61e940e24243852a090a0e2c3ef09da2a7451b80370a82132c01e84a713fe0fac0d681c504f20af428689a505de0b2c271849e857b103c192855906820bbc165849f09fe1c2c15e43eb807a28dc16d844707d513b63d28a3705b600f41f584e7953a28dc01b82db0a82020c01e84470726125c23984cd89861aca24bc28b051219d2239caa90249111e13686c487d71aa4261828914610e4e253836505f22c520a3c461094e25c423a8a470386051a17ec2e316b90b5605180da85a700bc019815284f3118442d82cb148d063e1cb8276828f0b940a3414185ce2d72091c99f0761046611e829307910266231839113bd018e261864a807b00f417e803d00c6026408c81230282154c0c782310ff20e441c989ab05a5063e01e809900c6046409185828283118429d84a710fa25c423a8573148e070c0a382d51696160a091c4470812048c26984610842129c169849708e62ba41dc41238842129c4b884cd0282048c4cf84e6823310841c783fb1046082c17e87e308c20b945958119155e164208cc4a7008a1eac08783ea813300f417e8119007a09e42a984a7169611842fb87210132063a13cc53b0232129c43e823108c211d413c8b4b007a15042b982d50ff21c8416889c50826040c53f42d58326086425681d30d5d09e608c8231007a129c2fb81ad036609e42a987f916760b541b7c8ff013213b213cc4ad094e118423a82db023217dc4f88b4b047a00f435786830dde0a5c1c5857d133a205a10dc2bf0ba6117208cc03d05fa00f436082790232134c01e86c1131206561c182c2823314bc253846108ea046453e819514c200f403181170d820acc4c484250ab20b0c0f58910832b150c01b82e30a7600542308063007a129c10d840305c60dbc0a0411988c211d401b853b1402065408c452f8a5e00f42c1c6c104f309e453f457d895a0fbc377452f894e11845a4803d0d8214bc4c482c3044e024c08b452f90fa134454f8af1059623fc3118099070113ee201811e80c700f403182fc89d7134c57c44e588c6119423444ab89de2d72251c077044d107e295871c8707025c113436b89861aba17ec4ad09561bf2169c4610a76129c23b8a9f0aa60bb41728a4b0975063e29d81411402107c48e414788c20bb425d414185fa2472091c4610a7605041f5836b10b504660da8141159a291a031c461007a1504253806309a611d44ff84a708c22d240d884d308ea29f404c853b01ea0df418b8383068a0b9c1718b0f002a26ec08c8417101a0c940468b2b0246128c46b41198a76063c15481470f5e028c2078118831f1fdc2ba80a3022d018e01e854100c502661ae836111fd018e230853b094e0df42688b5d10fa0b9c17189ff00c626ac0c78417101a0c9405189ea80c70df4268887d08c22d7401b81b507d6188c526403d807a018c169837509961084266854101060dec0308099094e25c42728a7d133e15f4273c29b0a5d02661b9837b0996108426684a714fa267c4b88b0f0ff201f4521809909fe0bf447f44e5843e290c2ac44cd80120bb4242c4850b0d0b4e01e83750a82020c482806305a62512242c4a712e211d428d85150a1e1212169c37306f6132c25389710a7628dc54e8461006e27fc03e809905fa291c47f81c309fe076425d4099871e0fec1694063807a018c2a08083094e0dd404c84cb06e613342788506899b00f41b9837b00c6150404184a706ea02643d284cb14fa071c26681af14ba2574440845b09ca0acc43344e5894e13d2266c03d00c6150404184a706ea0264265856b08ed026626584a714fa28dc230809903b6133410481f2899b129c51b82cb09fe23fa031c03d0a82020c4a284a7146e2a7401b84cd00220b8c16782cb059a280441988ff00c62984272802103b213ac11144cd88c2129c1ba8098869f142429588170ef50976151825c84ef14f454b4099899621cc2dc8476807b026401e857d069e111c04c803d04ed110e50881f2869f00f404c857d0a8200f426584a7069e15ac5a28872869f020c26584a7081e0d3c2b58239046211dc19583d594c2045a04cc03d0886133427380990996129c4b88573020615ac4248873161e163a04cc4a70a82020c04c844309ce132c2b98541101a0c941ea44e7888600f42a08417082a14f426584a70f4a13ec27382310329110e2a08083007a026422185828b23150c19245838f4a132c2538583078215ac4398477023606542c7c3af139613ea2b5c51d0ad5160e25384cb0f4a160c11884fb0a1a0f522c1c58308fa2b04159802b0239160e0b8811a8887129c265803d0f4a110c2a08583081d161e253847d08ee0bb430d45838782132c273819509f61434287857f90e6158e1d4855889cf11f423b83a10a2a14742b14443829a0d3c28e84e68133110c01e80990afb133413d87528ae72a9407e847c899b12ac31f42c185ce1f745a34099807a110c04c8a71099a132c25382c1017208c44d884fb064a143c2ac834110e5) (ReplayFast.packedGroup 6 0xc4c2f640d5835a11840c0400190ee21d418589010002035409c8920830325a422f801481ab24b4185892e81a314e42e383d68027004c32183f50c79004e1fc83f70df10016002881f002500160098005018e2aba00dc5f70559004e00280d108560afc00989eb0fdd004e00280d501a2069c05f8013035e16d4258801a80270afc16185f704e2004c0ed841d158617cc11340d1800a069c0c080d1035e0652068c30101a217dc0c843018586109412684730e81064615f82c3048e146458187f3158620620c0c005030206441e8841081ab06440028301084a0afc0c0841301aa2cdc3f74301881e0f0420a4191834e00140c8854b089e14341664191800a064418082e30af90c0600281a7089e0df20c8c005089e00140c88a75064a069c166c15706f908ce1ae8316834f00140c081a7099612d41e88549154e143458141a7810600120c0c0c7022d026625a8082800b00141e085e9013105de2f782cd07d5026600280990302091c21085190f4e05dc1198181800a060404c81a7000a108418087e30a2e1e9a180c1a701320c0450682c0860300144f580c306020b944d54301800a08c40d3809908421e9c51b850d0ba50b0628182c2857b11843fc855308e9069e0bb8194823329e41614099800a0264123824d023202641238005034e147428f825b000a091c28e83c102d2105212dc3b10aae11ea119c5f70b510266002818104b600141e08233082a026212dc359034d08ce0d387cd034e001411985490a26143c12483ad10e508ce25a81a6825b12dc160837c813304b406b81ad01320faa0d3c177030b179c18b4181806e06b417283ea82ef00140d784d3048e08cc56e859d048e093406b851d0f622d5a0aaca7107d104b642083b4808f05540d34005808e0014315863e800b060455281770302011c3d2810905860afc1248a79030a04b4289862b0a92104c0bd88110c5a18a4012800482ef011c0c080330586036c008850502ee096c50685030a9e0dd40bd854d146e182212dc2bf05460dcc5094177808e060401982c3048a036c0088505014a1044553817704b60c0429f863084b7011c12282c3030200cc06d80a50a0a05dc5068a37020a0af20bbc047030210440bb8325057e0a8c3fc8a1309de21cc1b8854c83030604315804704b618fe123851d02c9096e08b825b023d18c62a78a75064a178c0f783410bfd096e02382c30c6218ac15f825b0a070dd4281845b143a220212dc221048a00cc506860504b60a8c51b83750bfe2b7c03e4631881e18ac43282bf01760ab42da870a8c5718ac16141ff8a42118c0ff462b8a0a011a128c62b04aa09444a0462b8fd2258a2f5c5eb0499185640e86148c4b06bc2d446238962071a30cc51d1691182618081ee8303207412680cb0301052612680cb048e08cc3044047808e061c0ca4047808e052430ac24d0c03009c0c0c6a30081052640e8047808e05243008181023d18262d782e31675060612385190bee103c16182bf0302025c54283808293052416146078c0e00520a4c1af127d011e023814910ca17d62a185a88293011c4328149057e03d415640478bea011c300c5430329011e12385f70a320b0c02385a88beb12c42fa45f98ab6080a2fac1af003717642d440198036006400045ef806a00dc12645ed910a220a1f4c3e907ee0f8c33443e98cda0fa43c145e9955e2a9412645e780f220a22f2c4d90f0d01be03787908bb317dc11885370ba71814131432389521bfa023c86109a606bc023821d0fb20c8c2e8ca9515b90526161840d0292056218bc3170585173e2528b4f141a20aa2e5c60909f1171e0878b4e8a8721840d78543049916a616182bf09460ab226ac48b038d0f9616e830985e60c22074c52d07ca1e82023c1af01d2032c05d804705c616a2074c1af09aa092c074851d151d03a60d7824b01d214744a845c5835e134412385bf8a3a08d4119847b05c60bac00a45bd949218840fb45b996aa0b822dac2fd13560cda2d7c4d10af624922d6c3e70cb516ae1f3862a81cf039c12445a9962a091a2d3c57b08f9169620b83d287a30f44172857c8b47034c060861a8b3b06140f845918daa246c36b458f89a611dc28e8ab1162d13963d884e511150ae623082b8866f0bf43d442cf859e0cda00ec01d1165161e2aa891085fb118c17e42538722094a1e5c2310795160e51b886a81db0a14076457d8dda09c22a1c0350b8514be06a888e89ff118449144ed850a0a2438744e78a3a144c28f82d906ce1292271c52105a20e9c57844c387ce0fbc3b8408993ae02241eb40e78a3e094c119846901ce2c52256c39108d1127e0b782ac88e70b4c221c1eb0fe10b0626882c0852b22dc47e890912910a2e1458295052619d2145c28b0ced0f264ff81d886a30afc0b783d684e3091c12680d1162909b60b783ce838b2a0c3704025804a25120a1c44303e1049e2308140804b0f24256803d094e00945a58270804b00941e484ad007a0d42012c025079212b401e86cf04e629fa08cc2e5046611a2012c1c507820f2425381c508c20504256803d023210a4064802482331c5429181190c321894093826d0e6d049e38687230d2a049c0a1430d861a2302223c09114210e4e1c9826d04e618c21e4c1c5146e0bb425384cb12e22a741e481ad07d72c542348248879300f45404393910e))) (q (ReplayFast.packedGroup 6 0x165c10c8321110201d446840458586150400f80830705007e161827104421184022821d003e1d6430e8301033f134c0fa8461003e14ec56e818d0e92220416a819e86030114269822108c2007c16182b3843a0a663ac85d0832b2a540ed404584e2088423082c303ae068c0e9828b153a1c5410680250a4606542ae87a10aca0a640228780853313e4582404588c208bc1c783ff008a0be412d855505da2caa140c1c103c7025c180419584e208840e9828b153a1c541618781004a1e8428585090a46065415f829905462dbc08b80ad03c60a0438c42898626100c568811e84430b0c2a0822109a6087c10e85a7096e1d641b24221865a074c13882c3056607ec106802504421c5414582890f421eac295842f0f1a172c3ca422183a609c416182b3004a132c55b82210c3a0c5c1d483af02410c5e220835c83f710840e08441012e0d7c1c084cb0a0a0d440fd825c85670b0c2a082b309a6087c18b84b706cb06840fa435d82160a2c53287a085670b0c1c182b30586141454d42b385660cb60e9878085670b6c0e9828b004a0acc38a832c8567074c15982c30442187408b43598a4615443d0858d0a120e6c37941a3846e068a1a8c58903810d3e1c783ff0a7a2b2213bc38f04ee1eca1a1c823071e0fec13bc07104ed0c5e25b85a700622b02144c10b062e0a243d0432d869e1e8218bc497083e1e82189c40302350c4604184b685ff0f9c3c242d5874a1562168c3d905a10476159811c85a3047c40642c187f216aa156c3f90b590a5e1f788d8852310a400f85a3165d0a3e26984650c36015c56e42718e4a074c362417f8d5a1b8c0bf8680819b108404980430c3a010420480cd077109b64078432849b076c06a4247896e2abc0ad84e283a717dc0e94245964e1b8211ac3ef113508ce31c891b0c75018e25f80628247134409141ff8176032c00a41d3800a07120d9c02f0885065e31d83df0c71064e04b837e82b3101c4e64123824611ea0a2c2e508d1048e168839881cf148c2a887a10b161634284852b073a1a743a581450ee5030e06187110186039a089c2890225041e1ec85fd02a903de07b810701f6246207bc92b01ee24e206bc0d702450526502834a823324e412a895482270a143884105930225fc18888c681ff120c2408960807f00fc3c640e785221a3206dc40d02b103565ac81f081870a5c1478698817302e408680fb116902e649c80ff1175027e1c581e2807f10c43c3401b8f2610c43c540058c2a006c01f85f70172001421282c3057e0a8c48a837708850016002803f00362cdc4f880c3013e038c01f85f7000a006c4f88b370186027c43289eb058614f411881af09620654302825f11020a8c55585990659030e00d803f13d602fc00285690bed027e20b8316807f006c002803f035e21844d6824704e20b2c28980c2807f006c00285a910e2020a00dc01b0a32091c0d7803f00361464123809f000a209c08281190706076201fc01b0a32091c2868517000a046401f89d701870afc1a882ac80370b0c00d809f000a030c27d853d046202e44f585f705aa098c23086048187108415280c30686156200dc2c3013e001427d80e7003606cc00282bf0292035415682490366001404f811301b60044506807b08760bfc16083ce8293091409cc1090c89006e002809f01ce044c15f824d048e006c542851f0a2610ec59a84030b86003454e835881cf1894073411387f6108410d40e78586027c2d489a7048e001415f80c30a862184201835d04da006a061c3fb08420c4a04fc005013e143428c82490186039c4f6844b0a92044c311826281cf030c04f8519048e039c0d781058a32091c08c81d90a32091c0c98219023206dc4fc821502720414238815b007a074c34641058a2a154c282847481cf027c28c8247035e0612061c09f0a32091c1618a79000a030c2868517007e29bc4eb837103fe0762061c09f0a321894123403f86420764506803e813f001404f89ed0a6a112c2a480c313d602e4118811305aa135413140c3813e0fac04f800513da112c2fa409f800a027c2fb8983013e08c405c85f701aa001204fc2c30186065c04f80e70a0a0bf44d940c3832e039c061800505f627841de819701ce001429c80c30292001417c82fb0a72091c28f851d10961414082849c832f08cc073c2c301ce00140cb82490a3e144c1f481ff86a227820cbc0c301ce027c0cb80bb0a0a16d20cbc005082e0afc13682ac829309144d681ff0a4202ec20b82b881cf039c25b809f032e052412441978186039c25b809f0b6a02ec20b805f0c89052611a85b481cf001429c80c302920d94124824700662834073800f032e0f0425084fd05850d96002853906ca147416182bf09fa173a0a4c0050186027c0a483f7049200cc0d680e687ef027c0618149046a26ac1b28471141a139a0a4c0050a72091c28f81490b49039e29c824501de2b9405d85a48187027c073809f07ee109c2e084b7018616d21fbc00509ca0fdc3df441d898a172a04fc09f06f90fde12284fe87d721c400243e9950a0afa1acc9e105fe0d4204fc00506b2027c0a643c18a72233425243bd849a092415f816f077a105c59a435d8bde2c8a1acc70b10410c5e297880d06490c4e22e80970bc60c061af838083df1f0c0d78618834f0eb42a6419580f2089a0c8c1ef110a) (q (ReplayFast.packedGroup 6 0x7c26982e308f620740b380d100360aec08b41678036007c2698167096e084c01882ef141e06fa018c4b714fa134c0d880310b4d084e25b8a7d09a6083c0248475038e081c28683410ab1083e53e801503620cda0b3c01b02ce0df2018c03115b906fe17781be82cf14dc00f805b02ce0a5c070405b89a6002c0d8805b15b9059e29b801f161e059c0dfc15503470a3c00a4167887a219426984710b7a059c09ec1bf067a04f410b416790ca11ac2388537055a048a068c01b08222734016c7810e0d006e00f801b0896059c014802d045e0d3c17c81a2805b112c0b3802908c20e3c29e80d116562c3c10783cd0766008401680d881a3059c230838f00e20be44b6855501a20afa107c167089600a4230838f09a62cac5878555041e0eb406c85a708ea05f43d7848f010a08740f58148841f1efc1be41678896051a0b1c53d161e059a0a3c4d3096e29f44b88029025b00540e3817c8053134c0d882ed0b4d006e0968029003e134c0a3801b041e058c2d3420f8b7211844a784d3148a083c4cf83a7035616f4090420f88c2253c1728b0f0a76134c1d98b2b053606ac0e182c30b7a220200dc01f028e11844a7853b087a00a4269820f001e06ac11b8b5502aa004c2de83a111a6006c19e420f805204b40a3801f087a134c10783ad0756045405e848505860834109833d0ab1084e00d86b700de148c14384bf0fa501564e480551481083e0a98461129e134c10782e512e20efc0d0420f961e12ec1e3801483d30afc16182a3163105562698465035611ea0a9c51b129e267a0a3c029025a12dc0a9837c825b00a400f84d3087a07a4096853b082a055444e81471326083c0e8837c841f11844a78471035612ec0388850825b00a40968029082907a6267801a805314dc0de882f00520b0c30b84e903d22a8c1b641e9803e134c2ee837c8053007c0de82c309d2273429b882f0c2e134c21e81e900520cf41b685e500dd00a600f84d3005227320f4c185005300a42ac4185887a10c419e417d8a7a081a09fc2e70521007e09f801f05d2224c543415d953a13442d7887d05d60c4c56681c309260d5209fc271003d03a621c8847011e01f205bc6c30d0a02dc378404f847207a201bc3fb009d00b6151802c803f1bec0c283f5007a00dc07487810c8e007c26687a106b214ac16d8a370e0103a60748704806f04fc0ae8083006e06141fa803d0a46042c2a2860d051613342af415d81d2061401e83f5160a1514309859500de295a0a9c15d08ca050201bc53b146e12bc54e8279006e2cf2058c0b101ba0a2200fc153153a007a0aec2fd05360a0a074c6fb027e2a1c2798317030a03a4279815d051a0df20aec03d055e191c1fa85230fa6157c27b87ff04ca1e843c086c50d661bcc10782130be22d040ae850901e2168405b817c851b0de43c040e9853a061401e86c50d661bdc14980e8830b1c1c09fc13f01c61c1209fc6fb068627b41a58185037a0a3409f829d898e1aca146c3ed07c61baa09fc13f051a0a742ae87ff04ca159415b803f095213e209fc2a1051a04fc3a840f981f22bf423a434b86520d0e174818581c6061219ac42b12290cb606e82c5858a06fa18bc4bf06d50c4e17182eb161d0c0629b82ed07420b9459442ff89d206ec4b94125850e049213ac2750d75015602a807c84eb18ec13a86d685d32c2437042d5887a0cf2160c4db00ba245215cc63d0d7a09d436c42b3838e098a0a4c14906f90ab629b8297801e0a3e0e382068513006c49a425380e2094a140c5151102275c1b38a02820f0fec227834281a7041c4ab82e901a60ee2017c2870e59000e017800284ef1064464834a84e30b0c15f82a3012e01f41b9822684b708dc126c1c31599091e28c890682a70ffc530811e80af015c0a942298a7608c41e580a5142e0984247849309162d3c0428221963a08a210fc52d0ded014621480c900a107ee03d84f083cb017421587c1029e02843ad41e393e61d6c41f4073919601ca02cc0c500b1074e4be848712c900960128adc83470a8c58d418f8022063a0d0c4b10b05067e0d7858e820f0e4420d40c185ce12aa032c4c504c90126230856a808b0e143dd8403098100b629e839715910096016824c803f0ffc032401383a627a400f83d904e2150416180130106011401284d3043a169c30e82d105da0b940cf81e512ae003c0d04025803e0f6416180130a82020c0228271004a075c3948429044229c4083853d0f660bb417280c1161e255c30d81a3048d01160f187e680270b0c009821d0a82087c26985a70eb209c40cf82c30026087c2a084d30566169a009c01f008a01242a0801280cb0e3c3d5822f06d20ae4172825a808b09c400f82890092011426d834e80930a241618383019a074c13881fb0842019400f83d909962a7413b82c10c920ab402481b70ab107ee0fd8a9d05010a2600f81d3052e007c2a08739003e0b0c14484c28443032434f8074808b0fd417f401f803e1504041804506f9068614780151692068c25b419f89a6169c10e861d03ea067c25b81a082a710a4069815280eb10a452940458586150400f808300ea0a0421481d3019a0114269855905220c9406f813880eb150400f80830586074c012804509a608742d3861d05b62a5403a86e506b20a1c397872b066a1cd203ac4d3084a2c0c3db858703b6) (ReplayFast.packedGroup 6 0x1e94017803f0826064422780dd0ae621940bd841313b60824098804982062044313403f8fca0224274836c805f219432787a509a6108c060855902f6104c04484e9113d005e00f80170c9e00663d284b6802f007c005853702b2005c3f585150a320ba426982c309b6211c01d81eb04c611ec54a81c6802f0ba400581590a6e152c00f84d3002e05540e38019154a0cb422d401989a611ec28e8262802f056406e81dd049e11c407e8017152a276c0e3813102120b0c10e8759003218ba00bc1590846059a005c03f0016020c0288017003e00bc26980550092002c5a481b114c229f429e811700ca03bc17c81f90f75014601f8a87002e007c0178a7d09a6012423a853d02c61e941be402f807e007c269806b095e00bc2bd803f003e002c00b805508c205540d88a870a7a019417c84db00a101965878015011a0e5c3298a6115b500be03580170016015401f801f09a611c42de847105b612bc23f89e70a7a045c16880ad018a01bc40582ef00260be41eb842f005e1d8c3c787750e661314092402f8eae11342f885d7073e1de401780650eb901be269805d085629ea035c00b007e0c4202ac01f00aa00fc32787a5001601ac1be84d308c211d409381e480d7015400f8a7d007e193c3d280170062051c20b818f002a0bf41be4055803e00fc32784d30016020c035837d00ba10ac3a7814906b6087402a406b807e002c00f8083096e11c407e837d09a610ac0e88417101a2b4a01fc0170a7a152400b89ed05d200fc2588017003e055407180d106f901461ca89f7115e0f5a01fc2e90016007c01f89cd01be03f409c403f88560b0200bc017150e06f400f800b007e29f402b805100d6020c1be406b89a610ac4e5816280af134c27a405190ca00fe00583110a6e152c0718057002e088400f800b007e14dc035805702aa071c1038051149204540a54051803e002c028805d03b2055a035c01f001600fc20580e300ae005c26984710442026c0ca81f080af002c188801f0016015c071853700d6097c123837c80d7134c456405781c614dc00b801f09a611c4136825f06260146071837c807f005c174401b82aa04da00bc00b0036007c0418017007e103c53a805106fa020c269805d00b2015c02080931481015e269842b00ba09dc1928a4100b210ac02e84610a76134c10e807302da04b40a44051803600fc005801f01060df453a840f00b626c41928156807f005c230800b0036007c0418429005200fc064807509ba25b45248a8d15b62cac25d83a102a900fe005801b003e020c20a837d08522d5406940178016006c00f8083096e00fc028837d05fa005c107405194ea103c04184b709a615cc19282cc807f020c25b8a7d0062134c214897102a6255c00a8415017a014426b401b803e134c00581bd01c621944e684a707b2136c00d8a73058600ec106803f0f0a1e343bb8a91061100fe01f80570ed21e541f2878880af015c03584c509f20b743e2860280d710c43b04057883a1d9c42c8760807f1dc43af877f0862107200dc9cd0822182c02b89b109d2006c1b6806f09b200fa01dc05d0669006e16a860a8017006c00580e3150d002e01d8237003e29f400d800b00d6093425b406b8a7a08dc53e81ab09a612c41368262801700ec11b871b0076007c53e84b70a6e152c00f803b14fa12dc0aa84650016006c0358a9506520c0415c89b1030a09d2035c01f007629f40aa823703561194007800b16aa038425b85370822134c2de8927027a048a01dc03b0162007c035818906fa14ec52a846109a60574170895102360d5415d832b030205f4080811e8313006c03580b1080a2a1a096c2e3002a028c08d406b803600ec29d806b14aa2a1a035c06b007606f4207406b8162006c1948a86807702c400f84d3025a00ec29e8745093608e4195806b096e11d40b1837c80d7101408d403b803e02c4096806b081e134c08f89ff14c2169a00cc875003200ea09bc4d315b901ae0c4837c807721d414a8137031606a42cf856f03aa15b40dc806b00750626058853702c6007c09684d30936254423d81a305760f520b1c2e305d6068a096c4d302a60ca425b802912e2005414d8305121e012408d856308e902c6174801b803e1e9400d40898f0206ea00dc01b06f9013e5878015011a243c02740458a3614542318162803702c400d801f025a06f40c4825b01e204b4044812d08c225440de84d30b4e06041ca82f90576011402081168303134c230847512a22c3c58d8acd0302123c2aa808503d620fa044c46112a211fc29e83bb049e0b8c1898015163606040ed83970546022450483210fee27e4101807d0ab60d3417d8593056a172416482f48313007c2308951101a105c4d88325031208dc38d418988c22a240c080150a3e0be40cc412d831227b402d84b714fa0bf409641898a7a134c02d89b101a208dc0aa81890eaa098a0c4c34902cf0cb44de40d180b6071c12e817d002a186c17180d113ee0bdc03e81db0fed0346193807d138e1fda058c37d01a2118429d81bd0036007c2698a75081e02c40b38189035608dc0aa85bd064a048a0c4c01b01a202c40de840f003e134c2308a7502ce0cac4a8801505c60bf40d08a610241059e230853b09a6062453085bd0b5d02c60de840f14ea10f43c080b0816f1b9c38184c5016d03461be816708c6)))) (q (q (ReplayFast.packedGroup 6 0x1e2388555007e0ccc26981f30d2e20ec18f8a6106da06dc003829f13f208641ab8023040a16cc10a403f89a6017402a8451120e14542c3885f08ea076c01f405580ae114402a847114c21d3c1ad805d0856134c2ac81d912962c6202bc5c508560174269813f0f821144050805700b2186c23d85871379015e3e084510142017421584d303c5015617e820f0f8202842284051835e2b040f7803510b9013e00586c504d61b4a025c47b0aa61482024c6bb007b09ac31d403b85a606d201bc425100500560d881ab002900ce2658a6113fe11ea017c0f1155e03da014c00b038900962468808803318e431d83dd0031007e36380e50dad006631a863b0c8218dc31c8285071a01fa00bc67105e619aa005c00b0462005c29e8019003e145c2aa82490bee009456a81ad005e00cc0148a3701060dd42a64029801608c400b853d003e17dc28b8249003200945308555035a00bc019800515aa00a41128267042200f40ad8229017e15f417c82010266060c0eb8219055209fc0b04033828a0fec06b402f8016005c00c801f0a2e14f411882490bee009456a8a61005e203439d402f8016005c00c801f0a2e08c412485f7004a00145308b3702ea0852012c0050f72029c0e18aa103fe0be43dd401f8032005c00584610e4217da00cc017029a002a00bc00b003e005c00c8029146e12bc0128adf1262088c2db83c8804b007c0058231003228dc3fc82cf0491006600b800b0052089400f853b00322b542fb802f14c2099c108803d004a056a017c231142d0096112848f010a0d4a00cc01f0a76002c118802f003200cc06580bb0c0e00941b7403384621c6a012c4a7002e002c00f853b003200bc0678ad513e202b401480250a46087c26185450c1e00da012c0c30ede1c7c012402f803e002c00c80170052089455781bd005e00cc0ad8267007a0842019c01f0a76118400582310032285c0e1802f0bee00cc01d8aaf0ff2028c30382cf032100be01d800b003e08c400c8a17038606f4557801700520894247802f0a2e1554192819d02f605dc1d8402f801608c400f8019142e129c01d81c3037a005c3fc8387095a05ec55780ad0052017c0318049043e00bc2b384ec8093044c012403b802e002c00f82310032285c0e181bd155e00a411283d908262cdc23481450746126415e8267094e084410f803a807f15dc41a401f807e002c00f89f10bee08c42e98537166e005c02483e104f6065a024c5f713e208c44f585d3007a14a40568b370a8a18342eb823304f6164201fc00b003e17dc11885d30a6e020c00585f70462174c29b8017005200fa012c09f0de1007e0058029003e00640568049004a148c01e810b09861bcc2a2860d0bae246c0bf40258092002c0028029003e0094018c0c3006101260058005003200940678045848a1c1a01fc4b7044a0844381832305fd00ee2a2860f0a4600de24b83170c3d007e00c800b004a00ec01f80bb0b6a12dc1ba800b003e06b400c8029004a00dc01d8005007a02b453a813b099a039a01fc005048900ee0128706806f1344118842713960aca018c76f0dce1bc437a86b107121322017c21f0f4100a60d785f6804b1764005401f8bee002a00cc9eb0015005e002800b8016005c4498a87003e134c0058017057e0a8c15780f10892093c00c8135108e2c0c524821515b601a40c1859b149e17e200cc01f09a6002c00b82c30fae00642308025005221f423a804d011500a600f800b002e134c00c8025058608743d287d7055e224c0ee80290af606c402681eb08c203c408b82bb0656029459589f9042a0a7c0db8aeb009500a626984710531009615f82a306ed0066161821d0f4a1f5c44984b70062015c53e8041011603ac0b140178016007c00b8019104e193c269802510fa00ec0058019104e007c2698017004a21f40d8864f0f4a15cc53e8461005e0374027839505f202a401f810f1071009600f80190016209c32784d3002e12bc01282c31606136c30b82810a2e03a424987ba804b005c0058019104e12bc327801f09a6118401280dd005200dc0aa857b03622a94027839505f200fc41c843903d100fe06e84d3058a156422a87ba806f11c4009870680530374269842300b615644d882c4804b134c01b82a51046082c23880d9001e009200cc0170016007c00c88650c9e134c43e802900770b0c26d84668053002c00c8865002e14ec00f84d308c211d413c887d0362193c2b9802f02f6104c01483250bfe096415f402f89a621f40d8846108ea29f421087e512e2049c0a98519121e005405582c3034e086a00cc0170016007c258864f09a6006422782c31606136c4238413019a00ec10a81eb040603ec00986728033005c258801f0016134c257801902f6104c06e8029005e15ec0d884af0af62a9432782bf05860a8c5ab812f009100be238801315ea02da014c4d30846016c4ca85588033134c257853b08421f9401485170a3226c400c802f01aa086423883b700e2285c197848f06421384010402f8a32063413140198a32134c29d81d105ce094c50b883f091e07ac0428260802f002c00f84d3002e209c3278107003229f42b987a5038e00c412e817d008a00540998475072a0b2c0178425158900be083853d065a15641eb845507a500664138018802f007c269800b002e15cc07c88650c9e) (q (ReplayFast.packedGroup 6 0x4e00985fb0026134c23b81af0f4a00b600084f3001600bc2a780430a6a005c36b826900a1009e01d8680802f0004279804a802712d43d28b130026009c3d280388027004c02684b50f4a0004543802d0dbe01242758831002e08340e780ec809b013425a87a5150e0124104404d896a1e9419f4027804e1f8201ec04d0079016638080ff03a5014600084f300861b2a01dc0010075012e02186ba807f000427980430dd500f6310847c806300c434040118b6a00441bf4035941a066a015c40b001d005e36f868502f21be2007c0050d8a153c25a870500b2003c00b88a30f8e2704279805900562bf40078017009600f417983e301ea11141358b071319005e08f80510055003e015805100b6113c3e389c100562bf402c823d007e273408f805f006a03640078017128609540e4896680bf24cc00bc26b002d016e015854b0a1a153c3e3846f00b61f941f8405b80a2047a015c02b00b32734369402b80b2180408d802a80b313cc02589c10f8e016c26c805880b727043664059860601644c8898b0616236a02cc059130e0c3c4674059860e0c5446a404b93821c0201fc7cd0f8e02b42a58511007e012c37581df0b760df2028c6210585012e01f854b0a2602b4124804b026a014408d80ae80a3012c2a58513015a092428882af03be16ec1da82db0df61b1402786e90a4e08fc05a87cd0e0a131421f883d067205cc44c404b807e152c05685110d0e2bbc379403f807e152c28980ad04921b1201fc0b30c8a047c1618093007d012604c819e808b17ec0b440438e0a00ee01d8031096a0f6437986e10a4a00542a4850f030e21cc35982db10de1634510403b806212d426583bb081612cc07c80e3007605d438086d30c8a0bcc072893a80770f4420582e8803312d400c4031896a132c071800507b21b4c362822b0062102c2a487a50de61434287887302ca00cc0d28a0104860bbc2e6868680630014362802b84d61912013c4d10b7d007e0058a80802b002c3a34007921e155442f803b03d624540b58007147900461c0800180620dd400f80130086111c00a850506f60044178802b004e132c02280010356076c0a14001802611c43cd817102620002022c029003d010e04c8014806300ac00a84b5010619fc00a84b501060dd400f802b095e129c018858d0c261a941638842806308d416e867c803f005425a8706802300c400a84af06c612d4013837509960dec02489b3001a020c030801108b6047c00f4031804e00c415a80428063009c08f8015096a007a015c015096a012c210845d0812007a00ac015001600ac2048375081a100c26580450a1e11dc23a803305de016c0e28083150e0144018404586ea132c0158409008a11dc23a803305de016402dc0050f4a280202cc4cb008a11d41ba802b081200cc17787cf08ee10340138a8700a2020c03380110b62045a022c5150056010e265845a805700ac025800d08ba1084013837500862a6c5788120808700ac01384908067140423b402b86ea132c025845d08421094013802b08ea153c08e803300530014014403389960dd4025845d0842009c212802b08ea047400282ef0596002c09082a70d92011400e402b809611741ba842109962b04013846308c211b44d98190804f012c1ba84cb0d36009c01984771536145428e850f005607042ff4027804e00ce1bd8a5c804f26d401980270a3a092c25a85050085015e005849e8097115c1ba804b157616240b780210f4d012e1bd8439087601f2003c0070fb101264d989b705ae11ea023c00500162c82022c04506320c3c4be4045861a2312021c2c3150d00e625a8a86805f1524543402d80161b4200fc045000a00b200cc5490a1e143400a8aa70a9e132c2bf40158c8a0054200802d002a10040028044802b006400a800b003e0e4c368401f800a007a00cc015003e09ac13980050d850056011801502a2007c00285490a52153c1ec89e504d619dc35f804900321ae200fc015001601142a781510a9214cc1ec8529004609bc33d86d70db61b5400f85df05e60e240e6402380161b4a00cc3890bbe039417981cc802b006401180450a9210944e58015005e01dc422842c805f109400c8023008a15244e5850d00fa1e9c2688868802b053c08880910029008e15f82c30032002c04b807d08b216a40b584510701006600c800b07d10066011837300f60ddc0058045080205444fd800b164202e400c402380f2010a00ecb21054e00bc461802312b2043400e80c704a218ca017cb21054e008c128802f0c66031c00ec2a700462c844b1801d1186015c12889410cf211e44a9881b013a2ab44b5401d854e008c0258039003a047c328401d96420a9c11e802312c6256400e8913010215c42bc825104f9007653c8a3b12be0774023801c80af0a9c011804b85620944363403f8082010c013811a8047008c506819b07e5008e4e081ca802b0d1c03687d0800f14542698007169211d41a280150c4215d40f940158676004625e800b1419001e00380110356076a008c007031a146428a850d0a2e134c02585bd068a07dc19d8880800f14544a8803f09a6001c0fa83450fb5001e2aa84d308e2001c00881f3105a1a5a008ca250029001e03d800700220cc400aca611572282a003c471002a001c28a8517144a298416c832104320bc455c84b901e5) (ReplayFast.packedGroup 4 0x7600282a68023011c009800500160044413802f081a2bdc3f685130a6600ac153800108e200cc012824900620074463831512f100ce019803911820c544bd4039860e0c2c461403392ee22fc187897480631584380402f80160a9c322802d805602e2008c02d000a00ac00582a7002100b606d80128057025452e85ea80530004009402785e612a418d4021801608ea00fc40d001d00661618559011e07b4414400d80560032009c0130e0d005e0438a18800f001c00c805d003e008400b8a25025100860038a490031007e0058ac3057d00662aa855315ba217c0a740078aaa14640068ac7058607ac003814e802f2aec02b8020802700a400f40118c8a2c8405c400d800a000a000c013096a132c000800f07b2006450a8a670a920014006850d0a1e00cc0b48475034a0b6c17785cd007e005c11682410061000e02786448003002c0018013096a132c0008a1509660784181803d03962b9c1558b2100b20412000c4b5099626e425a80450006004c09584b5000211b455381410325000e25a854f00061a6c000801103fa10441d68138802312d400083fd154d000e0168013096a132c2838865142a12cc1b085490a26057c2a78ac7000a000c59082a703f6213400880bb025e204c013402d858612d4016400d801a28044b882fd1581))) (q (ReplayFast.packedGroup 3 0x178417983c3086a10dc2eb85f10bb616142c084a9004e122418e845305be137c00b40098026007c37d400780520b0c012800703660df40098005001a007c01b4007800a000c01580290016001c0048b0d00310026009802500160b0c0038005001a003c004802d03ce006c1778ac10a8e008200dc01b001500b6308800a8057004c161800b043a0afc0078257092a0102005c00b005216a2004c009057e03140a540258586015401484a3044e014c19a401d800a1b12006c00d00250016005801d000900464c78012800b00d40168011004a1914002802b022e031c37d86e102f21a1a016c6d3008e0462012c0470059) (q (ReplayFast.packedGroup 1 0x27b437b800d0de60024003801d00020f6c3434001802617542f083890012008c29880f10022003c1ec870105e60f1412a800b00021c12005c3890baa) (ReplayFast.packedGroup 0 0x80050029000600280030026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22431 : (runProg 6 (evenMask 217) (s22431,get4 s22431 0) p22431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h63 h64 h75 h80 h84 h87 h93 h94 h100 h104 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u40 := (R u104 Z2030 104)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u45 := (R (R (R (R (R Z5171 u20 20) u63 63) u84 84) u109 109) u127 127)
  have u53 := (R (R (R (R (R Z5189 u20 20) u63 63) u84 84) u117 117) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s22431 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6220 u75 75),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1141 7),Z2274,Z3825⟩,⟨⟨(R u7 Z335 7),Z6588,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u29 Z1469 29) u61 61),Z2619,(R (R Z4912 u20 20) u84 84)⟩,⟨⟨Z555,Z6924,Z555,Z555⟩,(R (R Z1815 u67 67) u100 100),(R u104 Z2916 104),(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z781,Z7796,Z781,Z781⟩,(R u104 (R Z2079 u100 100) 104),Z3384,(R (R Z5788 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6292,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1228,(R u126 Z2386 126),Z3877⟩,⟨⟨(R u65 Z418 65),Z6704,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1578 u63 63),Z2663,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z7060,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,(R u45 Z1876 45),(R (R u121 Z2964 121) u122 122),(R (R Z5312 u63 63) u127 127)⟩,⟨(R u65 Z856 65),Z2164,Z3489,Z5968⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z6368,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,(R u28 Z1302 28),(R (R Z2450 u109 109) u127 127),(R (R Z4765 u20 20) u84 84)⟩,⟨⟨Z473,Z6849,Z473,Z473⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R u62 (R u53 Z2780 53) 62),(R (R Z5085 u20 20) u84 84)⟩,⟨⟨Z663,(R Z7261 u75 75),Z663,Z663⟩,(R u104 Z1961 104),Z3071,Z5492⟩,⟨(R Z943 u3 3),Z2207,Z3620,Z6040⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6464,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1390 u75 75) u92 92),(R u121 (R u114 Z2535 114) 121),Z4861⟩,⟨⟨Z491,(R Z6886 u80 80),Z491,Z491⟩,Z1743,(R u53 Z2837 53),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z719 7),Z7598,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u104 (R u71 Z2013 71) 104),Z3322,(R (R Z5724 u63 63) u127 127)⟩,⟨Z1079,Z2246,Z3716,Z6120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6236 u80 80),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1148 7),Z2281,Z3831⟩,⟨⟨(R u7 Z340 7),Z6604,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u62 (R u29 Z1509 29) 62),Z2638,Z4924⟩,⟨⟨(R u28 Z560 28),(R Z6933 u80 80),(R u28 Z560 28),(R u28 Z560 28)⟩,(R u36 Z1821 36),(R u57 Z2940 57),Z5205⟩,⟨⟨Z811,Z7813,Z811,Z811⟩,(R u57 Z2086 57),Z3390,(R (R Z5815 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6308 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1233 u84 84) u87 87),(R u126 Z2393 126),Z4734⟩,⟨⟨(R u65 Z431 65),(R Z6716 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1603 u87 87) u93 93) u127 127),(R u36 Z2672 36),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z618 29) 45),(R Z7069 u80 80),(R u45 (R u29 Z618 29) 45),(R u45 (R u29 Z618 29) 45)⟩,(R (R Z1919 u69 69) u109 109),Z3018,(R (R Z5351 u63 63) u127 127)⟩,⟨(R (R Z887 u20 20) u50 50),Z2173,Z3503,Z5984⟩⟩,⟨⟨⟨Z267,Z6400,Z267,Z267⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2454,Z4775⟩,⟨⟨Z479,Z6856,Z479,Z479⟩,(R u1 Z1672 1),(R u62 Z2792 62),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨Z696,(R Z7294 u80 80),Z696,Z696⟩,Z1968,(R (R (R Z3119 u92 92) u122 122) u128 128),Z5610⟩,⟨(R (R Z967 u67 67) u84 84),Z2220,Z3651,Z6056⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6484,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u28 Z1395 28),(R u121 Z2548 121),Z4874⟩,⟨⟨(R Z515 u3 3),Z6890,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1756,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R (R Z5147 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z725 7),Z7628,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2021 71),Z3341,(R (R Z5751 u63 63) u127 127)⟩,⟨Z1108,(R u36 Z2251 36),Z3737,Z6148⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6252,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1197,(R Z2290 u100 100),Z3861⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6648,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,(R u62 Z1516 62),Z2648,Z4950⟩,⟨⟨(R u28 Z565 28),(R Z6942 u80 80),(R u28 Z565 28),(R u28 Z565 28)⟩,(R u36 Z1828 36),(R u121 Z2956 121),Z5245⟩,⟨⟨(R u65 Z840 65),Z7829,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u121 Z2117 121),Z3428,(R (R Z5851 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6328 u80 80),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1265 121),(R u45 Z2402 45),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨Z453,Z6744,Z453,Z453⟩,(R u28 Z1611 28),(R u114 Z2694 114),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z7078 u80 80),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,(R (R (R Z1923 u69 69) u109 109) u117 117),(R u57 Z3034 57),(R (R Z5389 u63 63) u127 127)⟩,⟨(R u114 Z909 114),(R Z2183 u122 122),Z3547,Z6004⟩⟩,⟨⟨⟨Z287,Z6420,Z287,Z287⟩,(R u28 Z1346 28),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨Z483,Z6865,Z483,Z483⟩,(R u65 Z1695 65),(R u126 (R u114 Z2815 114) 126),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),(R Z7303 u80 80),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u7 Z1992 7),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z5624 u63 63) u127 127)⟩,⟨(R u29 Z1025 29),(R Z2238 u75 75),Z3674,Z6076⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6508,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u28 Z1401 28),(R u114 Z2602 114),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z546,Z6895,Z546,Z546⟩,Z1765,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z7701,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,(R u104 Z2059 104),Z3355,(R (R Z5760 u63 63) u127 127)⟩,⟨(R Z1124 u94 94),(R u36 Z2257 36),Z3759,(R Z6180 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6272,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1206,(R u45 Z2310 45),Z3873⟩,⟨⟨Z387,Z6668,Z387,Z387⟩,Z1553,Z2659,Z4989⟩,⟨⟨(R (R Z594 u75 75) u80 80),(R Z7044 u75 75),(R (R Z594 u75 75) u80 80),(R (R Z594 u75 75) u80 80)⟩,(R u36 Z1838 36),(R u121 Z2960 121),(R (R Z5276 u63 63) u127 127)⟩,⟨(R u65 Z849 65),(R Z2131 u109 109),Z3470,(R (R Z5872 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R Z6348 u80 80),Z141,Z141⟩,(R u121 Z1277 121),Z2432,(R (R Z4758 u20 20) u84 84)⟩,⟨⟨Z467,(R Z6764 u80 80),Z467,Z467⟩,(R Z1630 u64 64),(R u53 Z2735 53),(R (R Z5078 u20 20) u84 84)⟩,⟨⟨Z654,(R (R Z7193 u75 75) u80 80),Z654,Z654⟩,(R (R Z1950 u40 40) u46 46),(R u121 Z3058 121),(R (R Z5417 u63 63) u127 127)⟩,⟨(R (R Z938 u3 3) u20 20),(R Z2188 u122 122),Z3589,Z6024⟩⟩,⟨⟨⟨Z291,Z6440,Z291,Z291⟩,Z1378,(R u104 Z2485 104),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z487,Z6879,Z487,Z487⟩,Z1706,(R u53 Z2826 53),(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z7457 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1997 7),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z5651 u63 63) u127 127)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z2242,Z3710,Z6100⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6532,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u28 Z1410 28),(R (R u114 Z2610 114) u122 122),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨Z551,Z6900,Z551,Z551⟩,Z1805,(R (R Z2904 u40 40) u64 64),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z774,Z7775,Z774,Z774⟩,(R u104 Z2072 104),Z3375,Z5781⟩,⟨(R u7 Z1132 7),(R u36 Z2262 36),Z3763,(R Z6200 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6224 u75 75),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1143 7),Z2275,Z3827⟩,⟨⟨(R u7 Z336 7),Z6592,(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u29 Z1472 29) u61 61),Z2620,(R (R Z4918 u20 20) u84 84)⟩,⟨⟨(R u28 Z556 28),Z6925,(R u28 Z556 28),(R u28 Z556 28)⟩,(R (R Z1816 u67 67) u100 100),(R u104 Z2920 104),(R (R Z5190 u20 20) u84 84)⟩,⟨⟨Z782,Z7799,Z782,Z782⟩,(R u104 (R Z2081 u100 100) 104),Z3385,Z5800⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6296 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1229 u84 84) u87 87),(R u126 Z2388 126),Z3878⟩,⟨⟨(R u65 Z421 65),Z6708,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1585,Z2664,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z599,Z7061,Z599,Z599⟩,(R u53 (R u45 Z1879 45) 53),(R u62 (R u57 Z2966 57) 62),Z5324⟩,⟨Z859,Z2166,Z3495,(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z6376,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,Z1313,(R (R Z2451 u109 109) u127 127),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨Z476,Z6852,Z476,Z476⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u62 (R u53 Z2781 53) 62),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨Z666,(R Z7274 u75 75),Z666,Z666⟩,(R u104 Z1962 104),(R u28 Z3091 28),(R (R Z5502 u63 63) u127 127)⟩,⟨Z958,Z2210,Z3642,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6468,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1391 u75 75) u92 92),(R u121 (R u114 Z2541 114) 121),Z4866⟩,⟨⟨Z492,Z6887,Z492,Z492⟩,(R u114 Z1744 114),(R Z2850 u63 63),(R (R Z5139 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z7601,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2016 71),Z3326,Z5736⟩,⟨Z1103,(R u36 Z2247 36),Z3719,Z6124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6240,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1149 7),Z2284,Z3854⟩,⟨⟨(R u7 Z342 7),Z6620,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u62 (R u29 Z1510 29) 62),Z2643,Z4934⟩,⟨⟨(R u28 Z562 28),(R Z6937 u80 80),(R u28 Z562 28),(R u28 Z562 28)⟩,(R u36 Z1822 36),(R u57 Z2941 57),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),Z7814,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u57 (R u45 Z2089 45) 57),Z3422,(R (R Z5816 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6316 u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1239 57),(R u126 Z2394 126),Z4742⟩,⟨⟨(R Z436 u75 75),(R Z6731 u75 75),(R Z436 u75 75),(R Z436 u75 75)⟩,(R (R Z1604 u87 87) u127 127),(R u36 Z2674 36),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z626,(R Z7073 u80 80),Z626,Z626⟩,(R (R Z1920 u69 69) u117 117),(R u57 Z3020 57),(R (R Z5372 u63 63) u127 127)⟩,⟨(R u114 Z897 114),Z2175,Z3505,Z5988⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6404,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R Z1339 u94 94) u122 122),Z2461,Z4781⟩,⟨⟨Z480,Z6859,Z480,Z480⟩,(R u65 Z1689 65),(R u126 (R u114 Z2809 114) 126),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z7298 u80 80),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,Z1975,(R (R (R Z3120 u92 92) u122 122) u128 128),Z5612⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z2223,Z3653,Z6060⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6488,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u28 Z1397 28),(R u114 Z2589 114),(R (R Z4875 u63 63) u127 127)⟩,⟨⟨(R Z517 u3 3),Z6892,(R Z517 u3 3),(R Z517 u3 3)⟩,(R u114 Z1757 114),(R (R Z2874 u87 87) u117 117),(R (R Z5148 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),Z7656,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2022 71),Z3351,(R (R Z5752 u63 63) u127 127)⟩,⟨Z1114,Z2252,Z3739,Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6260,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1198,(R Z2292 u100 100),Z3863⟩,⟨⟨(R u71 Z366 71),Z6652,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u62 Z1518 62),Z2649,(R (R Z4951 u63 63) u127 127)⟩,⟨⟨(R u28 Z566 28),Z7005,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u36 Z1832 36),(R u121 Z2957 121),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),Z7849,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u121 Z2119 121),Z3430,(R (R Z5852 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6336 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u121 Z1270 121),(R u45 Z2403 45),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z456,(R (R Z6749 u75 75) u80 80),Z456,Z456⟩,(R u28 Z1612 28),Z2697,(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z7154,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,Z1924,(R u121 Z3046 121),Z5401⟩,⟨(R u114 Z910 114),(R Z2185 u122 122),Z3550,Z6008⟩⟩,⟨⟨⟨Z288,Z6424,Z288,Z288⟩,(R u28 Z1347 28),(R (R (R Z2480 u40 40) u46 46) u64 64),Z4828⟩,⟨⟨Z484,Z6867,Z484,Z484⟩,(R u65 Z1698 65),(R u126 (R u114 Z2816 114) 126),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z7366,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,(R u7 Z1993 7),(R u126 Z3197 126),Z5636⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z2239 u75 75),Z3675,Z6080⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6512,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1404 28),(R u114 Z2605 114),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨Z547,Z6897,Z547,Z547⟩,(R u36 Z1773 36),Z2878,(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z762,Z7732,Z762,Z762⟩,(R u104 Z2064 104),Z3357,Z5769⟩,⟨(R Z1126 u94 94),Z2258,Z3760,(R Z6184 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6280,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1207 u20 20),(R (R (R u45 Z2316 45) u46 46) u61 61),Z3874⟩,⟨⟨(R u1 Z389 1),Z6672,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u29 Z1554 29),Z2660,(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u92 92),Z7054,(R (R (R Z595 u75 75) u80 80) u92 92),(R (R (R Z595 u75 75) u80 80) u92 92)⟩,(R (R u36 Z1839 36) u40 40),(R u121 Z2961 121),(R (R Z5297 u63 63) u127 127)⟩,⟨(R u65 Z851 65),(R Z2157 u46 46),Z3471,Z5956⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6352,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R Z1282 u93 93),Z2434,(R (R Z4759 u20 20) u84 84)⟩,⟨⟨Z469,(R Z6784 u80 80),Z469,Z469⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R u53 Z2740 53) u61 61),(R (R Z5079 u20 20) u84 84)⟩,⟨⟨Z655,(R (R Z7195 u75 75) u80 80),Z655,Z655⟩,(R u104 Z1951 104),(R u121 Z3059 121),(R (R Z5442 u63 63) u127 127)⟩,⟨(R (R Z940 u3 3) u20 20),Z2189,Z3611,Z6028⟩⟩,⟨⟨⟨Z292,Z6448,Z292,Z292⟩,Z1385,(R u104 Z2491 104),Z4850⟩,⟨⟨Z488,Z6880,Z488,Z488⟩,Z1712,(R u53 Z2828 53),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z7483 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u104 (R u71 Z2007 71) 104),Z3318,(R (R Z5652 u63 63) u127 127)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z2243,Z3712,(R Z6104 u75 75)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6572,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u28 Z1413 28),(R (R u114 Z2611 114) u122 122),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u28 Z552 28),Z6918,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1808,(R u104 Z2910 104),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z777,Z7778,Z777,Z777⟩,(R u104 Z2076 104),Z3376,(R (R Z5782 u63 63) u127 127)⟩,⟨(R u7 Z1135 7),Z2269,Z3789,(R Z6204 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6228 u75 75),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1145 7),Z2278,Z3829⟩,⟨⟨(R u7 Z337 7),Z6596,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u62 (R u29 Z1504 29) 62),Z2623,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨Z557,Z6928,Z557,Z557⟩,(R Z1817 u67 67),(R u104 Z2923 104),(R (R (R (R Z5191 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z783,Z7801,Z783,Z783⟩,(R u104 (R Z2082 u100 100) 104),Z3386,(R (R Z5801 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6300 u80 80),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1230 u84 84) u87 87),(R u126 Z2390 126),Z3881⟩,⟨⟨(R u65 Z422 65),Z6713,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1600 u87 87) u93 93),Z2665,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u45 Z606 45),Z7064,(R u45 Z606 45),(R u45 Z606 45)⟩,(R u53 (R u45 Z1885 45) 53),(R u62 (R u57 Z2971 57) 62),(R (R Z5326 u63 63) u127 127)⟩,⟨Z864,Z2167,Z3498,Z5976⟩⟩,⟨⟨⟨Z247,Z6380,Z247,Z247⟩,Z1322,(R Z2452 u127 127),(R (R (R (R Z4767 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z477,Z6854,Z477,Z477⟩,Z1659,(R u62 Z2786 62),(R (R (R (R Z5087 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R Z675 u46 46),(R Z7288 u75 75),(R Z675 u46 46),(R Z675 u46 46)⟩,(R u104 Z1963 104),(R Z3092 u64 64),(R (R Z5508 u63 63) u127 127)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2213,Z3645,Z6048⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6472,(R Z297 u69 69),(R Z297 u69 69)⟩,(R (R Z1392 u75 75) u92 92),(R u121 (R u114 Z2542 114) 121),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z503,Z6888,Z503,Z503⟩,(R u114 Z1746 114),Z2857,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z7603,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2018 71),Z3335,(R (R Z5737 u63 63) u127 127)⟩,⟨Z1105,Z2248,Z3733,Z6128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6244,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,Z2287,Z3859⟩,⟨⟨(R u71 Z361 71),Z6632,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u62 Z1513 62),Z2645,Z4935⟩,⟨⟨(R u28 Z563 28),(R Z6938 u80 80),(R u28 Z563 28),(R u28 Z563 28)⟩,(R u36 Z1826 36),(R u121 Z2954 121),Z5219⟩,⟨⟨(R u1 Z817 1),Z7827,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u57 (R u45 Z2095 45) 57),Z3425,(R (R Z5846 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6320 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 (R u29 Z1242 29) 57),(R Z2396 u109 109),Z4749⟩,⟨⟨Z440,Z6732,Z440,Z440⟩,(R (R (R Z1605 u87 87) u93 93) u127 127),(R u36 Z2683 36),(R (R Z5064 u20 20) u84 84)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R Z7074 u80 80),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R (R (R Z1921 u69 69) u109 109) u117 117),(R u57 Z3021 57),Z5380⟩,⟨(R u114 Z899 114),Z2177,Z3506,Z5996⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6408,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z2475 u40 40) u46 46) u64 64),Z4797⟩,⟨⟨Z481,Z6861,Z481,Z481⟩,(R u65 Z1692 65),(R u126 Z2812 126),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z7299 u80 80),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,Z1977,(R (R Z3121 u92 92) u122 122),Z5615⟩,⟨(R (R Z969 u67 67) u87 87),Z2236,Z3656,Z6068⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6492,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u28 Z1398 28),(R u114 Z2596 114),Z4887⟩,⟨⟨(R Z518 u3 3),Z6893,(R Z518 u3 3),(R Z518 u3 3)⟩,(R u114 Z1758 114),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z5152 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z7661,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2023 71),Z3352,Z5754⟩,⟨Z1118,(R u36 Z2253 36),Z3756,(R Z6172 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6264,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R Z1203 u20 20),(R Z2293 u100 100),Z3866⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6660,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,(R u62 Z1519 62),Z2655,Z4963⟩,⟨⟨Z587,Z7032,Z587,Z587⟩,(R u36 Z1833 36),(R u121 Z2958 121),Z5265⟩,⟨⟨(R u65 Z845 65),Z7851,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u121 Z2123 121),Z3456,(R (R Z5867 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6340 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1271 121),Z2406,(R (R Z4755 u20 20) u84 84)⟩,⟨⟨Z457,(R Z6755 u75 75),Z457,Z457⟩,Z1614,(R u114 Z2703 114),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨Z652,Z7167,Z652,Z652⟩,(R (R Z1945 u40 40) u46 46),(R u121 Z3047 121),(R (R Z5402 u63 63) u127 127)⟩,⟨(R Z911 u84 84),(R Z2186 u122 122),Z3570,Z6016⟩⟩,⟨⟨⟨Z289,Z6428,Z289,Z289⟩,(R u28 Z1349 28),Z2481,Z4829⟩,⟨⟨Z485,Z6868,Z485,Z485⟩,(R u65 Z1700 65),(R u126 Z2818 126),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨Z705,(R Z7414 u80 80),Z705,Z705⟩,(R u7 Z1995 7),(R u126 Z3198 126),(R (R Z5637 u63 63) u127 127)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R Z2240 u75 75),Z3707,Z6092⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6524,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u28 Z1406 28),(R (R u114 Z2607 114) u122 122),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z548,Z6898,Z548,Z548⟩,(R Z1791 u3 3),Z2885,(R (R Z5163 u20 20) u84 84)⟩,⟨⟨Z770,Z7769,Z770,Z770⟩,(R u104 Z2070 104),Z3372,Z5772⟩,⟨(R Z1127 u94 94),(R u36 Z2259 36),Z3761,(R Z6188 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6284,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1222,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3875⟩,⟨⟨(R u1 Z392 1),Z6692,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u29 Z1555 29),Z2661,Z5016⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z7055,(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,(R (R u36 Z1843 36) u40 40),(R u121 Z2962 121),(R (R Z5306 u63 63) u127 127)⟩,⟨(R u65 Z853 65),(R Z2159 u46 46),Z3472,Z5960⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6356,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1288,(R (R Z2448 u109 109) u127 127),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨Z470,(R Z6789 u80 80),Z470,Z470⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R u53 Z2744 53) u61 61),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨Z657,(R (R Z7198 u75 75) u80 80),Z657,Z657⟩,(R u104 Z1954 104),(R u121 Z3060 121),(R (R Z5463 u63 63) u127 127)⟩,⟨(R (R Z941 u3 3) u20 20),Z2196,Z3613,Z6032⟩⟩,⟨⟨⟨Z293,Z6452,Z293,Z293⟩,(R (R Z1388 u75 75) u92 92),(R (R Z2503 u80 80) u128 128),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z489,(R Z6884 u75 75),Z489,Z489⟩,(R u36 Z1723 36),(R u53 Z2829 53),(R (R Z5124 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z7484 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u104 (R u71 Z2010 71) 104),Z3319,Z5715⟩,⟨Z1076,(R u36 Z2244 36),Z3713,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),Z6576,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,(R u28 (R Z1418 u20 20) 28),(R (R u114 Z2612 114) u122 122),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨Z553,Z6919,Z553,Z553⟩,(R (R Z1813 u67 67) u100 100),Z2911,(R (R Z5184 u20 20) u84 84)⟩,⟨⟨Z779,Z7780,Z779,Z779⟩,(R u104 (R Z2077 u100 100) 104),Z3378,Z5786⟩,⟨(R u7 Z1137 7),Z2271,Z3806,(R Z6208 u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6232 u75 75),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R u7 Z1146 7),Z2280,Z3830⟩,⟨⟨(R u7 Z339 7),Z6600,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u62 (R u29 Z1507 29) 62),Z2632,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u28 Z558 28),(R Z6932 u80 80),(R u28 Z558 28),(R u28 Z558 28)⟩,(R u36 Z1820 36),(R Z2926 u128 128),(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z784,Z7802,Z784,Z784⟩,Z2083,Z3388,(R (R Z5810 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6304 u80 80),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1231 u84 84) u87 87),(R u126 Z2391 126),(R (R Z4733 u20 20) u84 84)⟩,⟨⟨(R u65 Z430 65),Z6715,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1601 u87 87) u93 93) u127 127),Z2666,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨(R u45 (R u29 Z609 29) 45),(R Z7068 u80 80),(R u45 (R u29 Z609 29) 45),(R u45 (R u29 Z609 29) 45)⟩,Z1898,(R u62 (R u57 Z2972 57) 62),Z5342⟩,⟨(R Z885 u20 20),Z2171,Z3501,Z5980⟩⟩,⟨⟨⟨Z262,Z6392,Z262,Z262⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2453 u109 109) u127 127),Z4774⟩,⟨⟨Z478,Z6855,Z478,Z478⟩,(R u1 Z1663 1),(R u62 Z2787 62),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨Z683,(R Z7293 u80 80),Z683,Z683⟩,(R u104 Z1966 104),Z3105,Z5608⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z2217,Z3647,Z6052⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6480,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1393 u75 75),(R u121 Z2547 121),Z4869⟩,⟨⟨(R Z514 u3 3),Z6889,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u114 Z1755 114),(R (R Z2872 u117 117) u127 127),(R (R Z5146 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),Z7614,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2019 71),Z3337,(R (R Z5746 u63 63) u127 127)⟩,⟨Z1106,(R u36 Z2250 36),Z3735,Z6136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6248,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1186,(R Z2289 u100 100),Z3860⟩,⟨⟨(R u71 Z363 71),Z6644,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u62 Z1515 62),Z2646,Z4949⟩,⟨⟨Z564,(R Z6939 u80 80),Z564,Z564⟩,(R u36 Z1827 36),(R u121 Z2955 121),Z5237⟩,⟨⟨(R u1 Z823 1),Z7828,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u121 Z2112 121),Z3427,Z5850⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6324 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 (R u29 Z1248 29) 57),Z2401,(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z452,(R Z6733 u80 80),Z452,Z452⟩,Z1606,(R u114 Z2693 114),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z7075 u80 80),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,(R (R (R Z1922 u69 69) u109 109) u117 117),(R u57 Z3032 57),(R (R Z5381 u63 63) u127 127)⟩,⟨(R u114 Z908 114),Z2180,Z3545,Z6000⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6416,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1341,(R (R Z2477 u46 46) u64 64),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z482,Z6862,Z482,Z482⟩,(R u65 Z1694 65),(R u126 Z2813 126),(R (R Z5099 u20 20) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z7300 u80 80),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,(R u7 Z1990 7),(R (R (R Z3123 u92 92) u122 122) u128 128),Z5623⟩,⟨Z1023,(R Z2237 u75 75),Z3671,Z6072⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6500,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u28 Z1400 28),(R u114 Z2598 114),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R Z519 u3 3),Z6894,(R Z519 u3 3),(R Z519 u3 3)⟩,(R Z1760 u100 100),(R (R Z2876 u87 87) u127 127),(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R u71 Z751 71),Z7683,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u104 Z2058 104),Z3353,Z5759⟩,⟨Z1121,(R u36 Z2256 36),Z3758,(R (R Z6176 u75 75) u80 80)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6268,Z35,Z35⟩,(R Z1205 u20 20),(R Z2294 u100 100),Z3868⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6664,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,(R u62 Z1520 62),Z2658,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R (R (R Z593 u75 75) u80 80) u92 92),(R (R Z7038 u75 75) u80 80),(R (R (R Z593 u75 75) u80 80) u92 92),(R (R (R Z593 u75 75) u80 80) u92 92)⟩,(R u36 Z1834 36),(R u121 Z2959 121),(R (R Z5267 u63 63) u127 127)⟩,⟨(R u65 Z847 65),(R u121 Z2125 121),Z3469,(R (R Z5868 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6344 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1276 121),Z2408,(R (R Z4757 u20 20) u84 84)⟩,⟨⟨Z459,(R Z6760 u75 75),Z459,Z459⟩,(R u28 Z1623 28),(R (R Z2717 u84 84) u100 100),(R (R Z5075 u20 20) u84 84)⟩,⟨⟨Z653,Z7168,Z653,Z653⟩,(R (R Z1948 u40 40) u46 46),(R u121 Z3048 121),(R (R Z5416 u63 63) u127 127)⟩,⟨Z917,(R Z2187 u122 122),Z3585,Z6020⟩⟩,⟨⟨⟨Z290,Z6436,Z290,Z290⟩,Z1358,(R u104 Z2482 104),Z4836⟩,⟨⟨Z486,Z6878,Z486,Z486⟩,(R u65 Z1701 65),Z2825,(R (R Z5118 u20 20) u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7440 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1996 7),(R u126 Z3207 126),(R (R Z5646 u63 63) u127 127)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z2241 u75 75),Z3708,Z6096⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6528,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1407 28),(R (R u114 Z2608 114) u122 122),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨(R u28 Z549 28),Z6899,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1802,(R (R Z2899 u40 40) u64 64),(R (R (R (R Z5164 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z771,Z7772,Z771,Z771⟩,(R u104 Z2071 104),Z3373,(R (R Z5773 u63 63) u127 127)⟩,⟨(R Z1128 u94 94),(R u36 Z2260 36),Z3762,(R Z6192 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6288,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1223,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3876⟩,⟨⟨(R u1 Z398 1),Z6700,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1558,Z2662,Z5019⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u92 92),Z7059,(R (R (R Z597 u75 75) u80 80) u92 92),(R (R (R Z597 u75 75) u80 80) u92 92)⟩,Z1871,(R u121 Z2963 121),Z5310⟩,⟨(R u65 Z854 65),(R Z2162 u46 46),Z3488,(R Z5964 u75 75)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z6360,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,(R u28 Z1300 28),(R Z2449 u109 109),(R (R Z4763 u20 20) u84 84)⟩,⟨⟨Z472,Z6848,Z472,Z472⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R u62 (R u53 Z2774 53) 62),(R (R Z5083 u20 20) u84 84)⟩,⟨⟨Z660,(R Z7223 u75 75),Z660,Z660⟩,Z1957,(R Z3069 u127 127),(R (R Z5480 u63 63) u127 127)⟩,⟨(R (R Z942 u3 3) u20 20),Z2198,Z3614,(R Z6036 u75 75)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6460,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1389 u92 92),Z2507,Z4859⟩,⟨⟨Z490,Z6885,Z490,Z490⟩,(R u36 Z1727 36),Z2832,(R (R Z5125 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z7535,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u104 (R u71 Z2012 71) 104),Z3320,(R (R Z5716 u63 63) u127 127)⟩,⟨Z1077,Z2245,Z3715,Z6116⟩⟩,⟨⟨⟨Z334,Z6580,Z334,Z334⟩,(R u29 Z1461 29),Z2613,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u28 Z554 28),Z6923,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R Z1814 u67 67) u100 100),(R u104 Z2914 104),(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z780,Z7781,Z780,Z780⟩,(R u104 (R Z2078 u100 100) 104),Z3382,(R (R Z5787 u63 63) u127 127)⟩,⟨(R u7 Z1139 7),Z2272,Z3823,(R Z6212 u75 75)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22431 ok22431)
