import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s32915 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422878792) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 126458870415456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040714443) (lf 1130500272620437512) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 6272586614173472079880) (lf 8121147495) (lf 8121147495))) (node (node (lf 684626317392527492) (lf 136347495432199) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468967) (lf 8043735279319965663286) (lf 7449468967) (lf 7449468967)) (node (lf 16711753881) (lf 134700107366420) (lf 16711753881) (lf 16711753881)) (node (lf 17249067233) (lf 6051207673089068548108) (lf 17249067233) (lf 17249067233))) (node (node (lf 5570224147) (lf 112160387203096) (lf 5570224147) (lf 5570224147)) (node (lf 69823350956087) (lf 1035937872303685696) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101321437) (lf 1130534359360454692) (lf 15101321437) (lf 15101321437)) (node (lf 3522869) (lf 882786897804951572) (lf 3522869) (lf 3522869))) (node (node (lf 6107127827) (lf 11543199788) (lf 6107127827) (lf 6107127827)) (node (lf 15503777987) (lf 981896876067078220) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176132714901618730) (lf 1103503967247908926) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539307) (lf 882806693175001126) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1138823) (lf 16644104312) (lf 1138823) (lf 1138823)) (node (lf 100066766635142) (lf 981879282807029804) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728595) (lf 1130534357481406472) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 7453232278088559411208) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 24740152582149) (lf 954875280248963148) (lf 24740152582149) (lf 24740152582149)) (node (lf 20669939748) (lf 109955995140154) (lf 20669939748) (lf 20669939748)) (node (lf 104576584825607806998102042) (lf 1130507970141470742) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260681) (lf 7305658327697637818380) (lf 3260681) (lf 3260681))) (node (node (lf 5704458261) (lf 900803493190123544) (lf 5704458261) (lf 5704458261)) (node (lf 4765294659) (lf 119853881704512) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971941) (lf 1103512761730449446) (lf 59930430971941) (lf 59930430971941)) (node (lf 3440961) (lf 7453223278585886048278) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 12214681654) (lf 1302559) (lf 1302559)) (node (lf 13490495625) (lf 9150566961834990714964) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833871) (lf 1130525565549002822) (lf 61030076833871) (lf 61030076833871)) (node (lf 3506553) (lf 882798992432857130) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 1035927979182309430) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 8412724198492798189612) (lf 94569476931722) (lf 94569476931722)) (node (lf 12544200348022960848916) (lf 1103489670241091596) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 208915397443676) (lf 891813890416492552) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 385055) (lf 1117012563684425818) (lf 385055) (lf 385055)) (node (lf 105015777091735) (lf 1008918473160097850) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241820749) (lf 1130500273828397082) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 5682272796012252938260) (lf 3293463) (lf 3293463))) (node (node (lf 10256524826167014998022) (lf 7527172385566955733016) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1613893) (lf 8412634141893413404744) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1130534359763107882) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457357) (lf 7453376400973216923670) (lf 3457357) (lf 3457357))) (node (node (lf 14966841503) (lf 15435874368) (lf 14966841503) (lf 14966841503)) (node (lf 927853687049044106) (lf 9150593986731289870426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 140753462198448) (lf 5682227753418909384712) (lf 140753462198448) (lf 140753462198448)) (node (lf 83571943604235) (lf 891820490707484740) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 7231862348606289805445) (lf 9329000506) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460010125) (lf 918834384642506806) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577716423) (lf 1130493676355878932) (lf 16577716423) (lf 16577716423)) (node (lf 69826975227999) (lf 1071931485487693832) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 139277) (lf 126450951569419) (lf 139277) (lf 139277)) (node (lf 12416630936) (lf 123152416636986) (lf 12416630936) (lf 12416630936)) (node (lf 12913288357382577569822) (lf 1130496975964553252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162411) (lf 6493992585651732906004) (lf 3162411) (lf 3162411))) (node (node (lf 13745439023113) (lf 9150539907251877609496) (lf 13745439023113) (lf 13745439023113)) (node (lf 125908377182341) (lf 9371954905720602493000) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 138001461477438) (lf 66527500755045) (lf 66527500755045)) (node (lf 3244383) (lf 7305793443383040573466) (lf 3244383) (lf 3244383))) (node (node (lf 2886000675) (lf 126457528238156) (lf 2886000675) (lf 2886000675)) (node (lf 14832738445) (lf 1144050653250650218) (lf 14832738445) (lf 14832738445)) (node (lf 2056439) (lf 7231790284410349322248) (lf 2056439) (lf 2056439)) (node (lf 1026904286984699928) (lf 909835983359918150) (lf 1026904286984699928) (lf 1026904286984699928))))) (node (node (node (node (lf 155659) (lf 14228217940) (lf 155659) (lf 155659)) (node (lf 125355869642914) (lf 126459138850916) (lf 125355869642914) (lf 125355869642914)) (node (lf 15101190345) (lf 1130507969201946632) (lf 15101190345) (lf 15101190345)) (node (lf 7986798647) (lf 7305604282303086018568) (lf 7986798647) (lf 7986798647))) (node (node (lf 900803498022609030) (lf 139646432968715) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1369121227842879504) (lf 8412697182392592056374) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 52233044189211) (lf 1103466581167652886) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195139) (lf 828744804203675660) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 125354526933016) (lf 10403094675) (lf 10403094675)) (node (lf 96114251527134608856825886) (lf 1008918473160097856) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1859683) (lf 134702523793446) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 8781541973183208931348) (lf 3359035) (lf 3359035))) (node (node (lf 120407194820755) (lf 119858310889516) (lf 120407194820755) (lf 120407194820755)) (node (lf 57729259987013) (lf 9150593979034708475980) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742765) (lf 1130534361105285182) (lf 7315742765) (lf 7315742765)) (node (lf 3285391) (lf 101166210678822) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 94567328596012) (lf 1204363) (lf 1204363)) (node (lf 1035927981061849222) (lf 7527172396562072010796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1745107) (lf 1130485979237498892) (lf 1745107) (lf 1745107)) (node (lf 16712130745) (lf 6494019600652427411464) (lf 16712130745) (lf 16712130745))) (node (node (lf 5167751181) (lf 1117004867103031372) (lf 5167751181) (lf 5167751181)) (node (lf 1499191) (lf 123151745286202) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1103492969447112726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 8191120057635816423436) (lf 3195149) (lf 3195149))) (node (node (lf 117108257235091) (lf 83569997725720) (lf 117108257235091) (lf 117108257235091)) (node (lf 5570650179) (lf 123152416636992) (lf 5570650179) (lf 5570650179)) (node (lf 13134568226422340206628) (lf 134702523826218) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162439) (lf 828755799991205910) (lf 3162439) (lf 3162439))) (node (node (lf 778271) (lf 13422362682) (lf 778271) (lf 778271)) (node (lf 50033081294923) (lf 9150593983432754987092) (lf 50033081294923) (lf 50033081294923)) (node (lf 13503584176538449985582) (lf 1130534361642156102) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375485) (lf 891813893100847152) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630683653) (lf 4295442439) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 1116987273641803820) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002017000365523092) (lf 1130514566540247052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056381) (lf 7231979435594699227144) (lf 2056381) (lf 2056381))) (node (node (lf 1187979) (lf 1035951068658057312) (lf 1187979) (lf 1187979)) (node (lf 105015642841255) (lf 1008922871206674490) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 1103489671180615706) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 6493929535256949604372) (lf 3277083) (lf 3277083))) (node (node (lf 87421443301523) (lf 8412616101106624823320) (lf 87421443301523) (lf 87421443301523)) (node (lf 55531042086981) (lf 8043735289215570313288) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526567) (lf 1130507971886301232) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 8191264178321450680342) (lf 3391829) (lf 3391829))) (node (node (lf 204817) (lf 112163608428616) (lf 204817) (lf 204817)) (node (lf 1679437) (lf 1144034160576118874) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 6493884492663606050824) (lf 974899) (lf 974899)) (node (lf 10200743947) (lf 909835988728627270) (lf 10200743947) (lf 10200743947)))) (node (node (node (lf 319495) (lf 139647305891898) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 1035927976698970166) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1843413) (lf 1130496974890811412) (lf 1843413) (lf 1843413)) (node (lf 14093884496544902529118) (lf 6124985642184786214924) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 401425) (lf 1117019160754192486) (lf 401425) (lf 401425)) (node (lf 16644513944) (lf 125351439925306) (lf 16644513944) (lf 16644513944)) (node (lf 15101321375) (lf 1103486373316771876) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 6494019607249497178132) (lf 3309867) (lf 3309867))) (node (node (lf 101715094462613) (lf 9371927857734559154200) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412670170696942895236) (lf 1035937872572366920) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1621353597059760200) (lf 138001998348358) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3408225) (lf 828753601907441700) (lf 3408225) (lf 3408225))) (node (node (lf 11476967587) (lf 123159530176596) (lf 11476967587) (lf 11476967587)) (node (lf 5302214727) (lf 1130484879457419272) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 666607518621007880) (lf 2056419) (lf 2056419)) (node (lf 1116976279800709144) (lf 1071965570348154950) (lf 1116976279800709144) (lf 1116976279800709144))))) (node (node (node (node (lf 548883) (lf 15033524320) (lf 548883) (lf 548883)) (node (lf 125355869642884) (lf 15435907174) (lf 125355869642884) (lf 125355869642884)) (node (lf 1679561) (lf 1130512367248523272) (lf 1679561) (lf 1679561)) (node (lf 16712130743) (lf 6493992579054663139336) (lf 16712130743) (lf 16712130743))) (node (node (lf 221195) (lf 954873081494143048) (lf 221195) (lf 221195)) (node (lf 11879678096) (lf 9150593966940080570422) (lf 11879678096) (lf 11879678096)) (node (lf 52232909905995) (lf 1103473178237517846) (lf 52232909905995) (lf 52232909905995)) (node (lf 3285391) (lf 8781325796003048243212) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 139648178307096) (lf 12013723795) (lf 12013723795)) (node (lf 12819284126) (lf 981901273039798336) (lf 12819284126) (lf 12819284126)) (node (lf 15504023779) (lf 1103489671985922086) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 828747003898052630) (lf 3522875) (lf 3522875))) (node (node (lf 981871590588432522) (lf 136350985551916) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1477237857281687560) (lf 9371972922318135263308) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1941733) (lf 1103503967650562116) (lf 1941733) (lf 1941733)) (node (lf 3359091) (lf 7453376409769309945894) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597587) (lf 100059450884103) (lf 1597587) (lf 1597587)) (node (lf 58827831861283) (lf 900814490588217388) (lf 58827831861283) (lf 58827831861283)) (node (lf 1728707) (lf 1130494775330652172) (lf 1728707) (lf 1728707)) (node (lf 1007723) (lf 7305676339897124077576) (lf 1007723) (lf 1007723))) (node (node (lf 774698310208405636) (lf 1035944469373550603) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 65425170161703) (lf 918844280247222330) (lf 65425170161703) (lf 65425170161703)) (node (lf 1810525) (lf 134700241584150) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 855785093665898508) (lf 3244303) (lf 3244303))) (node (node (lf 116558434312338) (lf 918817891968090136) (lf 116558434312338) (lf 116558434312338)) (node (lf 14161584323) (lf 1117018059967332416) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 1130511270018580522) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 7305703369191469744150) (lf 3293511) (lf 3293511))) (node (node (lf 4228112407) (lf 15435874362) (lf 4228112407) (lf 4228112407)) (node (lf 58829979639883) (lf 9371972926716181774420) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114718415) (lf 1130534361910591562) (lf 17114718415) (lf 17114718415)) (node (lf 3473789) (lf 7453376415266868084784) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074084997) (lf 119855827861562) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 954863182198292534) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827015) (lf 137998105378828) (lf 1827015) (lf 1827015)) (node (lf 2007277) (lf 8781505937789120135176) (lf 2007277) (lf 2007277))) (node (node (lf 1302667) (lf 1117015860944044043) (lf 1302667) (lf 1302667)) (node (lf 135802505322647) (lf 1144030862041055290) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 1130514567479771162) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 675621314945531924) (lf 3178785) (lf 3178785))) (node (node (lf 10671562903) (lf 7822338305145354944536) (lf 10671562903) (lf 10671562903)) (node (lf 125907571876035) (lf 954873079279550536) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 1130512369932877872) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 828753601236353050) (lf 3539285) (lf 3539285))) (node (node (lf 794689) (lf 125357748158536) (lf 794689) (lf 794689)) (node (lf 12249124504285601153092) (lf 9371972933313251541088) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 811059) (lf 7305541231908302716936) (lf 811059) (lf 811059)) (node (lf 83571943931928) (lf 882809987549134910) (lf 83571943931928) (lf 83571943931928)))) (node (node (node (lf 1368199) (lf 116553870213131) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 8265042165009354391606) (lf 3288719403) (lf 3288719403)) (node (lf 1843401) (lf 1103486372243030036) (lf 1843401) (lf 1843401)) (node (lf 140204310388959) (lf 7010429357724455305228) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 11879456905) (lf 136348770959466) (lf 11879456905) (lf 11879456905)) (node (lf 11585104751532957909034) (lf 1144040757645852730) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587355) (lf 1103490771363348516) (lf 17114587355) (lf 17114587355)) (node (lf 3244337) (lf 7305703368091958116372) (lf 3244337) (lf 3244337))) (node (node (lf 12416393367) (lf 9371954879332323426328) (lf 12416393367) (lf 12416393367)) (node (lf 56630151028807) (lf 8043735291414593568844) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930565173323) (lf 16443179112) (lf 59930565173323) (lf 59930565173323)) (node (lf 3391845) (lf 891813892295540772) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 136353669906516) (lf 12013854883) (lf 12013854883)) (node (lf 7449731143) (lf 1130488177992351752) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 828744803935240200) (lf 1859763) (lf 1859763)) (lf 11543863340)))) (node (node (node (node (lf 1138821) (lf 15436177510) (lf 1138821) (lf 1138821)) (node (lf 10847144912192639614982) (lf 17046683754) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15101141137) (lf 1130525561388253192) (lf 15101141137) (lf 15101141137)) (node (lf 2023655) (lf 828753600028393480) (lf 2023655) (lf 2023655))) (node (node (lf 1269899) (lf 1035937874786959432) (lf 1269899) (lf 1269899)) (node (lf 3959873587) (lf 1035927976967716918) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825608357357961290) (lf 1130500273559961622) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3383707) (lf 7010456379322219577356) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 8264961083723387158552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139650796011678) (lf 116555346772032) (lf 139650796011678) (lf 139650796011678)) (node (lf 15504007331) (lf 1130514568285077542) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 6272631657866327261206) (lf 3309887) (lf 3309887))) (node (node (lf 1812111373) (lf 109963377180726) (lf 1812111373) (lf 1812111373)) (node (lf 1646791) (lf 9372062994310682837068) (lf 1646791) (lf 1646791)) (node (lf 15906676909) (lf 1130534361507938372) (lf 15906676909) (lf 15906676909)) (node (lf 3375481) (lf 7305703380186586021930) (lf 3375481) (lf 3375481)))) (node (node (node (lf 872488965) (lf 900819990092513334) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 9150503889449974857772) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1744981) (lf 1130500272888872972) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 7231916385199915925512) (lf 2056411) (lf 2056411))) (node (node (lf 918828891447050372) (lf 1035947767908483083) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11437512780695877238806) (lf 1026930672914726970) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761947) (lf 1103472078994309146) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 882782499758440460) (lf 3162391) (lf 3162391))) (node (node (lf 1237015) (lf 1026904284635594776) (lf 1237015) (lf 1237015)) (node (lf 15235342531) (lf 139646433312832) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1130525563669954602) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 8191210135125922136086) (lf 3260747) (lf 3260747))) (node (node (lf 12819095707) (lf 14227767360) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 9372062998708729348180) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248936113) (lf 134706147213416) (lf 17248936113) (lf 17248936113)) (node (lf 3383707) (lf 891817192172601406) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221601413) (lf 126450682773515) (lf 13221601413) (lf 13221601413)) (node (lf 103915460059277) (lf 100062672142390) (lf 103915460059277) (lf 103915460059277)) (node (lf 1630359) (lf 1130485979774369812) (lf 1630359) (lf 1630359)) (node (lf 1941693) (lf 7453376393276635529224) (lf 1941693) (lf 1941693))) (node (node (lf 1695903) (lf 125351439925259) (lf 1695903) (lf 1695903)) (node (lf 9076626847213796245654) (lf 1117012562409111610) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451407) (lf 1130534358689366042) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227943) (lf 7010456383720266088468) (lf 3227943) (lf 3227943))) (node (node (lf 12282224791) (lf 8265096191712208519192) (lf 12282224791) (lf 12282224791)) (node (lf 125907571875973) (lf 8412697192288196706376) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 134701986414640) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 855785094605422618) (lf 3473755) (lf 3473755))) (node (node (lf 10625756967207314849808) (lf 139651399532616) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 13758980237) (lf 1144037459111002208) (lf 13758980237) (lf 13758980237)) (node (lf 2056437) (lf 5682263782215928414216) (lf 2056437) (lf 2056437)) (node (lf 954846692946640920) (lf 909834883848290372) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 79791760533807327459983364) (lf 123154362794048) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 8043699250522946633782) (lf 3154468903) (lf 3154468903)) (node (lf 1646745) (lf 1103492969312894996) (lf 1646745) (lf 1646745)) (node (lf 9445881521099733975230) (lf 8191020978444014092300) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1543675923) (lf 100065759117336) (lf 1543675923) (lf 1543675923)) (node (lf 1548460) (lf 954873077803057216) (lf 1548460) (lf 1548460)) (node (lf 17114587295) (lf 1103503965503078436) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 999900282278887444) (lf 3391797) (lf 3391797))) (node (node (lf 12416393353) (lf 9150620972045170425880) (lf 12416393353) (lf 12416393353)) (node (lf 12027736546106405347334) (lf 954875278302806092) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61030076604459) (lf 1130511271360757822) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 7305676356389798494246) (lf 3359083) (lf 3359083))) (node (node (lf 8338730055520019054755) (lf 14630600794) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1827023) (lf 1130494775062216712) (lf 1827023) (lf 1827023)) (node (lf 2007269) (lf 7453160220494521352200) (lf 2007269) (lf 2007269)) (lf 1138746))))) (node (node (node (node (node (lf 155653) (lf 13422911560) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 15033253984) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714439) (lf 134702523547656) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 6493947543058389352456) (lf 8121147447) (lf 8121147447))) (node (node (lf 7379382255801213173892) (lf 136347495432203) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867118911640) (lf 137998642249748) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2105593) (lf 6124994649384040972300) (lf 2105593) (lf 2105593))) (node (node (lf 3422773267) (lf 116558433779736) (lf 3422773267) (lf 3422773267)) (node (lf 69823216705591) (lf 109958276907072) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843423) (lf 1130496976098770982) (lf 1843423) (lf 1843423)) (node (lf 3359031) (lf 7453376399873705295892) (lf 3359031) (lf 3359031))) (node (node (lf 6107389979) (lf 11543248940) (lf 6107389979) (lf 6107389979)) (node (lf 15503843527) (lf 9150566957436944203852) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 1130525565012131902) (lf 1941613) (lf 1941613)) (node (lf 3162479) (lf 891813892429758502) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204359) (lf 16644137080) (lf 1204359) (lf 1204359)) (node (lf 126455045701766) (lf 1116987273641410604) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107603027) (lf 1103463281961631756) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 8191102041038283653128) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3020038157) (lf 954875280517398604) (lf 3020038157) (lf 3020038157)) (node (lf 20669939732) (lf 112155286831162) (lf 20669939732) (lf 20669939732)) (node (lf 122610245066955) (lf 1103489670912180246) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293449) (lf 747674510937079820) (lf 3293449) (lf 3293449))) (node (node (lf 5704458261) (lf 954846689523875864) (lf 5704458261) (lf 5704458261)) (node (lf 5033730115) (lf 1117012562409111616) (lf 5033730115) (lf 5033730115)) (node (lf 57731139018789) (lf 1130534359494672422) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522881) (lf 8781388851895389683734) (lf 3522881) (lf 3522881))) (node (node (lf 253979) (lf 136351656640566) (lf 253979) (lf 253979)) (node (lf 13490495625) (lf 8412724220483030745172) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324303) (lf 134703462809670) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 7453376411968333201450) (lf 3539321) (lf 3539321)))) (node (node (node (lf 2483134469) (lf 100064887128118) (lf 2483134469) (lf 2483134469)) (node (lf 11476942986) (lf 9150593961442522431532) (lf 11476942986) (lf 11476942986)) (node (lf 1531274456545656852) (lf 1130511268005314572) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2105595) (lf 909828288926007304) (lf 2105595) (lf 2105595))) (node (node (lf 647199) (lf 1144034161180262490) (lf 647199) (lf 647199)) (node (lf 101717107859607) (lf 112157300195386) (lf 101717107859607) (lf 101717107859607)) (node (lf 761941) (lf 134702523695130) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 6051207677487115059220) (lf 3326231) (lf 3326231))) (node (node (lf 10256632915856673923090) (lf 7822320290746845429784) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 46734412161093) (lf 8486421118188385828936) (lf 46734412161093) (lf 46734412161093)) (node (lf 65428391780391) (lf 134702523875376) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490125) (lf 8191246163922941165590) (lf 3490125) (lf 3490125))) (node (node (lf 999903581552459926) (lf 868416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 981897982156300426) (lf 1026940568922259546) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007735) (lf 6051162634893771505672) (lf 1007735) (lf 1007735)) (node (lf 123154362793995) (lf 999906881764573252) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1105927) (lf 136347495383051) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 954863182198341686) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966907031) (lf 1103473178103300116) (lf 14966907031) (lf 14966907031)) (node (lf 69826975227967) (lf 5534689831825006821388) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288473613) (lf 126453166194790) (lf 3288473613) (lf 3288473613)) (node (lf 16644513974) (lf 1117015860944044090) (lf 16644513974) (lf 16644513974)) (node (lf 15101321435) (lf 1103478676735262756) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 828753600833699860) (lf 3195179) (lf 3195179))) (node (node (lf 1677910025) (lf 9371900836136794882072) (lf 1677910025) (lf 1677910025)) (node (lf 8412670172896167502018) (lf 8486529204579442917448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 134703329247300) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277151) (lf 882790196339834906) (lf 3277151) (lf 3277151))) (node (node (lf 3422904355) (lf 13691076684) (lf 3422904355) (lf 3422904355)) (node (lf 15906480269) (lf 1103458883646619656) (lf 15906480269) (lf 15906480269)) (node (lf 2023651) (lf 7305577260705321746440) (lf 2023651) (lf 2023651)) (node (lf 1035911486239457304) (lf 8781560015069509140550) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 286731) (lf 14630871130) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 15301689444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695945) (lf 1103489669972656136) (lf 1695945) (lf 1695945)) (node (lf 17114800375) (lf 7453178234893030866952) (lf 17114800375) (lf 17114800375))) (node (node (lf 900803498022609028) (lf 139647305891904) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11215908654132681342992) (lf 8486484158687564480566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 51133398278219) (lf 1130488178931875862) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227907) (lf 7305586270103599759372) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 126454038577176) (lf 12013707411) (lf 12013707411)) (node (lf 96114251527134608588390430) (lf 1026932871938015296) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6913040483) (lf 101166210834470) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 909808495569223700) (lf 3391803) (lf 3391803))) (node (node (lf 86871821664394) (lf 123156845821996) (lf 86871821664394) (lf 86871821664394)) (node (lf 40136939708425) (lf 9371954907919625748556) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 1103490773510832196) (lf 7315693645) (lf 7315693645)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 981879286095626284) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 7822320301741961707564) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1103466580496564236) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284664) (lf 828755799051681800) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 81000834017446539126980612) (lf 1008922874092453972) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 7114063930) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029609626) (lf 1130514567211335702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 765688909446594572) (lf 3244301) (lf 3244301))) (node (node (lf 117108257235077) (lf 1116976278525132824) (lf 117108257235077) (lf 117108257235077)) (node (lf 6644392003) (lf 1117015860944044096) (lf 6644392003) (lf 6644392003)) (node (lf 13134568224772871192612) (lf 138001058709546) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211591) (lf 7305676347593705472022) (lf 3211591) (lf 3211591))) (node (node (lf 2080595991) (lf 14227767354) (lf 2080595991) (lf 2080595991)) (node (lf 58829174317131) (lf 9371954912317672259668) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503584176538181550126) (lf 1130525565817438282) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391869) (lf 101166881767472) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4630814725) (lf 4295442443) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 9372062976718496792620) (lf 59926672416811) (lf 59926672416811)) (node (lf 1827027) (lf 1103503963892465676) (lf 1827027) (lf 1827027)) (node (lf 2105589) (lf 7305766411889671651336) (lf 2105589) (lf 2105589))) (node (node (lf 1187975) (lf 1035951066443415563) (lf 1187975) (lf 1187975)) (node (lf 105015642841239) (lf 1026937269984591930) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853197) (lf 1130511268944838682) (lf 14832853197) (lf 14832853197)) (node (lf 3326235) (lf 828744804740546580) (lf 3326235) (lf 3326235))) (node (node (lf 100615582834835) (lf 900803495471939608) (lf 100615582834835) (lf 100615582834835)) (node (lf 97926090784102505085681668) (lf 8265096218100487585864) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 1103489672657010736) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 909809595080851478) (lf 3424597) (lf 3424597))) (node (node (lf 532505) (lf 116561655005256) (lf 532505) (lf 532505)) (node (lf 42336231399437) (lf 9372063002007264231514) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 828739306377019400) (lf 1007715) (lf 1007715)) (node (lf 10201686040) (lf 108864000032838) (lf 10201686040) (lf 10201686040)))) (node (node (node (lf 581639) (lf 109960223064128) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 100062672191542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745097) (lf 1130500273425743892) (lf 1745097) (lf 1745097)) (node (lf 14093884496544902529086) (lf 6272559594774731063308) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 9731940489) (lf 1144040757645852683) (lf 9731940489) (lf 9731940489)) (node (lf 34638576115739) (lf 1117018059967332410) (lf 34638576115739) (lf 34638576115739)) (node (lf 140202833862863) (lf 1130507971080994852) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326251) (lf 7305676346494193844244) (lf 3326251) (lf 3326251))) (node (node (lf 10268893333) (lf 8412724187497681911832) (lf 10268893333) (lf 10268893333)) (node (lf 8412670172895966150788) (lf 1117002666804592712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361843598295112) (lf 138002266783818) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3440993) (lf 7305676355290286866468) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 125358553464916) (lf 12013838499) (lf 12013838499)) (node (lf 6375989323) (lf 1103464381204840456) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 5682272789415183171592) (lf 2056403) (lf 2056403)) (node (lf 1143997877296545816) (lf 1071967769371410506) (lf 1143997877296545816) (lf 1143997877296545816))))) (node (node (node (node (lf 548899) (lf 15301640203) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 136354877866086) (lf 1368103) (lf 1368103)) (node (lf 1843405) (lf 1103492968507588616) (lf 1843405) (lf 1843405)) (node (lf 17114783975) (lf 7453223270889304653832) (lf 17114783975) (lf 17114783975))) (node (node (lf 352267) (lf 1008916276754251848) (lf 352267) (lf 352267)) (node (lf 1466419) (lf 9371954895824997842998) (lf 1466419) (lf 1466419)) (node (lf 52232909905947) (lf 1130494776001740822) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 6125012663782550487052) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 9371720692151699734552) (lf 14161207443) (lf 14161207443)) (node (lf 17047216310) (lf 1008922871206674496) (lf 17047216310) (lf 17047216310)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 7010456384819777716246) (lf 3211583) (lf 3211583))) (node (node (lf 221205) (lf 139649520484396) (lf 221205) (lf 221205)) (node (lf 13490512069) (lf 9371981929517390020684) (lf 13490512069) (lf 13490512069)) (node (lf 1941709) (lf 1130525565414785092) (lf 1941709) (lf 1941709)) (node (lf 3391859) (lf 891803992664358950) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 100064886734902) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 7822338316140471222316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728659) (lf 1103475376589717516) (lf 1728659) (lf 1728659)) (node (lf 1007707) (lf 7453250292487068925960) (lf 1007707) (lf 1007707))) (node (node (lf 918813498284261508) (lf 1117009265149542484) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 65425170161687) (lf 954873077803057210) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510321755) (lf 137998776467478) (lf 6510321755) (lf 6510321755)) (node (lf 3260687) (lf 891813890684928012) (lf 3260687) (lf 3260687))) (node (node (lf 954846693886673028) (lf 954846689523925016) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 15235326147) (lf 1144039658134208576) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 1103490771766001706) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 7453277321781414592534) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 868410) (lf 6375596055) (lf 6375596055)) (node (lf 58829979607107) (lf 9150621005030519259220) (lf 58829979607107) (lf 58829979607107)) (node (lf 139654017630414) (lf 134705073422430) (lf 139654017630414) (lf 139654017630414)) (node (lf 3506557) (lf 891809490222497840) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221568645) (lf 119856096297018) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292645) (lf 981884780365168694) (lf 97318390292645) (lf 97318390292645)) (node (lf 2023647) (lf 1103512759985618956) (lf 2023647) (lf 2023647)) (node (lf 2007261) (lf 7453367386077380771848) (lf 2007261) (lf 2007261))) (node (node (lf 1695883) (lf 1117015862219309152) (lf 1695883) (lf 1695883)) (node (lf 7010591510958326464662) (lf 1008926169741606970) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927827197329612) (lf 1130525562596212762) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178789) (lf 6125012668180596998164) (lf 3178789) (lf 3178789))) (node (node (lf 12282175639) (lf 9150503878454858579992) (lf 12282175639) (lf 12282175639)) (node (lf 125907840311491) (lf 9150539933640156676168) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 1130514568956166192) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 7305658335394219212826) (lf 3359067) (lf 3359067))) (node (node (lf 4362280977) (lf 126457259802696) (lf 4362280977) (lf 4362280977)) (node (lf 12249124504285601153036) (lf 9150621011627589025888) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 679987) (lf 7453115184498247565320) (lf 679987) (lf 679987)) (node (lf 83572212367384) (lf 7453376426261984362564) (lf 83572212367384) (lf 83572212367384)))) (node (node (node (lf 1630343) (lf 116557561364544) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 8412616117599299239990) (lf 3288719399) (lf 3288719399)) (node (lf 2040033) (lf 1130507970007253012) (lf 2040033) (lf 2040033)) (node (lf 140203773386943) (lf 7231790286609372577804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1187977) (lf 139647305891946) (lf 1187977) (lf 1187977)) (node (lf 11585104751532957909018) (lf 136347495776314) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14967070879) (lf 1130512369127571492) (lf 14967070879) (lf 14967070879)) (node (lf 3260721) (lf 792714905257377812) (lf 3260721) (lf 3260721))) (node (node (lf 101715094446217) (lf 1026904285038542872) (lf 101715094446217) (lf 101715094446217)) (node (lf 12027628456416746422278) (lf 8265096220299510841420) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 59930564976683) (lf 16845832296) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424613) (lf 7453376408669798318116) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 139652204838996) (lf 15235080355) (lf 15235080355)) (node (lf 7449862223) (lf 1103472077786349576) (lf 7449862223) (lf 7449862223)) (node (lf 1728691) (lf 7010438362724686807048) (lf 1728691) (lf 1728691)) (lf 12214255627)))) (node (node (node (node (lf 1204357) (lf 868359) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 139654620758136) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646737) (lf 134699302060040) (lf 1646737) (lf 1646737)) (node (lf 16577781943) (lf 7010510420318724866056) (lf 16577781943) (lf 16577781943))) (node (node (lf 1400971) (lf 1117002667811340360) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 9371981917422762115126) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961242) (lf 134702523662358) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 7305604284502109274124) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 819738702179123224) (lf 1220629) (lf 1220629)) (node (lf 4362592305) (lf 1117009263874179136) (lf 4362592305) (lf 4362592305)) (node (lf 1035953273856082082) (lf 1130525563401519142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 172045) (lf 116560447045686) (lf 172045) (lf 172045)) (node (lf 13490512009) (lf 8265123246295321624660) (lf 13490512009) (lf 13490512009)) (node (lf 15906480301) (lf 1103492972668338246) (lf 15906480301) (lf 15906480301)) (node (lf 3408249) (lf 792726999885283370) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409359877) (lf 900819990360948790) (lf 1409359877) (lf 1409359877)) (node (lf 94569476931722) (lf 8412670155297269645356) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132995510293) (lf 134702523580428) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007725) (lf 792708308187611144) (lf 1007725) (lf 1007725))) (node (node (lf 139271) (lf 1035947770391609434) (lf 139271) (lf 139271)) (node (lf 101717107957927) (lf 1117002666804314170) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321749) (lf 1130493676758532122) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 7453376395475658784780) (lf 3211543) (lf 3211543))) (node (node (lf 30238247673875) (lf 83569997774872) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161633475) (lf 1144050653250650176) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 134701583761450) (lf 61029942616135) (lf 61029942616135)) (node (lf 3293515) (lf 7305793441184017317910) (lf 3293515) (lf 3293515))) (node (node (lf 14966579355) (lf 14630469696) (lf 14966579355) (lf 14966579355)) (node (lf 99740291233317385788735498) (lf 8412724223781565628506) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1958065) (lf 138004682096744) (lf 1958065) (lf 1958065)) (node (lf 3408255) (lf 999903583229689918) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074183301) (lf 126453166161978) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511141) (lf 1116992771199549494) (lf 103915728511141) (lf 103915728511141)) (node (lf 2023575) (lf 1103466581033435156) (lf 2023575) (lf 2023575)) (node (lf 1810621) (lf 8781541966586139164680) (lf 1810621) (lf 1810621))) (node (node (lf 927828394321723526) (lf 1117018059967332363) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 9076653869361651826838) (lf 1144034160575987770) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451359) (lf 1103473179177041956) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260711) (lf 7305604288900155785236) (lf 3260711) (lf 3260711))) (node (node (lf 6715326495144419672198) (lf 8412670144302153367576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 125908377247941) (lf 9150566955237920948296) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108012517094375590) (lf 138000521297968) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 909828290133966874) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 116561923440716) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 9372063005305799114848) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 6124985639985762959368) (lf 2007267) (lf 2007267)) (node (lf 954846693215076376) (lf 999906876395864132) (lf 954846693215076376) (lf 954846693215076376)))) (node (node (node (lf 9740205138888510980100) (lf 126452897726528) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243499) (lf 8412634131997808754742) (lf 4228243499) (lf 4228243499)) (node (lf 2039961) (lf 1130514567077117972) (lf 2039961) (lf 2039961)) (node (lf 9408965512754617893054) (lf 666609717644263436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1812111379) (lf 10201022488) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 981894675969933376) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 1130525563267301412) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3424565) (lf 101165002719252) (lf 3424565) (lf 3424565))) (node (node (lf 828746454143238280) (lf 1116976278525526040) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12027736546106338197510) (lf 9150539935839179931724) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 1103490773108179006) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391851) (lf 828759099599880230) (lf 3391851) (lf 3391851))) (node (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (node (lf 1958095) (lf 1103475376321282056) (lf 1958095) (lf 1958095)) (node (lf 2007253) (lf 8191029983444245594120) (lf 2007253) (lf 2007253)) (lf 1105984))))) (node (node (node (node (node (lf 286725) (lf 13691347020) (lf 286725) (lf 286725)) (node (lf 125905692565637) (lf 136354475212896) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040845519) (lf 138001058430984) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 828747002958528520) (lf 8523800679) (lf 8523800679))) (node (node (lf 900799099506311300) (lf 136348770959424) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450033) (lf 8412670160794827784246) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1103512760522489876) (lf 1794139) (lf 1794139)) (node (lf 2105569) (lf 6272568601973985820684) (lf 2105569) (lf 2105569))) (node (node (lf 5570256915) (lf 119856968712216) (lf 5570256915) (lf 5570256915)) (node (lf 69823216705583) (lf 1117002666804314176) (lf 69823216705583) (lf 69823216705583)) (node (lf 1843421) (lf 1103478676869480486) (lf 1843421) (lf 1843421)) (node (lf 3408183) (lf 8191246162823429537812) (lf 3408183) (lf 3408183))) (node (node (lf 50031738740763) (lf 109962706092076) (lf 50031738740763) (lf 50031738740763)) (node (lf 8486430125394151096454) (lf 8412724216084984234060) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 134702925938750) (lf 7315742821) (lf 7315742821)) (node (lf 3211631) (lf 909828290939273254) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1335431) (lf 17046683659) (lf 1335431) (lf 1335431)) (node (lf 1035927981061849222) (lf 900814488306450476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107586627) (lf 1130484879725854732) (lf 6107586627) (lf 6107586627)) (node (lf 25233924214) (lf 747672311913824264) (lf 25233924214) (lf 25233924214))) (node (node (lf 5167521805) (lf 981896878281670732) (lf 5167521805) (lf 5167521805)) (node (lf 169328146415636) (lf 116553870213178) (lf 169328146415636) (lf 169328146415636)) (node (lf 122610245001371) (lf 1130511268676403222) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326217) (lf 828755799320117260) (lf 3326217) (lf 3326217))) (node (node (lf 172037) (lf 1008889885857628184) (lf 172037) (lf 172037)) (node (lf 5570601027) (lf 1144034160575987776) (lf 5570601027) (lf 5570601027)) (node (lf 59930162274341) (lf 1103478677137915946) (lf 59930162274341) (lf 59930162274341)) (node (lf 3547567) (lf 828753600967917590) (lf 3547567) (lf 3547567))) (node (node (lf 253975) (lf 139650191573046) (lf 253975) (lf 253975)) (node (lf 1646729) (lf 8486511196778003169364) (lf 1646729) (lf 1646729)) (node (lf 69826438291535) (lf 138001997692998) (lf 69826438291535) (lf 69826438291535)) (node (lf 3187075) (lf 8781541985277836836906) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 1116992772475125814) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 14295916741) (lf 1103490769752735756) (lf 14295916741) (lf 14295916741)) (node (lf 2056429) (lf 101164197412872) (lf 2056429) (lf 2056429))) (node (node (lf 647215) (lf 1144034161448697946) (lf 647215) (lf 647215)) (node (lf 135802102669479) (lf 1117004865827602490) (lf 135802102669479) (lf 135802102669479)) (node (lf 761933) (lf 138001058578458) (lf 761933) (lf 761933)) (node (lf 3195163) (lf 6124994653782087483412) (lf 3195163) (lf 3195163))) (node (node (lf 10256632915856673923078) (lf 8043681219631762702360) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 55530505183301) (lf 918844282260521032) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808136231) (lf 138001058758704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277139) (lf 891795196571336726) (lf 3277139) (lf 3277139))) (node (node (lf 253977) (lf 16643981376) (lf 253977) (lf 253977)) (node (lf 981896882577490058) (lf 1035947768177016922) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974947) (lf 6124949611188743929864) (lf 974947) (lf 974947)) (node (lf 126452897726475) (lf 107764488405060) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 73735) (lf 136348770959418) (lf 73735) (lf 73735)) (node (lf 6936768500368374268044) (lf 981884780365217846) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16577716375) (lf 1130494775867523092) (lf 16577716375) (lf 16577716375)) (node (lf 69826975096895) (lf 5682263784414951669772) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 139273) (lf 1117019160485757030) (lf 139273) (lf 139273)) (node (lf 136351858475160) (lf 1144037459110920250) (lf 136351858475160) (lf 136351858475160)) (node (lf 140202833862875) (lf 1130500274499485732) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244331) (lf 7305658332095684329492) (lf 3244331) (lf 3244331))) (node (node (lf 1677893641) (lf 8265123213309972791320) (lf 1677893641) (lf 1677893641)) (node (lf 7822338331541218279556) (lf 1026930673317609544) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500755017) (lf 138001864130628) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163))) (node (node (lf 6644129827) (lf 136353133035596) (lf 6644129827) (lf 6644129827)) (node (lf 8707854107422429315212) (lf 1130480481410842632) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023635) (lf 7453151213295266594824) (lf 2023635) (lf 2023635)) (node (lf 1035911486507892760) (lf 999907975907491910) (lf 1035911486507892760) (lf 1035911486507892760))))) (node (node (node (node (lf 548875) (lf 15033491552) (lf 548875) (lf 548875)) (node (lf 125355399856260) (lf 136354743648356) (lf 125355399856260) (lf 125355399856260)) (node (lf 1843407) (lf 1130511267736879112) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 1138699) (lf 918844284206678088) (lf 1138699) (lf 1138699)) (node (lf 1369129474381430800) (lf 9371927874227233570870) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 51133398278171) (lf 1103472078725873686) (lf 51133398278171) (lf 51133398278171)) (node (lf 3252619) (lf 7453160222693544607756) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 10201415704) (lf 14161191059) (lf 14161191059)) (node (lf 96114251522628260181950494) (lf 112157300195392) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181475939) (lf 138001058676774) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 999880488116797460) (lf 3440955) (lf 3440955))) (node (node (lf 119857371897994) (lf 126455380754476) (lf 119857371897994) (lf 119857371897994)) (node (lf 57729259986953) (lf 1026932872340865100) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 1130512371275055172) (lf 7315693613) (lf 7315693613)) (node (lf 3342703) (lf 7305793449980110340134) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597579) (lf 94567328989228) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 8412616112101741101100) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 1130488178260787212) (lf 14295916739) (lf 14295916739)) (node (lf 2056315) (lf 7010528434717234380808) (lf 2056315) (lf 2056315))) (node (node (lf 95117487743109) (lf 1026937272333533268) (lf 95117487743109) (lf 95117487743109)) (node (lf 34638307680279) (lf 136347495432250) (lf 34638307680279) (lf 34638307680279)) (node (lf 9224362949183415074970) (lf 1103503964563554326) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 7305703363693911605260) (lf 3162383) (lf 3162383))) (node (node (lf 83572884127876) (lf 1143997876692008984) (lf 83572884127876) (lf 83572884127876)) (node (lf 13356277955) (lf 1144037459110920256) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1130507971483648042) (lf 125909316706469) (lf 125909316706469)) (node (lf 3227975) (lf 7453250300183650320406) (lf 3227975) (lf 3227975))) (node (node (lf 4228112411) (lf 15033172026) (lf 4228112411) (lf 4228112411)) (node (lf 50032947060803) (lf 1026937270387376212) (lf 50032947060803) (lf 50032947060803)) (node (lf 17114718439) (lf 134703731245130) (lf 17114718439) (lf 17114718439)) (node (lf 3416479) (lf 7305793455477668479024) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9463472261) (lf 9328656442) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 100059853570102) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728711) (lf 1130525561656688652) (lf 1728711) (lf 1728711)) (node (lf 2105565) (lf 7453340364479616499720) (lf 2105565) (lf 2105565))) (node (node (lf 1302673) (lf 123152416636939) (lf 1302673) (lf 1302673)) (node (lf 100617327796375) (lf 116555346772026) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 1103490770692259866) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 7305586274501646270484) (lf 3490077) (lf 3490077))) (node (node (lf 10268893331) (lf 9150485864056349065240) (lf 10268893331) (lf 10268893331)) (node (lf 97926681079912863791333380) (lf 8412670170690432434248) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805726941383) (lf 1130511270421233712) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 8781559988681230073878) (lf 3473749) (lf 3473749))) (node (node (lf 794649) (lf 119860189937736) (lf 794649) (lf 794649)) (node (lf 59928551710733) (lf 1026943867457142880) (lf 59928551710733) (lf 59928551710733)) (node (lf 1007699) (lf 7010393326728413020168) (lf 1007699) (lf 1007699)) (node (lf 83572212318232) (lf 111063023288394) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 1122439) (lf 116553870213127) (lf 1122439) (lf 1122439)) (node (lf 8707709974640019669132) (lf 1116992771199598646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 2040021) (lf 134702523645972) (lf 2040021) (lf 2040021)) (node (lf 14093884496544902398014) (lf 6493920523659648335884) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879456909) (lf 1144040758518464614) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 1144039658134208570) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 1103489671851704356) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178801) (lf 8191120062033862934548) (lf 3178801) (lf 3178801))) (node (node (lf 101715094462601) (lf 1008889886529028120) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172896167501956) (lf 1144024264971468872) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030211084363) (lf 134705074077790) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 765702103586127908) (lf 3490145) (lf 3490145))) (node (node (lf 15235063971) (lf 126458065109076) (lf 15235063971) (lf 15235063971)) (node (lf 7449731147) (lf 1130485978969063432) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 6124994647185017716744) (lf 2056371) (lf 2056371)) (lf 11543085063)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 139653412798566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679505) (lf 1130514566271811592) (lf 1679505) (lf 1679505)) (node (lf 2089207) (lf 6272640657369000624136) (lf 2089207) (lf 2089207))) (node (node (lf 614411) (lf 1026930675263766600) (lf 614411) (lf 614411)) (node (lf 450611) (lf 1026920777712959542) (lf 450611) (lf 450611)) (node (lf 52232909840411) (lf 1103475377260806166) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 6272586616372495335436) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 819738698957897752) (lf 12013756563) (lf 12013756563)) (node (lf 17047216286) (lf 1026937269984591936) (lf 17047216286) (lf 17047216286)) (node (lf 15369789603) (lf 1103490771497566246) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7305604289999667413014) (lf 3244351) (lf 3244351))) (node (node (lf 221197) (lf 12214288438) (lf 221197) (lf 221197)) (node (lf 13490512069) (lf 1117004865827848268) (lf 13490512069) (lf 13490512069)) (node (lf 1941677) (lf 134703328591940) (lf 1941677) (lf 1941677)) (node (lf 3424627) (lf 909818391173873702) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7158066364012550996100) (lf 100059853537291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 8412634126500250615852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 1130496974353940492) (lf 14698569923) (lf 14698569923)) (node (lf 1007675) (lf 8191120055436793167880) (lf 1007675) (lf 1007675))) (node (node (lf 7527046280383705464964) (lf 1008926172627337306) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11437512784544503578662) (lf 981894675969933370) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869909) (lf 1103512760656707606) (lf 6241869909) (lf 6241869909)) (node (lf 3293455) (lf 101164465848332) (lf 3293455) (lf 3293455))) (node (node (lf 116558232961156) (lf 981868287690801176) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 1117019159478976576) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 1130512369530224682) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490121) (lf 855785094336987158) (lf 3490121) (lf 3490121))) (node (node (lf 6375858207) (lf 17046683706) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 1117009263874359380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958125) (lf 138003608305758) (lf 1958125) (lf 1958125)) (node (lf 3539325) (lf 8781541988576371720240) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10000375941) (lf 123154631229498) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 1008906378532044854) (lf 97318390292621) (lf 97318390292621)) (node (lf 1826967) (lf 1130534357749841932) (lf 1826967) (lf 1826967)) (node (lf 2007229) (lf 882780300735184904) (lf 2007229) (lf 2007229))) (node (node (lf 1302663) (lf 1144037459110920203) (lf 1302663) (lf 1302663)) (node (lf 9076653869361651925158) (lf 1035947767908483130) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 134700510019610) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 6272586620770541846548) (lf 3195173) (lf 3195173))) (node (node (lf 100615985488019) (lf 9371864807339775852568) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377182403) (lf 9371900862525073948744) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 1103503966308384816) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 7305676349792728727578) (lf 3391835) (lf 3391835))) (node (node (lf 6510092313) (lf 13422641224) (lf 6510092313) (lf 6510092313)) (node (lf 100344827939107644646129676) (lf 9371981940512506298464) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 13651140118577370775602) (lf 8190984947447971807240) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 900803497418096664) (lf 8191246189211708604484) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 1122313) (lf 119852807749639) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 8486403093894271664182) (lf 4228259887) (lf 4228259887)) (node (lf 1843353) (lf 1103489670777962516) (lf 1843353) (lf 1843353)) (node (lf 9445881521099734106334) (lf 7305577262904345001996) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1450129) (lf 1144050654123114616) (lf 1450129) (lf 1450129)) (node (lf 11585104751532957843482) (lf 139646433312826) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612367) (lf 1103492970386636836) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309873) (lf 855785094202769428) (lf 3309873) (lf 3309873))) (node (node (lf 10268876937) (lf 9150611964845915668504) (lf 10268876937) (lf 10268876937)) (node (lf 98531217785703672605851654) (lf 8412670172889455689804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 138004682702958) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457381) (lf 8781541981979301953572) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 123159932829786) (lf 12013887651) (lf 12013887651)) (node (lf 1695947) (lf 1130493675550572552) (lf 1695947) (lf 1695947)) (node (lf 9224480056518695862450) (lf 7231799291609604079624) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12214951990)))) (node (node (node (node (lf 1335429) (lf 868363) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 9150404810258172526636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1843345) (lf 137997836943368) (lf 1843345) (lf 1843345)) (node (lf 2023607) (lf 7231871349203642138632) (lf 2023607) (lf 2023607))) (node (node (lf 1663115) (lf 1117002668079775816) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 1144014369366818870) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 138001058545686) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 738667311682322444) (lf 3211529) (lf 3211529))) (node (node (lf 172051) (lf 9371765728147973521432) (lf 172051) (lf 172051)) (node (lf 175926223028272) (lf 1144030862041055296) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 134701315325990) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 828752501456273430) (lf 3375425) (lf 3375425))) (node (node (lf 761877) (lf 125356540198966) (lf 761877) (lf 761877)) (node (lf 13490512009) (lf 8412697198885266473044) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 1130514570432561222) (lf 1957999) (lf 1957999)) (node (lf 3424633) (lf 891813892698193962) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 954857686116761644) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531274456545771588) (lf 1103486371706159116) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007709) (lf 855785093397463048) (lf 1007709) (lf 1007709))) (node (node (lf 385041) (lf 119853881704455) (lf 385041) (lf 385041)) (node (lf 101717107957911) (lf 954875276826345530) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 1130494776270176282) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 891789699013197836) (lf 3227927) (lf 3227927))) (node (node (lf 30238650343447) (lf 1116976278525181976) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235375299) (lf 7822338331533634011208) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 138000118644778) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 7453367393773962166294) (lf 3342667) (lf 3342667))) (node (node (lf 12819095703) (lf 15033172032) (lf 12819095703) (lf 12819095703)) (node (lf 120410282221763) (lf 8486511200076538052698) (lf 120410282221763) (lf 120410282221763)) (node (lf 1941681) (lf 5460866824533992112136) (lf 1941681) (lf 1941681)) (node (lf 3506559) (lf 104465953521726) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 7114014727) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 1144014369366425654) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967005383) (lf 1130488178797658132) (lf 14967005383) (lf 14967005383)) (node (lf 9445858999802391134396) (lf 8191264170624869285896) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1187857) (lf 1117018061242564708) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1026943867054456890) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 1130494776941264932) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 693635713455046676) (lf 3309863) (lf 3309863))) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 117111747289221) (lf 8412724213885960978504) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720617126) (lf 1130534360165761072) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 101165405372442) (lf 3539291) (lf 3539291))) (node (node (lf 2617548835) (lf 123158993305676) (lf 2617548835) (lf 2617548835)) (node (lf 14832738501) (lf 1035953265735155812) (lf 14832738501) (lf 14832738501)) (node (lf 2007251) (lf 828743704423596040) (lf 2007251) (lf 2007251)) (node (lf 981868290710913048) (lf 1071964470836527172) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 9740205143286557491204) (lf 126450682822667) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468971) (lf 9150503894947532996662) (lf 7449468971) (lf 7449468971)) (node (lf 15101239449) (lf 1103503964429336596) (lf 15101239449) (lf 15101239449)) (node (lf 17249067257) (lf 8781316788803793485836) (lf 17249067257) (lf 17249067257))) (node (node (lf 5570207763) (lf 10201071640) (lf 5570207763) (lf 5570207763)) (node (lf 35738356244535) (lf 1008916274136809536) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 134701181108260) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 1071957876316946452) (lf 3473717) (lf 3473717))) (node (node (lf 1269787) (lf 1143997876692402200) (lf 1269787) (lf 1269787)) (node (lf 113812943986883) (lf 9371900864724097204300) (lf 113812943986883) (lf 113812943986883)) (node (lf 109412288176133265261609034) (lf 1130512370872401982) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3441003) (lf 7305703377987562766374) (lf 3441003) (lf 3441003))) (node (node (lf 6778298403) (lf 139652607492186) (lf 6778298403) (lf 6778298403)) (node (lf 13893198023) (lf 1130496974085505032) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 675614717875765256) (lf 2023543) (lf 2023543)) (lf 524299))))) (node (node (node (node (node (lf 548869) (lf 14228185172) (lf 548869) (lf 548869)) (node (lf 94569074278532) (lf 139653010145376) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695949) (lf 1103486371437723656) (lf 1695949) (lf 1695949)) (node (lf 8523800631) (lf 7010456377123196321800) (lf 8523800631) (lf 8523800631))) (node (node (lf 900803497552822404) (lf 139646432968711) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11215908654132681342992) (lf 9371900852629469298742) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52233044189259) (lf 1130534358286712852) (lf 52233044189259) (lf 52233044189259)) (node (lf 3187075) (lf 6493929530858903093260) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (node (lf 96111964126363120197550110) (lf 954875276826345536) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2105569) (lf 1130500274633703462) (lf 2105569) (lf 2105569)) (node (lf 3424567) (lf 891794097059708948) (lf 3424567) (lf 3424567))) (node (node (lf 85232590957989897410068490) (lf 116559775957036) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1646665) (lf 1008918473831350348) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 138001460822078) (lf 7315742797) (lf 7315742797)) (node (lf 3244399) (lf 999900283486847014) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597575) (lf 17046790270) (lf 1597575) (lf 1597575)) (node (lf 126456052375686) (lf 1116987273641459756) (lf 126456052375686) (lf 126456052375686)) (node (lf 12470404363979179180050) (lf 1103464381473275916) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 25233924200) (lf 8781397851398063046664) (lf 25233924200) (lf 25233924200))) (node (node (lf 5167489029) (lf 1026932874287022156) (lf 5167489029) (lf 5167489029)) (node (lf 20669825044) (lf 119852807749690) (lf 20669825044) (lf 20669825044)) (node (lf 9224371956933029675210) (lf 1130512368188047382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 7305676342096147333132) (lf 3178765) (lf 3178765))) (node (node (lf 696341) (lf 1026904284635545624) (lf 696341) (lf 696341)) (node (lf 5033746499) (lf 1026943867054456896) (lf 5033746499) (lf 5033746499)) (node (lf 13134568226422340206660) (lf 1130500274902138922) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3195205) (lf 6494019608349008805910) (lf 3195205) (lf 3195205))) (node (node (lf 516127) (lf 524346) (lf 516127) (lf 516127)) (node (lf 1663051) (lf 1008922871877861460) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 1103512763877933126) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 909820590197129258) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 1144014370239397942) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295802005) (lf 1130512367516958732) (lf 14295802005) (lf 14295802005)) (node (lf 2056413) (lf 1071957875511640072) (lf 2056413) (lf 2056413))) (node (node (lf 81605370723245044590002182) (lf 1026943869403299936) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135802102669463) (lf 981901273039798330) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 1130507970409906202) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 6272568606372032331796) (lf 3244315) (lf 3244315))) (node (node (lf 10256632915856606773254) (lf 8265042148516679974936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 9150503904843137646664) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526599) (lf 1103486374122078256) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 8781541974282720559126) (lf 3375445) (lf 3375445))) (node (node (lf 794655) (lf 17046683712) (lf 794655) (lf 794655)) (node (lf 981897982089117834) (lf 9371981937213971415130) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 6272523563778688778248) (lf 974931) (lf 974931)) (node (lf 136348770959367) (lf 1071964475802632260) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 188423) (lf 139647037456442) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 1008906378532094006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108007568218308758) (lf 1103475377126588436) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 69826438225983) (lf 6051198665889813790732) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 3288473609) (lf 1117019159478976523) (lf 3288473609) (lf 3288473609)) (node (lf 136351858475160) (lf 1035953265466703930) (lf 136351858475160) (lf 136351858475160)) (node (lf 17114603743) (lf 134702523777060) (lf 17114603743) (lf 17114603743)) (node (lf 3260715) (lf 747678908983590932) (lf 3260715) (lf 3260715))) (node (node (lf 84122774184073) (lf 9150566928849641881624) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412634141899923931268) (lf 9150611991234194735176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500738633) (lf 134703463465030) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 8191264180520473935898) (lf 3342687) (lf 3342687))) (node (node (lf 11208532131) (lf 139651667968076) (lf 11208532131) (lf 11208532131)) (node (lf 1695823) (lf 1103463281693196296) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 8191020976244990836744) (lf 2023603) (lf 2023603)) (node (lf 1116976279532273688) (lf 8781650087062056714310) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 286739) (lf 15033171979) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 139653278580836) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15101173961) (lf 1103490769484300296) (lf 15101173961) (lf 15101173961)) (node (lf 2040055) (lf 6272631650169745866760) (lf 2040055) (lf 2040055))) (node (node (lf 106507) (lf 954873081225707592) (lf 106507) (lf 106507)) (node (lf 11879686289) (lf 8412724203990356328502) (lf 11879686289) (lf 11879686289)) (node (lf 51133398212635) (lf 1130493676490096662) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260675) (lf 675616916899020812) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 136349643374616) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 1117004865827602496) (lf 140200551833759) (lf 140200551833759)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3506491) (lf 1071938082557460500) (lf 3506491) (lf 3506491))) (node (node (lf 119857170497674) (lf 11543593004) (lf 119857170497674) (lf 119857170497674)) (node (lf 57729259970569) (lf 9150611993433217990732) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1130514570298343492) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 882796793409601574) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 8486403088396713525292) (lf 58827831894059) (lf 58827831894059)) (node (lf 1794259) (lf 1103472078054785036) (lf 1794259) (lf 1794259)) (node (lf 1040507) (lf 7231889363602151653384) (lf 1040507) (lf 1040507))) (node (node (lf 112711552835717) (lf 1035944471588290644) (lf 112711552835717) (lf 112711552835717)) (node (lf 34638307581975) (lf 139646432968762) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956382669815962) (lf 1130525562327777302) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 792710507210866700) (lf 3211535) (lf 3211535))) (node (node (lf 954846693886673028) (lf 900803493190172696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13624713411) (lf 125351439925312) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 1103489672254357546) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 8781415873493153955862) (lf 3260743) (lf 3260743))) (node (node (lf 6375596059) (lf 15301640250) (lf 6375596059) (lf 6375596059)) (node (lf 58829979623499) (lf 9150611997831264501844) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911055) (lf 138002266128458) (lf 16040911055) (lf 16040911055)) (node (lf 3441021) (lf 882802290967740464) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000343173) (lf 116557561364538) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 918834384642457654) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728663) (lf 134699570495500) (lf 1728663) (lf 1728663)) (node (lf 2105533) (lf 8191210127429340741640) (lf 2105533) (lf 2105533))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 1117009263874179130) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 1130512368456482842) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 7453160227091591118868) (lf 3522845) (lf 3522845))) (node (node (lf 100615985504407) (lf 9371846792941266337816) (lf 100615985504407) (lf 100615985504407)) (node (lf 112713432342723) (lf 8486457146985404858440) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 1103490772168654896) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 7305649328194964455450) (lf 3490133) (lf 3490133))) (node (node (lf 794641) (lf 123158724870216) (lf 794641) (lf 794641)) (node (lf 59928551661581) (lf 9150612004428334268512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1007667) (lf 7231754255613330292744) (lf 1007667) (lf 1007667)) (node (lf 83567178874887) (lf 130854232637544) (lf 83567178874887) (lf 83567178874887)))) (node (node (node (lf 1237127) (lf 116557292929088) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 1144014369366474806) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745049) (lf 138001058529300) (lf 1745049) (lf 1745049)) (node (lf 14093884496544365527102) (lf 828743704692031500) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1187981) (lf 136347495776267) (lf 1187981) (lf 1187981)) (node (lf 32439015923739) (lf 126450951569466) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967070927) (lf 1130511269615927332) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 765693307493105684) (lf 3211569) (lf 3211569))) (node (node (lf 10268893321) (lf 9150593950447406153752) (lf 10268893321) (lf 10268893321)) (node (lf 1630279) (lf 9372062992111659581512) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 138003608961118) (lf 61030211084331) (lf 61030211084331)) (node (lf 3514795) (lf 792723701350400036) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 14227947604) (lf 11476983971) (lf 11476983971)) (node (lf 6375989319) (lf 1103466580228128776) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 6272568599774962565128) (lf 1859795) (lf 1859795)) (lf 11543085067)))) (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 16643981418) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1843401) (lf 1103503963624030216) (lf 1843401) (lf 1843401)) (node (lf 17114783927) (lf 6494001586253917896712) (lf 17114783927) (lf 17114783927))) (node (node (lf 1155211) (lf 1035937874518523976) (lf 1155211) (lf 1155211)) (node (lf 483379) (lf 9371972910223507357750) (lf 483379) (lf 483379)) (node (lf 50033349713947) (lf 1130496975025029142) (lf 50033349713947) (lf 50033349713947)) (node (lf 3449251) (lf 828747003226963980) (lf 3449251) (lf 3449251))) (node (node (lf 14161240211) (lf 819738699360550936) (lf 14161240211) (lf 14161240211)) (node (lf 139650796011678) (lf 1035944469373550656) (lf 139650796011678) (lf 139650796011678)) (node (lf 15504007363) (lf 1130512369261789222) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 8191048005539336503318) (lf 3277119) (lf 3277119))) (node (node (lf 761883) (lf 12214337590) (lf 761883) (lf 761883)) (node (lf 110514274869385) (lf 1144026463994724428) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676941) (lf 1103512763743715396) (lf 15906676941) (lf 15906676941)) (node (lf 3252619) (lf 8781559997477323096102) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1089541) (lf 100064886784054) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 918828889097732140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698569875) (lf 1103478675124649996) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 7010555456314998652936) (lf 2089211) (lf 2089211))) (node (node (lf 918828891648401546) (lf 1035947770123173978) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11437512784544503578646) (lf 1008916274136809530) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6241869901) (lf 1130534358420930582) (lf 6241869901) (lf 6241869901)) (node (lf 3326223) (lf 7305793435686459179020) (lf 3326223) (lf 3326223))) (node (node (lf 116558434312324) (lf 1008889885857677336) (lf 116558434312324) (lf 116558434312324)) (node (lf 14161600707) (lf 136347495776320) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820014244) (lf 1130514568553513002) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195211) (lf 101165136936982) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 13422362688) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 1144030862041235540) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2105583) (lf 1130534363252768862) (lf 2105583) (lf 2105583)) (node (lf 3359103) (lf 882809992917844030) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11074117765) (lf 125351036928011) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 1035927976698921014) (lf 95119232770189) (lf 95119232770189)) (node (lf 2023623) (lf 1103464382010146836) (lf 2023623) (lf 2023623)) (node (lf 1941725) (lf 8781532959386884407304) (lf 1941725) (lf 1941725))) (node (node (lf 1695879) (lf 1035953267681312868) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 119853881704506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 137999044902938) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 828747003763834900) (lf 3162407) (lf 3162407))) (node (node (lf 12282159251) (lf 8043735262827291246616) (lf 12282159251) (lf 12282159251)) (node (lf 125907840344261) (lf 8265123239698251857992) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 1130525564072607792) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 8191120065332397817882) (lf 3440987) (lf 3440987))) (node (node (lf 6510092305) (lf 136352864600136) (lf 6510092305) (lf 6510092305)) (node (lf 13758980293) (lf 1117015860944126048) (lf 13758980293) (lf 13758980293)) (node (lf 2023669) (lf 630578721601978376) (lf 2023669) (lf 2023669)) (node (lf 900803497686532120) (lf 8781541999571487998020) (lf 900803497686532120) (lf 900803497686532120)))) (node (node (node (lf 9739988966106397196292) (lf 119856096297024) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 9371846809433940754486) (lf 7449485359) (lf 7449485359)) (node (lf 2040009) (lf 1130512368053829652) (lf 2040009) (lf 2040009)) (node (lf 9445881521099734106302) (lf 7453151215494289850380) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1204243) (lf 94568200896536) (lf 1204243) (lf 1204243)) (node (lf 11585104749883086422042) (lf 1144050653250650170) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114587343) (lf 1130514568150859812) (lf 17114587343) (lf 17114587343)) (node (lf 3375413) (lf 891813891221798932) (lf 3375413) (lf 3375413))) (node (node (lf 12416393365) (lf 9371972893730832941080) (lf 12416393365) (lf 12416393365)) (node (lf 12027736542807803314182) (lf 8486457149184428113996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61030076801067) (lf 1103489673596534846) (lf 61030076801067) (lf 61030076801067)) (node (lf 3342697) (lf 828755801064947750) (lf 3342697) (lf 3342697))) (node (node (lf 15235113123) (lf 125358956118106) (lf 15235113123) (lf 15235113123)) (node (lf 1695943) (lf 1103473177297993736) (lf 1695943) (lf 1695943)) (node (lf 2040053) (lf 7305586267904576503816) (lf 2040053) (lf 2040053)) (lf 1105978)))) (node (node (node (node (lf 1597573) (lf 1138794) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 94562295431212) (lf 127005875298467) (lf 127005875298467)) (node (lf 1008919579920498832) (lf 1103512759717183496) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2039929) (lf 7305658325498614562824) (lf 2039929) (lf 2039929))) (node (node (lf 1155085) (lf 1144024265575612488) (lf 1155085) (lf 1155085)) (node (lf 100067571941522) (lf 9372062982216054931510) (lf 100067571941522) (lf 100067571941522)) (node (lf 104576584816600607743361050) (lf 1103486372377247766) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 828753600296828940) (lf 3227913) (lf 3227913))) (node (node (lf 204821) (lf 83567179153432) (lf 204821) (lf 204821)) (node (lf 1597507) (lf 1008926169741606976) (lf 1597507) (lf 1597507)) (node (lf 59930430971973) (lf 137999850209318) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408193) (lf 7305649325995941199894) (lf 3408193) (lf 3408193))) (node (node (lf 1279072873453092876) (lf 126456051843126) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1646789) (lf 981901274113589332) (lf 1646789) (lf 1646789)) (node (lf 69826438324327) (lf 1103503967784779846) (lf 69826438324327) (lf 69826438324327)) (node (lf 3449251) (lf 101166479114282) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 1035927976698888203) (lf 4630585349) (lf 4630585349)) (node (lf 11544125578) (lf 9150539918246993887276) (lf 11544125578) (lf 11544125578)) (node (lf 1531274456545771540) (lf 1130507969470382092) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 893021) (lf 882806691161735176) (lf 893021) (lf 893021))) (node (node (lf 647185) (lf 119856096428122) (lf 647185) (lf 647185)) (node (lf 105015777091751) (lf 981896874993221690) (lf 105015777091751) (lf 105015777091751)) (node (lf 794717) (lf 1130496975293464602) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 8781541968785162420236) (lf 3277079) (lf 3277079))) (node (node (lf 84022336846697872777953286) (lf 1143997876692058136) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8338874188302428700867) (lf 8043699260418551283784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 1103512761998884906) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440973) (lf 882787997316579350) (lf 3440973) (lf 3440973))) (node (node (lf 14966579351) (lf 15301640256) (lf 14966579351) (lf 14966579351)) (node (lf 8043708269824413548682) (lf 1008926170412744794) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2105521) (lf 5534653800828964536328) (lf 2105521) (lf 2105521)) (node (lf 3539327) (lf 1071961177267748926) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221798021) (lf 7114014731) (lf 13221798021) (lf 13221798021)) (node (lf 103915728511117) (lf 900819985864589366) (lf 103915728511117) (lf 103915728511117)) (node (lf 14161600663) (lf 1103472078591655956) (lf 14161600663) (lf 14161600663)) (node (lf 2089087) (lf 909801898499457032) (lf 2089087) (lf 2089087))) (node (node (lf 1140957193) (lf 1144039658134208523) (lf 1140957193) (lf 1140957193)) (node (lf 136901614297241) (lf 1035951066443415610) (lf 136901614297241) (lf 136901614297241)) (node (lf 105785658228184424664121374) (lf 1103475378200330276) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 6272631656766815633428) (lf 3326247) (lf 3326247))) (node (node (lf 1677910037) (lf 954846691000483864) (lf 1677910037) (lf 1677910037)) (node (lf 125907840311429) (lf 1008916274808094792) (lf 125907840311429) (lf 125907840311429)) (node (lf 9076870067985174806694) (lf 134702926594110) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211615) (lf 8191210137324945391642) (lf 3211615) (lf 3211615))) (node (node (lf 2885984291) (lf 125358016593996) (lf 2885984291) (lf 2885984291)) (node (lf 13758931085) (lf 1117018059967381604) (lf 13758931085) (lf 13758931085)) (node (lf 2007219) (lf 7010429355525432049672) (lf 2007219) (lf 2007219)) (node (lf 1008889888475185176) (lf 8191264204709729747014) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 9740205143287027277830) (lf 126453166161984) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 9371864823832450269238) (lf 4228243495) (lf 4228243495)) (node (lf 16711950489) (lf 1130525562193559572) (lf 16711950489) (lf 16711950489)) (node (lf 2105599) (lf 5682272791614206427148) (lf 2105599) (lf 2105599))) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 1026930672914726976) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520556818524) (lf 1103512761596231716) (lf 193520556818524) (lf 193520556818524)) (node (lf 3506485) (lf 7305793440084505690132) (lf 3506485) (lf 3506485))) (node (node (lf 3959644179) (lf 9372062965723380514840) (lf 3959644179) (lf 3959644179)) (node (lf 15503794375) (lf 8265123241897275113548) (lf 15503794375) (lf 15503794375)) (node (lf 109412288167125515646877738) (lf 1130514569895690302) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3457387) (lf 855785095410728998) (lf 3457387) (lf 3457387))) (node (node (lf 6778363941) (lf 125359358771296) (lf 6778363941) (lf 6778363941)) (node (lf 14966972619) (lf 1103478674856214536) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 6125012661583527231496) (lf 8523817079) (lf 8523817079)) (lf 1138752))))))
set_option maxRecDepth 524288 in
private def p32915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bba6a2c82b1a89442e0278080a2130274880c3f501b543ae0ca8c38a1a730d40ca8cbe98c301c463081e721d6318486b863721a642dc0d081c1037a06e418982a92201441688280c6a1fb43f406351078f2e1af2880c09721c643bc6a2910100ae01c4040815d21e309dc64e8cc500ce03fc074813f21e2441635e91038f2e1ac2880d0ef193a43fe602806704ee039c66290f102c603fc87ec6b3204e04fa87dc0c70d621a3435e8146a1f31a5437a50f7800e0dd2877c091012632fa874c1e700ae081a630c63718c20c52873c7a50d713186873809721c6435c06681a1038206f40dc90e9012609f48778c60a1eb01340584c6180e233946478cbb19f603a41f990cd02ba057c0b18c6117ea015404050efa1ae025c87190e721d209f404981b9037a07040d080cd0c921914133863921de330464c8d5707e643cc600804d016a0f646a98579092a27e2866c067219943ce033803d01ca058c84bc077018e425c34d50efa1ae025c87190e721d206f40e081a100e2091c87580e904fa024c87786ed0d0e1ab4878cc9d1ade019c1f980c6a1df09f414450ed80e243ae15f8220a1d301c411082bf1a55439e00e90e68d931e2436450e78c92191404b90e304ce434c0584cef99de2fd41c58cf2931b18dc4c789930b3e2632871c1ef0485435e348882b1ae9428e0ef809307be0f646cc8db100960c8c00a506f8a720dea415c637057e0c4a348d0a31a4618dc8738d5d0d220c5441590d704aa350413c809300d218dc0e08db7211e031c358868d0db2438a348cd231056435c8738d5d04aa350413c906f1a020774869863701ca308402690b7037a06e465b8cd901fe0c4c03680690552085436d80810d22057435f813ea1cf41bc6808d2303ba435c04b882b0c9219141428267048600bc8628cd90122439c07490e4a1cf435c04b8243004a434c1f3908f01b607046db50e584e601a431b80c70d621a3418986d905520852837d0d7105618dc12b825d1a8235740498271216e06840e081bd1b6e32dc847806701d2031c358868d0db241bc69190e3a13e0aa41895095a12a1b5a837c07103ce41bc11050e1835604fa86fc6870d72050286ec7a50dad436e0368080a1af315485b81b921ad43663d386c4a1af065466c50d58c921914135826f219f026c86750d38c6e41f2868c26f219f07a412150c78f4a1ca2860c7a70d5d20ae4158d74a127424c0ca809718a9422e2f685e100de01c416c908a905718dc4158d5d062a42160668290905742ec6a0882b048e34041248c5500ae025c13886392146431c61080b1019a42140c682a905820afc66c8cb71a4603fc0f090c0a19b03fc865c0c70d62432634686bd0281431e02b809701d602c2862c1b920e5430e02b80b0a18301a40b1813f042a42fe35f87890db542f609f807721671ae484ac7a50d3520ae85b90b30c7220ac06681b9212942ee04d823ea1730f641e1501f813a407a85bc637062942d634a86dca16718e42f585e1038206f40dc8db719b212546d890b1a066119a857c0e9018d42b60268080a1571eec3bdc7ad0ef5427636e80c70d2a1ad2108c63921390826104801d042142a631b82c10625429e31c90a581320632851c1a10c72068c0d28cd9196e428604c909ca13f078410a509d821e064284dc2872133031c37690978f4a1ab284accd92127064c0ca8c8718aa424602a80b0a11f18e41f783eb211b36a48198db0a11718dc06a8318a113420468050878c7218dc4c9898911ee135c23a898aa10b18dc0668318a10701c4840c1e70441021e0368086a0ff111c099507d819a0c5283dcff70c4141e600f8033040d41de029900e8d331edc34c90758f521902839c63920e302640c84ff98bfe3fe2837c2bf1ae941b631b8312a0d7036418a50698cfe16b433b504da09a1c22833c1f103e617d2832c15305b1418e30085650c4141862ff9050a08f411c384505f8f3641763d686f88d2f1e7434b87210639416e142831ca0b317fc312505783da00d238ec6990e394156303866c8e071ee4381505389fe1d243d68768a0a318bc336504f8f6e41363dc86f6a0430a8c37dc64120421bea825c4cb0cb91e563ca85d48e971e7c3a550498e8e1d4e3dc8752a08f1ee43cc5045893617543ab879f0f29146e28d85f4a0871e7c37d451b805e00c428d423d83ee08f2820c4ff0f3a1e7c3b5503f8cfa18aa81ec60706020ad281dc01b00620d9281cc46308ba046281bc06d01e2020281ac10b0259405e19a9016a06702741fe8335078d40c6096802f041940be144902d8dae1e94376502b80e618641c250298e5e409e3c486bea04b034c06b8034a04719043b990218f3e1eba0f6c1eb03da17d280fc3ff078d407620280daa03718dc57a501980da03c40425017813a0ff41df5015982a125460c5009813a0cbc804501387ee40460398393065a0e12807c06d01e60e84042500d80da0fdc1cd8384a01701b407983a1010540261eb83f5077d401e320831d0f561eb438f4499896e18cc1d7858709324016320875320071ee43d4423b83de08ea800c6230a523ffe3cd87718f5a1dc27fec63309b212841f686689ff718cc25b83af093d3fb62a88fec883312cc24d44098812106406d4ff98c4619ac7fbc7991feb1ee43db4ff38c0618927f8c5c905413fbe31a829905fa0bc27f6c1ef0451) (ReplayFast.packedGroup 6 0xbc0c7519f812608ca8cec5af0bd217848cd46f98f5a1be20c6c0990c720a44066818c903b026431c881ca3370fdc2aa519985fe0c728cbc423096a10f28cac1b9216d1fb63f685b2a32703dc0c751918f761c2e3d6870aa31f1a6c3d286b90289430e04b80ed04ba430a885c97d12520bfc49d50c9823e049c4af4a038716332a311c62313c719043cd87ad0f552636040881d8036063a40dc7890d651ea606680d522151e762ff86228eab432437247498f5a1d5238ec79f0f391c2635a80c689b3331c1088ca0849726cc31b8a1904960bfc4e1424b89b2092c40f86390e121c741608c8b0372063238ec9b30c6e286431689a10532181c15b87050f5a1c2c1794709993a084466244d98c7227e431b8a191386136448681d502be280c2398469142e27bc2ff8625084612d4337c79b087e19b63d6874889b3092c31b83150c7227e431b8a190372070466984d708ea280a250c2970545092e1258285138626cc316871d1319092e663863913f218b46a484a1048a460c696824b0cde1c243dc87a90c8212cc25b8a030826278a250cd4901d2331c1088ca1034a18e44fc863714322074316866d1a5a09c48af8c7301f219bc38884a10e4a1efc26c466f936618b44c644d98cd619bc30384d921f519b66638211136618dc50c881f0bda1784316822b05ea1c4439287bf094219ac30390e305ba2682250c7110e4a1efc3ae863913f218dc50c862d10360fcc1f6866d0b8e128240dc277103a206c84c518b878e35fa80dc2431a592a7654e918b203546365558a9d8c6e2a7417e830316712a7631b8a9d05fe29aa38ec31d0e3a1c228c5c30114b1462684f83010519461e14b82a0a30b35fc1f68d88a307026411f5179871e00fc03d4211836e08428afc09922ab18e48625135813218e401d8c73218b04240c7509185320c0c179508787be02d24c6c29705e51ede3dc87b720c1048614285e90bc2048486b8c611319405665f857919a1048631b81210629263e80a8bf0824304842f086370bd603640de81c10b661fb488e498987f6036a4c0c27104e6340a47bc06717fa34f469a8163071a01fa3f7c3ef07d645523f6c55108cd04864c781210c6e23dc3f687ef0372431418c821100360afc8728c9302c62fe23f7c639131226040c186470fde40be07590f48fdf18dc65e8bf1057e058c18c81bd19151fb6142812122ba03a408d87ed0fde18e44c489810c6e264c2ce82fb0c5a0a5c15187010dee1c943dc87bf0e120bc41798271030a426426c866e931f0a14090915d0c6e42dc06c81b9037a07042d9815d131e31748178195210e334a817d0871899317606680d12121263e2f085eb08ce15448af8cbc8c8f191c61281931859191e0cd819518b904864c78179131e460c8bc90bb0c8e17642f590e50036013c02990c5089203a447b90ef217640bc4c3812118d1439603680f30101263e8c19179217603a44c7801b218a43bc89a918121c944d685d898f003643148779179230618dc0ae9184931f42ec8bc91830c6e263c89a90c502ba43bc8c2c31501d2070485d902f210e34e289ac98f226a460603781bd230144d685d898f218a43bc8bc80e9230643968178bfd192e058c47b502f84e601a431b81e121ca0f9c2d98539205e448a4c7d17901d2460c139821300d242ec31c8637005200c485b80cd01b216cc1e38539037202c487790d30c7226244c79099076244d28c1c6390c6e068418c82c1214a45fa8c0c2c102b5454e14b9152a2ff06940d18c8aa2fb08d48bdc0c721821b8a370c7a50dc145e61429146a2ef03ac040517580da03cc1cd8088a2e718e4819914b194e00e48b8c16300ed45be31c8d37206634d28b6c1e10a8a08728b5c069213e086c2a28d34a2d31e5c36c516781fe43ea4c6c557131945960b68080a2c7064c63451618f2e1a7a8a2c06922894576854915ca2bf064c632515d98c244640748c93034a457288cc08d0122024c65e8d03037244628aecc611926453486b915704ee18dc18982a921f5456e0338140a2b315e468c51578c720fb41f891559a3240cc68b50fb80ce43ea8a6c0f701fe45328a9c2a1209a0bca8a8c7b90e11453e29e85451b4945368628cbca29718e404e903307860f6462351498542417c31151478c8a190c2e05145807601da37cc6f90541450e68c85451b391aa63d386a8a133426414451418c7232f466885452066333a801c5d50c82400c3c846998d3219b289fcc4708c6313289ec0ef218544ee1548318a2731e9c3715103a2061b6289bc069224544d668c8c152246039c81751338d5a1e94353513181c6093c14450f5812e43d285cc3f521711a561f683f11b391a1e36b86dd0d0e1a5434d873121ed44be35880c68d1b031c35686b10d0e1a3434d872d21ef43dc03d512d8f2e1cb2895c6dd0eca1cc2894d0f90511449e034806b1a2d44960ed8242a247078410b51219aa2447e2a2911aa173025c31c90b8a23b18dc2f685e105b20c4a88dc32706f544668399117805e090a88ac63907da0fc4889cd532066354287fc579064e12541dd4211813208426a2d0331b41318663090d5217620ac6a28d2aa1e31af409f4d45a1ae20ac038863701263514189831505520b3c06681a1038206e464e90f121fe05740af8081009e31ba888cccf20663342887c077000604fa886c6a90f4e)) (q (ReplayFast.packedGroup 6 0x1ae631b822905520c4c0b18d0f05fa0c04686892d042632f40c9817718c908a60b180e50272084c0d08065043232f404891a70d721afc3d287890d361acc11480c70e5233744c0c03d00ed1ca607280cd01a2019403b8037007230c486180b11a0e095c4c0422981b218e42f685e90bc218dc8ab87ef1a46346c2d981c105ba343c8ee8a9d07623464819855a8433058c0728213034242c41148cc1043232ec8d88cbf04f242f210cc16301ca084c0d080d900ca18dc0ee90bd221e0a043b28cd90dba0862114c1a1216208a40b180e500ca469c35c87a50d361ca461c803900ed42c60b180e504e642f2394c06502c606848d386bf0f121b6c35c87a50d36039406c86370e5242f403b8281000a00f44258219843214e42d94a25832a30d2425cd4123623402394c06502c606848d386bf0f121b9c36d86b30122039406c80cd0c6e078413c80c7043a14e414885b3048a08d411991c70b420bb40e08d888453058c0d080650452469c35c86bf0f4a1e2434d86db0e511fb62d98d5c8e53058c07281a101b2019431b90bd00ee09cc13c8281000a00f46728219237a14e42d98d408453058c0728213034242f41398279198246f465f421381a218e40dd82130452479c68d4229837606e410880d901a2192431c86370c8a46cc39487ed04520fac1f983ef211e45bc2d985511b4a35f46ce85bb0786452c85c83d704d635442088d8d063609241c78a248fdb18e42f085eb012602548588d36845346cc0dd81b90422068403282291a5a03943f6884b018d1fb68d980d90bc218dc2f582830fda3502425d1cf02c6212a114d1cf02c6039411491cf0372068406c80d501a2019431c818f005e00c407b83c7027e1afc3c486b30e5e031c13d827d044635fc6c485390aa2446c6be515584f609c46a4484b8452473c0d080650d621e5c35e81448e5346cc11491cf037606e40d080651b0634e4072809304f61ca406386b10f2e1af48aa472983760364068863923e6212c6d54229a39e084c0dd81b90342036406a80d100ca18e415491711a36360c8d980e502c634e4049827b23c633ec01e90f300ee1a6c3d2872923e636ac81983c71b4200cc18f832f0452364c29c838b06ed47ce06c863707d20fb46d08db723e315442d951ef8af236aa8b8c21301a218e48b891e7a3ce468468151e78426479c3f791cf02c606e468780e503420194049827b212d479e01d915f18c9477e032803f071e01e23f7c6390fdd45c606c80d10c7218dc8b883eb07e60fbc84785b30aa2212c6ce5171a3ce00f48ef87290f4a1a6c8e7806501ca45c28f6c2831a81479e8ef872d0f2e1ac415481b9034201948f191e719d6024c13d91eb81ca031a8f4d1b30c8619142e085511a6a35446be827b01ce478618d828ca3bf0aa406a91e123be4204677c0d901a2019403a863919ee40cc1e38cf3063e0cbc6778372a3cf46cc8f18ce0a3bf47848d982a9239e06e40d080d901aa034431c822100660f1c6bf8d370126477a8f0d1b30552473c0be824b0372068404a91e10af234b414191e323cb43cc67051e381aa42028f0c2a901aa01948f091e30a72446c8448551210233ca844c2a901aa42228f1c0d901aa18dc11485b303ce34028f0c0952366473c0dc81a101b218dc8f085b3012a46cc0328539223615446be91df1a6947866c48d4123bf09ec87951d787160dd28e7c211037632bc8e581b91942084c64991b3192e09ec07281a100ca024c06386b50eca1e2c35887970e5a1ab43d2869b02fa092c06c80d501a218e487b8cb70af232ac1e38033226a463e29c8222a1ef036403286370b66154429c8ca719660e3487b51358cce16aa425c3c70062063a109d135239e084a41ac0d1213e08548928c96842708440dc9135194209fc072884b0bda178410982dd00ca326418d883523ad42f6032910f0eca1b7410a800f000a42f289ac84b037606840688065226a09fc072918f02c6443c3b286dd213e08548928d38a21f019435186c1221d463e89a827f1096068406c80650c6e463c3c486b30db6085410d800b0a72031c2d991db87e6423a8c7c84b23b5440e881821aa26b212c0dc81a100ca44d40728163231e01da8eec6390c6e2a3417f8a52a3b71afc0d091d980ca058c0a251938f121c5a8aac1a101a2019431c8163232604fa425d1550372084403286371942039413f91cf23920c6c8eb884b060622228ebc2110372328418d81bb195e472c0d091d5818e1ab43d286ed0519474e2dd8cb6a3a3091414851cf842206ec65791cb0372328413f80e5034201948e780c70d5a1e9434d915f18b200ec0b28076a39f024c0478c97239b46f461451cb8c720fac1f78cab2066329a8aac1b900ca0abc89a80e502c601dc34d87a50d7245528d0d1a1048545560dc8163034201948aa8c7301f205028aac0d122a947266a482af1931471e13c81e1012618dc35986db018e087429c85a10b66423c6db51c5953a2aaa860c015018e430434451c38eca1ba2672cce5219e349a8d8c1e9236147061e38d52a37f07a413547338e361cca8dec09704aa08fa8ddc3c9016544ce89980c6a373015c12b81e9040d46de35780c6a36b349c1768d48a367026c87151b18136094c12051af83ce43b28d6c195186146ae0ca8c28a353458435551a781fe04fa8d2c2ed0465468e0dc8314a343) (ReplayFast.packedGroup 6 0x336404881a100ca423c06386af0f4e1b8c06682ed03c208cc12290928cc3039441a81bd0b42084c31c86611a36360c66988891a720bb44da83ed07e233966a28daa936b222469c81e10426334c04881a101b203440328639018e1abc35887a70f2e1b8c39682390af236ac81983c71b420c7c197854523ae364a444c21319a602440d080d901aa03440328639048600cc0ed81e9078e33ec6d5803d07da427406385390a8a1ab46d087a5223919860728835037a068403286390c6e0fcc8e586611112024406386b10f2e1cb44da8ce51a1e3464683866723f5457618d8b2499cb45740de80d10c7218dc0ed81dd2036090c67286671a6e47ee18d8495164945761f981a100ca024406386b10f2e1b6435687a50dda06f410a82a922ba03446968d49047e0914144515d8cce457418d91fb0ea9457604883f30c7218dc592915d23f712546a94889906a06f41f98213034218dc65e8cc71982199c18d888922b9198641a81bd23960fcc10981a10126198465e8cc719820c6c8ae51cb87e6039410981a101b2034403286392396092c65e91fb21de32fc80a80c70af240cc1e386b12282333c18f832f0f2e332c39691d6a3f7084c0d080d901aa03440328243237a00cc0ed8c2d011e00e4063909d0d5a14e42a287a5199e447634d911ca3970fcc07281a100ca024406386b10f2e1cb433089b50d661e243b18835037a47d433391cb092a34dc8de91f9832a31228facd2d23a746f48e6c195187d472e0d084e0a2e718e431b8d2d1a6e199c24a8bc6936b036406880650c720e9c1e38033063e0cbc1218d311a0626d48b7466187e603940d080650122031c35987890e2e1ac43cb872d0d5e1e9c39b86e3106a06f406c80d10c72198481983c7063e0cbc85c91ad22e60654623517380ca15141ba838b1887065462149b58a8a475a330c09107e6068431c862d0c6e45cc687901b1afe12542bc8ad7046a2f241dc83bb05de19844da51738c7218b431b866705da2b6c1868af5092a124c24485770ade3464659c2b10556400a652c57915ad20d62d08219042606840328c8b192632bc04891f7239620d464b8ca5196e0a04659909d01ce037c8e68c98996714f46594ca58432084c64585a1195e036464991cb23ee02440d080650c6e16cc29c9173213a09cc652509da13a085a41ac2190b4232bc8e58c9323ee084c645809103420364032863704f220d465b85b30a72085c36e87650d6a031c8b9c0e7194b16ec64c48358432324c13c85a1195e472c8fb8213191602440d080650c7218b431b8835195612542bc8bc915ae198417780e5018e1abc3d386e30e6e08d41dc83bb136b163c194832b032e400a41ac213191602440d080d901a2019431c9033078e329c18f832f0a8a32941c583750e5a1e5c35891ea8b4308640df8c93038232842f685e105ba168418d8a9d0eaa32648e991f70426322c048827f01ca068406c8065106a1b743b286b50d46031c1d883f122e632aa41ac27f0c6e085417e83011369168610c81bf192647dc1098c8b01220704650827f01ca17b42f082dd0342036403286390c6e20d410b85390b4216cc64c8cb70a8a329c8198cab07da031c35787a70dc647d464b82ed0af208e22d0d1f70426322c04880e519420684032918d229a32dc2d0915ca3ef03440ed81e10486325a41ac065043206fc0e08ca10426322c64980e5106a09fc36b87a50dda47dc14691c8a3ef06fc10c80e50426322c0488c930382328413f81a100ca1b743b286b5018e1b643cb87150dca47d464b81e105da0c2411c85a323a547d610981bf2357322c8de91aa906b024413f81a101b2034431c88350dba1b5c36c87650f4a1e5c35a86ed0e2a031c18382ed192e090c11f8033048a0f1c1438cab19320fb48e951dd848a08fa816c0d90c6e16cc29c902d043547562bc8d2ca2bb0a0403280e723a9453613980d90c6e16cc29c8217205b40b4146511d870a0e1c03d51198f5a1e4c2ea50df8dba1d943608146932b18dc4d282ff1329299612282328eab18e431b91dd05fa0c0456d42298c7218dc5328b2506062a9a10cc2290eaa437c11482190382346c3f79119042632f40b180e5034201948d386bf032a1e2461886b3237a031c681827d0b76348a86fc229043245340b180e50272068406c80650bd2178431b8d07223a45742d98d1f0ab6437c03f807723be0e1c01b80390076344c6188c6507be0cb42238364a0db016c4c0c1770259086610c8755855241b235cc065130108a61148755043108a63aa82130452058c07281a100ca32f468791a70d721af461881930f2e319438a8c5d23ea340c13d91cf85da0c1a3aac1390426070c26a822902c603940d08065239e32f4687809101fe0acc15686b91862064c6328c5d048a47d4681827b05da47dc8618cdd03be1d5411951f7842632f46878d0305da09ec12280910342019468382a30e021c943df8637155e18b484d91570cd147d61228065237a095c6838cdd04ea00f4143807723cf458437846b98426065465e42298c6e08a415483130d72473e15791710426331c07f816301ca068403291cf00f2437e86f869aa39f03340688037007200fc61f87291af1406e06881db03c2406a8b8c1390426070c8b88d790716471e2288d7ca2e3084c66380cd01a2064c0ca8c73187e0154394c3df0165))) (q (q (ReplayFast.packedGroup 6 0xa2c0f28213043246cc87781a100ca34b46c4827d032606540638c73187e1abc8618c5d0f4e33ac12286890dc61a7a677c66709c133861228213043246cc8778233046e077c680857919dd323e6d2828b0432084c06c80d501a218e48e083c721d20cbc6654c6987920f0a621cc971852323c62e8a6583be29920a0c06502c60502394c213043246cc8778da50342019414590f7018e310c8e091d121a61ab43d2869b03ca08648d980650326430c6348ce100aa00f43948d3123a70e2c03d51d18516310c8e08213043246cc8778da50342019487b80c70d5e1e9c37182ed23a608cc12291d0a3a70a2c10c836f01aa076c2f485e10aaa088a8e8d08503c9472e03280c70d621e5c39686af0f4e1b8c1c5832106ea14e411181db23a208ca8e0c2192366084c8c7c24b202a33628c5c57907751ca606680d10e51434e10c91b30426434a87bc27b23d9310e6d2828b042608648d990ef0342036406a80d100ca18e41e183c707ae42e46218d411a620a0c87480c6988736941098219236643bc0d080d500ca09ec06390e91886332a878c36f0bc217ac23350e98d621e5c396831f006601941c5918f06e9423e0ca8c4ca10f0aa41104da585160dbc10983f10cc2336485c87ed832a3152145c5bb03cb086410981a101b2019431b828b198207946a481bd0382318464c8d570b6636340b180ff0a72356c6a8838d07de0504814837883cb08641458213198203640f291151aba36346a883e91aa642e487541e5843246cc1458d2704f6084c66082ed21de068406c80650c7218b431b80c70d5e1e9c36286e30e6e1fb46a890331aa6280c6c68d5d0af22bd456b8239046e0edc331848f092e078e0f281e30b1e400a6c6c63723e1280e13d82ed0022004c0c383b304711fb61098219236643bc1458d2704f6068403280c70d621e5c39680d901a218e46ad838d0fda0dd418f832723811fb606c86370a7214ec3f648f7871a1a36032868c91130c7c1978a0306e50ab615982ad20051bd68b38c968ddf40cc6d5469f843246cc696821321de036406880650c7200f40ef8015046a0c7c2bc918a8c8703fc3cb90f08517190c322828b0b811a560b191a68cc31a546d483e91b6116866c181bf19410a2e3308213043246cc87781a101b2019431b85b30aa20a2c12286ef04e2091c124869f0b4207046da8c4d0dea42e434d8dab0f4a47cc378c6ad018d1a7e10c88f7037e33ec4448d6e8b430a2c3778249048a086406c86370b66154410991b321de0684032869f0dea36942d08c5107d242e46d7469f85161bbc12482710432036431b85b3042646cc87781a100ca1a6c34f87a50f2e1ab437880c723d247841f48c3f217235fa47bc163185243a464746f5819a0344032807f23be01dc1c68d8d006e421c62346ef8432036431b85b30aa219848d980751a7207040df88351a5a325c8f091e711ed0a2e322821901b218dc2d985510cc2084c8d990ef03420194324908f04d642e41458d391a6a34dc0e083e9106a4262145c645043219248d9908f04d642e406c86370b661544330821321de068403282710dde070437a828b0636333c66883e921351bbe10c80d90c6e16cc2a88213236643bc0d080651b4236ac1f49098851709c432282190c9246cc847826b2172036431b85b30aa2198410990ef0342019431c86f506360bb484d828b154e2aac37886ef07621e5c3d38daf1b3a1a7c371838d0466001403d508f843219848d98121106a1bd418d89828deb086406c86370b6615440328d831b0e35f40df838d19420a240b186f500fe1d943514a1f86360bb450f46618432084c06c86370cc20fcc1f583ef2222423c2d985511b3a35ce0ca914a8cc3190c32285c109aa084c10c91b321de06840328661038620d406387ef0d5a1e9437691e11ac2222616191e2906b455413a8d2c8fdf031c84c86ad0f4a1bb48f08d2d048e33aa330c2191056086431b81bd23660c4c154866104e234aa330c213043246cc87781a100ca031c35686b10f4a1e5c34d872d0d7a43dc0b191a7198916868d98d3d04e2031c35687a50dda47846c3882b1ae5086610981a100ca168441a81bd1112086465e8d0f1a361fbc04880e5018e1ab43d286ed0cc2478468346618b76198210cc6610b4203440328219239603942dd8d57063645340ed81e1048634e28e5c88901b218dc33085b30a72084c0d080d100ca18e48e580e52222474c121803303b60f1c84e809519a1474e8778cbf03c24272888c63907d60fbc88851cb8122086444480d90c6e19842d985390342034403286390bd21784072855b06de40cc8e581db001e00140f0824322de0fac24a80c70d5a1abc35886b30f4a1e9c3cb87890d361b1436c876300ee061c10d8303039a137a8e5d09d042e0fac36b87a50b761bb48f08d528433222406c86370cc216cc29c8835037a168410c81a100ca136480d8d830122039484e8d458c720fac1f78d7f136b40cc6be4889906a06f410c888904fe09cc13c84d91a5a474c6a44889906a06f41098cbd1a1e09ec13a8d031a0e46f48d64661906a06f433086d38da60a041418d0e8da7348c13f8d888cc3039441a81bd0b42084c0d080d100ca19846918cd91b1236dc8478091018e1ab43d2869b0da622246a08243047e076c0f482451a0200f484e807b0402158c6dd48898426) (ReplayFast.packedGroup 6 0x14ec6d7511d9b6217a42f08637234d36d60f284951b62476c0d78091237636d488e51bb81ce037c6a991bd1891469e2af914315e145c60bf8637214634640f0827d035e024431682ed0cce08cc11c830d0b1215dc659511d80ca026c87182431a32009401981db03d20a0467b80c7007a1ab484e87a50a7244748a14db581ae034c0f284951b62476c0d7809102fe019431b90e30486346401781db03d20a0467b80c7007a1ab435887a50f2e1a6c36c8077042a0574154815b063231741578d7e83cb05fc0f28829813a100431c882883cb0fec0f28dab030602440bf85bb1aae31fc6da8d39034609c407386370b6614e403290ff1b42363468d81e12246427436c83b10f2e1b9411c50ff81ce0fa447b50e9859e1a5462e418183020052869c0e707de14fc47b43ab8756031a0f2c49502fe18dc0f283fb2146422631c9088a1470c546bf41e5892a060c0bf86390c6e0fec2d985bb0a7231fc0f287f721130274414c3c7004e42223fbc17f07f616ec63f909310521fdc06d48299aa61924322882883cb12540d7809122de084c0f28d3d07de037c13a88f698ff026c121802518fd20a604b8c4904d6092441450939aa634dc324864501de4236624826b143f092450f50898c7202746b483c298ff1924322809b047e090c06d81e918fd369600883729ae7009c06d4d69882a036a63fc0ef04dd299604d8243006618e420083c68e530fec2f485e10c6e026c871869f8ab616ca1d5c6b122c201ea184cd8d0b76354210cd0b91899084e69c8c35092a42e469b41e58b76349a0bfc0e50432084c06c863902fe079466790331b1a4702145ccb71b1203fc176818683cb0a2c39481bf03820c240bf8213043246cc87781a101b2019431c863718fe07941d490330d3e461407f82ed15b62b5c0c385a30d8e323c3cb819502c60eac34586bd18aa469c55f90a321110ea66b9866083cb31fc14580d9043205fc39481c1075206fc18481e5042646cc87781a1019a019431c80c70d5a1abc3d287a70d361b14371873719e629948198c9d01fe061c1768d7f22e2058c8c5800700f132766508cab1406462a532cd7d05da299263fc28b01b208640bf872903820ea40df91b3188631fa394c21923661ca414580d902fe0ea486b827d105634aa394c28b043207940bf87290612084c8d990ef034201940638da5105606f486b8213043246cc87781a100ca031c35787a70e6e0c2431c908d1ad240cc64e801101fe462c6554c9d8426327410c4d6982fe35a2846c219236634aa6d2c6b30f121d8c35787a70e6e1b8c36290ef03420334068863919c233cc6d28d7d2066064c0ca8d7f18e630fc2bc805523760ee26d2c6390c6e0bb45328adb15ae40cc698c66723dd33ce6c4909305da09140c3800f0465338631c86371a5a34e46a0866709be074459246b78d6e031a63dc4b905da18b431b8579092e280c0f1caf5046e08e41db866303c53176657849519551a7e65b83ed19550ea61d4827b04fa35f46c68d88875346cc6968d351b1a43da184c309037e1a7c1458219236605fc62180c50302060c0f2821321de068406c80cd00ca064c0ca83a907da452c6558c7b1892430c62e8cf7048a077c11986e50f2e1af40a043a9832a03140c08183191e424c62a83b10752091412e8ac3046e340485186e50f2e1a2a621d16f07da350234fc309037e070410c91b30d3e310c62cd0f723ad310e1848213043246cc87781a100ca031c35786b10f4e1e5c37186bd0302060c0df81e5042608648d990ef0342064c0ca814118b230a48618c4294cb064c0ca8c77188e430c62e8a6519e531fe1098219236643bc0d081e5192e434c86191e48d3f05fc0f28213043246cc87781a101b236346538d351afa065413d8c47218643cc6794309842608648d990ef03ca05fc39481a100ca1a7c18481c31a62435c13e80c70d5e1e9c37186390306338463f8da099c3060c1098219236643bc0f2817f0e520684032869f0612070c69890d704fa031c35887970d7a1cb435787a70dc618e424a8da52066064c0ca8c7b1892430c6708c5c9b4b06040d08141194d34c610c8213038620ac0bf80d91b1a35a2184c21903ca05fc18487298c7216ec8ed8da123e61bba184c219236605fc34f81bd0e5209ec176821321de06840328639018e1abc35987a70f121b8c38b828b061236846db8c7fa066064c0ca8dab18fe31342bc8c5d048a08da184c72904f60bb424a8c8f0cce0c2431b8193039624b40b8816b18dd323e31c908c8e5318e46be8d83206612546bf469fa2de125469c417f842608648d990ef034201941458da502fe336465f8c8f04fa031a0bfc729051608648d9863902fe1a7c56b8d31038234b46c490e90af235fa698d0ff21e11a7e87f8da50516060434f81c11a6247428ebcd2d04fa3622698c2192366084c0d080d901a2019431c81c321ae09f464b8d39092a050469b86bf078e1e2418f832f0e5e0dcc1c58d30a1ff1ca46d2828b042608648d990ef0342019409c81bd0b4234b46c4827d018e1abc3d3873721d243fc6bf50e9842608648d990ef1b4a0684032872905163624696827d018e036406a80d10c720f1c874832f1af105fe0bf869f03821a7c0de90f0a3a31a7c0de8219105636941098c9da36643bc0d08065018e1ac43cb86bd0282327234fc7291b4a)) (q (ReplayFast.packedGroup 6 0x24403280c70d5e1e9c39b86e30d8a033c3778071030218e4316863710960bb456b8adb2396061c33386651b32004400781050206402411991a70b1215ec89283b4a38f471c6c151e3a36606040bf8639194a47b46b991e305da2b5c2bc91f0994b18e46d08d391b6e40cc1768ca51b55484635787a70e6e1bbc8d9919d043306040488db71a7208649058daa8d2b1a54653520b864e462a425c6b30f121d8c0c08cef1095440e0d681af1b051bbe0bf8637062a1bba4dad103018d230e13c909e8ddf06040bf86390dde03d446183e70b76461467989b491871bbc07a8181012205fc03288c31b060fe40d185bb0da633cc0638d7d0d62118c3cb8ca10d7a482a461c6ef01ea06040bf8639035e230c2dd8d8919e635f4039903323ab35fc69880daa24b13148014d318c72026c8ea88be99e7362468786390bd217841b785450abe22dc45d80da91871bbc687809100ca0fd41fb83fb1afe35f43698d89064e151406386b10f2e1cb41ba838d1b0d1bbe0c0817f118632cc3774a0388a20ea61f383a88ddf0f9c31c85bb23b636dc1f883ed0dde486a461d19d030205fc31c8637224a16ec5018d1b1a46199c07a88c3191f231406d4a03835a024403291250b761b4c06386b30f121d8c0c086390c6e33cc1b790331406323c1768ad71a622b6a647c07302fe48440d6818119dd280e0d6809100ca031c35787a70e6e1b8c36281810c72212c64780f505da078450183b510a608cc1e480a9048a02dc62a4cf38da606040bf86390bd2178431b855f243633cc2a288b715aa2f1c17686672423485c69c4cf38d5e1e9c37186c5035a0604048884b01ea33ca892c3fb0da644941fb9210a24b06b40488065018e1acc3c48763030217a42f0836f0abe484c0d6809100ca031c35887970db2034c0c086390c6e48942a28ad5178e0bb418186671a72449410e5225835a024403280c70d5e1e9c39b86e30d8a060431c862d0c6e36dc42583f5234e0bb4911ca0315ae2b6c0c383b50ae615ec33284c5020a040c80152218e56487e3d38736a43b026c06d43c3813a0f0a6d2cda5030d486e31c86371b4236a43338adb11860bb490b8d34a433019406386ad0f4a1a6c03d80052139485e04d823f242b0a3c06d52139a3633bc6915211830218e431b8da11b52199c4fe520f9a0646f4618520d987e46f4696520b81fe0502904c0c70d5a1ac43d287970d361cb403c800706e5481e07a91fca40b18e4901c09d078d480615791ff8af229628fec07101b51a7e2f485e10c6e1a7a0f1c6c50dc61cdc0f151fb86362aaa659c6390c6e05fc1f38cb2a3e311446ce51ef80ca14e484e41e5835a02440f251ed88a236a20f1c2ed04f606b4048862d0c6e125c2478a030af2078a8f5c663200547a685c8a24a3cb0ffc8eb51e388a234d28ebc17f23a718e48e8c637196547062288d169a27026c35787a70d121ab43d2869b01220194121801d005e076c0f48cdd007a005403b807b01f605741c58c6520fe344a1d6c32700ca031c35887970e5a0eb28ddc0650a8a42726dac283012206b403280c70d621e5c3968d371a0646ec69a84631b6946ee032911e830306048cec17f0c7218dc8b8c3f91965212e35887970db21ab43d2869b1a82026c8718d2305f61b4c0bf80651096077435c8243042a0574012802f05520abc0ad8cb6a2030abc85e454386de0fa42a150a384ea09fc6834db583ca325a6c9c6390c6e05fc2028cb38a0613ea2a1c7291a6d079607f82af21f506060f28db5030232cc2a18219843202440d68d928433037c10c4d939b6e09f431c90331b420fc404e8065018e1ab43d286a72146355c85c83f518d23132659c1e51b6a36dc31c8181206636841f8809d012234e48718d1b0502151465982511b0606b46c94cb3996606026c9cd930c7240cc3468da09b2718e48198da1071640246c9418181ca0602874c53b15dd33ee68d8db70bd217846d0855f18f7151457741819b6a36ac0c085439b0609460bf90b6830307946da8db707da024403281ad0506031c35787a70d8a1b8c39b8181236631ec69c418183ca36d46db83ed012206b40328283018e1abc3d386e31a36060469c857905da078411c41819b6a346c0f28db707da02440d680650506031c2478497030209446ab45418f2e1cb488f43ad8a8a0dea128c09b0506031c35887970db218b484c82450482076c0f4909d042a33ec2a1854105560944801418181361abc3d386890d5a1e943538db5012201948de823f0486313412281db0072124c1d6818098d3092463450a382fe35ca634cc690925422668b853b1a3d35ce04e86391ae536d66da817f07ea42226b9c3f501ea35cc1e34d89a1ae3622849c0651b52366401f91d2996702740bf80dd01be084c1218025220115de1fa83c6892700e40554489892a346431b866705da2bd42bb856f0912124c0d7862d0d661e2438b8cb3061936d60f284951b62122424991db035e02440bf80650c6e36d469b827d2146219c6bf83190552039406386af0d621acc3d387970f121b8c35e871721d245c2433cd370c6e0bb4333886910ce036c07a9092a147079424a8db11b6a34dc13e91db035e024403290a323d52bc61fb8d9d0c6e46746d7853b15e1428e0f284951b6a34dc0bf86372146469e35a87650f1636c413e91db0cce0fdc6ce8db10b56) (q (ReplayFast.packedGroup 6 0x354a146c1031a9202dc0c085ed0bc20a346a890d707d6355c23182dd0ddd0a3605b810307d20fbc6a991e51aad086605b8103030218e42f685e10432476c145828d07e20fb4621809b21c60ee41d4903308c60b746bf8229863608a21dcc63919c90a3631c8d89063626ea145d1151ab9086605b810302fe03ec10c916f07d6364c69c4219a3d2150a07dc3e718fd02de12882190206060404880650c72068c14591b3106a031c35787a70d8a1b8c39b828d0d2a1d5407d8d891afa40cc6bf8d310af2462c1dc8013079208d41228249187e03bc05b40fba39620d40d180910c720bb456b8853030e003c07d80ff04660914124824722961bd464e91250af232942318d9c8eab1a5414681a30122019410c8103051646cc41a80c70d5e1e9c39b86ad0f4a1a9c0c086390eaa36249058d7f013a42e41fa8c69187d1d5634a828d03460244032821902060a2c8d98835018e1ac43cb872d0d5e1e9c37186c5030218e431b82ed15ae2b6c42981870022003c07d8233048a092412386f50b3e0dea37acc8718aa340402d8d5a8d2b0a2c8d98d2b051646cc69681a30432040c41a81810d2a1bbe3aa82288d2b46cc04882a905861bd2146c1a30122019410c8103051646cc41a80c70d5e1e9c37186c50c6e0a3434a83fb0b66363429c8d7d11ee361a34ac071030202440bf86390c6e0bb44298187001e08cc12483fb105216cc06d87f70a7203bc6288d8d21fe311a146d1b30c6e0fec2d98d8d0a7234d447b8d3c8517068c10c81810122019431c86950da6031c35686af0d621e943d387970d361bb436286e30e6e1b643778cdd051635f46878d89206635fc891918b0a720c8c8098d788517060411591cb0da6068c048863905da2b5c0c3800f046609248a5828b22b2348a145c1a3012206041768187000603dc31c88510c6e2b6c0bf8065213e448c03b82a9051a05740ad828a99bb1bbc081817f1a26469c66e4d138dde068c04880650d2a1b4c06386b30f121d8c0c08da51a4647046894da58dde068c04880650d2a1b4c06386ad0f4a1bb410c81810c7218dc6da90931b4a27f4146c6390b3e2b5c17f828c9b4b36946d44db58dde1a5410c81810c7218dc6a0916f074e36d465291138cce4572849c09b018e1ab43d286ed136a427415481db0eaa090412282868ddf068c04880650d2a1b4c06386b10f2e1b6435787a70dc61b1435687a50d3608641b786ef21260bb46878d890a8a448a849c5e10bd2157c0c080910c7218dc56b8adb10a6061c56a800f01f6167c1198c8721260914124805d18aa356e07780b08ddf1a5436981a30432024403286ef1a1e34b46c4809b0a8a4274635c1db0482091484c46ef83021a540d1809100ca1b4c06386b30f121d8c3778d231a0631ac8eb8d1399de346a635c3f51a260c9c68c46ef83021a542f085e906de157c0d1809100ca1b4c06386b10f2e1b6435687a50dda0864377809b21320a34122875504820aa40ed82148ddf0dbc31c86371a8245ac2a28ad506062f1a34ac1a302060244032869518d6455406386ad0f4a1a6c3778d7d1a1e07848f790131af245e46c346ef8122019406386af0f4e1b8c3628219030218e431b82ed15b6214c0c3800f0466091412482470dde353603280c70d621e5c36c86ad0f4a1bb48c44c6b87f6040c0bf8c6b19bb31fc6964c6b83460864048806504ea231606386ad0f4a1bb48f046ef986244f466e469586de0fec34f421984a2040c04880651a9206b43778d5d0506031c35987890ec608646a88d491aba06b40c0845119de355a10cc1031a9206b404880650dde357414180c70d5e1e9c39b818102fe18e431b88c52366349c34a9171043123168ce88c48ddf040c6a481ad07f631ac8d983091a4e1bbc1c68d5a98d7040c1fd8d49035a0604048817f00ca18e431686372146031c35787a70d8a1b8c39b8c6b1aa2435c63f84511a4e46d49118d5698d7040c6a481ad030202441b787291a4e46d43778187071603dc07d80ff1a9a31ac64c816b20ff017483f50d78c72444a6d2c45903ca32da501c23f1a5923161b785e10bd2157c31c86371a92341c6ae8d57117f199c2a28bc68ddf0244032810322aa031c35887970e5a1abc3d386c5045606048da8da48d2b35248928d5c820706040bf86390c6e0a1437780712366040c1f386950612280c6c480f501b623142d188be9407476c0c08a0319491a561b78d730b761982081c1a30dde46cc0388285030205fc31c86370206475418c82a9059e1a5418490d723c603d46b980db012e22fc2bc91f8a3c705fc07a80db012e289234ac09100ca0414425827d018e1ac43cb86bd07ee1a528eac1030dde46cc0388285030205fc8e5830923aa478c6cc8c8ea3ab362407a8d7323a9366631c8d98991f18e431b8d411a5a199c07a8c8ea3970fe41fd81051096469c8928ca4a34f0fdc6be51258c7218dc176866715b5212e1fd83f71b5104161fb8d348207094437791b3030202440bf80650b76316406386af0f4e1cdc08292110122019437791b3020616ec62c80c700e206040bf86391096366617688530ccb03d406d41038dde46cc048806502060fec62c80c70cca0fe46c146658d5e1e9c39b83fb0dde46cc1fc821882071bbc8d98181012205fc03283fb18b2031c35787a70e6e040c082cd2d1b1235cc9058d7e8207) (ReplayFast.packedGroup 6 0xbb4157857b238908ce24a8c5d055e346a050c2ed0c7220c44198a5314b20ec42bd8579076603fc69181e103ca051c35f87890d1e1b9c00a8233006e028412280b118a912461e385bb231e17842f4855f092220d46bf44918bc216ec2f4855f078e463c2f6808b05ba0bb42488d19195636c48a182af14ad12461e385bb231e17b42f0808b05ba0bb424885e10bd2157c33187559a461bd62bc91c48cc70abc6538cb70af631ea248c5e10bd2157c52c8a570af2348c2488da8891302dc5fc8bed240230821e3c5bb231e17b42f0808b05ba0a3405b8bfd1a5a34dc6818c971a8201b407882af07da04140f2839b01c230d41dcc04d010904166a086390bd2178431686371a6a157c3aa8a5715162a6c54c82eb092e123c33185750ada400a045c1050b76463c37a87f7078e0a341dc839b011647321dcc46306de463c877884b10a234641dc806923b64494244839b018e022c0708c4890a30bb4231863907da15e442e8ad7092a078c3d386af018e0384626839b0115212e1cd808b0fd91fde2f085e90abe0f1c078884b1afe343c6be8d8919e615142bc87f690970bb44258db1223a199c22a8daa90971154362c2ed0c6e1b142bc8af50cce33ea362c5e10bd2157c6d48db7092a1b1237ac1050b760fe437a48359a1e35f46c485450af220a60c087f783062bba37ac3f70dea35fc6d58db105da199c88e46f58dea360c6db82ed0af233ea37ac5e10bd2157c24a91cb0d8a06042bc8d888d8b18e4176912515aa348c248c53f1b750f1e05b86390bd217845fc8c09182a3084176857915ae263c231855f18f630421d4cd410bd2178469a855f0eaa45ca082cd370b7635041f68d0300d202dc5fe80f1197e0a3487786390bd2178431b81050752031c0708c35012e0134045839b0aae453c8b98d3909f6103c05943ad82ce0202045c04d01e2022a1d4cd4107da340c03486b10f2e1cb41d484631a6a0c9c3aa837a87531acc3c487631a820fb469c849519c104166a085e90bc204141fc83f70eaa34e42af9172811705bc045428d851a09ec13c8d0e851b1bd46964251880a1a7a05bc251016d05fe032817f018d06461f383e91b1a35f20bfc0650d621e5c35e9087027d02de05b817f178a331a0bfc28d02fe0ea40c891b30aee20a40d386392066027405b817f0bc217ac1d686c5199d0eb631c9033013a05fc2f085eb09220f1c05b80650759124605b806504220eb666090ef19b2039c1f880c70d621e5c39683f5111248120c8c1a7051a428c31c83a9206602741d380b702fe0eb486b8ccf1a2e039c1088191021212421d6c28d075218e4819809d02fe17842f583ad0d8b08441e3c19100620f1c1ff8466875b428c1d683a7016e019466c8cc1197a45041f880e707ea48141978ccb07164864343800b042d0eb631c9033016e05fc032840114ca4814018832f20e6332c6608ccf197a32fc01f838b01ce01ec34d87a50dae1b1489143a987521fdc1d486d3051a0eb45e280b719b221446608cd1199e32f404a83ed106a06c410c8463191520d6073809b016e019406386b10f2e1b6422c8c8b055e31ac10a43ad87520eb43fbd1b3178a21422bdc7f7196d121e6a98d270af235721d6c28d07521b4c5e2836f0cc202dc66c8cd1197a069c04a80b71982039c1d643a9816e05fc1fd8835075220d41fd828d02fe429c2434491994e212c63b4487a14602dc6688ccf197a114405b817f18fe32fc0f0824b0ae615ec04a8cc101ce019431c862d0c6e08646699111213a031c6a686b10f2e1b6484c909f045a18241558adb0922121c801483582fe429c41a484b855e058485e483587f60a3405b86371982334413a80950b6614e466b81a721fd15de8aa88351a4d0a3605b824b02fe18e42dd884b198e362404c819100620a342bc85771afd0a36146884b8b7605fc42591b3214e214a425c84b016e05fc31c8a211886027481983c7199e00c40c84c43944216ec425817f214e02dc0bf8ccf10a201cc90b4a218b761b4c42580b702fe019431c8a21074e02741e3803300620c7c8398cd9197a45041f8837b0e621d9436e8243016e01948918cbe944305fc2dd86d3214e28825e2c17f214d28861b78661016e019466c8cbd19a221442a2832723620dec65d873103ba1d9436e821690a302dc8c7484b816e092c0bf885123662f14510884a978b035c2dd91b310a618e4069817f032200bc11185e90bc20dbc2aa4853816e092c0bf8cd91ae64052428c0b707f2034c125817f0c7221444258853032200bc1218a21820a15e46b983f71b39214e1fb8cce90a305fc6b980b7043216ec369817f214e0f9c06980b70496336465e8cd1202a02548de8243185a076c06f91ba8fef15e464b47559a82151468146f584fe340a362c53f19ad0ea66c690a7199d0c26863869a851b02dc0bf8639198e34b404c9117032108660d881b5195e084466940b781ca02da0c0cd0f1b1218e42f485e10abe35f42a28bc48207436439540b784a202dc08181810c720864146828b0d2a02dc1468639230a362481983f107510a3605b8309051a35148e3428d851a08640c086390d2b0bb42a1c31b154d0c261468219016e0fa41848d7f21724732184c0b707de0fa4081818105da32cc11586490c7219146d590b904d631341248a20851b02dc1f3810302fe0a34184882907d2))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc2a181bf02861b1405b8bf901d201a418d914c828714e40ed8025003a428c0d680b70bd217846008d071932472403480ff043a156c36e839b0eca020c360815d0285150e0668025003a428c0d680910bd217840e185430b42156c1cd81510105168605b8c1907d616822a1cd57092a056437742138c8a192404d823f048607a41378025048a03ec85181ad0122150c10985a1816e2fe407480690636426a2a1c0b71802084e075898883b3022c0ec82131a3234dc0f080691aa60c6c074914c842718dc0ec80d90b66033406a808b0bda17a42f08213037e0b742d0854305da198c02686c58ab61ab61cd80848cc702dc5fc8c0117da0c6c1578a4c8a8706fc2a145a18c92022c2f685e103b2036431b85b3042606fc16e86ef0a72428c0d680910c8a09ac2a182ed21d6168450f8c308b4301a489181e100d21b7436c87650f2e1ad43728239076242ba2a1d0a31a4e340c64b8069063603a4157902c87731924322826b016e2ff42d08c008427022c1dc85430426346c24a866283b3022c0ec8d3705da02dc60a8d530c7218dc18d840f01d601343568405020b13ec03681048d5b18e45538637155e02dc60a806d1b56135c0828aa8881f34dc6a986490c8a42320ecc3fb0116428c0d68091016e18e431b86c517f2340c683806d01e60bb418d80e910922aac55383af0762125455180c71a361ab427d87a509fa103c36881d9032606540ae8c651862015404146c5842618e41fd91d08d7f118c16e45a1816e287c5f242338d66031a109c0690116428c0d68091077201b42a1804d04260bb435f8663092a0c6c0748aab0762031c35987890e2e473c11985a11add198e026806d0bda178433146bf809a01b42f685e11aae1254331c2190cc61bba109c04d013e01b42f685e11a4e084c34ac2290432198e16e85a182da45da2a1c6490c8a09ac51282ed21d6150c24a8a1f1899150e31c8542877302dc31c8bfd1802263c34a42198bda178416a86ee820b11d423880828117022c06881a1020a331c6688cbd012a01a413f85bb231e33648d891bd047e090c1f68cbb185a091400e8043043203840504219816e2fc41e5900f1995041604580d1016e17a42f08105043230242dd83b91a5a090c01986be877308642dd91851b121b4c0458d0f203635fc05b8c09020a068406680d50af20e6c1dc8069016e30240488c3f01c2031c35787a70dc6021411a8051049a33aa10cc5ed0bc2086468c866305ba32ac15785a08cc7086408280b7182a35ac0b69174843316ec082808b01a217a42f08219237a090c01986bf0751086604585ed0bc2198c16e85bb020a033406a821907360ee42f685e105ba289417686f50fd91afe2ab900c8cc716ec082836f011603440df866107361afc00e804d0486198a35fc0cd01aa0212331ca250cc6329489287ec8cc712548474661816e30844c78c19224a2ff48de81808b4326544cb448986fe02121d4c0b7030306545f241678c72296452983af149d0416048808b01b2449c34f8661020a35fc6878d891afa406c193854502ce328407f81810af234b490691b119d6010c3aa41818bc2343c06c869f1b1235f42a285e90abe20a20b3c0d90d3e362409c85a1092a06042bc91f4820b178404580d90d3e17a42af85ed0c6e041468c8db122860ea406c869f1b62450c2f085e90abe18e431b81bf1b56199c88e8183178d041604580d90d3e1b4c2f085e90abe19848938091034203442f6816705ba198c082822b237a090c0ed84890d7e0abc6538c290a8a038484e448984a242248a782518c721222082c5e10bd2157c08282511a2e340c68f82ed0af243a2331c5e10bd2157c31c8d23196e36a41578dbb0a7e122652b818315150ea616e8cab055e295c54d82ff14d10946157866305da325a082c10505da47fa10cc0b717fa0bb424441678116036434f80d10bda17840df82510d8a059c121818505aa1bbc24a91bd211d059e1d48d388117022c04d8243004a1b9c045809b0486009405b816717e203c406d85bb19b232f466385ed0bd2178431b855f199e151410c82dd19160abc54d866707f2334a10cc167016e2fc4045809b0486061466241678116026c12180250dce022c1158219241a46c467580431a1e01a42dd91851b1235fc048809b0486076c6be83270a8a059c65080ff0eab005434487a70e56446a0b3c5e1016e3024045809b048600bc01291bd0bda059a10cc08b0136090c01282190dcf03d41fb80da830b03c40c242198116026c12180250922086235fc195241d08662f085eb0432119a175c2eb23d50866045809b04860094248821882cf03c40c282d502b6059c323449181ea0f1e1fc80da843316ec045809b04860944078821884a317842f4855f016e18e431b8bf9184230444c788bf1831086601780250bda17840c282d502de056a0c2c025003a4592050d1330155022e2f485e1011602848c781ad0356440c6bf8d0f1a5a362465084630af2157c6be81810a8a061457740a184a2331c0d882190142322a128c1ad0356440c65080a188c60942045d0ef016e022c2dd918f078e12440508c0901e20ece05b8c0900e60e6c042828d809e013432340a18bda178416e828d0c6e0bb40508d19195636c403481e101fe0abc52e8a590b3e437c10e40a18bda178416e828d05da122407880a10eaa) (ReplayFast.packedGroup 6 0x5f41258d2d0af216ec6c440bb8116026431c91a1011608442f685e105ba16ec0c880bb01e201b440e808502fa092c10884111ad61bbc2bd83af02ce0abc68185791a45059e0b38a60832302ec0bc80f100da026431c898c81f7019c0348c92817705f41258211013202dc31c863717f230545f6806904fe02540d382af0b7630841f6857917fa460c8d891bd048609145fa8be5005e038402180a120e60ebc0dd8a8d0cce3062045c08b236602ec668918f01f6333c1f48327032246cc8778cc7034e03ec667806b197e09ec66080e9018e1ac43cb872d063601c40ec81e720de088a0ecccc1236632fc32486451976099c1238982832302ec04591b30b76463a0a1c03306d502ee04591b321de02ec0a18d7f228e352407481a3016e30248d985770c6e03ec0c88d7d00d60c9c06386b10f2e1cb41fd85b30a72361c1ba838920ee35e20a1c0bb011646cc05b8143182a103c026807103b1050e04580bb028601c414681d981e606120a1d1b3016e18e45fe8c0107720bb40ec831b01f62aac5538c11075e2a8c60e841107be2a841c48c0c8177022c8d98071016e17642f485e10c8a02ec2dd8143181235fc6968d890af211446be85551b0e088c29d801d03ce403c67585311af2148c5ee41438b7602ec04591b300e202dc2ec85e90bc219140a18c151a6e36c417684511b3a15546d782230a7600740f3900f19ee14c46c7852315cd050e2dd80bb011601c42f485e1028603c42288555044600740c2c3a50109050e8d98c5900e202dc2ec86390bd219146108bfd07da15e41768ad703c61e9c3c281431822169c60e85390446404c0f38c0d0a5e2fd42918ae882870fb405b85a70a76307205dc08b236643bc03880b70c72440c05d8c091afe34b46c180f107d612542dd8d8918b215e445e83b31afa482c39b87a70d5e031c0708c3f21e201340b780808177022c8d98071016e02ec60a8dab1a6e0bb40a18db10cce2bc44338d6b038606141618220828702dc60a80f100e217842f580fb08ce05bc14680808177440c04591b321de16ec87b866101e20a441228251051608fc05d82391b6e34e42bc82ed028608dc26f82a905861b940e98643195d08e68d9828b00e217842f584950dde0b0c0e182391b320fdc233428b9ade125469591251ae909461f583ed1b6d08fe8d990f7220643bc11f8db71a7215e4176885d22f608da11fd1b321ee440c87784950dde0aa416181c3047244948b38cb6847346cc03890f12396323a114d17b047103ee2018d8c811703ec668808b198e428c660823f198e32f412585ed0bc209441f483b1199e1afc1144251812a03a40d38069118908fe04580fb198e32f48518cc101d2334404a81a700d2334c88888c482db014c80540fb81f6022c6bf91471ac235240748d0f04e601a405b8c090c6e05b420280f3074a084c67581dd23a603442d98539042e1b5c3d286ed051209141238a02842701b4028808482db068c05b8c0900da02446c183eb07f603cc109809b0e52090c63f839b003a070c0b68082842702dc60480f31a9203a40348273018e1ac43cb86d900da34b46c391230fde14fc02886ad1af9059e31b816705fe29fa0a1c2ed0de9041624b848f200503ee07d808b214606b404885ed0bc218dc08280d1028634646a98db100d20c6c07485411b5606fc16e8cab231a0abc5268a6f05da168c69b91dd2135050e08280cd01a2022c07d8213037e0a2c11f8243048a17b42f082dd0dde123c24b90a3035a02443168143063603a48c683b1075215d42b6825119260ab417543a99a460946034909a828717b42f082dd0c6e341c6ae91c905d62a741d48a5d0b3e050c12843a983061bba175c6ef091e125c316863705d64632145c5ed0bc20b74851828b0dde06b4048831b01d246341d8857b00ce031c35987890e2e0ea42bc81e51a050ea60d68d231a820abc8e7428b890e46d48e24213811603ec05b83a91802341c1458d5d1aae01a410944df8c722a9c55584950af236da082c08b01f602dc31c863709be30546a9831b0a8236ac08291f88a8336c431c86370cce2c940c18aae89bf022c07d84df0752150c2a042eb8aea15b452682eb14dd150e85180b70c7218dc2a1810517f1150e31c86370a8604140d6809101d201a41f680c70d621e5c39680b703ca2fb4231911f1821150e05b86390c6e0414610454189aa428c07491ad035a0244034819518aa0fb40f280c718521ac42a0913e8753022c07d86390752150c18d85a11a46455c68d849510ea084a2d0c0eb009a16840d6809101d201a485183ed018e1ac43cb872d042601b435683ed00d2447c6d045a1809a01b42f685e11b6e125434a4543816e18e431b8c21131e444c60c43a98c6e0ea418d85430fda01a444386671a35150e3f683ed0426423a26fd0a3016e18e431b8c011a0e0a2c6ae80690426355c26f8105809a03ac1fc810489bf01a40d680911872038406386b10f2e1cb40f28c9908c6448210cc09b0c921914868823e8427428c0d680910c7217b42f08637092a199c10c86ef164a0b740b6896903aa074c26f80c710361d8a0ecc0b718422ff42bc82ed23f503ee0ec809b0486076c11f82450116428c0d68091042634646a98069063603a484d914d01f5084e04581d9013608fc12181db004a007412285e90bc218dc10980cd01b2)) (q (ReplayFast.packedGroup 6 0x51a0bfc07102fd1b8e1f991348143023c05046dd80d2427236cc06913691a6631786988daf025487f46d584e6434a343c06b0d0d1b4e0d290f28da3024c8d246cf84ea4782366c3f319dd079613f81e48d8b01ac8b646bf87d6446a35ec05b206106360d2818c8d6b01cc3734141834a0502359c1a52161124e04784928d6318d48a946af8c6a4242356c62f1ff11a7e317905480f7019403d407780ca01da03ec06500f901e6032807880ff019403f45818c6216022bfc6310afd15f6318857c893b18cc24e421580d20852055c08f015508d60498234830f02440c3437780d60dda1bac06b06e90ede04a83b686e701ac1b9437b80d60dea1bcc06b06f10876034821c842f01a410b421b80d2086a0a3c067028d05160338144827f019c09f43b5812a0ed21ddc095077519a6317866885e318d4178449f8c66127a24dc63309351066319841885ef18d417b42f58c6a0bd2179c63505e519ae317866a81f701bc07d46958f3e1e52349c79f0e0d1a463cf87728a6f1eb429b44df8f2e137a347c7a50de11a2e3d287828d131c94391467b8e4a1c4233cc7250e0119de39286ce8ceb1dbc3b646638ede1d6a330c76f0e9d191e3b787428c8b1dbc39a46438ede1b32320c78f0efd18b63c787408c571e3c3ba45318f7214c22ecc7b90ef1175638d87768b531c6c3b345a38eca1e2a213c789084d16863c4876289b31e9c26c457b8f4e1c9a2bbc7a70da9150e3da86408a831ecc32045378f56190229ac7b10c8114ce3d786408a631e442ea44278e8a109a00ac693002914be347801489bf1a2c00a44d98d120052183c2ed035a09ec18344af80d2230a256c0ff00ce4382255c0eb009a436a254c63720d108f604d823c894f17dc81f449780b640d21dfc09d077d02e604b80b8816b025c05a448f8bf214c2244c0711fd908860388220878302741e043c5813a0f12112c0710449088e0388222844f01c411342438136090a11dc09b0475090604d8240890f18dc33d44498c6e19da207c6370ce90ee631b8678876718e425443ad8c7212aa1d4c63909590e1631c84a686fb01cc1c2415b80de056a041c06d0105022603680888167025c05940b1812e02c21a7c5f90a5d0cae2fc8536865317e429942eb8bf214d2156c5fb089102160368084851b17dc315418b8132062a0c7c099031d0a2e31c84ae81030e9c040425180a24062125c0b7182908fe05b8c10847302dc6004237816e2ff2108c0b717c907e605b8c1c83c71a0432e41d99bca06646e941d381ce45120c2c27501d20c6c143417389f610bc25640c7a21e02ee3b287188103022c8ca808b0c6e0c4c04585ed0bc202ec84582d9018e03c40b9809b048600740a9808082e7031c04585e10bda02ec16c818501e205ca0c2c0f1011617842f682d9211643d404581bd01e2025c06d804d0bda17a42f5825d22ee02140fc814b006a02cc1be834f067d05ce845817283031c6c39e41738c8e03ee02783ac818f059c05dc08b0c6e0c5406880d5019a031c0458637062a033406a80d1017603ec0268085082202ca07dc08b0c6e0c540668185052102ee15480bb011618dc18a81c1016e263c31c89f88177022c31b8315019a035406880bb018f46f4121801d018e05cc04040c7816e06045f840bb811618dc18a80d9019a035406380bb01f615e4348828d0b66122434f40fb8116340c14081d28177022c31b8315019a42a48bf80c7052202ec0e080d501f615e40e9c5bb0d210616324864504da014481b817382e6191a07dc095197e34e41f580fb215a05cc8b140fb8c9219141368c3500a240dc070815d2199031e05b81e28177022c31b83150382033485480fb050a025417d86390c5a324c64591f7195e31741f58291048a031c64b80bb04f22c8411a8bc915ae1b9437482ef063a1e5c3b2871f0db21cec3d6821d07761e4c302832906561752063c08b215246aa05dc5bb0af5022e05d8167011620740368239019a061205dc0bb011605f405b80c7236615dc0ec84d9181235fc6a48067034a074c04a80e918e603e40af8239037608fc86541d9811602dc11b80bb018e46cc2bb808b03b2084211fc3eb23e508e6853808a8423025410880b7180203a45f680670362457c5f480f902be429c0dd8c1907d6432a063c0bb011608440be80b701f6031c26c8c091afe343c6a481a503a60254074827318e603e40af90a70376360c6a290ca818f022c05b80c7046f076460a40c7811602ec10885ed0bc20b7406381d982f220740368081019a429a0e9c10902e61ea483940c78dde05f412583b1012a428c10880fb013202dc31c8bf9180203a45f682af0362031c35887970d7a06348628be8831b03e40af813e817702ec045818d1ac202dc604881d00e203c40ec418d817646cc038808b042205f432485ed0bc219140e982d7031a092c840822104da08dc00e80ed0309074e05d8071011605f40e9824b044200740179073019a076411bc0bb236602dc60a81e397fa16ec2bc8c2083a702ec0e980f10116207403881d982f202020e9c2a9017646cc038808b042202dc31b8c1517da2ff404a81a700ce09ec2dd8c2107da15e40c88c190cce063459c82450b521e1c3c5878d0f2e1d9438d86bd0d6a1bac063823503a6003c09f4191813206ec2484167816e301205dc08b017635fc04c86392342) (ReplayFast.packedGroup 6 0x1e6c82e84a098a30a8c626c6790f461892452c4c509722292419c0970032026c015820d04d91bf641b870505da20ca315c62b0df9312614a811f0545311e14a82a2988720542b088189067025c04c88330e0930fe37d91869873027404c84e5075920de41b8195106e025c04d81931cd530d6068809d0c6e0c64045484b897615042998661109530c6211843e983b027404c84c918391f6e08f81270fb530b621f8c298546308633c8750983b10ac1d44c11803200ac1034833983a0abc760819b1cfd0ade01c807682d305a415b8833005203440ad847b1821307604b80991da6066c7494c11908a0bf4442488b8f6a09b2423c5350c56149a41bc0970136026474a819b1da90ade0b48833056e222c42382ff106d222e17e830311150ade15b816905f6193430a845507711fde1f487f6980314442fa4bfd84da2fe600c802b041921de04e8099085e13c4145483d8c6a14da0b4c0d1062200a40ad80970e0a05a45fe80991eb11c1604b809917f2300215bc833005203440ad816b02e2307401480d102b605ac6088833107a180c14c813901a2025c188887705fa0adc5fc82f30e161c1260ec183012e026474b819b1dad306614b9020982b135c24d4c11813a0264606c42f0751302601c80792352124a419c869106522c64588532980b294c21e4c019db2066c74c4bf9832606547384869805203440b8815a9067213441980d10622025c5fc886917fb06547584bf981323d64434c1d105fa0c0442a878510d12fd60f7822297e3477c5f6d0b3027d2fa64f589db068a272a5f2c1f503ee17d25eec1e704450eee1f4832706f648841dd4bc787da0c9c2a2837a978b15141bc4b218782480c265875895e302541f5868e95df09fc0da912e95d306e40c54ae78c0a19aa453c05101051ede3db8798912b3ffc310452b8a1a14aa446c895111a0d1c453489586920d0c44a4adb93c63fca3d7c7af06e52b5e201840e8fdb1fb41bc433988a20ce4207854706f92b5602d8132954f15441124aa181f203fc7324a9d80ce432a54cc05f00692a360ef824d233d29fe340840e94c30ff45304a69834a44140a248e783720c423b5c4bb09fe1da43b5866d0e3a110c21f83890b8e1882465c46908e20d92390d0430e4121f6341828c826f04240c54131826e006c09844cd899a239c43e84731195298619a837c94bb1a443be436d8b2219721b1c363003e0db252cc6830cb9295e197836494a719842a048758b0a21d2527c42b05590bd617f82f4944b0d6c1564a2182a6287e30e846691d7187416b4757852a0c0415b457f8a6a19042bf43318bde123c1a7805f06620d92266c4cd11d617fc312879b0e161d5a501c35b05d527e63869043094126d630e815305ad263e26a83b291c31d2c38648c58a260d3a45ec515006922e633087a10c4922c63a5843e90b31e6c312484b8e3a10fc2e38624899b19fc266483f8a2a144c01a475d88560e123acc42f07651d5e04880931179133643e88cb09ce13343ac88e0899b13343ab871d107e103a3acc4cd0eb219043ae867b01220254049859d0b02174417b8858899b024404a84cd0842212c45c84b9093d212e21784cc8f8b12d442544cd931e22c443e88cb09ce13343e2808d0986231445c83b3081a107430a83b9132b06e406d483f8c2e182c41f8ff311cd263e43e846911952636093819e930718541dc48c590fa232c0488095109611a445844cd8122025425884c7099a22e442588b090fb074443e48c38a86170c31248bfa0ea0a5c8a882f6917b2164444c29705ed221e0f4824090eb0254049885090cf278c312485d8e1a1c74312485387f2107406d48518a1a15fa425c423093d121e30a8486909301a4398912d216a44bc0058216906b02541f6868e9063006c103482989960ea240ec05901650c36176830c903720740d5881a903b207478981b31ebd20760d881ad036a3c5a40dc1af035a3ce23fbc327071a1fbe1ba87ed861201ea3dcc0670d7e40a40a346a7a1ce1a9a3dac5f904191ece01f80e7071e01ea3d8c0e30796011405047af861201e23d6c04d01651eae01190708f5306dc087818a8f4f06c4157813e8f4b10bc26384e307091e7e0c590a5022e0e123cbd1290d811e561d280888f27151c2a685f4866f0ce419b85f48453024c13d82ed04511e4684a82168f1f0ccc1b2478d87ee0df23c5c5b1081d1e260ee86b9212a08523c3c06f037a036a3c2c6150d02139c1dc4783837e056a3bfc1bd05820c423bcc5bf0b7a19723bbc1c109211dd60e0901c8ee70c841b9476f80be0d923b6c1bd00de2622168c2d1059617d23b3c4591f911d9614b82f08ec700cc106475b87ee107a3aac69b03a5098e13182610cb91c5e38b869a8e9f0cb41b247458d1e1adc34d873300f6001c1b947438dbe1ccc1bb42ef85de400a3a0c1ed041d1cf603d8737a12a12ba39ac32d06f91c060d587008e5b17dc17247298c2a103a393c10702b51c960d580ff22b509a620180da84cb09a432c82648e4719cc18b471b805e083a256c4af217e12b238cd0e709591c5e8738140816b03bc1ef80b48e270cb41b4433386660cc42fa471180ee42cc25647078d021854273840e8e031a6c873915a8deb1b6c81381468de3058c25646ef81de02c2375c61d05b90b6e89c871285a70b4c2f382da8dd344ac1ba46e781fe))) (q (q (ReplayFast.packedGroup 6 0x3b340388ee500c6120c0ae8d4d1de216ec6b78f08904301cc6b58d57070e35ac1b8882100da009c00b836507ae390c1e48e45064e01b40388e1907de035403180230a7e1afc395921f076a121424a90711c0920861b883ef070e009c00b8d6b06ca0f7c1eb807100de018c1c68d611f9a3cdc7c48eb5012a06cc06f88211f5635340ae8cee904301c47c4806f1e6e009c00b836507ae3f3403185bb1f9e340c1408bc702ba20826b5c06d00e6111c6b58ddc9aaf355c77b4d798be6179c2334d758c42356e82f82a29a9b039c1398d3d8d1e2a7434d800300ed33ce0f086dc986309e489b4a698196005c05948ad80860282450c027002e17ec2fc83688497035c038806d004e4814040c0810495223644688a1068a22b2229c4b518610dc61b88a6908a5313662684a099df111c68148e5888e2392534c4691aad23960bb8d0291af111c0bb812e919f174c15148c79c8a0e2471f437186e22032457c5c905451f0e3cd905d188d1f0603986ad9db6065473a445386e2114c0398f051e0e140c3e888cf0aca1ab2229c371070e035c065807100de114c1c5838d1e023b9c7688f0d0a061f0c20f83c907ae0f7c7858e7b07d234f401c80df119215143b5cf0f0b763bcc1398cee88a7114c23987d088a701b40388ddb1bce0dc42298475119e37a429f86ad8ace23246a688c688a7140c356437180da13f41b887d10f82379c356806d00e2376c6f380731bc613f43e88387004e005c23784531bd20e2429f8de106d233743b548218e5e44b4813912f0012456a356c38701ae032c20f83c900da120c2688a2508520ab41eb8de500da01c46ed80731bc637a469e853f0d5a23923e0c4fd06e201cc03687c10b4a39022aec59d00e601c429d855c8fc739841c48e568f8334dc1b8806d02ee1f0472247e18a1a161429447c1870e01b41b880711c321f440138017071214fc71f844706d235343b5c8e50ed622ba3d0c511091d1ab62b2856711ad19d60bb82e88c8b19143d045a582ee34da2bac8350d3515b613f910086e315b46ad83710b4a01c403985590b3a0e1c3e8806f1a8205dc356838b0aea3e3c2dd8ceb0cea3eba356c7d100e201cc2ac859d00de3e4c7a285bb19d63ecc33ac0e704e6058c0d291010fce1ab43f545a580e60e1c3e8806f071e0e346a081771faa3cec229816319ba1f821b8c56d1ab60dc42d2838f070e1f44039806f1a8205dc79d81630fce15943f145a580e601bc7a280711f263f943e8806302ee03940b187e30fce1f0464b86010f321e847fa867509fe12cc3ee84f10fd6418433485a514d10dc62b68d5b070e1f44038806f00c60e2c1c6857519e63e3c7ed817701ca058c41087e70f8215141b88a691fba3f4435686730fd533ce2b68d5b070e1f446a0482199e623922bacd411e7d15b61c387d101ae032c038882107160e347738f0d1e02107c1eb83df07923c2c73d809507d20c9c01c80df1a7a35d478782810a8a0edc472856d0aea1dac31388af0f360d6c3b8852711ad35d60378ed100e23b9c2dd8ef304e6205c677c06319de069484b4d73a0ba0a9a69ec32707d2035c06a853919d613ec2428d3d06f520861c387d100e601bc01380171d9a3c1c1c78eff1042205c6a6836908de058c3f0c7e70ace1f82410c565104135be0398f0700e23b942ce853d0abb205c2acc55d0bc615626adc0731ab635ae77b8d61871a3bea6adc3870fa201cc6ad8483088e3572679c62719e61e826aecd5d071e0e2c7e54d5d9f820e347e24d5b88de355e01180170269354e7ce82491f5135460cd81931d350db62fc836c944b10a42688a249a9b186466e4d498bfe19a2534c2af04fe29a26a2c1931c1135060bb8447090533ae3098cea90f7074443d4d3da4420ed269cc2ff20c134de0118017025934d60d590cc8f5703543d54d318df21e6a62acc550c4d34b615790fc9a57348c693cdbd032a3762691c19b0326370268fc4a719ed1fbe00980050fdd346e3418c649a3316441a74d0f869a15ec34e413d80de01b4687413b827a04ec8604d178b321972315c62b0541344e8f382889a1f1bd46ee806f00da341e0af8df08deb058c0b28eca843b1bd410e4d038046005c0994d018c72035c065841f209633ee06b80cb0b26107a67bc0d500e201bc18a82d299e719d425f84fe99df01cc038806f02c605947628ecd0a7e3b42449c8930faa07544354ceb80e601c42d6855c90f314fc6ed47d188f61f440e581d10fbd1f4643c81cd0fa1339608f84a09943047c6504ce198421282253c60b094d3376039807119af14442ad488b8caa222a669d0b30289332e13986dc8d0f1a1c10b4cc783ba0a0410b4cc5a04a0df2660c40306f91e2e33f878a997709dc071912e996f419c11043b7876e169c2d1873a996712540c346e783561b9a657c1b1028d32ae0758084994f100419e83c0994b14d4320857c92b7047c093895a9943049c3ec4c9d897218cc14c8183208932662d68613081d325e3008620992710a4647c61d0be9322e0278086990f14342934c7f82a6187423c8c7698f7171c2e48c2c98ef10bc1c28a6108cd295e288834e86b3123c1a7805f14ad0d461a88359006931ce70c8f8107163e0a635c51106fe156a3c8c79100f531a625f886698cb183c14644a98c2612a262ec02b0441316676b81951cdd30e62638c3898ab) (ReplayFast.packedGroup 6 0x95e282898080c702c4130823f049605741b880f900e201b4031825704b20fa419383e31c3a38e47248273034a03a469643e3809203e4038806d00c606941f18e371c2e1e9c157827f0d7643f426c876b01c207747148dc9237238421f1c0f900e201b41f18e1b04ea1eaa1f1c0f911190966036862884af02c4130823f02ba0dc407c807100da018c01282591c42394c0d28321009216fc26c876b03ba38cc709824104ae066c6e942598ef202c4130823f049605741b880f901aa018c19383e30c9e195432d86d919de012418882a90b4a096435d818c84b301c4036806309b2096467d81e103be383267dc07100da38540ee8e0e84b3009412c824099df0fa407c807100da387471c888d84e61eae0d28d568db30354011818b1ac1141e10382ea87c702c43bc8261047e092c0ae8371070e035c065806d07c6141c20f8cfb07ca132c3d58d228a0f1de4282850708fa069436c865d07d2104c4464a698336373a446c07100da33bc70e8e391a6e395236cc06d0ca217e460583e511190f8e1f480f900e201b436c850307c6305c5fb8bff0fbf06cc6ae46d987d20e1c06b80cb00da107c67d83e10db2069453487df01d238ea534c07100da38ec1398e248fbf0fa454e46d981aa01c403683890fbe387471c865d0a7e069407482730cfe44ec36c477981aa42dc04546299ca60e2472f423f8122023c06a806d004608fc0c58dc0847f024404a80cb00da005c11f80b307b2382a2dfc6bb22b5092e058826104960dc22d5c6290b55092e1c380d7019601b43ef85bf0496196c2828d01083e1eac1f08d22849701b43ef824b0ef229a406a806d0046097c0c58d228fbf306c1c48c0a87bb035c0658027002e107c23e836484c302c41c6838b06e20e1c06b80cb04c2141420f83dd07c235ba130c0b1071a0e2c1b880b702ba0e1c06b80cb004a35ac13087df083e33ec1e48d450eaa0f646be85bb0b7e36547ec8fdd0cba0fa4193854505020edc12f857904823e826bec7551f5d35161c6838b1ade0e1c13080e5071a02dc4508d45204e1a840cd86b91d5e1de4534825b1d391f7e013801708fa1f7c6b7841306c935be0cd8eb88fbf032c00b87de9ad702c41c6838b06e20e1c23a80711ad6066c7514d6b81ae032c20f807107be3e3a403c127100d35860368d229abb09cc6abc0e91539231e33f865c8aeb0dc408d813d016201b46ab8575118d355e1b8806d0aea1d540cd8dca8aeb03942ba8371007601da6a6c1a5199b03e48ad457586e201bc2ba8193047e3c423f1c1b322b515d62ba83708eab032c00b83df01651c5e1c78d8a84c303e4130457581f21c5a130c71703a508fe06a8023031502c606a807300de008c05881a50346062c78a40b18fc60dc41c380d701aa032c039802304c2107c67d80b11a9a15d43aa823f099641c46a8423f82ca039401d807300da08fc031865d0ef216dc666838f00ee1a6c0cd8ead1d7e3adc13983d7106a3aea666c19b1d791d56039819b188915d606b80cb070e33ec20f807307be0f641f085751b160e3c6d1457582ca039401d807300da08fc031865d0ef216dc66682810eaa0e3c7e9857500ed1d56140816501ca01cc0318fe11f6620d43aa4d4d81ae032c1c3841f0fc601cc1b8807103363a841ef8f8d071e3e4a058c0b10fc60dc40b280e5007601cc03780770d36439c0cd8e8b1a8b03e40a040b181ae032c1c38261083e1f8c1b883df07b202c2666cfd7071e3fa21f1c50507c529a6065829084c31f8c1b880d500e6008c130818b1aa12606283865c84c3064c06a80cb0046005c05984cf07be0f6405882610f4a41c2130c07300da08fc66683e28163032c00b80b103260594072803b01aa01cc038806f00c6008c12c826103163d947a78f551ec23d4c78a83230d7203e43b5869c8fc70dc4036807301aa008c0c58d448ed7024c0f084d88c53197c18b45a5802e009413182068abb17bc156437180e601b41b886290ed629a42d2807100de01b41f789811c3a37d472a81b31a6e38e42dd855d0fc534de29f827301d221241bd800d0026332a4c0c06d0046005c1c489811bd1340e2688429055929a63b5862900e601b44638e408b4b16946f143e38a0e19741f18a6899df1644446c387111923966fa83891bf91f7e20980b28ed71f7c1c7876b0c5201cc6ae80730b4a3c1a46bc2af0d65208612780aa8fbf01cc314876b1f82169477f476b8c5201cc6ae862907160e343b581771e011dae314838b071a34dc78044dd89ba16a436146298c520e1c013801701ae032c465841e8c532084011801711ae0dc431487df071a1daa3f5c28101411dae3ef83c907de01c40378ee71da20f5c1ef81b31e1639ec04a83270072037c3f5837b178e1daa3f5c0df012a01c47738063004a1cac89686a9225e124c13c824504823bba3efc06d07920fbc06a807100c6008c6ed83d71bca0c9c6f4853f0d7e1cac90f83b5090a12548388dd88fbb08b47f747c18bc6119a314c8210c52239406a80cb0046005c20980b303161f02314c38700e620841b884d501ae032c037841f07ba0f5c4728ecd1e0606cc1f58629088a0e14237807300de3b340368de309aa119c0b186150fba1f7c26b87ea8c5301cc06b80cb083e23941ef8e7500de0f74013801706d233bc3148cdd18ee1eac3e04cef80da01cc6f1808f00de)) (q (ReplayFast.packedGroup 6 0x18c45e44fff918619e415085cf0b92219a60ac42318293fee4f6856513952e7e3198631173d0ad614a860305693fe625d84b517813fc65e0842317511f5603187d4974312cc5d04a9b8bfe180c3008a9a91871e8c4614d9d9b3a0f927f6d0750ea63fea463c5f90b22231a7f2c32f07813f7682782a29fab17fc6284fd38842174c7e94a598b2229626ccc5971b313f4e6d882ac979318bc3198bc89dff18cc77f4ecd8cfa3b32667cccf0b86173c6284fd1a0021e6c2e886f88c5717243154d739ae6189a7e7c4c510cd3f262c8832a9f8307fc4c54faf8c3614642fa4fa183fe26427c9cbdb03a22cea7c7c4bf09722f027c6c567136d333e43385330b92333a7b0c62503f635ca7afc59114ad2e4e2ff860117253d5628a8203091d3d4e5958f4f839a3d16237893c9e7f072c4b74f3b823e24e26c4c2951b11035e07480d6970b12fc2628b849e7307445e845078b22141a78bc5870b0a2dd278ac4b9097e2e6a789c5871e2522562c28895190d3c4e76290ab0c093c468118c868e63168c398484b824e212a786c6791fe13c2602f83688a8316242a04f058c02219a302c59f0c0a19a277fc4231809216614a911910b12dfe25a84c109762dfa77ec1231b1d3be62f385f10aa93bde61484429de700741104ef187820cec2fa4ee583f60d046594edb8a6e1e6c64b48bd8656123c1af88bc9daf0bec82d4ed5897e2c4a769c1d1163925b60e5896c980318746004ed183fe37f66fe8ff29d9b182c2074ca58b3a3292649c1270986363a348c1d11755191e02b80b88c8307fc295c29505410f561a485870a8214cc64986470d220f54126852a8a6b14d43208ec4946b161451a45078066007c2834ec58a1e167c2be4b8d8b82291607a829087a7191c1e94a37948a16342c58a36948b29142c78b8c946b16242c38a348a0f0cf419785069d73130c25f84c516e53ab602b80b29d4713145bc4e9b83a22ea274cc28504cd325e2b08c969d2b161c64cc5430a8219e43308c989d27161c4334e8f80ae03bc0594e7f8b0e16145c74de3824e31ec6f14e6183f60a825c4cb0f03a22e2272fc3f51b420f0272ac3f50781392637f86790cc2150c2e68440919f233c2204b87961a07445c34e3f83a22f3271dc1d1170938e60938d8e9aff161c6bf4d8f98f6363a712c1271161385e19a83fd078138162c285369bfb0a546984df18a2218642fa4de18c6e37826f3c5651411376e0e88dda9bc735cc3124de18c2a17d26edc1cb12d5375e5988dcf83a22f3a6ddc1d117ad36de33f8982995719f4655489b80c6226a435c06310d536d607980849b63046c15148518b0a21426d7c607060219aa6d5c635183136a6250905f0f3936969018da1867a0cbc1a74d9d880e480a6ccc35714ad364e0db90a09b1f18946c6c79b20ba19b464c4d899a62189a457c5370a661e6c82188af0c41360e2888d829b0f11ec0984a5394a611026c1c60d0aa935fe287857e9ae735cc3cd4d7d886617d26b5c5ef08cd35862198157143d35762f781570231356e21981189aaf017c1064d4583a22e9a69bc585164d29662fb8a589a5b007c10647b78f6e1892680c50f0b3e16023e1c7c31fe533ee6ad8ff299df0d7c10282ea99b33bd477e86671df133463868ccfa0860a8a65fc5ff10b915fe318857e8d630bfc3584cbd8c5e14dc3cd879c9977073449c4cb388863084153488f80c6223a655c60b07712b7e56f859f15c9324e318858519253266467843e917f18d445f4c938a1a15fa5e2c62f0bfe219a4f1c9e30c4d0ede1f683b68673115c19c4229835a08a2445c65111152bbe0478cba94d301a457747b983661ee2186c27b061914ae2c2852a9043010c41041af835e32ca532c5fb192526061f88bc48da309ec36846cf81d21b3a366c1b50d991b1613e86c48d7f01ac35f437183760dc211fc1bb047d2396180869e8bc30704391418d80ce0632249c0df0925157e0488639012a33448198ccf012632fc8d98cbd14ca33642f485e10abd232631c818f0062429406c92030372022a446c67f193121ee0268caa8fdf151434347df8122024c444455f8a8a157c26647af88a215523d6c02f003608323d3d209000200343d747798be2156a2b6c1630ad91dae0738686830b091c0c246878fde1a1a3aac405038219cc27d46d989e21d6234bc05b026914ae1a4852a8c53186c28885548b7f0d241a389c88b4b05bc25540eb81d61eb209bc1bb026d15d628c80348a0b17fc83d866887c72f94121437187fe129427d40b18c321552031c06301620dc4282838d0aea01bc1f1457587160e3403787551e7d1416031837100de01b42828063016201b4037875511c914160cd8dbe87c7066c747426189a20ab2031c0630aea0ba4031846d19420dc2125c6691fee189206bc1dd1995018e058837104c2018c06b824a87bb1a5c313424b8336057407c807100da1d546e98dc5012a0fa4125888d1b91092e1c383dd00da01c43aa8dc500e6375c2dd84130a7e156443d88c881af0e1c06b8062847f129483840d787ae0f72031c26106e202c41c380d7019601b41258063047e107c1ec8a69070e035c065841f07b201b41c4819b1bad09662ee85d708cd08fe0ae823f0a06096403683d907c60fbc0cd8dd487c701b41f1819b1b910f8e07c807100da066c6e287df1ba9096606b80270781) (q (ReplayFast.packedGroup 6 0x2d2a8d3c69b00ed46961ed836aa3430f7c40e4f118b0a3c428cec5b10e0d465e27b878aa32b049c5d4518f8bf217ec389518d873621ea8c5c297045a0bda7f7cf891e6e0abc7de422b85fa3fbc18e822b1d3146262619020894718d4803433b8676128c9015185823631528bfc137070945ee2d6861322f30dfc2aa51778b32123a879d0f3006945d630a84f9077137de032806700d637da8b9c44f196d459e8b386b8a2e3195c32d826aa2df42e4197808a9fd7165c1954fe187b2015405c4e9783363a5a7dccfb90a7e3dfa3f7c3f10fdd343e01f83230796343c334c0df00f5106626b8ff50ea610643344f97898614da7cacf911f2a3f842a28fea9f2345bc7c8853b1f2d45be29f853d1fc530ae0c9819b1855213e093884e9d2f064c74b516d98ba036a8b5c03d00f10b161138223058a419a5f2cbe50481459e8f3828686eb0c9c1f48374a2cb00e403c516387ea3f928afc29905e53b060dd818a9bb33b040b18dd8a2bb41341795093806600c4849479581e61e528acc599069d455e0f78220a2ab013c099515381ea0e6c04245698a7a331c36f85d50ad125c64248375001b003400986dc8e631cc459681cd127d1cc60e881cb12e1169e29d837b0e62169a15cc06700d20ae28a7c4c709ca0eca7e8c4c90db114a67e885c50a513f467e88620841f017c107514d8a2e0e042ad4f2f8bde0ecc1d4833d20293a46797824d1d21452e8a882f2a28f017c5e5476b84e61daa8a2cbdf0b162e528a1c32707d201ac04a81ab0d6e46dc0c09139076a060c8cf51418646012c29743ab80ca0eaa89fc09b012e09943f8513d8366333289dc0f300da07041e3513787d20c9c1b943bf81de0fd41ec80b3003e0efa89ac4bb1b1d44ce14b8fd4a2570bf48925129824e311a893c2952205449614b82f2a24705f43575121885e13c42334fd38986110a298d05d0c6a0a5c298853709623f4a337c66f0c41447e2a88222861b06b41864d4d82be3532840c5852101231e31b88c69e2b130c78a4cef8b3633ba643c585190d280e2cb8a029043038c4104239898e08e27aac5991ea9414631790508277019c09d41058c660412371c2830dc543f603390fca23b1b6c3508077000a085a69ac0911a69446e20983c0a22f164488ad05b0951444e09384a0a22301741b25105852e440e08f8c508b6316c406d44eb89d61e2a880c053010d43fe04b809d07c943de04c809d075143d60ab82d8a1e7428c85550f18be623aa877c3830b5e02c22f2c5e50bce0462875c51306aa0d3a874c32b091e144c1b24eff896a3bfa871cb010b3e2c0a870c5f10bc60b5a86fc54f0be9245617f8914a1af186c2ad50afa15e2cea818c5150e99377630e90309a0f090c13646f5845a22fa163c2c70be908e6271875884231bd46838ddc824308e40908210a1a70a5c86650d188ea0ba2828c6350c622bd2216c355085a0ab27e1c5c920a11d9611587649afb18646be4fb79f6e3f0c3338fc6979702745e550c58c724312866c2ff05e5432e16a900105d128562b28a14a18b428c647c42f191d429e0b983ac8a0f141c1e05037819a40da067d0a7019e170285fc0cf214d08de02f834e824342ec0908249046d06de0db810f02b520c6017883097970cbc01a4b6f97722f845b78b990c5a2f2a85cd205011542de16a817105b942c611190648eaf181c3ab50af95ee0bf454f50a7a14e170284ec61b214617d2848d091213942b658d82ff159d42ae30e8d7c95372a6c43350a38536428a05ac05901690af615e85f4a153116c22785f4819f033c2d950a787f6107a851c29d006942861fc841ea07f17fc81f424b8bfe092a37dc4bb230e161c37d509f8b8e10f284ecaad060629b256fcadf15c118b62c3862c8eab1874219829d0be91bae3aa84fb037e1baa832c61d20c9426e8c38ad09443288424142f185fe0bc284ac2fd1259424e14f83328f4f01ac3d3509186020bfc52d508f82b2287a086c10b021a17d280ed01d05190cfe218833ea11b0a5c14a8a54a097412c6d744e989d20564233508b886a0f02844c423096a40b253bc56714ed421e17482d8a10314342be507b8c36155a839c62f0c622eda830c34920c141be273888ca0d30b84146502da05a41d2830c347168d3fb61a48347167d2a5e56d8bc5152d18ae31884b71fd914a631585288aeb18642fa85170ae91ede2ff87b6949316342c28a48a0bf19fc1dc4fff83fe3ffa82dc67f0b5a22343bb85c0889319fc22450558ac2280242cc60310b10f5631883d4a0a70b84253499383fe264a38dc05b0e35413e16f828c87ab0ebc1ea44198b8e1062825d04f0a553c463188f10978718cc3188bc2946f0074017813284d301cc13443d1875e0f4251aca35146d411602a813298530a5461445418c62150281fc6251fee19aa81bc0d9083d40d61ff83c2a06310c42fa502d8ea6126a812c34320a6465a5c0c6330c622e02811c4d505f632aa80ec48105c130a60918c2908a5406e1a8834ea03318bc3188be0a02b0ffc1e0500f8246114a194c5110651402e24d84d507712dfe2c887a08e9b164424744b396fe12ca316c423075e0d0c21e83d10c5a1d32801c4d5111928f68208624946728cc2c78587147928ce5bc8589146540060a986ea897b007401983648967400425e84b316e140065b984b7173530062fc8c009793) (ReplayFast.packedGroup 6 0x604341828d05be029443f81cb0fc9029600c8029025a00ac11180a4820716ec7c540a5812e0264691887905b5028e05180210c52144486b80a50b7618a2052c0a50c36025c014809b013216447af8b7f0b5a07ec608826b0c9e192409d828d20da0b7c15d8c01088a040a09dc0d1062a025c43288f5110a0bfc35881951b99040e3ed8d26814b41dc7af402181460294081813b186a17e406980d10042032400c808522da366466b85590c1a184c42288f110ca406445483b50b222dfc2dc82990b0e046c148825b0cba12c4810413b81a6034401080c9062245b466b84a90c1a211417188851c8623d2081c0a30902034c35e86830d8e182c08185b30276360a363c09701320a3417081771a5512060648019010a436c24086bd85c60344188802b044a2114442886511d20bf47dc46ad9aa63aca16dcd510d590296052822f81a20c42053cdc7014e370c1238dc8814f09241268e10814b028c04e8097011a026c04c86bd014a1f1c42288f1110a05a443286cb05fa381c7168dcd1c9a38dc6f9822f045a08c407183e9064e06ac07f9143014e4302052c0a30d7a00ac05286c7044a21fc42686cb0a7e0b6c70d40a5814a1bf4655850303a2215237ec0a301a61b1c2d986830b22170209dc0d30b6600ac112813b1c3d029605186bd0d7e1b2c05286c78b221b1a052c0a50276238a365c09b013238c47258e08827714fc09d46c78a2218342ad90830f411afe23d90528d7b0604442884510ca0bf401080d101a603248b686bd11d20b8c7dc46bd8192006486d802101a2034c8b685110ab6184c0ba83b48b4f179c3bc43b5908a034418c81690dfa21921b3ce670a4639ca0c0c0c90032021424090da8147060405141d99cb622ca0c0c0c9003205ce1d28084814706040b980a31ba220640ec882285b7026c04c8e1505da37fa0ecc53b0a7e197c15480970032026c0158099094e088c1068e0d1c2a37fc6e28e2703be09340ec8e1b061a0b6c36841d98cbe0b043398ded06ce388a0c0c0a31032028c6e8853f01a200ac18a8223104e1fe47238e1a82e7028c6e88173027614fc474818101a616ca09dc0d30b6600ac112809d1c42026c09d41738056089404e809b02e60764710813b8276389c29d88e283b314fc47481818a7e02740168019013611dc236889906d20e247178e531cae09e41f483270af2169a0b9c1730a7e20620b9c02b044a05cc474802d003211dc236889906d20e2470e4173805608940b981691bd905ce01582250cbe0d9c71186730136385404c8dff1c360bb413d81ab01fe027471083e9012e3714035808d02e606041c386bd226d060601680190302158c1c488dd03b238720c0c89d107611ec23687d7185222420b9c09d1c420c9c1f480991bfe00b400c81870d8e1b2c896818102e50d9e04c8dff03560274710832707d200b400c849509c21d843af912d243e05ce1b983b5070e0e241e483671c39040e30a802b044a034418b80a51086238c47988610a7e0c0c70d40a582d200ac11280d3013616cc0528103027614fc42088ed0606216a09dce150af2389a081ce2d0af23942052c02b044a02747268df91c423e4415788408147383c05180d10629028e7078dd100d6027404b808d005a006404d80991046377c876886902e604ec40d80a51bd636fc6f78dfb1bf212541f7832701460ed41e483cb1bea0e7c1b340a384f60bb439d87390302470c36486b7035e028c00786d0814b377c876886902e606c429c806b013a025c046809b014a39746ea8e3507d209ec08186bda25a03848974103813a397419383e906f5029629c809d005a006404d809907de02947058e3305da09ec081837b06f20c841c38e5303b311b41b441038132027470580ff013638cc04b8dd30e561cbc89c9027151a1f8c70981d902ba1af2052c539012e026435f872b21b2040c0528dc105da03fc0d741038d7e1cbc2d0902707de06c404d80991c0203fc24a86e702060c0c27040a58a721afc89683ef036201ac046809904f6029489780e31c0631741ddc5bb0ab105ce29c809d012e023404d80991b9a39347038e2d027637cc0528e4e8277140c04e80d3005a42e406880c9013205cc27d84cb08ee107a052c1ab01fe0c9c1f484950f721afc1dd872b0e5e436490f9027035e0ed48ad822f04620294053813aa1db183443e4ddf8c1a21f416f8ddf104e1fe4723c2ff0ffd377e04b8dcd005200640cd812d1bbd390e1808e3c9c1f383c2544e29a2a24492707ce0f094e23c404e809b1c56390c2d685791c8d040e04d80991c0238d435f8103035d383e2d6802b21da15626e3cdc71c1e093c7144e4b85da392a6e8c0991c12025c0ca8dd09cb730744604e59885e0a2a70fce5b0a7a387a6c1c09b1c62027472c8e5b0af223c46c188e2917b165c45e51cd806600c414f51cb8b2e0d3a2aec4d106b6157450151c98c62161c26285369d8312fc2618ac8886b00c421a88291d820e120f1c63703c52b4e25c84bf15a503b625f84b9163d02ce13680ed01651ca62788728a05f095481751a9a352124a8e3c1e7223d14a62c58528a38b0b8c6b843db87b620723b1c05f0ec60da27e0cfc113fd47060cd8c40a37b066c61d51bb8336309a128c5f900a208340f482090caa194443d825104d546de0938960a36b0c2489b51ad83ba09cc10b51ab824e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e147801b0d5205742fc87ad01ee00bc5f986fd0552052c5f585bb1836307c0d2813f0d8242d439c875f04462fdc29e8cc68ebf176c2eb91788e73006c0228c1b0bf21eb45f980310bf60da4605852313a11b1e3638be28dfb17dc1718c028d53436c39d440f82ca01e20a8c5d70bbe17dc16a82e9029e0b72055c1271395011602280ab02a20e1c2ed85d70bbe19542ca85bb0aaa103c6ca8d8b071a302c251879510f605bc25882d8881f176c05585d70b7615540228151070e17e432a85f70bf60a3c2ca88a106c641dc20383df0826103c17484b10d4e026c90e814f070e175c2ef85f70bf6177416e877714411a9e2fc86550bf609b435e8f0889632fd45ee826c881f359c6b8838d180505462fb82e30e0a359c6b1838d20ee300a055c045070e176c2eb85f70b7602ac1718d63231e404c00e84b0815701141c386fd0156008435a85bb02a201cc02283870bb6175c32a828f0b2a09142078c0b0e76463c809815300be44543538556881f02ac01086b503420aa40a88045070e0564365840f0d520512055c045070e19542ca8d95231e19f400e805f1a0d01162fb804500ea01941c5838f1b461c14154873905d205c40bb80ab190203e40c6819b204e313c12a825d1a7633f4395809303be45046d64739808a09461c78d70808b0e1c2ed85d70bbe19541478595008a306c38285bb04a221ec04481510aaa09b45fa84a302de0b62022c5f7071201141718d6702a2300a022c389070e176c2eb85df0caa16540228c0f0f2a16ec308825110f605bc2aa82d917ea09b2022c2a9004205442dd86b50e721cec0a780448e7717dc1748c028e73307c2fc825504ba2fec5f985230e56304c2bc8a0a8e570f6470b47058bee471237ec67d10f6097412a8d2f19da302c04985bb1b2e09f422c8451081e36441f986d28d7b00cc00f888a881f17e42ed85d70c9617dc2fd8ca308a216ec8098363231e19f420785570826007402f805d0906088435e8c568d9717dc0ae816305d2326a354d0270d4205441c386cb0d52097433e8ced007a039403b46cba04e1a8415bc0df056d1aa606880730bf2176c2eb86550bee17ec1478595048a31048098363231e16ec88a85570826017c24186a78d4e09b2022c15d034205440558145008a313c1c78be281572fac1c78cb0808b01141c385f90bf6091435d86a90d8e02ac1a18be88d8f1aec3548245079202ae07080aa8d4f455c15481a102ba1af423a875b07921b1c8c7805d17ce308c3538c568d8f31046058ca30d4f124c35381448d7b114408d817b057e066c6178be318a6309c6258c3d07e60a0c33388250da505461c3828f0b2a195443d825104da021400f80190112176c2eb85bb0d6a1e340a8855722ae1a96042801b009e21ec2eb85df09460b5c5748c2b18d919f602c918e8c67049c5a74629922a245a1f0c0ef07c24282309c6290c2518ae17f830114a918a60e681cb1379184e48381d111f9060627d818101b518460bc87948bb311ec17045b9822a062a2bec22305b915065438ad105fa2c72268c611209d128e078817901110f4e07880530109083e1b48033041d02a626184c516ed0086054802107a620643ff8b7f094607ec41387f903061ac21dac5870c55008601087ff103e0f4c2b28803082220141d785870a1e0ed431990750bb215f4762859d104e1c1c0e88810894714442d6888d0c261eba054c021102a02a43f883d3076a128c7ff43b5890a0ed2251c5850b1a20b2054c7ff048a20541e98485003200ac106913f050a0ed440f87f90b0a128c05482fb05fe12a441343d39016008460e83d31c722022240c127231104be2cb812e87a7130c26284bf1146104c45543b5897e12e44528413116906667af8ee516fd04ee08f8cce825f13441ad90fe8153310c010408385d20b5a010c08300421fa405481cd11a50086237808301520084459812f033204ec010841101a600b4446837c827723c40168029003200ac09d88a911a60ed443b88c0876b12ec31685b883331144010413b88f23312097c083004202a409d812e830318e406980d1013a0264853413b88a2027404c8e58825f23c446988f501a6034446084fb1166135c317809d013204bc43281831ece15cc844412f812e00a400c809b01323d5c7548199026a3bb2041c021005a00a400c802b010611dc662408388f611b4306887d01520064014812f0fb620dc1da80c901060344010809d012e023404c82e105521164228888d062a206c1e980e50276398c73b8e791ce22a840b183eb04f643f209dc0d1062a026439881951db204ec0c082ff0f990f4e04b80991a4d0ed61bf802083b309341248ee0815311cc20988a90152130425b81d881530ed44178413115223c404c823911820ebc2c380a907a615021dac41311521204478809920de08e447a88850b0e230425b886505fe0ed22dcc37f113912c61108556890300840168019005600a420b8cc4888b00e42b586690baa1a921dac635012e026c2518c3f050a07ec13242db82c23bd20c0c07502ca376209dc7d30052006404c812d023e3762010c021104604ec308887d05be1f2c0e587fe8277034468d87ff0fea04ec0c08317104e0c0438241819a3604ec04b80990c1619f480e8803071a0b6a09dc17705c1029646981d11109028e89691368043028c01088230c22) (ReplayFast.packedGroup 6 0x42ba0a1c44d0be904fe23c82e881f703ec12682471d0d03ee74082491e35030601290848157049c58d404d824e258a023d0a311d5011633f9174804b009409f85fb008a0aa437e81430bee011415482e318da46f402282a9004a1bf4147804d0ebe1aa2022c0c1004a176c2eb86550b2a16ec02284590aaa12c411385a50586300a022c045018200942eb85df051e011c1cc80fb02961aa48a986fd01560b5a0a5c5d70732177c2fb801d04420b5c1748179015705dc0558be681f701c41fb840f0732009414780fb003a088415f86a5073200dc0d08025051e1cec5f5817b02ba11d40a280550d8e1d6a07dd1530dfa0afc60140478b76030403880250bb6175c2ef86550bba0a3c2ca855517ba12c45fa8223044e025c00e81db0d52011c16b877708cd011e0bc817717d6303c6fb8bf317f62f9c023809301f2063435d84d906420c9c605814b1825030601280c117ee052468440c1818203ec012873b02a3054c37e40fb81820a3c07d816f029212ac12941498bee0542060c0c1004a17dc0a482e903ae2f8c0cd817717cd075e2fb80c1029205460bc82e88293009409f85d70bbe17ec16c86fd1876066c636814382ea4552060c0250bae177c060814305b2463437e41438bbe095404b80250bae17dc17482e302ba0b7435a81b9231a2fac5fd84ad17dd03062dd804504ba095401280c1074a21ea060c0c10bae176c2ad85f717e62fac5fd8c1f181e306c0ee81a501260fc42a286750ad2270450986dd082e075c82a40c184f20a0469f402581ca05242fb82e303be0b0415f82a905d205740a88255004a04fc022916b0d36439c86e81430f12030425781451929050e2fd8c91031a050c63141df879605242fb82e902e218cc64f827b034e039401281df0126177c2eb82e305ba01c40ae8151007a09140228cb122d61a6c34e83ab0dc215dc1f386d10402103c64485230376328c656814b07d632a2319c0e5004a17dc0a482e305d20aa40ae81a5008a334c8b543cb8bee052417182e902e205dc154815d02a20954012803d192a319c0c680e5204e1a8402280788323439c666414982a2009409f85fb032241140a4419182ba0394012815104aa34a40ef803d051e091403b869d0aee08041e5819107be358a1e5c81d1ac606462918d7082a300942fd815102ba04c40a4c1490ec1054602285950caa00940fd826d027e17ec147824502a2046c09a801700ba18cc06f8c0922ca131434d819115d20654664868b19a9064626280df011e01942dd819107961a2c6d68db91b0a0fd40ca8283034e487466a868f03760fcc6d9468b8bf217dc2fd8523141a363c4f54191811e35dc6cb81a7050606543478cc907e606446c846338bf217dc2fd8c41189e148c4f58c93141905460228065027e054461185bb01be4594642869b011e065462d8ae918e2069c141868f106a0fcc63c823f18f9054602285f7237a0b8c05586550c6616ec2ed85d70b2a0e642aa84b102a206e461546338b7601142ca8655004a07ec136809b0bb6175c2fd828f0d6a155425886330816201c90e46338bb6175c2aa85fb0cea18cc6dc8da30a8a34721e2c40107810ede2fb82e91ac50e4e1e09015078a03640c583b2815717ec055414b80b217e42fd814a804b0394012432380ba04d20a5c32f2349050e02a8134804b050c02285bb0bb6175c2ca80250a72155c2aa807107ee103c1cc814a84a746f43b0414b8342052c86181e721061ed41548159006e016c36580790d36439c191814504a6328a191cc4f03363202129d1df0d36439c0a291bb18ad052e0d08cfd19da052c8ab82a902b232340b181452166477a0a5ccff0bf219542fd826d19be09f43958cf5064615e45b28b5106920eda012c0450b760194012807117ba088c5fa8cfd19fe00cc0ed8cdf02961e34678853b13a5052e2dd8cff04fa024c1228411081639542078cf5034215e41f6917c804b050c02285bb0296430c12986bd0d160e4c01280170f691a2e3c686751b2a1c146dc8d1d1a76368c154832107e21b142a286e88ceb1ce44e943938b7601140a1814b04a6430c35e8065048a105c208840b0782103c0d083931b2a36e46278dad1a3a00fc1e583ed0fd50e4e1c983990e710e4e2fd89ed142228044f089b10c621bea0a5c5f90bf633f467f8cdb19da14f450489d313da10441a489e0828701142dd85f90bb6175c2fd814b06c60e4c2aa81430446355c67f8cf119b60a043f741438bf217ec00e814289270a0490c440f8bf219541478595242a487404b8bfc829701142ca8245079210441ef86a704a630bc01c84930d56458403d413f8bee04fc33a813f0bf6052c0ae81308297052c09f81070bf21eb467381091986039464d80f70e021eba09fc14b0bee04fc17487610bf21eb467381498bee0ba40228d7102ca17e448488ff0a460e7c6b1413f829601d42fc87ad01ee17dc0ae8779034205240bd82e305521a2c62f8c8d007604fc07290270d420114207468b805e1de42ef85dd029204640dc85d70bee052c03a817b05c60b741118539055206ec0ae80f70b760114345869b01ca45aa345c1a121ce1a2c09f8cb5193e1b8c65647af808a45aa3bcc0230052175c2ee86b50922053423347618bee0ba4636414b851e006c354814b00361d7e23c80848e731ce429e853f1b4d1ce6690853b1a29)) (q (ReplayFast.packedGroup 6 0x58c1c6807e83b700bc110400783b600bc11081db03e239f4141800683e30fec0ed8023005200bc00080db048639ac13d8e7104461bec36541dd8a92437a0edce69004606861408e7d00020fec355417388022c820a7c1b507560b0473840c78cbe069415480c91cda00040b18e6f057e39c43af80c6818b0a7408982c6800b01b400080f1096216c418b4001800239b40028dbd074a1aa2000ce7b000a36f40008e69034209cc074814f070e0e6c1d08e751ce614fc19089710e8603120a7c0011cd209cc73d80051b7a068406c80cd20ee022404282131ce60d9c0ae801f1cce07747e489d1071239d40b7900d1cc614e436382168013409c0a040059cf603940b980011cd206840028e750a7e0e344b8827f1ce2053c00490b300fd00160008e6903b639e40b981a103e239dc04a8005029e39c4534916903e6116473141f384fe0abc10a800f21f5053e0de81631cc500160f88e77012a000473481db1cf205cc0d087791cfa07cc8ef86b900ee39cc7338005202614e436e8ccb04f2053a0f9c0011cd201a40d0869b03e62bc20f8c39903e107ce139817e83e30cd40008e6901b230946118a61205614e40f88e73007e0e3c03d869b21ba30c47359033085e0f8a0f8c3d71c2d05ce06c80bf03b639e41f783eb1cea39dc19a8173070e0e3c73983d7223640da0b9c0bf03b639e41f78e7502e61a6c1f58e77066a01ec01b803f073239cc1eb88cb206d076e0008e69034206fc0e08e630ada39c2062c0c5000239a429f83ef043639e40df81c11cc60abc7384173a1ba03140008e6902e614e461882171cd6076c1214173a1ce02fc0008e69034207c473881731cf206fc2b68e6283e306f40dc8e63154205020b9c3eb1cee05161cc8a60801306840de81b90012398a07fc0e70d71000600080ff1b7a1a940a240ff8002309461180ff03e639f473782c3044e153c8b940ff81fe00040728065037e39e40de8e71034201dc351916121f205cc110915703ce39ac73381850d7639b41f985bb1cf905ce352800081ff000406a80d1184a308c01e803f1cce39cc0f382230442186c1668155066500063958000800f18a473840019cc636f40728163000239f400381e71cce00f403b869b21ce0cec0d080fe80132a848ad40019b7a058c07281a1092607c40048001000600f487e8e6704ee09f40a7ce6d236239aa004c16303e203940d0814f00ee00245f6414f83e601940d080e503e21c4484b8e65050606e473841458442033400e817281ff456c0dc8aa0800f088c73d911f1cea088415485390342033400381451b7a0e3407f8e7907de1a94731873906f103fe0df81c101fe398a0a2ce7b21b605b4028832906ce2422003c221029e398c73d82a9044614e40d081450d86409c39986a10a4636f41c6807d000e0dda207c5a10e5d07ce73d8e6f092616742078e6902c6398c1618221044e07cc22c80b0881f0a040d081631cc60394207838d090f116473a41f1855208840f982270b3a07c4058433b9cf603fe07f8e7d1b7a039473881a101b201946128c23090e0aa48418e67007a089c110915700ee14e42a785511cd645848338e750d761fdc1f78e77067639e2243cdbd01ca06842438e670da700f43748076890f03fc73e8dbd01ca39c48e38e75071a1e4403f8e790d3606ec87386f11cc907be6de8e71063609d407290831cce459c1228247047639aa07fcdbd01ca03fc73281bb03de39e41f984870552420c73386d30ccf455c0498e6a890f39c473c866707e6167407281a1221e168c3718539090e2f7441286d31ccd031e072831b018e0c2a3c8c0e503420e341f787a7050609d473e817f8b7639b207fc1ef034236f404880ff1cea14ec1f888f681ff04e40be81c3184a308c0ef80ff03de36f40bf83ed1cee1e4419a81a101aa00846de8c251846420c1548bf11ce6017c8098bcb2146152c855417f81fe02440d0817e83df36f405e827d050609dc7358e711cda07bc0de81b91cc639940b191b10f23399c01e87110f130aa4110477980ca0a0429e86dd0d1e00148d3477780e6008406d476184e203d4736463380421d7c73887610c6639aa3afc27505061d7a3b0c27104fa1d7e7368e7d01ea0fec8fe473ba2ae39aa39cc72f204e0512395c6111cdd1c161c3838f06fa0cb4739421d85da061a005c00900160872380c4931cf91bf673182cf1ce11bee37d80f31b791bee2a88e751cf6037401e838d00f61a8c07a90f91cda09c412382888dd342cc8ec46e182ba058c0ad8e628db70e3473d46cb9cde46bc73346c780da1b6c813814522b60abc5508e7101322652362c00f042d069e0d382750d1d1af60c58e648d77024c13d912e8d5709cc13c8e6d242e39aa199c33315311aa62518e6e8d4f14fc73d41f1984630940f981f1028512b61f784ad1cf11a961618e6e8d173bcc0424675a106399a319d1570c530afc7374577812633ca2b4c8e71cc9148e0bc8e6e89b30f5c8b144b1804239ea256c3e91cee027489d44ab894a40ca249c3f107e639d4230c4511cf1117613980690dba42640ed81e1048a0904735440f8a7a124c000800b0f210f2e0b88e6e8757068c732832782e206da12ec54506420fc41bd425593f24492129ce9718b1080658a82ff1595050e22b814283bf1174230906683af063484a893e831b18a448e414ba122) (ReplayFast.packedGroup 6 0x53c0d98e6280171cac6de8021001614e405d8e69020a2f740d58e67007a051c73a853b071a39f403d84010d3600bc73b40bb80160084000853d0a7e39f41348e748017002c40b800b00e601c41dd400b801639f40108001017639a40ef80da8177061c010872b1b7a00048fe83e7070639d41fa83f90c6639dc73c817f2106399c05d81e082ff1cac6de8095071a05fc072868c830f00840c38e69020a2f7473381ab03c2051c73a41e5a0ce088a0f0c72b1b7a0e3401e83e70fd9061e0058e7d0e5636f4000828103be487473581871862437434d81e11cea0fc40ed41e18e5636f4382872b1b7a01ec01f90111ce5077e14080210e5636f400083e70356076c35a8e7483b70e3434341ab8e56061a005c0210002002a0bfc1b3036a1bf20a3cc25184611341628e6e820b000490340c782e2056c227845b057902ee03a8186805f431c89b400b81ea2622003cdbd0016001c0bf400b89620004248800a800f01c40038e68801736f473683e70002036c0038e69001639c408280c710a60aa418d8dbd01860f9c0008c25184613ec017861d085e39948ec90670d8202ec1838216820b36f40b181ee805f3094611802e801736f4003800b1cd100be1b88e7707d239d42a881df0445002e00086730c520c62003c6b311ae0aa42f08e70800b00c40a38e750356399400283e707de0fa473c8e77094a480a002c0051cf2002c0828e63004600a400083f901b606940798dbd02c6001473c81ab1cca051c73a81051cc6001c07b8a9d0f4e02541c58e771ce61294804400b804600a400080dd078d001601780051cd21e240028e69020a398c0d9800701ee002c87d8093236639aa005c02f03b614e41114005820a398c00282af03c239c2002c1471cea001473e8545020a398c0d9800701ee076c00590fa83c306ac73282a911cd00160f281e11cda084c0828e630366001c07b8a9d21f6058c15482af1b7a001473841e5805e024c10b400d8a8a00320f0c0e9020a398c0d981471cea001c0d7c6a7001b2124006837a835706ac01180290002199410d83fb1cf906ae10d8e7d07f639b407481051cc606ac003809100ce07c435b85a9035e39a40f282af1ce20aa410d8e7d00021c8c73c8317020a398c0d580310cbe1384242849503c107c60828e63035e39a40f282af1ce20aa410d8e7d028e39d400083ef0e4639e20f2ce6d035e39a40a38e75020a398c0f28e7103e212b43598dbc83e339b407481f083cb03a40d78e69020a398c0f281051cc6008c014800107ce036c07988d71b79086e0a38e75035e39a42a281051cc60004114821b04ba076a10dc1051cc606bc734821b055e39c40a38e7507e206ac003809100ce1c242d182290a8a00042d5421b828e086c73a4229828e39d41f881af1cd215140828e630356024400380f7055243ec0edc1471cea041473180f7004600a400080dd01b60fe41fa8e790f7239da0d7c17d035e041401781db044906be01781af0c5208820d7c1af1cf5086e1f881f1820a398c04881ab01ee001c87d41af82fa051c73a81051cc6008c0148001035e084c10d83e701b607c407a80f30d3639b46de90e70de2058c15481ee843704140a3817d035e084c73181ab0122019c0038233204e086c37341af8bca3be42aa85ef0231051e0828e6304520a0c73480290002051c35a8e6c828f03a413f81af0a7204147318147055e39c4154845d055702442b442838436051a13fc14705520414731802f0002124c73e8aa71cd209761578227862239c210ec5510e0106be01883f707320df20a3c3f7003606bc0a38db51b79051e10e8e6d006206bc219837d020a398c07b84511cf206cc0a3902702c603a429c81051cc6001c6128c23223a39a40f98551022a39f473283f31a6906be11390270d420e746de821d1cda0e540d78e72844f04147318227045306cc2304227820a398c07b8146843b00a400086b4843700bc3c441db853a356a0d7c7b31cf5061e0728dbc820b0414738877f1cdd053622a8e78820b043c73280f7005e053410d86c9020a101420081af1cf1041610d86c9029a084c0878e6503b639a40898111005e309461181050a721e4c73a8217035a001c07b803105da15dc0c383e9090a07869018e76820b086c364810f1cca06b407b8031005e09740828e770486407c735848504390416018814d04ba084c0878e650122001c0d681db1cd201a408881130052008c00080db044e1c248e1821b23261b2407b802f184a308c12185b31cd6197c33881e105da0c3436885f50452061c15882ab0a121624082425d821e3994018811304361b2407b802f1cf209740d7ce77035e0bb410b425da4060f0426583b2844f089c73c83eb02e639da113cc251846118c73a822707d239da113c415194e11942fa421b80620444089814d021e39940d68091000e076c7348069042608cc01480230002086c73c86f309224784736421b984a308c1f78e750f260e646604213804600a400080dd131105360878e6503b639a40118029000239f40a680dd01b60fdc1fc83f51cea39e473b84950425085e1218e6a84272f1c20786cc829b39f40878e65035a076c73480690122001c109912f225a053422c8e7504ba2604739838722021b6c6de42138222043c1f983f11cf240e473a41db8d4a076a0f9c54b0aa617d20f8c0f31b7a))) (q (q (ReplayFast.packedGroup 6 0x15de17f87b68adb119c1ca834e8aa710bc27886d90c2a0ee46f081b90b71153e2a48c768a47098c000439d8b160e74291847512b618fc23984710b0e153c6c78bac8a9f2ebc575854f16cd148e1ce858b0b0e154c2914569824e2c522a9c47b0c25153e1a180c28a9311543d487588a77324c5d8452799262d9a291cbdf0a2f324c5d6439d8cb60e72284c17d131d0e761e4846908de0e743988501885e13c47e88615095a1ea470b8466873b11b423784690b1614042ff8509073a13543ac817d0b1641643cd870b0a2e434c0e689268a2f162c65d450995ba44144b5439d8c7e0e72280cb31179e07544ba44f79596324c57543a98bce177c1d444f589ee2b5a1d4c5ed0be60f8a114c229075113a6094812b006905ce19e8172886b06948ec43bd877a10d2230c46109511386261898c834318640d040f181e21a2a1f0c50107c1048686a812089bb037c8b244cf807219a2258c619229912b6264875c835f0e940d744938c2a465a248c0ef234112262ca8d06890f101437543d5896a0f52232c4c31bc5118e2d7911a88c333ac82d445d89764092224c639191d10ae30e84e8881f12d431643ff896a30521fdc29b1f5d0fde2b38de68797137466643c780b6415a1ddc1cd03a224ea1d5c22317ba145424743a189ea1e2a1ced04120b1078e26781e286f712e40c1902c86ef17e468b4371824e3f4a107c05f041d0d9e0938b1c86bb17dc3078ef08677044414f425d8486099207dc25d01f63a12197c297054907960f282d886333c940b18e18861b180c31143078606288a163c6350532446215fc97b08de2ed215ec7bb20ba1c2c25082b183264332157cb1b09a224ca155c4bb10cd0a0e2ec82e284ff238489242698be20a7414d83511a3109862fc8cef2189053e1ff814e8453062c0c781bb0709089e113822913bd097604f80fb1e32093c793422997d2089c1a189d0844f16fc5f4421d824e047c4ae421ba13e189210bc3110771084e29985cb0a4d07c61a785131b3907be8bf8c0c83c3185422441dfa1222a7a0edcab714e244ac57e41d788ee11b41ac41af82ea322a0d5c63510cd061e1ae8260828f27d40c381470e0d068628b83810aa9051e0a38186831b0aec10f91af22de42ac19941878bfe27f20c2c45905b1051e2d6814682ff047c810414f865e480a0a6c5c313c5051e3008bbd0c02180c5458785061e22dc45d841d233900160028eaf1d3a091c755410580e20412065c42b0bfe0ab41a088948187130c0938ce1088501fe2cc82ea801f0bec81f400d898612fc5d4400b9ff22e845d440098be2178c16a4007831a075c1808303123d00160028f9b049a3dba002c24f04923db2001c3d90172007c72a400180060aa40038e690002002c3b0873a80070034731872b1b7a058c000800b01ba00140a38e6d04ea000c7388e751cf60e3403f8ae90d361c6473240078016000406581a08007000413a8e7104e239ac13b8e7d04e639a431484888003003c395800b000e39dc0a68e75001a398c6de80011cd2000c34d90e721ba106c53085390d8a0502003c00d1cc61cac1f683eb000d000e0008e69001a398c3958dbd02c6002c061800f029a39d406e8077029e000c73990130a72002488e4001818619d40068e630e5636f40b181471cda030c00580dd00021ae435190f902fe39ac0c2822682ff1a8c87c81471cda002c06e8289048a08ea061c00f0552030c734800d1cc6002c3958dbd01ea1acc73640c38552030c0068e63001603743958dbd02fe399c0b186d282ff053473a81e7043a088a0a6c00d1cc61cac1f883ef000f001c73e400f829a39a4007817f02ba39bc15f82e082ff003473181a5001e0534734817f001a398c00580dd0e5636f40329097000600f487e8e670552420a0bfc005012205fa0a6c00d1cc61cac6de8163029905fe5748e64829b003c0068e63001603743958dbd034a42f415482ab001a398c00581a501ba1cac6de80651a79051e07a800a801f002c06e872b1b7a01940068e631ce206c40a6912f22d2441c0a38e69055e05fc0078cae828f051c3958dbd030e00f433a4187828e00347318e7103621cac6de8065001603740a6800500021b8484b414f8e5636f401f814e82ff0abc10a414f801603743958dbd000a00043708076829b051c0068e631ce2053473482af0fe5053633381479ce2051c0488e65000a00040c541478552003473181b1001603743958dbd00ca44bc883800d1cc61cac6de800500021bc435e410583ce0cca017c47705d1003600580f5090e39b40068e69029a09cc1f781a9001603740d7400d800a00041e586a502b5002e0058e7507ee00043bb8e7a8017002c061800c80171cac6de800b01d200bc73482730d4e076c73d400d801a01bc0a383e9020a39da0a3c00b005e39a413980e9035d04160009108801b002c0178e6904e61cac6de80e91cc6041429c800d1cfa39ec0ed83ef000d0036005802f1cd209cc074800c820b002c0178e6904e603a40828e7d001b0fc400641059cc6002c0178e690e5636f473d853f071a13343b586d5000f001c73c40bb80ca1d12017c0710002442473b80bb005e39d205dc07100020fdc05d402f80e200040178e7907f202ee25880da805f01c473d800b0e5636f4000802101b60fec73e853b04ee1b5c0178e6e801739b40058e7a805f) (ReplayFast.packedGroup 6 0x2eaa130c7b704960bfc0e88ade804f196432486550cb6001c1ce815f0502011c013826309c6135421790f711360984288829b06b2128405581271d350d6657182d783a22ab214dc6f71fea0a6c0e88b35166e181459d429b97a62f5c3028bda84c7138c5c482a105360b5a013c15f085e196c32a8033004e00c400f851304522f2c13184488537138c26a829b0a222e4c31287991fea34e40e88b8a853710bc3aa83590451075e023865b0a9213cc0af82810c3a10bc32a86490cb233dc0eb85f10b720a6c14e8c0d04c6451c24742d799262af2132cc9316f9098e2f88659069d075e60081e480c3196c217865900c200c428983bd03ae08a2030c39d08f604c402384e30fa2196c2a484f309de057c140842f21ee1954324864f0cb2018485190c5107e300428a8119094a0994131825b0a5a0f94067c64f0cb2033a132c659065643a490a83df04b9018632d8047085e006c1028229202a0d7c7f5404782be1874217865b21ee192432c8759070a1ea450f8073066a011c030847704ca31da030c047079601840af42a199262c1a030c42f0cb60e143ac87a9143e0cd403990f70c921964030826598021e8410290a280c310bc32d83850eb21ea450f83fd066a187432c837d18fe15b417490e0808f0f2c217865b070a057c3ac87a9143e0cd403990f700c2011c169801d04ca0dfc111426580c2057c30e864f085e196c3ac87a9070a287c1e5828d05ae0a4c0be8281073a385c20982650b0a0a846dd82b18b421e6c82e870b0546172c1588a18854316144e1426589ee099433385691faa2cc2132cdcf1e7205e665f90d280c30f2c217865b070a057c3ac87a9143e0cd4039817d0502187487b8e17094611ec23c8c7f00c2097c14990a3015e0ea40bc82650b0a07ec15086790f4616845f08af30d622cda12fc6550c9207cc16e417982be10bc32d87590f52128c030817718fe287c1c2828102fa43dc32a864f0cb2148a030c42f02be1954324865b094631fc1fd87590f5205dc0bc8a1f070a385c1fe833500e643dc12f825b00c24852284cc9313d5128e0af842f0cb61d643d48a1f070a385c324839d05020ff419a807302fa187487b86550c9e1964098802f18ee14241fd852304be096c90a84a300c3062401a83d700c1148e70b833500e617042a383d707b21844862806103f60af450786b1137d1426174858508e626cc86484a10dee4544892910b0e620bfc0e68632890b256c5c78d8f16e90f2e0af865b0eb20a048d1433986ce416405542bd935e16144d942b395da41645754281885e196c32a864f09e21ca436c8553070a10043d48ca7143e104419c415f8cb6193c0af84f10a461b620afc39d0c7e0acc284815f05fa0bfc2a081271b1e077c23d84730e61057e1228007073a0acc14b85090626196c2a4848502be13f411c87a509c611cc23a817d05ca04c489285011e6a3eec77a870d009a06941e5819b0e3a02fc758905905020f6453e415f8a120e74159815f0d22181c54185bf03962ea423d895882bf142431f815f0e6211ec09381d11b1e2f6a0afc509073a0acc32d81d102bd0a06385871f0cf61efc386869320861d5c81e8daf05460c7466682810f2d057e14b863f090a199415e84d503521d640be912b0e1a19ec82186930f7e0a8c3ab8daf02be0fcc1e54665824e072c6c7891908f62a42303c1d10a1116fe30383030cb61edc31284d50f361d6438591228a130e74159863f085e196c2df85091c72298a2dfc5bf0cca29b4307864f20d119961ce82b30cea19ac2398b3b21221992335c65b0cea1d640be839d0b7e0acc18985490e620c0c30386af0cf61efc335859d02620b84280867119b119d61ce85bf02620acc189865b0a92138c17087310606140477a8671824e24ca334c31305ca24f459d90910a01199e5998585167118ce69b8b288b7f0e74159829708f618cc59d8a6d0156424433284d50b7d19961ce80ab14da0a5c32d875902fa33448af4633873a0acc32d842f0a1218a66498a628a13180c3128c4d0f361e641b3870b1fea0c0c35785090d3d0ace32d85490c7e0acc5578a4d154a181c093862908f6363c5564629852a247c8818aad08e6073455442b38c7e0acc31f862908f617640938d8f03a22b8a316cad119262bda314c1cb0bcb074449242b3862611cc23a82e50566294452d85e11b1d0ace09882950bc23b2c77a82b30602314457b45e1824e047c49145d983a22b2215ec299057a23922e5c127159916fe7ee869e8b5310bc5c884f10e5216a42a945ab83e60b622d0c62720b2159c5b645238c2a0ee410bc1b9042d140677a815f1e690f3e0e88ac0873b11a40f7c46f0c25021e17481e4800f10bc32d865907920e741e790eb08de001c156834f0a9207bc70b90150f81001e1ce83cf0792111c1b0865921d6196c236846b0a0219543248549000e0ba40434443877625b459440878c3a10bc87b8cf7218a428c28881e4800f0c4c17280870422001c77a819b09223ac21e7c39d0b0e168423d8473026243241e784430dfe128449481cb1555110e2c3863f0cc2110c5d381cd12bd0f3e32d86550c92193c32c8341079e148c19545a18b0e16844f7863f1c7116a6653838485630a5c15845a398420a922d0c39d0b0e0f2432d8af3176a0a5c09380c305460d041e786ff1a32190c797817d09c1)) (q (ReplayFast.packedGroup 6 0x313431f80279b1e2a92003c007046a009c026808908d2085c030c13700c2130c4998aa51636047c89940618c5e14cc8218bc500c104de58e83cf127e130c09d408988ea009a026c02708ea11a411c817d042e022409b81cb009a05e42f041378112009c23a8217000e11a411c817d0396333c261896302f2248a044c2350cb6009c234847508e208e43d484e3042e001c21783cf026e187450f8c7705d202220bfc11f236d022609887a9031216e406681b905a6154466c8089042246da09bc13106260b948488ef5236e1ea42804027804e076c0038235026e0a6c0bf402783b6001c11a80270c3a04dc0bf85fd032e0f2c5544197a11a18ac0cb819d839611bc49241978356067425086f7032e452a0edc007046a009c30e813702fe18642fe821703b62b945ea908d035611ac5b08565033a35d20edc0270c3a085c0038235026e05fc0e88aaf14de12fc31a8ada82ff085c7c9817f1656072c16b417f8c5e074455684bf052e408408f8f44826f009c30e86190bfa08d4003817f042e04dc31782170cb612fc83a915103b61a6426a875902fa2a6c0ef41db8c5e2a6c848417f804e18748468235000e085c30c81370c5e0a0209bc13715ca2eac8468635090104de1e781370c6a18b209bc4bf1535009e11a8217000e009c09b83cf042e05fc57283bd175505fe316863510963b4a09bc027042e0ac2013c027046a04dc0ed8f5303b6196c11a800706b210bc1d984d505fe11bc0bf84bf1e7d05fe31786990b9207440bf896e83b7196c21781db076501860308aac83b7001c11a84d50c5e00341ac81db05fe1a642e381d11c4a2ea20edc62f001a14cc8218060826f04dc2ff80070c5e31a209bc65b085e009c1d984d5101a13cc27790f704be092a065c2ff156611bc4904027800e10bc32d90f702fa009c26a84ef09e604dc0c58023019608a431781db0a6e1eec6a4825f8b3a097a0edc5ff042e196c25f84c3098a076c5548b13052e11bc881893683b717fc21782631d822b0423582ad144a2adc1a081db0ace225457042639a7246448694229842e08a425f84c305622eaa114c0cb046a085c00382290c5a11bc09d892c8453032c10b82290e6211bc1314229842e001c11482b188de1cc2114c635052e120434840cb846a085c7c98027026e13543d4817d046a001c10b864f019611bc1ac82290cd22cac25f8297056108a617f862f224a1c3433d90430a86067425040cb8c5e003429b853320ea1eec821915106b2018417f8fc32199018605584a0804f05f411a8217000e193c065806108d611e4013800d079e18bc158829704522b3a1e7caf717720ef631a8046804f018423c846b02fa085c0038731178a3b040bc8026830f3b042628187097e2b02158c62f20ea45448108481023e0ac4869892b08de2b3a158c93d08de0aba030c65b0f5231dc065842f08ce085c030821720a20a4c10b8235000e07bc130c261050312044f44261897e14dc3cd81d1138a41644e341898caa19242d540cb885e196c1c287a908ce385c21787a908ce0e6432d87a918ee085c217905104c206241c28467066a01cc0be8235000e43dc32c82810196375c0ed84bf152d076e56e8b2702f22f42065c21720a20ac41de80cb15ca2cb4549912b208e3fca065d08d0cb62f1482c85ff0f363144385811b03b6159c1e78ec101962b821e7c179079716fc53343bd96562b8c023839383962ea416bc46f12dd0ac610b84bf20ea14cc8a8871d03be2f143138adb14ed077e1588a5b03be4492158c2d70d5e44ac59d429b897e2f12140c8bd0a223d548a3834e84c310bc32d83850f52119c1fe807321ee195432485b9073231dc3c9825f8c9e19641de42178cb6193c27886d90c2a085a11ac65b0c9e183c11a84f10db2085e1dc8281042d0976584834315f908d6003846d08f611cc8288235008e097408f893303a2256212ec2972042009c25f81cb12b108d611a892303962a9211acec10453178464c41e5804e0bfc76041d788f641a20afc5f103c9030e2dc851b0315011e26181271831009e2618ed4800f009c23b80c3004e011c27184d502be0a0430e839d000e10bc32d90f703ae3d5411a847917122e4c312879b20ba08a45518ce5126108d6324865914ae300466e829d06a1075e0618027008e13540af8281073a001c31f8479090a16140eb4229879e15dc13241d783ae2e545868577172d033e2b78234818710440134061a346097a013c061004e011c271839d019e11ec6eb8585176a2dac57983470185033e32d80cf008e13cc27784e302be0a041ce84830fa210540c040cf80c2009c023865b09e613bc271815f0502001c21790f70caa19245c480cf07f61f4432d90f7242a036c077825d041a1eb400f83930451033e3e89215019d0186030839d008e138c26a815f050218fc1304061804e196c2a4804709e613bc26a815f050218741ce8007085e43dc32a864f0cb20a6c03085f105621edc12582fb0b3a0b7403883bda42a1702158c6670a761614158829715e90a6e30f82a103ae15dc2d48585172d075e27b858515850186023845109e613bc0af861d085e196c87b855b00e235a2013c04708a2138c26a815f050218741ce863f085e192403081d7004e098460085110576156a130c26104c6092c71c8b170b3e2c62131cc931639098613081d11926) (q (ReplayFast.packedGroup 6 0x49423681cd03bd049600380270872193c09d812502ba13440cb8aac824b053c3a88679024e1284092414f824e114a09dc13b029e06ac6108452822f063c8528d93022e00c406c837d08cd07c60dd90a4839f1c343a58452838f311c826912a833b449486981d105f62f6c5e08ff12015033e0ce80cf0086071c0e78127023e11b40efc47b1265073e0e7846d01122c4a0e7c47b011207342368932838f010c0e8847b0396241a0cec043033a074423d81c6833b2aa423d8124819f010c00380cf163e047623d81cd1269033e0e58043000e11ec030c1d112c9009e003811d00c2009c067819d18aa0e1c14b8565138226ec0c180210c9e19643fd81db0f42445c0fd825b138e0a942e086f70b3a10620cec11d0339067e30a832d09ea0df208ec027052e18d40678043000e193c25086f70ea645440e8811d1b5235d42e385fd028e12e40c1902105e6222424d849f05f613542b983b917b1047603085650c9e001c067802703a2128433c87a30dee45443a982970c6a010c62690590b8e17f40a384b90306408417988890936127c17d84d50ae60ee40e78bd480c304740e88060823b010c00380ed00c2009c067864f023a11ac0e6846f125d04766c784a10dee45443a982970c6a4084588819f0306187408e419f89421bfc330829708a633ec531406180c2067602189bc80c3009c14b80cf000e01840c1814718a101860308043000e27d2030c0cf004e128437b9151052e0bcc17d90d311121bfc3218753033a18d4021864f097240840cf809f03e211ac0ef83cd0f8a12740308baa83e32d8430a83b909aa12742b98b5e83bf033c01384a10dee454414b82f305f6434c3a98043000e193c23581df16e6099421186152015077e32d865906ae07c20cec027052e033c02180070c9e06745938b5d177612e40c184a10dee1d4c8a882f32256434c17d8a8f17a218741dc84d50936108c2358ba2833b033c021819d0c7e077c57e846b1b1e2c4a0efc027019e010c25086790f46325c50080cf004e128437b9151033a16140218007039e060c5df41cf852e434c17982fb09522f620cec027052e18d40678043000e408478a846b09722d5a09bc821221a44c2013c1370086009c0ce8aa8838f072c49241378086033c013800715a6363c564402783a204dc003804315a6033c013413783a211bc092c1cd123d033e09b811b000e196c324821d046a033c21482ad08de11ac2168361038e21ac092811f122d071e08f87d2824b10a48518a65180220fc0ef90a501b206ec1be908e823b449417b82fb0532097c24e40cf843a049c58c8217043a010c00380ed024e2c4c5888125023a08e40e784250b8e04dc531861d0c9e091442e8183023a04944368871052e18d489282f705f609ec118825f09be127437287150cc6401406787bd1a92071c18541cf884a171c0c1886d10e20a5c58c83b110ba449417b823109be071c0e786ba84730874093813714c6187410b80071622060c0218b13046a03b414b86350c9e098c3b4879b04fe0a04386870f0cf6198c2a1849f163221cc43785710d2a445c11c42998ae62c62140c183224a0bec12f84fe84ff187c19c42638e161d24892849b05f6097e26a84d707722c7211cc601162d08d6093821d046a11bc79d821d0cb6046c2378429055a0d04021800701da11ac12f85671e2208e212fc11f125d08e608f893a846b26e410ec1d1024e010c10e846f13d108a62308b4e843b0744021811f120d085e021821708de087408f8924843b07440a74217824e053c02185d8826f049c09b814f0086047c2f28137029e010c23785d8829f049c08f8aa508de247a09bc1270086001c10e80ed0c6a180c32d864f10ce18943cd8749029e0b1c09b8b110306127c2b88b18826f196c3018043043a193c0038299085211bc09b91031275053e2108137163211bc1dd8b28826f046c076861f055218d430188670c4a1e6c3a4870b0532085c0c982fb060603b417b8573029e04dc58886150772135424e414f855a11bc17287310c2a0ee48ba814f214a3d6a10ec2fd042f3fcc3cd870b0326457a0e4c1c9069d077e2f88d5c83b73e344df41c9907e081419541c59eaa406a0d5d1291499010e23a8042832f0abc59180ab011106260938ace8277049c0444137964a2c741b38088809b40ec1914043809a010c2398469000e072c09b817f024e17840bc818312ad04de09b89612266248a09bc4c31b1e259c4958453052e060c3a3915121990136021846908e211cc003864f009a130c0938d8f026e185427383b905f6072c4b3892b08a6060c13f4137839625fa026c04d05f61e140e58962809b072c4ab89611246258c4a1818309ce449438690430e3a0134250408999c2114a026d063111a0872021c46908e6001c02184690c9e01346498b1112662c74552811f0c2a139c1dc82970306128417d915c80c313544c1404d88d211cc3278b23163605fc59d8aad08a6185427383b903061d1c17d8e2880870914317804316462c6c0bf8aad110224f425a81830846403c45887470ea207140e4875322a219dc33c849f09364494270832f07d60c141e688ac8087197c31785ff009a24d43e78933123e12d40c18423024e10fc45887470ea23fd43a991510cee19e424f849b1ffa4494270832f09b60c141e6804301c20282026c11f00c2) (ReplayFast.packedGroup 6 0x806100856715650b9623482e505b50bbe2f7845f21ad0bb68d183b285cb130c77e42db96aa159c5d842d792ee159c4a742cba30e1c848cc42c783a22bfa140c43105010afe26184c516790ace0a180b08563049c6ba429b945a16245b24043853611bc021429b853623fa157c1cb16090a6e14d81cb039a2bf20e7c4f1039d0ab67448f1d049a3ca2152c1bd08cd0a6e2348042843b2d5c8d58452802f005c10e4299802e0f1a145c01709d1047600b811c838b005c0e24269802e09a20c6c01703190a0600b857484ff005c199427b802e4272131c017107d060600b818084c3005c88b425f802e16c212ec017218908e600b90a28463005c45e422f802e0d42114c0172429086e00b877481b7005c06d414f802e102201ac0170069030e1a489408087010c10d860b074217dc33f86370452132c21784f10e5232ac44680c3051605cc70b83c106ba119c018847b0596053a114c2290085030e0dc818b086e030a116c4e5229e422c1d6421b8086086c265822989e208b210dc9a9008608a45a68b3d0b162d4c57c84c5107a1e6c10d81d11695086e272821a8453010c261852709e2223406a82290a661c74117813d16d6061c788422f992e274a116c88d039d08a62c585851689073e30a854e836f1e7c1d64189a0ba44a2021c9cb031206dc021867f039e2bf40e684d1125d073e33f81d1039613444a340438086164c0c481b7135208a40e78afb03a22d5a0e7c423045a2bfc5808a5f024e0a5c28586090306073c1799023193908b60c1822d22561c348219128845b07445384229802e445411784a8836f104c021418983122acc57c8b49030606da10dcc97111a2d3a0dbcb4909722d4c5a680d516a21614782823120062d3a0c4c1890a4e06dc6498b5a836f12d410d8585036d086e06a8046838716342c28a30836f38e45b5418999262aea021c9c91396062402181c31399010e5ac84230086223426a849916c9010e5ac842309822d8c5b2850f036e010c76641b7875e161c06a8ca4831306dc59e8b3f08462d0455880d50312223426a8b450b0a0dea0c4cb47096a2d045a185610c022d142c28188838f15844e941b781aa06dc5ac8b4916b63fb42c584c10a661c743a5821a836f071c25b82390b1606dc5a8889116a60ebc286857f045a28ac12e8595045106de2c580d5036d027e1d7809e84bb035476d4239896e071c06a8b4d16ce108c5b28587075e0ed424c84d5111a2d8c300850f05de35fa0e3cab9156a2acc0e1c3490b163bfa0dbc42306921304602418981aa188a099cfdb1fb212547b140d58c622c0c06a81d116bd0356239863102662d4409380d4827b2d4c8308b66826711bc23486311606252c0ea8b5e81ab18f4318863b199e2daa039c4e514fd01c630a8759036e31da037c21f20f501b6190834a80c7170c2e6866e805f13245274017802e072c3fd4017802e018c01787d480c711e403188008047166c1374017802e008c036806f0fb101b623c806c804701b4011847908723282011c07100da005c23c84710fce44d4406401782ba008c00b806f026604f2037c46b00db01b408d80711136008c00b8073111e01bc099407380c611a4237889280df363c25d8475101901b6037806d02f608443ea40719a3e11dc06a84a7062e1fec253807300e2018c41c889f06021a0c0c4828d0c1a3ee444b418980e201bc7f7418793ae28342b18a1282fb17c42f385ed0be632dc2ad416f9c920a8c2e785d314a503c628a81e7091d01161878044813f321c027ca5d21010036079800d009e0212006c16f01e6021400d801d0706152c2a88475083e164c00680f104c61704325829f028500361c180f308ea107c2c98451111a11bc2268085003221ec23d815d0a96154411a825d065201b406d818904c617040e3864b04de050c11d82930592070c0be9051001a027c0c3858d04c1062600e8551038e12241484187930e097c4c2409f813e28ec52084bb1c71027e28b85890a2e414404f81870a6e1e6c11682b2830f12fc0c3822d1799027e04f84bf1f822e8c11c843b1dbd027e29b88bf0f360aca006c09f001a06245ef8a470dea2baa0c4d051001a41d42a191510cf209ec0ff8189054a049c15f427b890228fa0c4c1ff23160624152425f8ace0d1c12f426583363ad2131cc612171071e32c8007038d097e6b78f0084bb0e5c196878d04ba0e5c0298235065a11bc12d425d872e440212dc36906ca165c3d0423986e2049c2d1423580a20e946da423190ce41d42e38753093607440a3421d9bba43ca10bc2171e820fac7a1421787de0fa47a4420d85da2ab20efc69706460baa0ecc0570419072616d8e3c838f193c5c641ab81ce344c3d9419d9fe63fdc6d74197898a2d020c7c1d90001056e7508f7d04923de20a7c1bd02b504ee01d80e502ca01da092c09304e244ba08ec59903923d541a840ed8bce17c42ab40cf819e2e3c2c78a46819f16342c58a38813f2924523858917bd010e26a8498800f010c0138007019e027c0768ae31f1e0e4c5e081830c9e10e40939113038e1bdc548875322a218740ce40ed83a2027e0138043000e196c32c80ed023a2aa458f8b2b030611b458984772226049c21186f70dfe1d4c32186610f8a138422083a7013e0d041f2825c823b04940038027023a2c8a092c13b004e04947a78b1a8277))))) (q (q (q (ReplayFast.packedGroup 6 0x2a2043c6170c6e021a054c04d0c6e00342fc80270852185c7e481ed0b220114875846f00420a6401a802f00ae41c430f82e904a5009e02681c5001a3fec0138475043a02a2013c1c5009a19fc11a819f001a164430f82db097a0cc481d8a21004e1d342f882be804f013424980450cfe185c31b800d0bf2008402f820704fe009c1bb822907520f848b842db809a008416ac045031908d602681c5008a08d47fd82d508ea02a612e80a91df90b5600681c50b2201342498d190a260df428a85f10bde187c51082bf890619fc1118493008a00848008673171a08a42e042358042063210ec5f90b2e078c01382f8838b00840268261001906867b08fea82f313144ed40cb8066032a0acc599038904162968016819700c400f90790b320412026c04d08e2013423480ca82872da42c48a2e81530afc2b280a8819701340658159083a008420680da8197003402680cb0b22104c20683310a06287c1be90131189032e288861d034216440108413083a0cc406580db070210aa082c021045e098c1a7404d809a11ac08281430c3e00340268411004209a42c8861d05d205e40ab811d046a07ec10e42358b2200841959031045d087675c846514662f1446186792135077e45c843c820b050c006804d0b22295c5bf8235004209a430f82e902ce04120a1c4790099032e2c88d190ede123a026c04d0c2502060e589b6809b11bc30f81df05d2077c02680cb010200342c88331043a0b54289814285af3ab413542d58c3e00342c883311a3212f402f8365040e0cb40138a21219e092c155c49104d5092e14790a0843b187c0068591066217e424785e90be2144c3c68a2109aa1edc17d82c52001077e30f8483001a01342c881530496087414e848f03be0a2e11a817a84f708e4532421d8be2087212ec8ff0aca242a10ec5e302f107961a98d188197032c026861f001a16442fc802109060d6c2148a250c3a3fac1a7805b092e17a41318157010d05e61d582d881e30084875835b144a0d3c28a828a819711bc010800d02f20d4c1af8239009a054c30e85910bf20204065852d04ba092c0bb90590f3619b413d80f1216e0bec81f81e521c6074410e8b4a84f708e401a80170866232408c424ba16203c483240cb801a05e41a9815d0b22123c2f780ca83cb15941558120831b105420380da82f300342c8834f0a2617bc0ae80cb809a02042ff861f0f1a288426a87b70496079451e812121c638e406541438bfe187c3c68a2109aa1edc12581e5147a04848718577156d04862b28a00810328544ec404d8c3e00347af8b7f00be144430d85910bf200840d08081009a120c875842904f645bc83e841e809b11bc0a9861f001a020430d851103423d7c5bf805f0bf200841b284b1046a0634026817a81033d7c1ad808109050416288861b0bf200846008755020a0bbc8434081804217e47af8b7f0a22186c0d0805f06a608e416a83d720ee0f7c0a1812102f202020a1c5110c3617e401087550286041466b42d582a6186c4da818d05b90b4e30b830f09da0ee2166c587075e14d2159ca611441087e263865c801b003410f8471038d087e006821f05660b2648482bd93fe07544df42b38ac2415448581d51381082e019801f04150aae0e889c0843f003423c81c6840313145ba41c787ee071c1fb89d083e7115416e41a18b5e466a0c2c42f09e6423a041c7a91cb10036041846b0019030604081208163102c0d04083801a11e4006840b030a02c4060800d06fe020c1648ef90952167426a824b0e61020e00680b10c36187c010841b01b605640e08082830b02c430d800d0c3e0dfc2d38455210d02c6006840b001a0dfc30d8185016217cc16684668163061410f800d018202c4121837f111a167430f82e90042104420d83a50b6a16ec06d8159211e23ac21782fb207e07cc003800e83e7187c1748a0703e608440ea811b163a2c940448aae83e7258c4bb897d12d2244c1ea8954816302c40064185801a0dfc2d3818481630dfc01080b10bde423c0d0c41b01b5061630f82e90c36008416a82d908361e1a060c4710019003e13381d904d50036006846f001a11a4309400d801a1354007859d0b5a092c076400f801a13540078021018203b433f846100861ca42c9856713fe27ac4ef845d13ed03060ed800d09aa15dc00782b2801b2234076862f001e00342ce80c081db0b4c4ec40c183b617fc81f82ff04020af415589ac801b2234007861b0c3e0684241815301da0bf42aa844d0706003406082d703e60a4c15d818520b21e6c82e8db102f50b5e85c81799056059a060c0210ca2192c2e080c1240d03b64468185001e187c24181530c3603b416e81db20b21e8c3448ed7001e223430f848302a6186c2ac80ed05ba076c22682f705da05e2169c567141d0ace76082bd178905e678a8bc5057a17fc0bc81931899061664982da801f140c23a861f05d206142ce861b05a6154416b846721e2003c15942d7830a11d430f82e905a6113c16684130c3e0ba41b18227076e35940ee42d388ea167430d82b3207e0bec16982d508b2169a159d06f05ca0b5a0c2c41306c611d4837861f05d2089c1db850306c6089c6b281850c360bcc16782c905660bf62f7854b08cd0bce1b182271f6e0b5c16d82f313cd061630d855901da061217bc6570c9a1702179c4c11df9) (ReplayFast.packedGroup 6 0x11424988c709a610bc43b82ed01f901fe0c580072062166400a8009008a1c1c12184890166025c0564009831640c40a6861f05d2005400385f90912025c0758167001201fc18e83288013088c30e815f001206f418a414d8316001c00a8599206211d40e3814d061e19fc46382430912134c05980970e5202b6056825e829b11d475c804d029a01340c584751d720a8481883250599071e0038223200217c40e38489103a01fa166c63b1d720c5c0e88bab174a2dcc5d382cd17350ca62fc807f00b2005a192c0070b32088c00a81530c3a013424483250be20b7417d82431d320f72192c0070bf201fc224831d838e2072150c2a10b0e0c5c58c418b83160134192418b8b2217e4194804d063a018e313818b00c50ca617c821e863b18fc18e4325864a3ae44f186350c62172c66743259d720c72031c06313c6049c5cf431d862e28ca0a6c14d0c460c5c839415f8bde17a40af41b786c20d540db4317824e31ec6c68620861b1664137430ba3520ada0ddc1bb01b50c161278eb2843f1a1410f41558c2e0552002c09b0042025c0024303958a0ebc56c4005800a44fa0aac30f02aa0b72180c967075e254a17ec17108cd0bce5878b37075e2c8a177ce7f22890bb631b83e285d7131425c8b82827b0b2409e42e58c6a18c457941df8f0646041dc418b83be130c0c5879a85b7063c76f42d7801a278a053c0fb02c2029a169c41d114d030e4a180c312910b465da8bb30b3e2ee2059c0b304cd0b261648baf06860d1c5c742c9868a0d1c5bd42b9839a072c59542b592de074449e421f8c72087a158c45f05b107260e48f34850325144a784d7128d09ee6be8281006909761e190350f1508b62c8851505d508ae02e8368809f013c3f041e1807600e400041b784c609ea0c5d1c903c101ce26284b9157d00c61298617098e139403981b708020f0411680310315084e30b905e8257434c0c984a0802b0ae400a4129825e157450181290256098a00ac2b1002a084c6498a828427005415881d10c510626310879b0e3a1dc4109401583120054301804d0c421e6c82e912913dd0056234818904ba0054301804d0c421e6c82e846f225235120c4c25d009a0054237818908ea08ac0e8898a8457180c310879b0e1618c42c487dd1d820c320c4c015056a0974301804d0c421e6c0c4846f000e164c0e884750c0618843d186890f361c2c564822b1b1109b604d809704d90b1e43d8e1884bb00542378603009a09744dc42b5802a11d415a42bf8b2a20ca15cc47500290ad63018631009a0ac475c86230b0e324c4ed42b188de0052115c1fb04550a6e6498f1684ff18c4702425d852a0ac200ac01504ba246c0e58a6a84bb00540a1890c802b005447c81cb132e005600a804d0c0618843cd905d0a5607ec623811b189244a48e489030aba24020fec39f1f91071e2ca828f0752099a07ec22904cd0056301804d0c421e6c82e801501fa256c62340fd88d20b2200ac0fd009a180c310879b0c6216147cb801481fb013430186210f364174623811f11f9012e31889e2802b18c4026830d0c0618843cc87030f361dec385905d0ee2321c3f08641009621d428686310c060a5462381fd10b20ae419280fd002a14bc8e18427091612348408851225609f48cf4187838e061a118c1e5046101be28c806e84a71a0416941e58a260792005c00b16dd08d60329096834f03a40d3421d8c6a30fa103c4430b0a376c65d863280c701344f18063173d08061a3834512a1078625c8b7083bf130c75141a184420352026c04d034211c4309417d8bbe05f20edc39508cd070e6b58d18834311e4026419d8cfe45d412f81e0832f130c1004179898613145be4121898a12fc4ee40f1898605e206ac61918d5021e2628b0a8103130c25f89e8809b0484103804d01aa077c04089c913aa161c2628235010d02062ca80f1010209720a1c603224d035606a8143098a04844e4414381aa050c09081db0469050e090808681ab03540a18601034103560a1856102420354006819d14e6070c0cb8ada8387104c0e141438242013410e8b43098a003453a8143046b035456d421d801a0134090821d14ea180c0d0421d945e29d47688b6282431594103804d001a04842098a11133e278431886030b0e3f3a090c04d038e08742b2800d024228444cf89e1097e18c43018e92843b15940068a2502361f0c4cf41a1840e0d6c512811b0341081e0268c931ff507be26181271ded077e02681c683b7076c51485871461076e2c4858f168907160e889ce83870b1c5ae419d83860a6a026c04d08d207bc02640ed898a12e453c40d789863892026c04d16fe07ec06b804d16fe07ec7af83410042098400680ed1bfa2692076c4c30bfe41640ef879b0ba61be206bc00d1bfa266a054c2d704cd021e0068998809b01340218567001a008433f84610b5a41bc2c185930e5212cc5e18adb150a2a5453d840f151101360768539009a076c04390590f323fd4472819d07e60c043d186890e061e6c82e88130a561d5c15a831d034a035a043c00d13390136317800d0ace26644e589d5052a16142404027889e0b42006c00d009a008402280b0801b07140268637001a17e430f80210b22009c214846f21d602a41b0823914ca098c0ab8086815300340e2802708de10a402685f90c3e34642f8808702ae)) (q (ReplayFast.packedGroup 6 0xec792402f80da0f64017403ba0523532017c0cd1f0200447718055004e00ec1cc901714c21d6c0178f5f08ea030c4ad4101a3be3e2207bc7e30d861ccc3b940cd819a01b2071d1b500f1035e0088ee300aa116406b40cd804e0f6a036c0eb1d3d01766a68f24807700ec70c80eb00b900ee0368f8300223b8c03a803b0d36431c0cd8e9f077e12442528f8118e6038a01dc0e500223b8c01d8f8300aa033403c406d802201b477140eb80220cba06bd13d1e4901b60c98f508023004423a807a80bb03ac74f4011802211e40368130802300440368d86802301747c0806d00aa120c0ba816b1c323c94072803f020e01e4008869b21ce10d40a082a901ee040468580150d2e2d4c7b4852501ad041e036848302ea386402e823e802300fc0728055004e01e434d869d218e439c2bd814100220d341e4875b21423e0c071c1c70ee5017602e806d064501760848f5100da40ec1ef805c80db0154013806d088e038c235875b083e42847c384ad035e31cc23784930501038e036802707ea11ac20f40dd849e0c2a036c3c90872111c7c081af1c32038c072803f00aa01e434d869d21ce15ec036834b1f06004422c81411e4901ee234813080ab057402a87951c31015603a831900aa3a7c0ca87a91ea1015603a81651dc6015418c810702ba04b202ec1951d3d009e07780f31d3e386401382b7034a3e2c0798e1901de3a7c0648d091a1a01ec1c3819b1dc6037402e823f9f02038e1c78f8880bb111c809832d00ba15342a3825b089a0ce206ece191f0603361c68f8880f7009c199807b073223fc237847b011f272c64989d680f73e0c34d90e7004e06947c5807b07d2071c7c284551e4a1c948ad8f5101ee08fa03dc69b218e0dcc3b99137063e3e047c283d70789009e0798e1900ca03bc74f8039011e03d47bd80cd01923424686815d063205941948ee3020e116422a8f83038e3e1c0d480dd00f61a6c8b090c7034e038c3b983731efe3ddc7c0831f004e07dc02e803481bb03cc70c831902ba05947718459020e41fc639407b81ba01ea0d2c0f31c3203bc74f803901ba0cc41438f87065631cc0d2807908aa0c620d2c32b1f060fc41438f8701ea3dec13b80f31c3201940778e9f011e037434d81a50d1e068c7a8428781de3a7c19781a901de3a7c04780f31c320fcc06e80f51ef609dc1988f8100ca2bbc8b0859d225a0c94639833b050e03246848d0d00b61164792844d08ae1eac0f680f7006a0cd47c287b1048a41e219dc0f308b20c62192ce1909ba0c6422c83251f05069634d80f51ef609dc0798e1900ca03bc74f808f01ba0cec0d3868f1efe0694792810f15d10cee1f883ed1f0612ac7c24339821a0a62143c08f1c32019434786ed00723dec7b4828704690cc61988333835206947c384551e490cc61958f8307e203d47bd827701e6386403280ef1d3e00e404780dd019a2bbc8b082350276057418c83291dc6055c83f432f83363b8a195c0f51ef609dc0798e1901de3a7c01c808f01ba114422c8f8706320fcc0d482348653386418c81650e4e3b8a10ccc83190219720b0c161061503062f4859922ee0d3c1ab83df0c9203041e9821904d503061eb808b018246bc0b342db966a072c4bc81d108ea2f4a0afc5cd0b9e30b2020c039008237a2053c0a702be0b6a192c77306f23f1c2a28f80863b065475a43119f422832187c5431e1a188a183c66d20ba3e5c0c4c4c3031104ae33c867b02550bb6102820300690b5e1838a1c859b164472f42c583d60cea150cd190a2639520eec2c503ba0aec0be429b80d602541f4912e850f03a412781cb050d0496066831081c7038c092425f8986240a100c06500d639020e3cf8307de3e1a0cbc197045d06f62cc8d06832f088c0aac61d02a9012e093804b2092114a094c1290011005e1a7848f00be005a0c7c35306be08e20c5c4bf140905e60938a3e82bf00040c7824f1dd1055614e90f4829b12e44824121803200b41b490fe823703642d940f18be6005a056c1ed0069021e0198d2c8097060c1ff4031801200c40258b0b1c760024018808708d2065a043c01500960024018800d08d20c5c5ba40638f364174385812a809700c4004804b009a018c2348b8501e2047c043863108de25ca043c04b00c611a4004804d00622e144f1406380c6012c01880090b0e11a471f404b809a00c40048197010e012c28b408780620024056406380c600240188087009a2cbc2c3846f029a24e2031c0090062021c031407f800e0be2031ce39162900c6018815f002a018c03f8121001a05540788341023600bc5c089e280ff018c0af8585170d018e234803182be005400680311d72018c318858513c5018e6498b7880630054006807f031618fc0bc803100c5062e00a815f001a062c078812713b5062e0068585062e2de203fc15f002a00340c5863f00fd062e3ce879b0cda417465e858516f2062609382a70a4a233a0afc4c502be00242c58015001a05541a2804308d6131400a800d0b1605541a489ef0c620b5a0afc4c502be0054006858b01e2055408d8341005e2f244f1415f802a00342c58cbd02aa0d244f94155831217142e18846829b047c07840c38402030a07ec12701e322bc2e185cf1ae902ce14e8154815b0a6c28b407f81e232f2004cb7f073a062c00380150c3a16642fc807f0012) (ReplayFast.packedGroup 6 0x215a064c7df10bd020e3fe81d10396203c3e4847f010502e60e888d4814f074446640839106020c0e888d08107014446d88ef10ea1e0433d8082814b0f6405c40a183820602042c8c90abd020e3ef886280d317ec2414049a37e09ba022cb0f166e2cec1798f1280830ae415a40278bf2063c08240198082124c30b8069004e3f9400c84f10106448200cc04101aa0064013867f008a03d407780490142002407986370e9a08f4042846d036e11bc4c8815701ee111c05340a18c6e017c83c8831036e0d92024c637000e01241bb8203048645c2042c67f0c6e134c06540278032098404280268137144c19f408584462f7411640278c2e021401381f30425009e01381530c25009e00c80690c2e098404d80270385026e00c804501ea164433f85c0810b17c468c406980320984249867f01aa067c1be85131a31010616a801981aa0264015809b003200a40168097013a0324010813f079204bc0a08245010a04d405287db000237a47858edd1dde039422181a3008215e403485ad1e1d01a666282231dce3c1c03483e904f20282052c0970282001c2c8802b1a0e07ec09f867f09a2029409780210c4e1e6c82e9187109e35ca0a0c0c918220a44002413f8192124c06a841e825b31b4637865c80b3079c0ec402386c60da402c8022822f12844d640458926011406d4109801a1882083c00d0c4d040e41e853101010406803821d0a860a140fd867b0eca099a07cc10101ef03e412f890f0206244482c879b0ee21e642ff80f90c7e03dc484846b0086159c486850d190e0d0429888fa820703e40818071097e241a081c14d01f323ec080890f002a003431a80f913c504060808473120d040627e861281f303dc4848585121903de028861281d70bf4241403d807a08d2047c1f1022d010e4db81c508e6275c02689d7008627643ce89b700c626a2021c08f139e0144021408f89fa023c4e789b703aa11bc47f40e38c9a42fc17b40e1801a1e7206bc59906ee0f8413540d588ee04fc00940b3823a02cc05840cd8e3a189a038c4e5111a11d403882531872053c26381ce80e31394263847100e1030e6d1838b1b29028e095854280a3104c2fc859100a2087c3d28007081a141a03dc07b07d60fcc7f1407b9fbe0fb47f3405188e611d4051841300a2030c0e582f280a316442098e5f014611d4028807b08d204c40bf8de480f7104c2388475014601ec2c88e5f019a05940b182af071a11a40988f0308b23b3a066c2eb129a25ec4a98967071e161c1e8873f0e960dc4234896080f7434402885910826397c05184751c8a3f34061816500f63bea061c30112f5028e23a841300120134061820505d23a3c1328efb025a042405140c38d0a014402681f90186032e17c836c8187196c2c885f904ad014e11b848e80a311c420985910bf2030c028848f1f9217a42f885e300a611f43c7405188e2014420e8084818711c4169816d1f9102f61818af281470c747ae407d8c3a432a03cc5f91be100d601a89c480bb183c0eb405b9326283a01cc4c3062d00de0268894806b0744502401380ba03540fe802f08ee17e41c382a902aa059c00880a30072004c00680cb05b614fc06180bd1d4a372c75984af00f2437401a869b006e016c03e846b0002048c4f840c380ba05540fe80a30026032c1768886817b01740178013001a0044154851d070e02f471584af0dbe17542b540bd8026003428e8387088901e630e81eb056207b2009c03900ba0044154802f070e391400980791d6900e6017816700ba07f405181550c3a17e402b826302b241e411c90a905b1004e0178e4500ba03540fe80a300220aa428e838703d246e40cb8eb51f8a00e426791b11a1e1a6c34e8fab1f9a43742bd8273042a004c1a683c90541028e02e8011055200bc1c3809b012e008475a8e4500f33e7c033c737099d01760fe802f070e079c02e853906fe0684154820100ce026404d8097013a008475a8e451f3e3f347e58f5d01be0dd41f4872f225a409c3738f37059e3ef40d686ba80cf17e402e851103fa079c0d0802f02ce1d541178f5e80bb2f740fe4055824e05ba024c007061900be01783a31f9100ee16d814b1f723ef2017c47900a24392013c4050ce616ca008c03b035200bc7c280111dc601540708f810092009c02e8387074a0e6470c8f8301ca01e48b0829a80bb004477180cd004e038401d81a9005e3e140088ee300ce3e0c061829b0146441c02e8c7280cf009c0178f8500760fac0d4809508b2035c792902700ce02f411940a3804e00ec0d4802f1f0a030c051829a80bb169402e40bd81ca0b1a013c0bd00223b8c0708f81009200bc7c2805501d63c940138e1908b23e0c63980e2804f03ac79280271ef603dc7bb827d020503de0758f25004e3dec0088ee3033640bc74f4027804e09d413882771efe3ddc7c5809b0ed903ae0708f8100223b8c01d8d4d020238640758e9f10f6004477180f9005e3e141f58055070e0e6c07b8f828203409c35080bd01c23e0402a810081c300447718491019901b636781a70dd900ee01d8f8700da11440088ee301c231cc0cd887b1d3d03867c383f900da140c013841f00223b8c1ef80cd83363a7a01dc03b1f0d030e07080e5058e3a7a01dc4511f0600bc7c2801100763b8a036c4511f0600bc7c280111dc60e1c01dc455226e))) (q (q (ReplayFast.packedGroup 6 0x4c008801510460c4c30a8125012e06e42498787073a18dc00b85f9066e0df408e8433023211e4098401185c60894008801505b6208c0038db7029600ec7de802f0a7a3efc12184030452099c0fd80ba802f3d542f985e70be2473414f91590222076c3c68d7880270b8c00a800b1eaa16642fc85111ebe2dfc446861921de014c189814b22de3ef4849802105da09ec08a810b1eb2064c77a400b9eaa16642fc800b0052004c06880d9037e07042798da5011600b400b801502960b8c11080111f7a00bc288805304f500be08d82db0a7a3efa00bc5f9002e01f42888222805b1a0c3078c6508960a0c03c857c802700a400580510026144487784fb0c72015a009c02900163d5400986830c1e0a34111845505060c5416e40139eaa088c009802900160c5403e401380a2004a014c05100320a0c25380128017001c0054013802a00d2005c02d00160ea4009802f0be24564028802900320e7427c818d00d900be2cc85e7232e19fc2f8848f0bda0b140df82690452035a016c5f120ee4562014cf5504c2088c33f80b300660474171810b00cd004e0058f5500a200a400c829e801716642f8805322b217cc7aa805100160264014802d013a0344069829f09f60e7441480d506c9002e2cc85f1091e07ec029915905261354028801308f600bc1718269073a08e40c782bb0e9e36848678085017202a41428045045216cc0c2800a808b13542778405001702b416d804500163e5416580bc805f004c23d85990be2014c8ac848f0bda3d54017829f036e04d40a9828a805f0a7400a831308a205f4112803a802702fc1748061023a004c017810b02220054189814b039203e2030c05100c102fe2cc85f100a645642f385ed00a21a0c52c8477051a0b8411c818f057612c412580e28177268c4e2904b143502e614782aa816f18c474a40b59732161c5f040ad9a62041a053c9e50b0e285a02ec68300b902960e889b88127024c4dc409b89f20a948ba4097a32e036a04ac30f0b86173c8a4409383a227a2036d03b097a0a7a013c02700d900f6013803c8123009c05d408d804e29a203dc0270d6d01be013912e80cf08440bd80f880c30e742414057885e01e201fc03f039a072c58f403f80c224d2019c60b2039007e6498b9c8037006c126824f1a49006e66f824919c5000e037807b0b76116c1f783eb00361164122801f2176000c01980b7007e113c0ee403f89aa02dc1f783eb0036116400f82452176000c0198171007e156c2db80572152044406381df0235015e16080c50426046c063403f87de13541f5801b08b2091400f90bb0006056c26c80bf02e60c9c154803f00ae3e647d980671f5900fe75e8ea71d6e00fc1c7873c80af13541f783eb003605cc087833d0bde116405b82452176000c019809d049e09247b5829903363baa019cc451a6609246a7401f848a3ea400f888700060c147b8401f9f5209147ce86ad048e02447b8401b8ece11647d8801f00360444089845b1b3602dc12285f5047a3e8c12486ef1d75007e22c8fb1003e00cc05b84591f62366c122844f08b602347d18249048e3aec7b9809700ae02b2046c17108b2460c7b2813103263c0a019c0b708b2366c122844f08b600cc5f28fa28067366c1228249048e3aec7b98097016a191c14c8d02803f00cc05b8459048a113c22d801f04823e8a00fc01f1b36091412482471d763dcc05a809b0e8101ee037845900de023412284d507e60fbc03d80031d7e3e94124824d1f6a0fcc1f78f7509b23f5c2de8fe9071e024c6d0820a81270f9c1e08411008502361f983ef016e024c122808d0481024e22c8da680df02dc1f583ef07e60f9c12280931e9a3d1c1cc833500de40ac226800309b232d41228f5f17ca3a441048f228127024c12284d5042e0fac2dd80951e65024e1f780a5012616ec7984093848a024a052c145089a091405b80a50aa2153429c80b70276066c34d90dd0006309c7418c3117ca3a12052c5470a9a0cd404e8245014a326c765810d1fc2113414c8be50559029619a8399014a118c2dd8ec9014e000407783d90eb5029e1228249049e3b1c4438ec2814b11342a3854d066a02741228fe1014a17ec08682990b762f9407d40a5848a3f840bb8399066a029470b91cb0172029c51b824081731c6c56a40a78b7603ea052c3d7222101ee22c807a812b025474680b51e7a0e647a5838f00850256122824f04923c844438f2c8127024c795888700063c7c1278e8a8127091412482471d163c7c048c0570149019e1c78066811b07dc0fa90a8810b186466b408387f206ea037c3eb07de3d345308f46804f009c041804d010a01bc43a408581060134313879b0e160322013c7fd004e236402880a6804f020c026802700df03343be402781061ff400a80cb017213340488093004e021446f80e100de1e6a042cb7f0106013404a8093219e0b347d340278106005406580b9099a009c2e285d102121e6c82e870b010a39845bf40858ffa024c46f82f110ad009e0418015019602e42668095012616042ce802711be02143cd80e0810b1ff4048809300df1c2c17a8856804f164c0418015011a14445bf8f5f010a014c037802681731ff404a80931a02237c02880b88197032c04180f5802a014400c40cb81ea1e6c38580ca81eb020c026862681e707ec09440cb8fbe) (ReplayFast.packedGroup 6 0x9623a8dd68047049c12a401d803a02bc0de40018002078a00fc0010bde03c2007c4cb000b003c002801f08fe27ea010c3470085007e0108029002a009c08389fd00c6009400f81070f3600a44fe862f0045009e0068021007226e2002c00501f10096028800e800b0014010c469001d0016010800503962c8a002c00f09fa051c01489fd0c5e4164882879b000a008e1838ac6800b050c0078005001a00e40288b9c804311cc007c03f08f6003c5918c93073a26e2007c1d117820054083800f13fa018c4d6400f81ea005408387990f362efc0a38bbb0b0a00dc286800f1359006e02691850ab9003e1a08102800b324c540400385520052000c00302920002001c001074a000432986550c9619440d7812d033621ec61d4001800a000c00080250ca6192c32885c107f2105c20d803c800b001400785df0bee01f401340058bbe006c2eb800f0002194c00286d908aa0b7401040058ca2009400184170c9617042ef800f000200142438020800b000c012841b0bf206745fc80048037026400180010836020a007c023001e000c00d85db0bae192c2ee809b22f6089401580b08047003c0018417083600041fc80250ca6192c32884790b8200f43968046804317dc01d400f804a194432585c12366194c00083f90006105c20d803d0b3a135401285f90caa17dc328800f04ce008c010800d01060c4465c8ce319be33a418d820c804733f42fc85f70bf60c440148022807b19cc050402785c6357a011c50500b5000e001801b0086014c01185f90bf60f7c1b140238bf617e41b183c900061d8c5f1802517fe19543288bf304de04dc139827117ee08ec5fd401b88a20002001c00108a2000c02185f90bf60d8c02a4003808601541e48001004a17e42fb85fb0006353c28183df090631140ae830b048a093c1078cf08007104c2fb85fb0bf21944329812100860e34241815d00021154012864b082a0f5c1ef805d0b8235646588dad04360fa46c28275036200f40248cfc8003000c2fd85f900ae009c2ee85d70bee0d8c20980eb065a3c241ef8713003a009432a80231a82090400d806103c2120c0ae845900ba0f2402281a900ee0c2c34d8c270322000202bc0270006018402b80590bf617e4209822680b3009c00185f70bf6120c0bb804300c2015c1c786530caa192c3288219008a06a400185f70bf6120c0ae80270bba175c07584590086018402b838f02761a6c8738ccd1961015e01285f90bae17dc2fd85dd1a96015c20980eb090611640ae8177194631d46a690270d42066c07f81d3188233b402c8d1080af175c2fb85fb0bba015c07584830eb605dc07791c118e9015e2fb90d0808b000c021802700c217e42eb85f70bf617740228cad08b203ac0338d9e808b36cc0128d55008617e42fd838d071e367c6c8867d065a0d8c6258f090792058c0354003804e0184012864b0ca2106c1cc839f0b82000c6aa8d911b661ecc35190f904b200946aa80570d9e3602001c0250ca2192c2e0839f0732106c1c382590272015c0018d4b1a9e351c19083ef06e644b407281b500ca009435d805f1a4a0b0c8ab400380ca039c00183ef00d236546c28773036a09d4022406987de01a46bb877306121eca034c3ef01ce06d413a80908007039c0328d8b1b4635ec3d981b504ea45840d5800300dd015e16081690ed9009e030806d1ada015c20d80251a8601943258651073217046b88d6700420fbc3b680271abd015e03680610bf217ec021805708260d8c6b1838b08b2359a02bc0430ca617e432a864b0bee17ec328806902d611640968d670716358c1b1819b00ad01b612c83990086018412882590732018401286530bf2195432585fb0ca2326c6a18d630cfa0cb41b18f09187608ac1e48ce7025a093c0b0406b81ba33e2033c38b08260d8c6c8406180c2305c2fc85f70bf609641b783990086019c209847506c6302c601813d05ce003408386450721019e1cc8beb0bee17ec2418c0302ba0e640d9802517fe05dc5f380e9199a1b0487c90b5004a2ffc32586510b82019c29c855117ee09cc8d68c3105122fcc5fd8245110d019e60d85f90bee061a030cc17004a2ffc32585f70bf619440a88459181e01ac1f7806109060e1c20d839f0b82306c60580210ee61db43998c0704ea06d4074807a80c317e42fd84170826010c1b1805380a6306a02fc025036a023403782751a09003e01285f90caa19440f3800e8037009400d8c37185e091c619405d804a039c06f8c36801f003c104404980be00942fc86550bf6194410480870f6a0dac1ef804880af358c1ef8c3a80ab01d4061805380a61c5c607405387120e3460540478bee00ec6af40458e6601ea01dc015029500960128a448067130c02a4029992600a4049402f93d2444c4d6402d8c6a173c31885cb054500a6209803103f601c4016802f0cf21e8c0838028805b00c40fd802d00a2013451a8094805f461c039402d80a200b403f82be805b005430a84eb04a6107406d40299bfa03b2011cf0900450066341805100ba13443094013814e01441ce801306b1005e82e911280270b9402880810022166400b80190025005e6d580ab05fe001c0804013a0a22bdc05a80471771004600a800b1eaa1664009882300220c4c092867f0c2a025c00b809b0bde10cc21882ed091d005e2cc8f550016)) (q (ReplayFast.packedGroup 5 0x16003800b0b1e00140268051005d002e002800700460132003c013000b00140128585007100160288035001e3d540f28007000200742c18011001600143dd905d007607ec1368b7f04623fac11182391ac21cd4835807c800b003c008805100023d540f28007003a030400a8005135a07440224015808e009c0248239003e01e402f805515cd00160938297001e002c00881e500a218fc0448ef7000a0d045108f5f0f19003e028863f082200b4018800f0072162401b801500b6005c3dd802b0332017a015c59f0a7200143028ae709aa0184159802a806300c401e8014806300b4028803d006e012c018402d800200f4016403ba30e00ec153402f805e0744018403d8b1200e201dc127001900d623c8040800b10bc002401d840a007200fc5eb003d004600c80108027004c02c402380a2018a00dc01b08d2017200dc4c30011000633f80230c2e006c14682df0002184a011c6bf003700d4000c07108e6104c02b800100a2009401c8585000a1e1417d801b030636ac011811f007e11f407c400188e601c40028039075e11cc01c8051004a11c483787070086000402f859d0ac6013a000c03900861474038870720de11a4002859d00be158c000841300a6027c0ff803c8003010c837805f0ac601c400284690c2a139c28e8595000e0004047825d00a60d8c0994039807600e40e5847501f100e601c81d10075000e0019194804b000c0124035800600d2009c0030025018e0018b888083000c020406180060b5a02fc00305b50176001818a80b7000c0bc405980060bba02bc00305d5015600182d080a7000c164404d8006033a024c0032159011e00188b2808b000c556403f80062dea01ec003147100ee0018b368073000c5eb4037800628fa018c003148500be0018a26805b000c525402980062cea013c0031771006e0018ac4802b000c511400d80062b3a004c9f10007009c00485090012009c4d78003133a041c3cd905d0942047c23789088013006c00a81070f364174006800903a2269a004d18703f6002200dc01b005241643d18c93006d00a60148c9313e5006e64989aa801b003400a81070f36417400d802d022e26b408f918701e603e2016c0510019006e0068015020e1e6c82e8051005d003601389ff137e005400681cb121211f401c89ea8013006c0044027873a0054013800d020e1e6c3b8803103f61f840168b79001a14a2018c031005b0e740168413010100b601e8015020e1e6c82e87a3073a00a4016830700762eda01ec015020e09fc3cd403b959a00de09589b880570e140024027820e1e6c336905d001a062426180fc804b009407c81cb1661) (q (ReplayFast.packedGroup 3 0x2040108001024e000c0194001873a0204788803303de0a5410380011341003e008839d1372270c2c284c3024e003a008c011001624e2008c01108260af2008c39d165e26e40918b0b098202da007c15f1931000600080130022003a000c2df0001004e307800080231a0c000400f851a0002001c5210005003600080a508e627a2005c47b0001002600c8000800f11cc000400588ee0002001c51f196500061ce80070002001400180270c5e003400d80a28007000c00280328007000c003c001005218bc4dc80050036150c33c91130089000e00381d10005001e0048051004a105c0104003803600140018dab1359) (ReplayFast.packedGroup 0 0x140048001001e001c0058dda8003001c1ce800d073a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32915 : (runProg 6 (evenMask 217) (s32915,get4 s32915 0) p32915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h20 h26 h28 h30 h64 h78 h84 h87 h90 h93 h96 h104 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32915 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4142 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R (R Z5173 u20 20) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2019 71),Z5988,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6767,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4461 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1148 7),Z5465,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2288 108),(R Z6162 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R u126 Z3293 126),Z6903,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4757 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1560,(R Z5593 u96 96),Z1560,Z1560⟩,⟨(R u104 Z2482 104),Z6400,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3570,(R Z7150 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5059 u20 20) u84 84) u93 93),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u107 Z1805 107),(R Z5728 u117 117),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2745,Z6590,Z2745,Z2745⟩,⟨Z3809,(R Z7589 u28 28),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4182 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5227 u93 93),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6812,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z259,Z4514,Z259,Z259⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z5509 u93 93) u96 96),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2321,Z6200,Z2321,Z2321⟩,⟨Z3355,Z6964,Z3355,Z3355⟩⟩,⟨⟨(R u14 Z453 14),(R Z4814 u93 93),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u1 Z1663 1),(R (R Z5628 u96 96) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2573,Z6446,Z2573,Z2573⟩,⟨Z3616,Z7209,Z3616,Z3616⟩⟩,⟨⟨Z705,(R (R (R Z5098 u20 20) u84 84) u117 117),Z705,Z705⟩,⟨(R u104 Z1857 104),Z5766,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2837,Z6644,Z2837,Z2837⟩,⟨Z3863,(R Z7665 u116 116),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5292,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2161 u58 58),Z6070,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z6841 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4644,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1373,(R Z5535 u93 93),Z1373,Z1373⟩,⟨(R u62 Z2365 62),Z6252,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z7037,Z3428,Z3428⟩⟩,⟨⟨(R Z515 u43 43),Z4838,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨Z2626,Z6492,Z2626,Z2626⟩,⟨Z3675,Z7272,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1920 u117 117),Z5821,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u120 (R Z2926 u116 116) 120),Z6715,(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,⟨Z3895,(R Z7741 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4408 u93 93) u117 117),Z87,Z87⟩,⟨Z1119,(R Z5432 u96 96),Z1119,Z1119⟩,⟨(R u107 Z2232 107),Z6116,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3228,(R Z6883 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4695 u117 117),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R Z5568 u93 93) u117 117),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R Z2427 u43 43),Z6356,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3517,Z7084,Z3517,Z3517⟩⟩,⟨⟨Z548,Z4866,Z548,Z548⟩,⟨Z1758,Z5692,Z1758,Z1758⟩,⟨Z2668,(R Z6536 u28 28),Z2668,Z2668⟩,⟨Z3753,Z7370,Z3753,Z3753⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5143 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1965 104),(R Z5871 u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2954 121),Z6740,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4026,(R Z7821 u116 116),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4152 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5178 u20 20) u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2061 104),Z5996,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z3033 57),Z6772,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4467 u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5482,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2299,Z6170,Z2299,Z2299⟩,⟨Z3319,(R Z6907 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4762 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1577,(R Z5601 u96 96),Z1577,Z1577⟩,⟨Z2507,(R Z6410 u28 28),Z2507,Z2507⟩,⟨Z3589,Z7157,Z3589,Z3589⟩⟩,⟨⟨Z638,(R (R Z5065 u20 20) u84 84),Z638,Z638⟩,⟨Z1821,Z5736,Z1821,Z1821⟩,⟨(R u62 Z2781 62),Z6600,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3823,(R (R Z7595 u28 28) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4200 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u87 87),Z5247,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6036,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u108 Z3107 108),Z6818,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u14 Z267 14),Z4548,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1341,(R (R Z5514 u93 93) u96 96),Z1341,Z1341⟩,⟨Z2344,Z6210,Z2344,Z2344⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩,⟨⟨Z470,(R (R Z4822 u93 93) u117 117),Z470,Z470⟩,⟨(R u1 Z1677 1),(R (R Z5634 u96 96) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2582 u58 58),(R Z6454 u28 28),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3642,(R Z7228 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨(R Z2849 u56 56),Z6652,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3873,(R Z7690 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4369 u93 93) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R Z5308 u117 117),Z1079,Z1079⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨(R u126 Z3199 126),Z6848,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4654,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1378,(R Z5544 u93 93),Z1378,Z1378⟩,⟨(R u126 Z2380 126),Z6262,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7042,Z3446,Z3446⟩⟩,⟨⟨Z520,Z4843,Z520,Z520⟩,⟨Z1729,Z5664,Z1729,Z1729⟩,⟨Z2652,Z6500,Z2652,Z2652⟩,⟨Z3708,Z7280,Z3708,Z3708⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R (R Z5127 u20 20) u84 84),(R u16 (R u14 Z769 14) 16),(R u16 (R u14 Z769 14) 16)⟩,⟨Z1924,(R Z5834 u117 117),Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6720,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z3979 u20 20) u84 84),(R Z7748 u28 28),(R (R Z3979 u20 20) u84 84),(R (R Z3979 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4420 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R Z5438 u96 96),Z1125,Z1125⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6124,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3232 u64 64),Z6888,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4704,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R Z5573 u93 93) u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2434 107),Z6366,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z7107,Z3524,Z3524⟩⟩,⟨⟨Z575,Z4882,Z575,Z575⟩,⟨Z1762,(R Z5698 u117 117),Z1762,Z1762⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6544 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3759,(R Z7491 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5150 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1990 7),Z5960,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z6746 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4044,(R Z7832 u116 116),Z4044,Z4044⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4164 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5183 u20 20) u84 84) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6004,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u121 Z3048 121),Z6795,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4476,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z5492,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2306,Z6182,Z2306,Z2306⟩,⟨Z3324,Z6916,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4767 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),(R Z5609 u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨(R u121 Z2535 121),Z6418,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R Z7178 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5071 u20 20) u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5742,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6618,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3833,Z7612,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4313 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1041,(R Z5254 u117 117),Z1041,Z1041⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6052,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6822,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z294 u78 78),Z4571,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1359,(R Z5521 u93 93),Z1359,Z1359⟩,⟨Z2348,(R Z6226 u116 116),Z2348,Z2348⟩,⟨Z3385,(R Z6992 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4827 u96 96),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1694 65),(R Z5641 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),Z6464,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,Z7241,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1885,Z5778,Z1885,Z1885⟩,⟨(R u120 Z2859 120),Z6672,(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3877,Z7712,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4390 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1089,(R Z5421 u93 93),Z1089,Z1089⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6096 u116 116),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 Z3204 126),Z6855,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4667,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1386,(R Z5550 u93 93),Z1386,Z1386⟩,⟨(R u126 Z2391 126),Z6272,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R Z7051 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u107 Z526 107),Z4849,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1741,(R Z5668 u117 117),Z1741,Z1741⟩,⟨Z2658,Z6508,Z2658,Z2658⟩,⟨Z3715,(R Z7322 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R Z5132 u20 20) u84 84),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R Z1945 u40 40),Z5842,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u57 Z2946 57),Z6724,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z3998 u96 96),(R Z7774 u116 116),(R Z3998 u96 96),(R Z3998 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4431 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),Z5447,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6134,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3254,Z6892,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z366 71),(R Z4716 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1469 u30 30),(R Z5580 u93 93),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2439 107),Z6374,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3547,Z7121,Z3547,Z3547⟩⟩,⟨⟨(R u108 Z582 108),Z4888,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1771,Z5709,Z1771,Z1771⟩,⟨Z2725,(R (R Z6562 u28 28) u116 116),Z2725,Z2725⟩,⟨Z3776,(R Z7524 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5155 u20 20) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1996 7),Z5968,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2962 121),(R Z6754 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4124 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4172 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5189 u20 20) u84 84) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z2074 104),Z6020,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6808 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4496,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1248 57),(R Z5499 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2316,Z6192,Z2316,Z2316⟩,⟨Z3341,Z6923,Z3341,Z3341⟩⟩,⟨⟨Z436,Z4806,Z436,Z436⟩,⟨(R (R Z1605 u87 87) u93 93),(R (R Z5613 u96 96) u117 117),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R u121 Z2548 121),Z6428,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z7203,Z3611,Z3611⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5090 u20 20) u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5752,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u126 Z2816 126),Z6628,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3858,Z7636,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4322,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,Z5266,Z1049,Z1049⟩,⟨Z2136,Z6060,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6831,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z298 u78 78),Z4631,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1365 u28 28),(R Z5526 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6238,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3422,(R Z7014 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z493,(R Z4832 u96 96),Z493,Z493⟩,⟨(R u65 Z1701 65),(R (R Z5649 u96 96) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6484,Z2613,Z2613⟩,⟨Z3666,Z7262,Z3666,Z3666⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,Z5788,Z1895,Z1895⟩,⟨(R u120 Z2913 120),(R Z6710 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,⟨Z3881,(R Z7734 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4403 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1110,(R (R Z5427 u93 93) u117 117),Z1110,Z1110⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6104,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3208 126),Z6863,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4679 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1391,(R Z5564 u93 93),Z1391,Z1391⟩,⟨Z2415,Z6292,Z2415,Z2415⟩,⟨Z3501,Z7059,Z3501,Z3501⟩⟩,⟨⟨(R u107 Z538 107),Z4861,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1754,Z5681,Z1754,Z1754⟩,⟨(R Z2662 u116 116),(R Z6526 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,(R Z7353 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z5137 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u104 Z1954 104),(R Z5849 u117 117),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2950 121),Z6732,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4010,(R Z7806 u116 116),Z4010,Z4010⟩⟩⟩,⟨⟨⟨Z163,(R Z4442 u96 96),Z163,Z163⟩,⟨(R u7 Z1141 7),Z5456,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6146,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3260,Z6898,Z3260,Z3260⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4753 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R Z5588 u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨(R u107 Z2446 107),Z6390,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3564,(R Z7134 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u108 Z592 108),Z4896,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1790 u43 43),(R Z5713 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2735,Z6572,Z2735,Z2735⟩,⟨Z3801,Z7571,Z3801,Z3801⟩⟩,⟨⟨Z859,(R (R (R Z5168 u20 20) u84 84) u117 117),Z859,Z859⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5980,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6758,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4144 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z897,(R (R (R Z5174 u20 20) u84 84) u117 117),Z897,Z897⟩,⟨(R u71 Z2022 71),(R Z5990 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z6768,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z189,(R Z4463 u96 96),Z189,Z189⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2294 108),(R Z6164 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6904,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4758 u20 20) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1566,(R (R Z5594 u96 96) u117 117),Z1566,Z1566⟩,⟨(R u108 (R u104 Z2485 104) 108),Z6404,(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,⟨Z3572,Z7152,Z3572,Z3572⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5060 u20 20) u84 84) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u107 Z1808 107),Z5730,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2772,Z6592,Z2772,Z2772⟩,⟨Z3818,(R Z7590 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4184 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5233 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6815,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z261 14),Z4516,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5510 u93 93) u96 96),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6202,Z2332,Z2332⟩,⟨Z3357,(R Z6969 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z456 26),(R Z4816 u93 93),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u1 Z1666 1),(R Z5630 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2576,Z6448,Z2576,Z2576⟩,⟨Z3619,Z7214,Z3619,Z3619⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z5100 u20 20) u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u108 Z1859 108),Z5768,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2839,(R Z6646 u116 116),Z2839,Z2839⟩,⟨Z3864,Z7667,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4356 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5296,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6072,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u126 Z3195 126),(R Z6842 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4646,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1375,(R (R Z5538 u93 93) u117 117),Z1375,Z1375⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6254 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3430,Z7039,Z3430,Z3430⟩⟩,⟨⟨(R Z516 u43 43),Z4839,(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1723,Z5658,Z1723,Z1723⟩,⟨Z2631,(R Z6494 u28 28),Z2631,Z2631⟩,⟨Z3677,Z7275,Z3677,Z3677⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R (R Z5123 u20 20) u84 84) u96 96) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1921 u117 117),(R Z5824 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2938 57),Z6717,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3947,(R Z7745 u28 28),Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z88,(R Z4415 u93 93),Z88,Z88⟩,⟨Z1121,(R Z5433 u96 96),Z1121,Z1121⟩,⟨(R u107 Z2233 107),Z6118,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3229,Z6884,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z337 7),(R Z4696 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5570 u93 93),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2428 107),Z6358,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z7097 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u16 Z551 16),Z4867,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1759,Z5693,Z1759,Z1759⟩,⟨Z2669,(R Z6538 u28 28),Z2669,Z2669⟩,⟨Z3754,(R Z7375 u116 116),Z3754,Z3754⟩⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1966 104),Z5954,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z2955 121),Z6741,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4030,Z7822,Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4160 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z913 u84 84),(R (R (R Z5179 u20 20) u84 84) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5998,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z3045 121),Z6773,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4468 u96 96),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1206 u56 56),Z5483,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2300,Z6172,Z2300,Z2300⟩,⟨Z3321,Z6910,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4763 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1578,(R Z5602 u96 96),Z1578,Z1578⟩,⟨(R u57 Z2509 57),(R Z6411 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R Z7161 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5066 u20 20) u84 84),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1822,Z5737,Z1822,Z1822⟩,⟨(R u62 Z2789 62),Z6602,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4224,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5248,Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z6038,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u116 116),(R Z6819 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z270,Z4564,Z270,Z270⟩,⟨Z1352,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1352,Z1352⟩,⟨Z2345,Z6212,Z2345,Z2345⟩,⟨Z3375,(R Z6980 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z481,(R Z4824 u93 93),Z481,Z481⟩,⟨(R u1 Z1678 1),(R Z5636 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2585 u58 58),(R Z6456 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3644,Z7231,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1874,Z5773,Z1874,Z1874⟩,⟨(R Z2850 u56 56),Z6664,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3874,(R (R Z7695 u28 28) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4371 u93 93) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1080,Z5312,Z1080,Z1080⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6090,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3200 126),Z6849,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4655,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1379,(R Z5545 u93 93),Z1379,Z1379⟩,⟨(R u126 Z2382 126),Z6264,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3449,(R Z7043 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z522,(R Z4845 u117 117),Z522,Z522⟩,⟨Z1734,Z5665,Z1734,Z1734⟩,⟨Z2655,Z6502,Z2655,Z2655⟩,⟨Z3710,(R Z7281 u116 116),Z3710,Z3710⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R Z5128 u20 20) u84 84),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1931,Z5837,Z1931,Z1931⟩,⟨(R u57 Z2942 57),(R Z6721 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z3980 u20 20) u84 84),(R (R Z7752 u28 28) u116 116),(R (R Z3980 u20 20) u84 84),(R (R Z3980 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4422 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R (R Z5439 u96 96) u117 117),Z1126,Z1126⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6128,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R Z3233 u64 64),Z6889,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4707,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1459,(R Z5575 u93 93),Z1459,Z1459⟩,⟨Z2435,Z6368,Z2435,Z2435⟩,⟨Z3525,Z7111,Z3525,Z3525⟩⟩,⟨⟨(R u108 Z576 108),Z4883,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1763,(R Z5703 u117 117),Z1763,Z1763⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6548 u28 28),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3760,Z7505,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5151 u20 20) u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1992 7),Z5962,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6748,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4046,(R Z7842 u116 116),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4167 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5185 u20 20) u84 84),Z917,Z917⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6006,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u121 Z3055 121),Z6800,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4486,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1235,Z5493,Z1235,Z1235⟩,⟨Z2308,Z6184,Z2308,Z2308⟩,⟨Z3325,Z6919,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),Z4783,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u96 96),(R Z5610 u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96),(R (R (R Z1601 u87 87) u93 93) u96 96)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,Z7179,Z3608,Z3608⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R (R Z5072 u20 20) u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨(R u104 Z1845 104),Z5746,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6620,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3835,(R Z7616 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4316 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,Z5258,Z1044,Z1044⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6054,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6823,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z295 u78 78),Z4584,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1360,(R Z5522 u93 93),Z1360,Z1360⟩,⟨(R u62 Z2351 62),(R Z6228 u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3386,(R Z6994 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z490 u90 90),(R Z4828 u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1695 65),(R Z5642 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z6466,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1888,Z5781,Z1888,Z1888⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z6702 u116 116),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,⟨Z3878,(R Z7716 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4392 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1103,(R Z5423 u93 93),Z1103,Z1103⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6098,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3205 126),Z6857,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4668,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1388,(R Z5559 u93 93),Z1388,Z1388⟩,⟨(R Z2396 u78 78),Z6284,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3488,Z7055,Z3488,Z3488⟩⟩,⟨⟨(R u107 Z529 107),Z4857,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1744,Z5670,Z1744,Z1744⟩,⟨Z2659,Z6512,Z2659,Z2659⟩,⟨Z3733,Z7325,Z3733,Z3733⟩⟩,⟨⟨(R u16 Z775 16),(R (R Z5133 u20 20) u84 84),(R u16 Z775 16),(R u16 Z775 16)⟩,⟨(R Z1948 u40 40),Z5845,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u57 Z2947 57),Z6725,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4000 u96 96),Z7797,(R Z4000 u96 96),(R Z4000 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4432 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),Z5448,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6136,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3257,Z6893,Z3257,Z3257⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4720 u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1470 u30 30),(R (R Z5582 u93 93) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2440 107),Z6376,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3548,(R Z7126 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z586,(R Z4890 u117 117),Z586,Z586⟩,⟨(R Z1787 u43 43),Z5710,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2729,(R (R Z6564 u28 28) u116 116),Z2729,Z2729⟩,⟨Z3778,Z7546,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5156 u20 20) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1997 7),Z5974,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2963 121),Z6755,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4173 u20 20) u84 84) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z942 u20 20),(R (R Z5192 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6022 u116 116),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z3059 121),Z6809,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4506,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),Z5502,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2318,(R Z6194 u28 28),Z2318,Z2318⟩,⟨Z3351,Z6925,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z4809 u117 117),Z440,Z440⟩,⟨(R u16 Z1614 16),(R Z5615 u96 96),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2556 u117 117),Z6440,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R (R Z5092 u20 20) u84 84),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨(R u104 Z1851 104),Z5761,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2818 126),Z6630,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3859,(R Z7641 u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4324,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5271,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2154,(R Z6062 u28 28),Z2154,Z2154⟩,⟨(R u62 Z3181 62),(R Z6837 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z303 7),Z4632,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1369,(R Z5530 u93 93),Z1369,Z1369⟩,⟨(R u62 Z2360 62),Z6240,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z7016,Z3424,Z3424⟩⟩,⟨⟨Z496,(R (R Z4834 u96 96) u117 117),Z496,Z496⟩,⟨(R u65 Z1703 65),(R Z5652 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,(R Z6486 u116 116),Z2619,Z2619⟩,⟨Z3668,Z7265,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1897,Z5817,Z1897,Z1897⟩,⟨(R u120 (R u104 Z2914 104) 120),(R Z6712 u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3882,(R Z7738 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4404 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1113,(R Z5429 u93 93),Z1113,Z1113⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6106,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 Z3209 126),Z6868,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4687,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1392,(R Z5565 u93 93),Z1392,Z1392⟩,⟨Z2417,Z6350,Z2417,Z2417⟩,⟨Z3503,Z7061,Z3503,Z3503⟩⟩,⟨⟨Z540,Z4862,Z540,Z540⟩,⟨Z1755,Z5685,Z1755,Z1755⟩,⟨(R Z2663 u116 116),(R Z6528 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,(R Z7356 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z811,(R (R Z5138 u20 20) u84 84),Z811,Z811⟩,⟨Z1957,Z5852,Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6735,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4012,(R Z7815 u116 116),Z4012,Z4012⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4450 u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1143 7),Z5458,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6148,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3263,(R Z6899 u116 116),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4754 u20 20) u84 84) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1553,(R Z5590 u96 96),Z1553,Z1553⟩,⟨Z2451,Z6392,Z2451,Z2451⟩,⟨Z3566,(R (R Z7135 u28 28) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R Z593 u80 80),(R Z4899 u117 117),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R Z1791 u43 43),Z5715,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2738,Z6574,Z2738,Z2738⟩,⟨Z3803,(R Z7578 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z864,(R (R Z5170 u20 20) u84 84),Z864,Z864⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5982,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6761,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4138 u20 20) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4148 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z909,(R (R Z5176 u20 20) u84 84),Z909,Z909⟩,⟨(R u71 Z2023 71),(R Z5992 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z6769 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4464 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1182,Z5467,Z1182,Z1182⟩,⟨Z2295,Z6166,Z2295,Z2295⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6905,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4760 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1568,(R Z5596 u96 96),Z1568,Z1568⟩,⟨(R u108 (R u104 Z2491 104) 108),Z6406,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨Z3574,Z7155,Z3574,Z3574⟩⟩,⟨⟨Z615,(R (R Z5061 u20 20) u84 84),Z615,Z615⟩,⟨Z1814,Z5732,Z1814,Z1814⟩,⟨(R u62 Z2777 62),(R Z6594 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3820,(R Z7591 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4187 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),(R Z5235 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2100 57),Z6032,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6816 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z262 14),Z4524,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5511 u93 93) u96 96),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2336,Z6204,Z2336,Z2336⟩,⟨Z3359,(R Z6972 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4819 u93 93),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R u1 Z1668 1),(R Z5631 u96 96),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2579,Z6450,Z2579,Z2579⟩,⟨Z3620,(R Z7217 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z5101 u20 20) u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5769,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2842,(R Z6648 u116 116),Z2842,Z2842⟩,⟨Z3866,Z7672,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4364,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨(R u108 Z2164 108),Z6074,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3197 126),(R (R Z6846 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4648,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1376,(R Z5540 u93 93),Z1376,Z1376⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6256 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3443,Z7040,Z3443,Z3443⟩⟩,⟨⟨(R Z518 u43 43),Z4841,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1724,(R Z5659 u117 117),Z1724,Z1724⟩,⟨Z2632,(R Z6496 u28 28),Z2632,Z2632⟩,⟨Z3703,(R Z7276 u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R (R (R Z5125 u20 20) u84 84) u96 96),(R u16 (R u14 Z759 14) 16),(R u16 (R u14 Z759 14) 16)⟩,⟨(R Z1922 u117 117),(R Z5828 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2939 57),Z6718,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3955,(R (R Z7746 u28 28) u116 116),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4416 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z5435 u96 96),Z1123,Z1123⟩,⟨(R u107 Z2234 107),Z6120,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3230,Z6885,Z3230,Z3230⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4702,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5571 u93 93),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2430,Z6360,Z2430,Z2430⟩,⟨Z3521,Z7100,Z3521,Z3521⟩⟩,⟨⟨(R u16 Z557 16),Z4876,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1760,(R Z5694 u117 117),Z1760,Z1760⟩,⟨Z2674,(R Z6540 u28 28),Z2674,Z2674⟩,⟨Z3756,Z7377,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5146 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1975,Z5956,Z1975,Z1975⟩,⟨(R u121 Z2956 121),Z6742,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4032,(R Z7830 u116 116),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4162 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5181 u20 20) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6000,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z3046 121),Z6793,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z194,Z4470,Z194,Z194⟩,⟨(R (R Z1207 u20 20) u56 56),Z5487,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2302,Z6178,Z2302,Z2302⟩,⟨Z3322,Z6911,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1579,(R (R Z5604 u96 96) u117 117),Z1579,Z1579⟩,⟨(R u57 Z2512 57),(R Z6412 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,(R Z7170 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5068 u20 20) u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1828,(R Z5739 u117 117),Z1828,Z1828⟩,⟨(R u62 Z2790 62),Z6604,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3825,Z7605,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4240 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,Z5252,Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6040,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3124,Z6820,Z3124,Z3124⟩⟩,⟨⟨Z285,Z4566,Z285,Z285⟩,⟨Z1353,(R (R Z5519 u93 93) u96 96),Z1353,Z1353⟩,⟨Z2346,Z6222,Z2346,Z2346⟩,⟨Z3382,Z6985,Z3382,Z3382⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4825 u93 93),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u65 Z1689 65),(R Z5637 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6460,Z2596,Z2596⟩,⟨Z3645,Z7232,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1876,(R Z5775 u117 117),Z1876,Z1876⟩,⟨(R u120 Z2856 120),(R Z6666 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3875,Z7705,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4372 u93 93) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5418 u93 93) u96 96),Z1082,Z1082⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6092,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3202 126),Z6850,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4659 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1381,(R (R Z5547 u93 93) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2386 126),Z6266,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3456,Z7046,Z3456,Z3456⟩⟩,⟨⟨(R u107 Z523 107),Z4847,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1735,Z5666,Z1735,Z1735⟩,⟨Z2656,Z6504,Z2656,Z2656⟩,⟨Z3712,Z7282,Z3712,Z3712⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R Z5130 u20 20) u84 84),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨Z1934,(R Z5839 u117 117),Z1934,Z1934⟩,⟨(R u57 Z2943 57),Z6722,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z3996 u93 93),(R (R Z7757 u28 28) u116 116),(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4429 u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,(R Z5441 u96 96),Z1127,Z1127⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z6130 u28 28),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R Z3234 u64 64),Z6890,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4708,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,(R Z5576 u93 93),Z1461,Z1461⟩,⟨Z2437,Z6370,Z2437,Z2437⟩,⟨Z3545,Z7115,Z3545,Z3545⟩⟩,⟨⟨Z580,(R Z4885 u117 117),Z580,Z580⟩,⟨Z1764,(R Z5704 u117 117),Z1764,Z1764⟩,⟨Z2722,(R Z6558 u28 28),Z2722,Z2722⟩,⟨Z3762,(R Z7510 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5152 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1993 7),Z5964,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),Z6751,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4121 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4168 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),(R (R Z5186 u20 20) u84 84),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6008,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6806,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4490,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5495 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2310,Z6186,Z2310,Z2310⟩,⟨Z3326,Z6920,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R Z4799 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u96 96),(R Z5611 u96 96),(R (R (R Z1603 u87 87) u93 93) u96 96),(R (R (R Z1603 u87 87) u93 93) u96 96)⟩,⟨(R u121 Z2542 121),Z6422,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z7181,Z3609,Z3609⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨(R u108 Z1846 108),(R Z5748 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6622 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3837,(R Z7621 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4319 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,Z5262,Z1046,Z1046⟩,⟨(R u121 Z2126 121),Z6056,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6826,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z296,Z4624,Z296,Z296⟩,⟨(R Z1363 u28 28),(R Z5524 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2354 62),Z6230,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3388,(R (R Z6999 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4830 u96 96),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R Z5645 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z6468,Z2611,Z2611⟩,⟨Z3658,(R Z7248 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5114 u20 20) u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1893,(R Z5784 u117 117),Z1893,Z1893⟩,⟨(R u120 (R u104 Z2907 104) 120),(R Z6704 u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨Z3879,Z7717,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4396 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R Z5424 u93 93),Z1105,Z1105⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6100,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R u126 Z3206 126),(R Z6861 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4671,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1389,(R Z5561 u93 93),Z1389,Z1389⟩,⟨Z2401,(R Z6286 u116 116),Z2401,Z2401⟩,⟨Z3489,Z7056,Z3489,Z3489⟩⟩,⟨⟨Z531,Z4858,Z531,Z531⟩,⟨Z1746,Z5671,Z1746,Z1746⟩,⟨(R Z2660 u116 116),Z6522,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,Z7336,Z3735,Z3735⟩⟩,⟨⟨(R u16 Z777 16),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1949,Z5846,Z1949,Z1949⟩,⟨(R (R u57 Z2948 57) u58 58),Z6728,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨Z4002,Z7800,Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z141,(R Z4437 u96 96),Z141,Z141⟩,⟨(R u7 Z1137 7),Z5449,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6138,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3258,Z6894,Z3258,Z3258⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4732,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1471 u30 30),(R (R Z5583 u93 93) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2441,Z6378,Z2441,Z2441⟩,⟨Z3550,(R Z7128 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u108 Z587 108),Z4892,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1788,Z5711,Z1788,Z1788⟩,⟨Z2731,(R Z6568 u28 28),Z2731,Z2731⟩,⟨Z3780,Z7551,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5165 u20 20) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5976,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u121 Z2964 121),Z6756,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z5220,Z943,Z943⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6024 u116 116),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6810,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4508,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z5505 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2319,(R Z6196 u28 28),Z2319,Z2319⟩,⟨Z3352,(R Z6957 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4812,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5616 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6442 u116 116),Z2560,Z2560⟩,⟨Z3614,(R Z7205 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z5096 u20 20) u84 84),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨(R u108 Z1853 108),Z5762,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2825,Z6632,Z2825,Z2825⟩,⟨Z3860,(R Z7645 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5273 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6066,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 Z3182 62),(R Z6839 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4633 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1370,(R Z5532 u93 93),Z1370,Z1370⟩,⟨(R u62 Z2362 62),Z6244,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7020 u116 116),Z3425,Z3425⟩⟩,⟨⟨Z499,(R Z4836 u96 96),Z499,Z499⟩,⟨(R u65 Z1704 65),Z5653,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,(R Z6488 u116 116),Z2620,Z2620⟩,⟨Z3670,Z7266,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5120 u20 20) u84 84) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1902,Z5818,Z1902,Z1902⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6713,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z3885,(R (R Z7739 u28 28) u116 116),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4405 u93 93) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,(R Z5430 u93 93),Z1114,Z1114⟩,⟨(R u107 Z2226 107),Z6108,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3210 126),Z6871,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨Z1393,(R Z5566 u93 93),Z1393,Z1393⟩,⟨(R Z2423 u43 43),Z6352,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7066 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨Z1756,Z5687,Z1756,Z1756⟩,⟨(R Z2664 u116 116),Z6532,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,(R (R Z7360 u28 28) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5141 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1961 104),(R Z5853 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2952 121),(R Z6738 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4018,(R Z7817 u116 116),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4451 u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1145 7),Z5462,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2281 108),Z6158,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3291 126),Z6900,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4755 u20 20) u84 84) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1554,(R Z5591 u96 96),Z1554,Z1554⟩,⟨Z2454,(R Z6394 u116 116),Z2454,Z2454⟩,⟨Z3568,(R Z7136 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z599,(R Z4900 u117 117),Z599,Z599⟩,⟨Z1792,Z5716,Z1792,Z1792⟩,⟨Z2740,Z6576,Z2740,Z2740⟩,⟨Z3805,Z7581,Z3805,Z3805⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z5171 u20 20) u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2016 71),Z5984,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z6762 u116 116),Z3018,Z3018⟩,(R (R (R Z4139 u20 20) u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4150 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5177 u20 20) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5994,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3031 57),Z6770,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4465 u96 96),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1203 u20 20),Z5472,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2297,Z6168,Z2297,Z2297⟩,⟨Z3318,Z6906,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4761 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1574,(R Z5598 u96 96),Z1574,Z1574⟩,⟨(R u108 (R u104 Z2497 104) 108),Z6408,(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3575,(R Z7156 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z625,(R (R Z5063 u20 20) u84 84),Z625,Z625⟩,⟨Z1818,(R Z5734 u117 117),Z1818,Z1818⟩,⟨(R u62 Z2780 62),(R Z6596 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3821,(R Z7594 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4188 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5245 u96 96),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2105 u43 43),Z6034,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6817,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u14 Z265 14),Z4530,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5513 u93 93) u96 96),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2342,Z6208,Z2342,Z2342⟩,⟨Z3372,Z6975,Z3372,Z3372⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4820 u93 93),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R u1 Z1672 1),(R Z5632 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u58 58),Z6452,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3633,Z7227,Z3633,Z3633⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1871,(R Z5770 u117 117),Z1871,Z1871⟩,⟨(R Z2848 u56 56),Z6650,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R Z7676 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4368,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨(R u108 Z2177 108),Z6076,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3198 126),(R Z6847 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4650,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1377,(R Z5543 u93 93),Z1377,Z1377⟩,⟨(R u126 Z2377 126),Z6260,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z7041,Z3445,Z3445⟩⟩,⟨⟨(R Z519 u43 43),Z4842,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1726,Z5661,Z1726,Z1726⟩,⟨Z2651,Z6498,Z2651,Z2651⟩,⟨Z3707,Z7277,Z3707,Z3707⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R (R (R Z5126 u20 20) u84 84) u96 96),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨(R Z1923 u117 117),Z5831,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z6719,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3966,(R Z7747 u28 28),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4418 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R Z5436 u96 96),Z1124,Z1124⟩,⟨(R u107 Z2241 107),Z6122,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3231,Z6887,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z340 7),Z4703,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5572 u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u107 Z2433 107),(R Z6362 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3522,(R Z7105 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z574,Z4881,Z574,Z574⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨Z2680,(R Z6542 u28 28),Z2680,Z2680⟩,⟨Z3757,Z7385,Z3757,Z3757⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5147 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1977,Z5958,Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6745,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4042,Z7831,Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4163 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R (R Z5182 u20 20) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z2067 104),Z6002,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6794,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4474,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1224 120),Z5488,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2304,Z6180,Z2304,Z2304⟩,⟨Z3323,(R Z6915 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4766 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R Z5606 u96 96),Z1598,Z1598⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3595,(R Z7172 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z5069 u20 20) u84 84) u117 117),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1834,Z5741,Z1834,Z1834⟩,⟨(R u62 Z2792 62),Z6608,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3830,(R Z7610 u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,Z5253,Z1038,Z1038⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6046,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6821,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z292,Z4570,Z292,Z292⟩,⟨Z1358,(R (R Z5520 u93 93) u96 96),Z1358,Z1358⟩,⟨Z2347,Z6224,Z2347,Z2347⟩,⟨Z3384,(R Z6990 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u78 78),(R Z4826 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1692 65),(R (R Z5639 u96 96) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),Z6462,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,Z7237,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1879,Z5777,Z1879,Z1879⟩,⟨(R u120 Z2857 120),(R Z6668 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3876,(R Z7710 u116 116),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4384 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,(R Z5420 u93 93),Z1088,Z1088⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6094 u116 116),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u126 Z3203 126),Z6853,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,(R Z5549 u93 93),Z1384,Z1384⟩,⟨(R u126 Z2388 126),Z6268,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3458,Z7047,Z3458,Z3458⟩⟩,⟨⟨Z525,Z4848,Z525,Z525⟩,⟨Z1739,Z5667,Z1739,Z1739⟩,⟨Z2657,Z6506,Z2657,Z2657⟩,⟨Z3713,Z7313,Z3713,Z3713⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R Z5131 u20 20) u84 84),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1943,Z5841,Z1943,Z1943⟩,⟨(R u57 Z2944 57),Z6723,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z3997 u96 96),(R (R Z7768 u28 28) u116 116),(R Z3997 u96 96),(R Z3997 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4430 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R Z5442 u96 96),Z1128,Z1128⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6132 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R Z3235 u64 64),(R Z6891 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4715 u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1464,(R (R Z5577 u93 93) u117 117),Z1464,Z1464⟩,⟨(R u107 Z2438 107),Z6372,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3546,(R Z7116 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u108 Z581 108),Z4887,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1765,Z5707,Z1765,Z1765⟩,⟨Z2723,(R Z6560 u28 28),Z2723,Z2723⟩,⟨Z3763,(R Z7520 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1995 7),Z5966,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2961 121),Z6752,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4170 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6018,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z3057 121),Z6807,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4494,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5498,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2313,Z6188,Z2313,Z2313⟩,⟨Z3333,(R Z6922 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z431 65),(R Z4800 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1604 u87 87) u96 96),(R Z5612 u96 96),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u121 Z2547 121),Z6424,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z7185,Z3610,Z3610⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1848,(R Z5749 u117 117),Z1848,Z1848⟩,⟨(R u126 Z2815 126),Z6626,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3854,Z7622,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z35,(R Z4320 u96 96),Z35,Z35⟩,⟨Z1047,(R Z5264 u117 117),Z1047,Z1047⟩,⟨(R u121 Z2128 121),Z6058,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6830,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z297 u78 78),Z4630,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1364 u28 28),(R Z5525 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2356 62),Z6232,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3390,Z7009,Z3390,Z3390⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4831 u96 96),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1700 65),(R (R Z5648 u96 96) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u116 116),Z6472,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3663,(R (R Z7255 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,(R Z5785 u117 117),Z1894,Z1894⟩,⟨(R u120 (R u104 Z2912 104) 120),Z6708,(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩,⟨Z3880,(R Z7733 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4399 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5426 u93 93),Z1108,Z1108⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6102,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3207 126),Z6862,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4674,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R (R Z5562 u93 93) u117 117),Z1390,Z1390⟩,⟨Z2404,(R Z6288 u116 116),Z2404,Z2404⟩,⟨Z3498,(R Z7058 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u107 Z535 107),Z4860,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1750,Z5680,Z1750,Z1750⟩,⟨(R Z2661 u116 116),Z6524,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,Z7340,Z3737,Z3737⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z5136 u20 20) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u104 Z1951 104),(R Z5848 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2949 121),(R Z6729 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4004,Z7802,Z4004,Z4004⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4440 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1139 7),Z5453,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6144,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3259,Z6895,Z3259,Z3259⟩⟩,⟨⟨Z387,(R (R Z4751 u20 20) u84 84),Z387,Z387⟩,⟨(R Z1472 u30 30),(R Z5586 u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2444 107),Z6380,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3563,(R Z7130 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u108 Z588 108),Z4893,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R Z1789 u43 43),Z5712,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2732,Z6570,Z2732,Z2732⟩,⟨Z3800,(R Z7568 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5166 u20 20) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5978,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6757,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,(R (R Z5222 u93 93) u96 96),Z958,Z958⟩,⟨(R u104 Z2078 104),Z6026,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3071,Z6811,Z3071,Z3071⟩⟩,⟨⟨Z247,Z4510,Z247,Z247⟩,⟨(R (R Z1282 u90 90) u93 93),Z5508,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2320,Z6198,Z2320,Z2320⟩,⟨Z3353,(R Z6961 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z4813 u93 93) u96 96),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1659,(R Z5625 u96 96),Z1659,Z1659⟩,⟨Z2572,(R Z6444 u116 116),Z2572,Z2572⟩,⟨Z3615,Z7208,Z3615,Z3615⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R Z5097 u20 20) u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z5764 u117 117),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨Z2836,Z6642,Z2836,Z2836⟩,⟨Z3861,(R (R Z7650 u28 28) u116 116),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4351,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5275,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6068,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 Z3191 62),(R Z6840 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4636 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1372,(R Z5534 u93 93),Z1372,Z1372⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6248,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3427,Z7021,Z3427,Z3427⟩⟩,⟨⟨Z514,(R Z4837 u96 96),Z514,Z514⟩,⟨Z1706,Z5655,Z1706,Z1706⟩,⟨Z2623,Z6490,Z2623,Z2623⟩,⟨Z3674,(R Z7270 u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1919,(R Z5819 u117 117),Z1919,Z1919⟩,⟨(R u120 (R u104 Z2924 104) 120),Z6714,(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩,⟨Z3886,(R Z7740 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4407 u93 93) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1116,(R Z5431 u96 96),Z1116,Z1116⟩,⟨(R u107 Z2230 107),Z6114,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3211,(R Z6872 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z335 7),Z4691,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1430,(R Z5567 u93 93),Z1430,Z1430⟩,⟨Z2425,Z6354,Z2425,Z2425⟩,⟨Z3506,Z7083,Z3506,Z3506⟩⟩,⟨⟨(R u16 Z547 16),(R Z4864 u117 117),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨Z1757,(R Z5689 u117 117),Z1757,Z1757⟩,⟨Z2665,(R Z6534 u28 28),Z2665,Z2665⟩,⟨Z3752,Z7367,Z3752,Z3752⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5142 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1963 104),(R Z5858 u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2953 121),Z6739,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4022,Z7820,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4452 u96 96),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),Z5463,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 Z2287 108),Z6160,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6901,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4756 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z5592 u96 96),Z1557,Z1557⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),Z6398,(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,⟨Z3569,Z7145,Z3569,Z3569⟩⟩,⟨⟨(R u14 Z605 14),Z4903,(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u107 Z1799 107),Z5725,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2744,Z6580,Z2744,Z2744⟩,⟨Z3806,(R Z7588 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5172 u20 20) u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2018 71),Z5986,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6766,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4140 u20 20) u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32915 ok32915)
