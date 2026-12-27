import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s25463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864774695634141208) (lf 90117) (lf 90117)) (node (lf 3288702989) (lf 8412724216084984234060) (lf 3288702989) (lf 3288702989)) (node (lf 14295916739) (lf 7305703368091958116372) (lf 14295916739) (lf 14295916739)) (lf 3260711)) (node (node (lf 900803497552822404) (lf 1116987273641295912) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106115288719513) (lf 134700107235348) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820749) (lf 108857557303328) (lf 6241820749) (lf 6241820749)) (lf 3227993)) (node (node (lf 1204243) (lf 8043681230626878980140) (lf 1204243) (lf 1204243)) (node (lf 125907840311491) (lf 1103496271203270726) (lf 125907840311491) (lf 125907840311491)) (lf 15503777959) (lf 864774695634010123)) (node (node (lf 2214846487) (lf 1035927976967716918) (lf 2214846487) (lf 2214846487)) (node (lf 59928551710789) (lf 909801897425715208) (lf 59928551710789) (lf 59928551710789)) (lf 25502253148) (lf 954873077803057159))) (node (node (node (lf 1597573) (lf 8486276976612030644248) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 9150621005030519259220) (lf 4228243499) (lf 4228243499)) (node (lf 12544200348022960848916) (lf 765696601867108374) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3506485)) (node (node (lf 11610988677) (lf 1116998268757737512) (lf 11610988677) (lf 11610988677)) (node (lf 1564735) (lf 1103486372645683226) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 7305766428382346068006) (lf 15101321435) (lf 15101321435)) (lf 3375461)) (node (node (lf 10268876933) (lf 8486457131592242069548) (lf 10268876933) (lf 10268876933)) (node (lf 1630279) (lf 666607517547266056) (lf 1630279) (lf 1630279)) (lf 61030076604459) (lf 112159246352424)) (node (node (lf 352291) (lf 8412670166292385923136) (lf 352291) (lf 352291)) (node (lf 990906280989720716) (lf 666609716570521612) (lf 990906280989720716) (lf 990906280989720716)) (lf 3326211) (lf 1008918476045942860))) (node (node (node (lf 4630585349) (lf 7527172385566955733016) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622125) (lf 1103458883646619656) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769429) (lf 891820483057057814) (lf 66526963769429) (lf 66526963769429)) (lf 3522881)) (node (node (lf 1187975) (lf 116555346772008) (lf 1187975) (lf 1187975)) (node (lf 106115691421873) (lf 1103490771497566246) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944728738600517712) (lf 101166881636400) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391859)) (node (node (lf 18143619751945) (lf 9150620983040286703660) (lf 18143619751945) (lf 18143619751945)) (node (lf 48933166964745) (lf 936823494652723208) (lf 48933166964745) (lf 48933166964745)) (lf 1958063) (lf 900814492534374444)) (node (node (lf 30239321546787) (lf 8265060189303468556360) (lf 30239321546787) (lf 30239321546787)) (node (lf 13893198023) (lf 7305703363693911605260) (lf 13893198023) (lf 13893198023)) (lf 3326221) (lf 1117009264881107028))) (node (node (node (lf 319495) (lf 8486511163792654336024) (lf 319495) (lf 319495)) (node (lf 12282388627) (lf 1103512759717183496) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955624935450) (lf 101165405241370) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293515)) (node (node (lf 2214731789) (lf 8043600165833586163756) (lf 2214731789) (lf 2214731789)) (node (lf 13624729795) (lf 134703329247300) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 936853182003937342) (lf 15504007363) (lf 15504007363)) (lf 3441021)) (node (node (lf 14698111123) (lf 8043735279319965663286) (lf 14698111123) (lf 14698111123)) (node (lf 14027399305) (lf 792708307113869320) (lf 14027399305) (lf 14027399305)) (lf 1859763) (lf 1116987274916986924)) (node (node (lf 3288670247) (lf 1008916274808094792) (lf 3288670247) (lf 3288670247)) (node (lf 15101206735) (lf 909808493555613716) (lf 15101206735) (lf 15101206735)) (lf 3326231) (lf 123152416636939)))) (node (node (node (node (lf 155655) (lf 981868287690604568) (lf 155655) (lf 155655)) (node (lf 103915728511117) (lf 9150611993433217990732) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728659) (lf 101165002588180) (lf 1728659) (lf 1728659)) (lf 3195179)) (node (node (lf 221195) (lf 1008906378532012072) (lf 221195) (lf 221195)) (node (lf 105565532897432) (lf 134701583253526) (lf 105565532897432) (lf 105565532897432)) (node (lf 14832853197) (lf 765703202024013862) (lf 14832853197) (lf 14832853197)) (lf 3440987)) (node (node (lf 1812127763) (lf 900814490588217388) (lf 1812127763) (lf 1812127763)) (node (lf 125908377215173) (lf 134704133767248) (lf 125908377215173) (lf 125908377215173)) (lf 1892581) (lf 981868290710913048)) (node (node (lf 4228112411) (lf 8265042170506912530496) (lf 4228112411) (lf 4228112411)) (node (lf 100344827939109294114947140) (lf 666609712141336588) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16376365244) (lf 1026930675263766600))) (node (node (node (lf 1597575) (lf 7527091320773662916632) (lf 1597575) (lf 1597575)) (node (lf 7449600047) (lf 8486529214475047567450) (lf 7449600047) (lf 7449600047)) (node (lf 1098999269653364932) (lf 12348293142) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3522871)) (node (node (lf 139275) (lf 1026930672914726952) (lf 139275) (lf 139275)) (node (lf 11732417495893667069982) (lf 134701314785312) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101321375) (lf 7674737338654227218470) (lf 15101321375) (lf 15101321375)) (lf 3506533)) (node (node (lf 84022336846697872777953286) (lf 8412697176895033917484) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736546106338197510) (lf 101164196741128) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7315742821) (lf 119856096297000)) (node (node (lf 15235080355) (lf 8412697187890150195264) (lf 15235080355) (lf 15235080355)) (node (lf 6376005711) (lf 891789696731103244) (lf 6376005711) (lf 6376005711)) (lf 3547567) (lf 1117004866834595916))) (node (node (node (lf 172037) (lf 8486403077401597247512) (lf 172037) (lf 172037)) (node (lf 91880723694654925561987088) (lf 134699301470216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426865689) (lf 114355115524118) (lf 66526426865689) (lf 66526426865689)) (lf 3227973)) (node (node (lf 1302667) (lf 1117012562409111592) (lf 1302667) (lf 1302667)) (node (lf 106115624304816) (lf 1103512761730449446) (lf 106115624304816) (lf 106115624304816)) (node (lf 123710025212113) (lf 7453376415266868084784) (lf 123710025212113) (lf 123710025212113)) (lf 3375481)) (node (node (lf 10330573015638421438472) (lf 7822320307239519846454) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 48933703852041) (lf 7231871349203642138632) (lf 48933703852041) (lf 48933703852041)) (lf 1958065) (lf 981879286095626284)) (node (node (lf 56628540203047) (lf 9150503904843137646664) (lf 56628540203047) (lf 56628540203047)) (node (lf 16040714439) (lf 81366008119316) (lf 16040714439) (lf 16040714439)) (lf 3260687) (lf 1008926172627337306))) (node (node (node (lf 1630343) (lf 9150611964845915668504) (lf 1630343) (lf 1630343)) (node (lf 34638307581975) (lf 1103473177566429196) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 891803990382395424) (lf 122610245001371) (lf 122610245001371)) (lf 3178833)) (node (node (lf 3288473609) (lf 819749697295401004) (lf 3288473609) (lf 3288473609)) (node (lf 15235375299) (lf 16443179096) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520133) (lf 7674755369545411149892) (lf 59930162520133) (lf 59930162520133)) (lf 3383707)) (node (node (lf 12684845197) (lf 954863183674900534) (lf 12684845197) (lf 12684845197)) (node (lf 99740291179273090748661770) (lf 101164197281800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007269) (lf 1008906381149601846)) (node (node (lf 1400875) (lf 9150611991234194735176) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 6272640663966070390804) (lf 15101206733) (lf 15101206733)) (lf 3277083) (lf 1035953267681312868)))) (node (node (node (node (lf 286739) (lf 83569997578264) (lf 286739) (lf 286739)) (node (lf 103365704237196) (lf 8412697198885266473044) (lf 103365704237196) (lf 103365704237196)) (node (lf 48933972369429) (lf 7453376399873705295892) (lf 48933972369429) (lf 48933972369429)) (lf 3178801)) (node (node (lf 1269899) (lf 1116992771199516712) (lf 1269899) (lf 1269899)) (node (lf 136352328261784) (lf 134703462531094) (lf 136352328261784) (lf 136352328261784)) (node (lf 1843421) (lf 855785095410728998) (lf 1843421) (lf 1843421)) (lf 3162463)) (node (node (lf 12013756563) (lf 8265060173910305767468) (lf 12013756563) (lf 12013756563)) (node (lf 125907840311429) (lf 5460866824533992112136) (lf 125907840311429) (lf 125907840311429)) (lf 1892553) (lf 83571944275992)) (node (node (lf 14966579355) (lf 8043699256020504772672) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 6272559594774731063308) (lf 112713566560397) (lf 112713566560397)) (lf 1818814) (lf 1117002667811340360))) (node (node (node (lf 1335443) (lf 8412535036313332006936) (lf 1335443) (lf 1335443)) (node (lf 16040468655) (lf 8486529217773582450784) (lf 16040468655) (lf 16040468655)) (node (lf 1098999269653250196) (lf 101166210138134) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3473723)) (node (node (lf 253963) (lf 954875276826345512) (lf 253963) (lf 253963)) (node (lf 12819292335) (lf 134703328296992) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 828759099868315690) (lf 14967070927) (lf 14967070927)) (lf 3441003)) (node (node (lf 10256632915856606773254) (lf 8412724198492798189612) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15503777987) (lf 74772696449032) (lf 15503777987) (lf 15503777987)) (lf 7315693613) (lf 126452897726504)) (node (node (lf 368675) (lf 9150593972437638709312) (lf 368675) (lf 368675)) (node (lf 7449731147) (lf 891789696731185164) (lf 7449731147) (lf 7449731147)) (lf 3260681) (lf 1008922873824018516))) (node (node (node (lf 10000343173) (lf 9150503878454858579992) (lf 10000343173) (lf 10000343173)) (node (lf 11879702701) (lf 134702523547656) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 7453232287984164061210) (lf 66526426767385) (lf 66526426767385)) (lf 3211591)) (node (node (lf 1433735) (lf 125351439925288) (lf 1433735) (lf 1433735)) (node (lf 4765294659) (lf 134701583630378) (lf 4765294659) (lf 4765294659)) (node (lf 15101296848) (lf 107764488273988) (lf 15101296848) (lf 15101296848)) (lf 3473785)) (node (node (lf 12349284500) (lf 9150485880549023481910) (lf 12349284500) (lf 12349284500)) (node (lf 13490512069) (lf 6494019600652427411464) (lf 13490512069) (lf 13490512069)) (lf 974947) (lf 1026915282369413164)) (node (node (lf 88859811120685952352403462) (lf 8486457146985404858440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 53331750395977) (lf 891794094777614356) (lf 53331750395977) (lf 53331750395977)) (lf 3195157) (lf 1035947767908483083))) (node (node (node (lf 79790579942186610048679940) (lf 900814488306286632) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 105015777091763) (lf 134699570364428) (lf 105015777091763) (lf 105015777091763)) (node (lf 990912328639266970) (lf 891809487940616224) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293521)) (node (node (lf 5436219409) (lf 7822284272944942678060) (lf 5436219409) (lf 5436219409)) (node (lf 46734143692867) (lf 1103496270666399806) (lf 46734143692867) (lf 46734143692867)) (node (lf 1892455) (lf 999907975236354118) (lf 1892455) (lf 1892455)) (lf 123154362793995)) (node (node (lf 103364428988556) (lf 8486484158687564480566) (lf 103364428988556) (lf 103364428988556)) (node (lf 8043708269824413548682) (lf 7305793433487435923464) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7986798647) (lf 900825487650652224)) (node (node (lf 783720904639398026) (lf 8043735291414593568844) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399313) (lf 7305658332095684329492) (lf 14027399313) (lf 14027399313)) (lf 3244321) (lf 1117018061242564708)))) (node (node (node (node (lf 1106053) (lf 7527046284777389129752) (lf 1106053) (lf 1106053)) (node (lf 3288719399) (lf 9150593983432754987092) (lf 3288719399) (lf 3288719399)) (node (lf 51133264076821) (lf 8781559987581718446100) (lf 51133264076821) (lf 51133264076821)) (lf 3375413)) (node (node (lf 9887797105876965343236) (lf 1008911876090232872) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 21072527386) (lf 134700509429786) (lf 21072527386) (lf 21072527386)) (node (lf 1826911) (lf 936849888703545382) (lf 1826911) (lf 1826911)) (lf 3408225)) (node (node (lf 5704458261) (lf 9150503889449974857772) (lf 5704458261) (lf 5704458261)) (node (lf 8412634141899923931268) (lf 630578720528236552) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16711983305) (lf 100064618266664)) (node (node (lf 10625756950164884619280) (lf 918839884214009920) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 990906280989769924) (lf 7231790286609372577804) (lf 990906280989769924) (lf 990906280989769924)) (lf 3195139) (lf 954875280517398604))) (node (node (node (lf 1089541) (lf 7822284261949826400280) (lf 1089541) (lf 1089541)) (node (lf 12819226791) (lf 1117015860944126048) (lf 12819226791) (lf 12819226791)) (node (lf 1720518) (lf 891809487940616214) (lf 1720518) (lf 1720518)) (lf 3350935)) (node (node (lf 647199) (lf 981901273039798312) (lf 647199) (lf 647199)) (node (lf 35738356162593) (lf 1103475378334548006) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 7674737340853250474026) (lf 53332690018385) (lf 53332690018385)) (lf 3309935)) (node (node (lf 48929945346069) (lf 8486529189186280128556) (lf 48929945346069) (lf 48929945346069)) (node (lf 48933166964805) (lf 792708304429383688) (lf 48933166964805) (lf 48933166964805)) (lf 1648378493627121710) (lf 136348502523944)) (node (node (lf 827433) (lf 9150620994035402981440) (lf 827433) (lf 827433)) (node (lf 14027448523) (lf 828755799320117260) (lf 14027448523) (lf 14027448523)) (lf 3195149) (lf 1035944471588290644))) (node (node (node (lf 13221666949) (lf 9150539907251877609496) (lf 13221666949) (lf 13221666949)) (node (lf 11879686289) (lf 1103492968507588616) (lf 11879686289) (lf 11879686289)) (node (lf 51133398212635) (lf 7305676349792728727578) (lf 51133398212635) (lf 51133398212635)) (lf 3342663)) (node (node (lf 1695919) (lf 136347495776296) (lf 1695919) (lf 1695919)) (node (lf 13356277955) (lf 1103492971191943216) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 130854232637528) (lf 7181492323) (lf 7181492323)) (lf 3219847)) (node (node (lf 1269787) (lf 8412634131997808754742) (lf 1269787) (lf 1269787)) (node (lf 13490512009) (lf 765686709349597192) (lf 13490512009) (lf 13490512009)) (lf 2007267) (lf 94565113888779)) (node (node (lf 1035923583015338118) (lf 8486484168583169130568) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396644407632502292496) (lf 1071938082556788756) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3211543) (lf 1117012563684425818))) (node (node (node (lf 110511187435657) (lf 1008900880973791272) (lf 110511187435657) (lf 110511187435657)) (node (lf 104465954169010) (lf 1103473178103300116) (lf 104465954169010) (lf 104465954169010)) (node (lf 6241869909) (lf 891820483057057824) (lf 6241869909) (lf 6241869909)) (lf 3391829)) (node (node (lf 11879456905) (lf 864785693569187884) (lf 11879456905) (lf 11879456905)) (node (lf 55531042086981) (lf 1103496271069052996) (lf 55531042086981) (lf 55531042086981)) (lf 15504007367) (lf 774702701744422923)) (node (node (lf 990895282450497676) (lf 1008906379203444790) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 981897982089117834) (lf 7453376393276635529224) (lf 981897982089117834) (lf 981897982089117834)) (lf 206716307161176) (lf 1026926277217255488)) (node (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 8781397857995132813332) (lf 6107603027) (lf 6107603027)) (lf 3260709) (lf 136347495776267))))) (node (node (node (node (node (lf 155653) (lf 900803493189976088) (lf 155653) (lf 155653)) (node (lf 7315267629) (lf 1008918473831350348) (lf 7315267629) (lf 7315267629)) (node (lf 14295916691) (lf 7453277320681902964756) (lf 14295916691) (lf 14295916691)) (lf 3309863)) (node (node (lf 900803498022609030) (lf 918834384642424872) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 136902151184567) (lf 1103512760522489876) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839366271999406669900) (lf 114355115524128) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3277145)) (node (node (lf 1543675923) (lf 8265042159511796252716) (lf 1543675923) (lf 1543675923)) (node (lf 125908377182403) (lf 134703462678598) (lf 125908377182403) (lf 125908377182403)) (lf 127008828350631) (lf 900803497418096664)) (node (node (lf 4228128799) (lf 9150620988537844842550) (lf 4228128799) (lf 4228128799)) (node (lf 42336231399437) (lf 936823495189987336) (lf 42336231399437) (lf 42336231399437)) (lf 2007261) (lf 954873081225707592))) (node (node (node (lf 1138823) (lf 774702705905336344) (lf 1138823) (lf 1138823)) (node (lf 7449468971) (lf 8412724223781565628506) (lf 7449468971) (lf 7449468971)) (node (lf 12544200349672429617172) (lf 891797393312530454) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3522869)) (node (node (lf 13758472325) (lf 918844280247222312) (lf 13758472325) (lf 13758472325)) (node (lf 4362592311) (lf 1103492969715548186) (lf 4362592311) (lf 4362592311)) (node (lf 15101321435) (lf 7305793449980110340134) (lf 15101321435) (lf 15101321435)) (lf 3391845)) (node (node (lf 14295441557) (lf 954857686116761644) (lf 14295441557) (lf 14295441557)) (node (lf 12027628456416746422278) (lf 74768938352648) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 13355938164705535475786) (lf 116557292929064)) (node (node (lf 2886000675) (lf 954868681233039424) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 8191020978444014092300) (lf 1695823) (lf 1695823)) (lf 3350935) (lf 1035940071326973963))) (node (node (node (lf 1409392645) (lf 7822320290746845429784) (lf 1409392645) (lf 1409392645)) (node (lf 35737416622121) (lf 1103463281693196296) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332377) (lf 936857579513495574) (lf 53332287332377) (lf 53332287332377)) (lf 3547567)) (node (node (lf 1302673) (lf 1117009263874179112) (lf 1302673) (lf 1302673)) (node (lf 106115691389105) (lf 1103492970520854566) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517664) (lf 1071957878195994672) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424627)) (node (node (lf 48930482233365) (lf 1116987273641803820) (lf 48930482233365) (lf 48930482233365)) (node (lf 48933703852101) (lf 74772696530952) (lf 48933703852101) (lf 48933703852101)) (lf 16040911055) (lf 918828891312324652)) (node (node (lf 30239724216359) (lf 8412634141893413404744) (lf 30239724216359) (lf 30239724216359)) (node (lf 14966972619) (lf 7305766414088694906892) (lf 14966972619) (lf 14966972619)) (lf 3162383) (lf 1117009263874179083))) (node (node (node (lf 581639) (lf 1008889886529028120) (lf 581639) (lf 581639)) (node (lf 100067571941522) (lf 1103463281961631756) (lf 100067571941522) (lf 100067571941522)) (node (lf 12765561280206010400794) (lf 7674737332057157451802) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3342667)) (node (node (lf 3288473613) (lf 8264961094718503436332) (lf 3288473613) (lf 3288473613)) (node (lf 14161600707) (lf 134703463465030) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7674737355146901635140) (lf 15504007331) (lf 15504007331)) (lf 3473789)) (node (node (lf 981871590588432522) (lf 8265096208204882935862) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 936859236700815496) (lf 891813890416492552) (lf 936859236700815496) (lf 936859236700815496)) (lf 1728691) (lf 900819990092513334)) (node (node (lf 2751782921) (lf 9150593976835685220424) (lf 2751782921) (lf 2751782921)) (node (lf 123709085556937) (lf 936830091722489876) (lf 123709085556937) (lf 123709085556937)) (lf 3408153) (lf 1117015861950873696)))) (node (node (node (node (lf 155659) (lf 1008889885857480728) (lf 155659) (lf 155659)) (node (lf 103365905588394) (lf 9150621000632472748108) (lf 103365905588394) (lf 103365905588394)) (node (lf 14698569923) (lf 7674701299961603538964) (lf 14698569923) (lf 14698569923)) (lf 3244331)) (node (node (lf 352267) (lf 1026920777309929512) (lf 352267) (lf 352267)) (node (lf 136352328261814) (lf 16443179030) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810651) (lf 828759099599880230) (lf 1810651) (lf 1810651)) (lf 3490139)) (node (node (lf 5570256915) (lf 9150485875051465343020) (lf 5570256915) (lf 5570256915)) (node (lf 117111478853765) (lf 1103512764549021776) (lf 117111478853765) (lf 117111478853765)) (lf 16711999717) (lf 1008889888475185176)) (node (node (lf 4228112407) (lf 900825485704495168) (lf 4228112407) (lf 4228112407)) (node (lf 114912724082885) (lf 5682263784414951669772) (lf 114912724082885) (lf 114912724082885)) (lf 16040845503) (lf 1035937874518523976))) (node (node (node (lf 1204363) (lf 7822239225953552613400) (lf 1204363) (lf 1204363)) (node (lf 11879702699) (lf 1026940568922259546) (lf 11879702699) (lf 11879702699)) (node (lf 1098999269653364884) (lf 108856349032470) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3359035)) (node (node (lf 253969) (lf 1035937872303685672) (lf 253969) (lf 253969)) (node (lf 12953575607) (lf 134701583253536) (lf 12953575607) (lf 12953575607)) (node (lf 14967070927) (lf 891803991590617126) (lf 14967070927) (lf 14967070927)) (lf 3359079)) (node (node (lf 10256524826167014998022) (lf 8486484153190006341676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13490512067) (lf 882780298318888968) (lf 13490512067) (lf 13490512067)) (lf 7315742797) (lf 123154362794024)) (node (node (lf 12013887651) (lf 981890278997311552) (lf 12013887651) (lf 12013887651)) (node (lf 7449747535) (lf 6272586616372495335436) (lf 7449747535) (lf 7449747535)) (lf 3178761) (lf 1117004865827602443))) (node (node (node (lf 4630683653) (lf 900803495471939608) (lf 4630683653) (lf 4630683653)) (node (lf 11215841098488869093392) (lf 1103473177297993736) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769417) (lf 765696601867157530) (lf 66526963769417) (lf 66526963769417)) (lf 3260741)) (node (node (lf 1433739) (lf 1026943867054456872) (lf 1433739) (lf 1433739)) (node (lf 106115624272048) (lf 134702523826218) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101313244) (lf 7674737344151785357360) (lf 15101313244) (lf 15101313244)) (lf 3408249)) (node (node (lf 101715094446217) (lf 8043681236124437119030) (lf 101715094446217) (lf 101715094446217)) (node (lf 12101460473106039095364) (lf 7305658325498614562824) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16040730801) (lf 1008900883591462956)) (node (node (lf 88858040197222780681601030) (lf 8043735289215570313288) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040845519) (lf 747678904554274836) (lf 16040845519) (lf 16040845519)) (lf 3293455) (lf 1026940568519524363))) (node (node (node (lf 1122313) (lf 1116976278525526040) (lf 1122313) (lf 1122313)) (node (lf 1396180759832092710) (lf 134702523580428) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 120410684874907) (lf 936839987327189024) (lf 120410684874907) (lf 120410684874907)) (lf 3211601)) (node (node (lf 5435957257) (lf 9150404810258172526636) (lf 5435957257) (lf 5435957257)) (node (lf 8338874188302428700867) (lf 134705074077790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603340847750594628) (lf 936856480538820676) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 83571943604235)) (node (node (lf 14832328845) (lf 9150539923744552026166) (lf 14832328845) (lf 14832328845)) (node (lf 99740291233317385788735498) (lf 1071957875511640072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007253) (lf 1026920779659116598)) (node (node (lf 7181017131) (lf 1035937872572366920) (lf 7181017131) (lf 7181017131)) (node (lf 14027432081) (lf 6494001592850987663380) (lf 14027432081) (lf 14027432081)) (lf 3326235) (lf 1035953265466703883)))) (node (node (node (node (lf 548883) (lf 1116976278524985368) (lf 548883) (lf 548883)) (node (lf 103365905588364) (lf 8412724220483030745172) (lf 103365905588364) (lf 103365905588364)) (node (lf 51132995625029) (lf 7674737328758622568468) (lf 51132995625029) (lf 51132995625029)) (lf 3211569)) (node (node (lf 1400971) (lf 918839882200645672) (lf 1400971) (lf 1400971)) (node (lf 4228210715) (lf 134703730999318) (lf 4228210715) (lf 4228210715)) (node (lf 14832804045) (lf 882806693175001126) (lf 14832804045) (lf 14832804045)) (lf 3277151)) (node (node (lf 14161240211) (lf 8412634126500250615852) (lf 14161240211) (lf 14161240211)) (node (lf 125908377182341) (lf 630578716099051528) (lf 125908377182341) (lf 125908377182341)) (lf 16711999689) (lf 1116976279532273688)) (node (node (lf 14966841503) (lf 8265060184905422045248) (lf 14966841503) (lf 14966841503)) (node (lf 121510062301381) (lf 6493920523659648335884) (lf 121510062301381) (lf 121510062301381)) (lf 15973728446) (lf 1117002668079775816))) (node (node (node (lf 1597587) (lf 819738702179123224) (lf 1597587) (lf 1597587)) (node (lf 11745452199) (lf 1026943867457142880) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 891803990382395414) (lf 14967005383) (lf 14967005383)) (lf 3506491)) (node (node (lf 385035) (lf 1008918473160097832) (lf 385035) (lf 385035)) (node (lf 12819292319) (lf 134703462531104) (lf 12819292319) (lf 12819292319)) (node (lf 1827023) (lf 101166478983210) (lf 1827023) (lf 1827023)) (lf 3457387)) (node (node (lf 1253401) (lf 8486511174787770613804) (lf 1253401) (lf 1253401)) (node (lf 8486430125394151096454) (lf 6272586614173472079880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7315497005) (lf 126450682626059)) (node (node (lf 827427) (lf 1026926275271098432) (lf 827427) (lf 827427)) (node (lf 6375989319) (lf 909804095509102604) (lf 6375989319) (lf 6375989319)) (lf 3293449) (lf 1008922874092453972))) (node (node (node (lf 13221568645) (lf 8265096191712208519192) (lf 13221568645) (lf 13221568645)) (node (lf 12953460911) (lf 1103486371437723656) (lf 12953460911) (lf 12953460911)) (node (lf 12691792317210304249880) (lf 6494019610548032061466) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227975)) (node (node (lf 1695879) (lf 1117018059967332392) (lf 1695879) (lf 1695879)) (node (lf 5033730115) (lf 1103512761998884906) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 936857586492899398) (lf 1859683) (lf 1859683)) (lf 3506553)) (node (node (lf 101165338624136) (lf 7822338321638029361206) (lf 101165338624136) (lf 101165338624136)) (node (lf 110514274869385) (lf 828755799051681800) (lf 110514274869385) (lf 110514274869385)) (lf 974931) (lf 1035922479140667403)) (node (node (lf 127005875298467) (lf 954873079279550536) (lf 127005875298467) (lf 127005875298467)) (node (lf 53331750363153) (lf 909808493555531796) (lf 53331750363153) (lf 53331750363153)) (lf 3227925) (lf 1035947770391609434))) (node (node (node (lf 79791760533807327459983364) (lf 918828887084204072) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101717107957927) (lf 1103512759985618956) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 96762929217568) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342673)) (node (node (lf 9731940489) (lf 8043645201829859950636) (lf 9731940489) (lf 9731940489)) (node (lf 46734412161093) (lf 134702925807678) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 1071965570348023878) (lf 61029808136231) (lf 61029808136231)) (lf 126452897726475)) (node (node (lf 120956615032972) (lf 981884781439172662) (lf 120956615032972) (lf 120956615032972)) (node (lf 927853687049044106) (lf 7674728314962298044424) (lf 927853687049044106) (lf 927853687049044106)) (lf 2039929) (lf 954868679756480523)) (node (node (lf 95669055742090) (lf 8265096220299510841420) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101206673) (lf 7453232284685629177876) (lf 15101206673) (lf 15101206673)) (lf 3277089) (lf 126450951569419)))) (node (node (node (node (lf 1138821) (lf 7822194189957278826520) (lf 1138821) (lf 1138821)) (node (lf 4228259887) (lf 8486529211176512684116) (lf 4228259887) (lf 4228259887)) (node (lf 48933972254741) (lf 936830092259754004) (lf 48933972254741) (lf 48933972254741)) (lf 3391797)) (node (node (lf 81000834017446539126980612) (lf 1026926274868150312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953559213) (lf 1103473178505953306) (lf 12953559213) (lf 12953559213)) (node (lf 12913153249393756454942) (lf 101166210547750) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440993)) (node (node (lf 10182981044251920580612) (lf 8043735273822407524396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8412670170696942895236) (lf 666607513789169672) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2040009) (lf 100059182333963)) (node (node (lf 87046201075363972919787536) (lf 9150503900445091135552) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 936861435992506508) (lf 7305577262904345001996) (lf 936861435992506508) (lf 936861435992506508)) (lf 3252619) (lf 981896878013235276))) (node (node (node (lf 872488965) (lf 8265006119719660945432) (lf 872488965) (lf 872488965)) (node (lf 16040452263) (lf 9150621013826612281444) (lf 16040452263) (lf 16040452263)) (node (lf 1818822) (lf 96762929217558) (lf 1818822) (lf 1818822)) (lf 3375425)) (node (node (lf 647215) (lf 1008922871206674472) (lf 647215) (lf 647215)) (node (lf 175926223028272) (lf 1103478676869480486) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018337) (lf 891806190613872682) (lf 53332690018337) (lf 53332690018337)) (lf 3342703)) (node (node (lf 18143619768329) (lf 1026915280154820652) (lf 18143619768329) (lf 18143619768329)) (node (lf 40136939708425) (lf 101164196823048) (lf 40136939708425) (lf 40136939708425)) (lf 1648378493358686254) (lf 136347495235595)) (node (node (lf 368645) (lf 1116998268758081600) (lf 368645) (lf 368645)) (node (lf 14027448519) (lf 7453250294686092181516) (lf 14027448519) (lf 14027448519)) (lf 3244301) (lf 1035944469373550603))) (node (node (node (lf 1105927) (lf 8412697165899917639704) (lf 1105927) (lf 1105927)) (node (lf 12953460881) (lf 1103496267042521096) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 7453250302382673575962) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 7600842271574581133446) (lf 7379517379178834346028) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 13624713411) (lf 1103496269726875696) (lf 13624713411) (lf 13624713411)) (node (lf 15504023779) (lf 7305793463174249873470) (lf 15504023779) (lf 15504023779)) (lf 3375485)) (node (node (lf 6107160603) (lf 8486421108292781178934) (lf 6107160603) (lf 6107160603)) (node (lf 14027399365) (lf 828759097586614280) (lf 14027399365) (lf 14027399365)) (lf 2007251) (lf 94567328989228)) (node (node (lf 1035927981061849222) (lf 981894677043822664) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12396644407632502259728) (lf 765693303332274196) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227927) (lf 1026943869403299936))) (node (node (node (lf 684626317392527492) (lf 1026915279751708712) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101167352135846) (lf 134702523645972) (lf 101167352135846) (lf 101167352135846)) (node (lf 6241869901) (lf 936856480001851424) (lf 6241869901) (lf 6241869901)) (lf 3473749)) (node (node (lf 14026940553) (lf 9150449846254446313516) (lf 14026940553) (lf 14026940553)) (node (lf 97926090784102505085681668) (lf 134703328460868) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15504007335) (lf 774702708119928856)) (node (node (lf 120958896734348) (lf 9150593966940080570422) (lf 120958896734348) (lf 120958896734348)) (node (lf 1679437) (lf 7674737322161552801800) (lf 1679437) (lf 1679437)) (lf 25233924184) (lf 918844280247222279)) (node (node (lf 3288703019) (lf 8265123241897275113548) (lf 3288703019) (lf 3288703019)) (node (lf 12470404363979179180050) (lf 6494019607249497178132) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3162407) (lf 136348770959466))))) (node (node (node (node (node (lf 286725) (lf 918817891967893528) (lf 286725) (lf 286725)) (node (lf 103915728511147) (lf 9150593979034708475980) (lf 103915728511147) (lf 103915728511147)) (node (lf 1794259) (lf 7674638249566820237332) (lf 1794259) (lf 1794259)) (lf 3326247)) (node (node (lf 1138699) (lf 954863182198259752) (lf 1138699) (lf 1138699)) (node (lf 136901614297241) (lf 134700509380630) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 828755801064947750) (lf 15101305051) (lf 15101305051)) (lf 3359067)) (node (node (lf 1812111379) (lf 8412616112101741101100) (lf 1812111379) (lf 1812111379)) (node (lf 117111747322053) (lf 1103512763877933126) (lf 117111747322053) (lf 117111747322053)) (lf 131407143297191) (lf 918817895927611416)) (node (node (lf 6375612447) (lf 1116992771199942710) (lf 6375612447) (lf 6375612447)) (node (lf 59928820162629) (lf 999873890375893000) (lf 59928820162629) (lf 59928820162629)) (lf 2007229) (lf 981894678989979720))) (node (node (node (lf 1204359) (lf 9150359763266782461976) (lf 1204359) (lf 1204359)) (node (lf 4228243495) (lf 8486511200076538052698) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 909811792090447894) (lf 117112149942421) (lf 117112149942421)) (lf 3359031)) (node (node (lf 13758734477) (lf 954873077803057192) (lf 13758734477) (lf 13758734477)) (node (lf 4362592287) (lf 1103496268250480666) (lf 4362592287) (lf 4362592287)) (node (lf 1843423) (lf 7674728331454972461094) (lf 1843423) (lf 1843423)) (lf 3424613)) (node (node (lf 14295408773) (lf 9150539918246993887276) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 747672307484508168) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13355938164705535475754) (lf 116557561364520)) (node (node (lf 11476983971) (lf 9150539929242110165056) (lf 11476983971) (lf 11476983971)) (node (lf 5436465227) (lf 8781316788803793485836) (lf 5436465227) (lf 5436465227)) (lf 3449251) (lf 112157300195339))) (node (node (node (lf 106501) (lf 8265042148516679974936) (lf 106501) (lf 106501)) (node (lf 35737416605737) (lf 134699301388296) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 108857557303318) (lf 66526426865737) (lf 66526426865737)) (lf 3178821)) (node (node (lf 1433745) (lf 1008926169741606952) (lf 1433745) (lf 1433745)) (node (lf 106115557171377) (lf 1103496269055787046) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738332016672) (lf 7305793455477668479024) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3539315)) (node (node (lf 48929945329673) (lf 7822284278442500816950) (lf 48929945329673) (lf 48929945329673)) (node (lf 44535120437257) (lf 828753600028393480) (lf 44535120437257) (lf 44535120437257)) (lf 16040911023) (lf 954857688331354156)) (node (node (lf 56628003282983) (lf 8486421118188385828936) (lf 56628003282983) (lf 56628003282983)) (node (lf 16040714443) (lf 7674737324360576057356) (lf 16040714443) (lf 16040714443)) (lf 3211535) (lf 1117009265149542484))) (node (node (node (lf 1122439) (lf 9150593950447406153752) (lf 1122439) (lf 1122439)) (node (lf 2523156) (lf 134699569823756) (lf 2523156) (lf 2523156)) (node (lf 121510733373595) (lf 792724797103849504) (lf 121510733373595) (lf 121510733373595)) (lf 3457357)) (node (node (lf 5435957261) (lf 8412535047308448284716) (lf 5435957261) (lf 5435957261)) (node (lf 15235342531) (lf 134703731900490) (lf 15235342531) (lf 15235342531)) (node (lf 1035953273856082082) (lf 891820484265033796) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506557)) (node (node (lf 10403094669) (lf 8412670160794827784246) (lf 10403094669) (lf 10403094669)) (node (lf 1663051) (lf 909828288926007304) (lf 1663051) (lf 1663051)) (lf 134155586912434) (lf 918834388602028086)) (node (node (lf 26940786663433) (lf 8486529204579442917448) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432137) (lf 81369766297620) (lf 14027432137) (lf 14027432137)) (lf 3162395) (lf 1117015860944044043)))) (node (node (node (node (lf 286731) (lf 1026904284635398168) (lf 286731) (lf 286731)) (node (lf 96768634470540) (lf 1117004865827848268) (lf 96768634470540) (lf 96768634470540)) (node (lf 14698569875) (lf 7453367392674450538516) (lf 14698569875) (lf 14698569875)) (lf 3309867)) (node (node (lf 614411) (lf 1035927976698888232) (lf 614411) (lf 614411)) (node (lf 136351858475160) (lf 134702925594646) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101305045) (lf 7305703377987562766374) (lf 15101305045) (lf 15101305045)) (lf 3539291)) (node (node (lf 10403094675) (lf 7822338316140471222316) (lf 10403094675) (lf 10403094675)) (node (lf 125908377247941) (lf 134705073340504) (lf 125908377247941) (lf 125908377247941)) (lf 15504023753) (lf 1026904286984699928)) (node (node (lf 6375596055) (lf 9150485886046581620800) (lf 6375596055) (lf 6375596055)) (node (lf 121510062301387) (lf 666609712812425228) (lf 121510062301387) (lf 121510062301387)) (lf 1949918) (lf 109960223342664))) (node (node (node (lf 1335435) (lf 8043600154838469885976) (lf 1335435) (lf 1335435)) (node (lf 11879702695) (lf 9150612001129799385178) (lf 11879702695) (lf 11879702695)) (node (lf 1098995421161226388) (lf 5905842198) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3391803)) (node (node (lf 385041) (lf 109958276907048) (lf 385041) (lf 385041)) (node (lf 12953575599) (lf 16443179040) (lf 12953575599) (lf 12953575599)) (node (lf 1827035) (lf 936839987864404006) (lf 1827035) (lf 1827035)) (lf 3457383)) (node (node (lf 10256632912558071889926) (lf 981879283881033772) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13893181639) (lf 891787497707847688) (lf 13893181639) (lf 13893181639)) (lf 7315742765) (lf 125353386082344)) (node (node (lf 15235113123) (lf 8412724209487914467392) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 7453178237092054122508) (lf 5302214727) (lf 5302214727)) (lf 3211529) (lf 1117004867103031372))) (node (node (node (lf 565253) (lf 9150485864056349065240) (lf 565253) (lf 565253)) (node (lf 11215908654132681310224) (lf 1103475376321282056) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287234073) (lf 6272640667264605274138) (lf 53332287234073) (lf 53332287234073)) (lf 3342661)) (node (node (lf 1695883) (lf 1035951066443415592) (lf 1695883) (lf 1695883)) (node (lf 106115490054320) (lf 1103492970789290026) (lf 106115490054320) (lf 106115490054320)) (node (lf 123709958095056) (lf 891809489148756016) (lf 123709958095056) (lf 123709958095056)) (lf 3424633)) (node (node (lf 101165338624136) (lf 8265042165009354391606) (lf 101165338624136) (lf 101165338624136)) (node (lf 12101460473106039078920) (lf 7674593206973476683784) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1712305) (lf 1008900883859898412)) (node (node (lf 88859811084653856798556166) (lf 8265096218100487585864) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712209) (lf 765693303332192276) (lf 1712209) (lf 1712209)) (lf 3326223) (lf 1026940571136852058))) (node (node (node (lf 40134926016521) (lf 819749693805658152) (lf 40134926016521) (lf 40134926016521)) (node (lf 1396180759832092694) (lf 1103490769752735756) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 999920078253867210) (lf 91265370996768) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244369)) (node (node (lf 3288604689) (lf 7379562415175108132908) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 134706147819630) (lf 1613893) (lf 1613893)) (node (lf 15369789637) (lf 1071964470836396100) (lf 15369789637) (lf 15369789637)) (lf 9060024331)) (node (node (lf 12684796045) (lf 8265123229802647207990) (lf 12684796045) (lf 12684796045)) (node (lf 120410416455883) (lf 7305766411889671651336) (lf 120410416455883) (lf 120410416455883)) (lf 8121147495) (lf 1116992772475125814)) (node (node (lf 90068884478223274941366282) (lf 9150620998433449492552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101206729) (lf 828753600833699860) (lf 15101206729) (lf 15101206729)) (lf 3178785) (lf 1117018060974129252)))) (node (node (node (node (lf 548899) (lf 6715389545532692463640) (lf 548899) (lf 548899)) (node (lf 1433647) (lf 8486511196778003169364) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 8781541973183208931348) (lf 46734814781461) (lf 46734814781461)) (lf 3244337)) (node (node (lf 1663115) (lf 954868679756480552) (lf 1663115) (lf 1663115)) (node (lf 21072691242) (lf 134704133701654) (lf 21072691242) (lf 21072691242)) (node (lf 1810645) (lf 891813892429758502) (lf 1810645) (lf 1810645)) (lf 3318163)) (node (node (lf 945853788618653843) (lf 8486421102795223040044) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8412670172896167502018) (lf 7305541231908302716936) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2040037) (lf 94567060045864)) (node (node (lf 53330676293657) (lf 8412634137495366893632) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724033677) (lf 828743704692031500) (lf 114912724033677) (lf 114912724033677)) (lf 3162371) (lf 954875280248963148))) (node (node (node (lf 1597603) (lf 9150404799263056248856) (lf 1597603) (lf 1597603)) (node (lf 12819226795) (lf 9150612004428334268512) (lf 12819226795) (lf 12819226795)) (node (lf 14899888326) (lf 91265370996758) (lf 14899888326) (lf 14899888326)) (lf 3522875)) (node (node (lf 647179) (lf 1026932871938015272) (lf 647179) (lf 647179)) (node (lf 864796144030826654) (lf 134704133701664) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 7305793452179133595690) (lf 1826975) (lf 1826975)) (lf 3539307)) (node (node (lf 18143619768341) (lf 1008900881645305900) (lf 18143619768341) (lf 18143619768341)) (node (lf 1646665) (lf 6493947543058389352456) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 126453166161960)) (node (node (lf 368681) (lf 9150611986836148224064) (lf 368681) (lf 368681)) (node (lf 7449731143) (lf 828753600296828940) (lf 7449731143) (lf 7449731143)) (lf 3326217) (lf 1026937272333533268))) (node (node (node (lf 10000375941) (lf 8412670144302153367576) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 1103489669972656136) (lf 106114751766673) (lf 106114751766673)) (node (lf 1794139) (lf 828755800259641370) (lf 1794139) (lf 1794139)) (lf 3260743)) (node (node (lf 1433759) (lf 126450951569448) (lf 1433759) (lf 1433759)) (node (lf 5570601027) (lf 1103489672657010736) (lf 5570601027) (lf 5570601027)) (node (lf 6913040483) (lf 108863999901766) (lf 6913040483) (lf 6913040483)) (lf 3539321)) (node (node (lf 12349284488) (lf 8043699250522946633782) (lf 12349284488) (lf 12349284488)) (node (lf 14027399367) (lf 7231889363602151653384) (lf 14027399367) (lf 14027399367)) (lf 811091) (lf 1035922481624170540)) (node (node (lf 127005875364007) (lf 9150539933640156676168) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553310987325458780586000) (lf 936830091722407956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277077) (lf 1117012563415990362))) (node (node (node (lf 79791760605864921497911300) (lf 954857684640038952) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 105015777091751) (lf 134700106694676) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 108863999754272) (lf 1810525) (lf 1810525)) (lf 3277139)) (node (node (lf 11879456909) (lf 8412580083304722071596) (lf 11879456909) (lf 11879456909)) (node (lf 55530505183301) (lf 1103490773510832196) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 1071971067906162768) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83571943735320)) (node (node (lf 120958896783508) (lf 8412724203990356328502) (lf 120958896783508) (lf 120958896783508)) (node (lf 981897982156300426) (lf 882780299661443080) (lf 981897982156300426) (lf 981897982156300426)) (lf 206716307161176) (lf 1008911876090232839)) (node (node (lf 94569476931722) (lf 8412670172889455689804) (lf 94569476931722) (lf 94569476931722)) (node (lf 8265082710607389065360) (lf 7674593213570546450452) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3326241) (lf 1117019160485757030)))) (node (node (node (node (lf 1204357) (lf 8264916047727113371672) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 1026937270387376212) (lf 7449485359) (lf 7449485359)) (node (lf 12544200349672429731908) (lf 8191291198819703324692) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3424565)) (node (node (lf 11611021453) (lf 1035933474257109032) (lf 11611021453) (lf 11611021453)) (node (lf 1581245) (lf 1103475377529241626) (lf 1581245) (lf 1581245)) (node (lf 1576312652513787934) (lf 999900283486847014) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3490145)) (node (node (lf 10268876947) (lf 8265096202707324796972) (lf 10268876947) (lf 10268876947)) (node (lf 8412670172895966150788) (lf 6124985639985762959368) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 136354878750920) (lf 105562176487464)) (node (node (lf 1335331) (lf 8043735284817523802176) (lf 1335331) (lf 1335331)) (node (lf 990906280989769868) (lf 7453151215494289850380) (lf 990906280989769868) (lf 990906280989769868)) (lf 3260675) (lf 981896874993221643))) (node (node (node (lf 1409359877) (lf 8412580072309605793816) (lf 1409359877) (lf 1409359877)) (node (lf 16040583343) (lf 1117018059967381604) (lf 16040583343) (lf 16040583343)) (node (lf 14899888326) (lf 108863999754262) (lf 14899888326) (lf 14899888326)) (lf 3408193)) (node (node (lf 81605370723245044590002182) (lf 1026937269984591912) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 175926223028256) (lf 134702523793446) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332689952801) (lf 891813893100847152) (lf 53332689952801) (lf 53332689952801)) (lf 3482023)) (node (node (lf 48930482233367) (lf 9150611975841031946284) (lf 48930482233367) (lf 48930482233367)) (node (lf 48933703852103) (lf 891787497707929608) (lf 48933703852103) (lf 48933703852103)) (lf 1958119) (lf 136348770959400)) (node (node (lf 827437) (lf 7822338331533634011208) (lf 827437) (lf 827437)) (node (lf 14966989007) (lf 8191120057635816423436) (lf 14966989007) (lf 14966989007)) (lf 3260685) (lf 116557293109332))) (node (node (node (lf 73735) (lf 9150566928849641881624) (lf 73735) (lf 73735)) (node (lf 864788446912544912) (lf 134699301928968) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955625001034) (lf 7674611231267590848538) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3490121)) (node (node (lf 1187857) (lf 7527091331768779194412) (lf 1187857) (lf 1187857)) (node (lf 14161584323) (lf 134701986283568) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 7674737351848366751806) (lf 15369789635) (lf 15369789635)) (lf 3391869)) (node (node (lf 10404368998033136959498) (lf 918834386655871030) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 114912455598217) (lf 7231916385199915925512) (lf 114912455598217) (lf 114912455598217)) (lf 2007219) (lf 1116987274648551468)) (node (node (lf 1035927981531652230) (lf 9150566955237920948296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396644407632368042000) (lf 101165002129428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 3277079) (lf 1035951068658057312))) (node (node (node (lf 7379382255801213173892) (lf 1035922479140667432) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 104465954168998) (lf 1103489670777962516) (lf 104465954168998) (lf 104465954168998)) (node (lf 6510321749) (lf 909835981346619424) (lf 6510321749) (lf 6510321749)) (lf 3490133)) (node (node (lf 14027202705) (lf 7527172396562072010796) (lf 14027202705) (lf 14027202705)) (node (lf 117111478853827) (lf 1103512763743715396) (lf 117111478853827) (lf 117111478853827)) (lf 16040911047) (lf 819738704125280280)) (node (node (lf 1302559) (lf 8486529194683838267446) (lf 1302559) (lf 1302559)) (node (lf 44535388921925) (lf 891787498916200456) (lf 44535388921925) (lf 44535388921925)) (lf 16712106168) (lf 918844284206678088)) (node (node (lf 26941055131661) (lf 8412697194487219961932) (lf 26941055131661) (lf 26941055131661)) (node (lf 1745107) (lf 7231889370199221420052) (lf 1745107) (lf 1745107)) (lf 3211559) (lf 774702701744554008))))) (node (node (node (node (node (lf 548869) (lf 954846689523728408) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 1026932872340865100) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728707) (lf 8781442893991406600212) (lf 1728707) (lf 1728707)) (lf 3162411)) (node (node (lf 106507) (lf 981884780365135912) (lf 106507) (lf 106507)) (node (lf 136902151184537) (lf 134701314785302) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853205) (lf 7305676356389798494246) (lf 14832853205) (lf 14832853205)) (lf 3391835)) (node (node (lf 5570207763) (lf 8486403088396713525292) (lf 5570207763) (lf 5570207763)) (node (lf 125907840344261) (lf 134703731114058) (lf 125907840344261) (lf 125907840344261)) (lf 1071983720075411622) (lf 954846692946640920)) (node (node (lf 2080595991) (lf 7822320312737077985344) (lf 2080595991) (lf 2080595991)) (node (lf 44535388872717) (lf 1071931485487562760) (lf 44535388872717) (lf 44535388872717)) (lf 1810621) (lf 1008916276754251848))) (node (node (node (lf 1335431) (lf 7379517368183718068248) (lf 1335431) (lf 1335431)) (node (lf 7449468967) (lf 1008926170412744794) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 96760244731926) (lf 121510330671253) (lf 121510330671253)) (lf 3424567)) (node (node (lf 7527046280383705464964) (lf 1008916274136809512) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228309039) (lf 134700509888538) (lf 4228309039) (lf 4228309039)) (node (lf 15101321423) (lf 882796792335859750) (lf 15101321423) (lf 15101321423)) (lf 3457381)) (node (node (lf 954846693886673028) (lf 8265123224305089069100) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12027736546106405347334) (lf 792708304429301768) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 13355929156955920744490) (lf 119855827861544)) (node (node (lf 12013854883) (lf 8265123235300205346880) (lf 12013854883) (lf 12013854883)) (node (lf 5436465223) (lf 765688905285681164) (lf 5436465223) (lf 5436465223)) (lf 3514795) (lf 112159515033676))) (node (node (node (lf 4630618117) (lf 8412616101106624823320) (lf 4630618117) (lf 4630618117)) (node (lf 35737416572945) (lf 1103466580228128776) (lf 35737416572945) (lf 35737416572945)) (node (lf 48933972287513) (lf 999907975236206614) (lf 48933972287513) (lf 48933972287513)) (lf 3195205)) (node (node (lf 1695889) (lf 1026940568519524392) (lf 1695889) (lf 1695889)) (node (lf 106115624304824) (lf 134701315194918) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944727638820388896) (lf 882802289893998640) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3252619)) (node (node (lf 48930482233353) (lf 7527172402059630149686) (lf 48930482233353) (lf 48930482233353)) (node (lf 48933166948361) (lf 7010510420318724866056) (lf 48933166948361) (lf 48933166948361)) (lf 1958097) (lf 981879285827190828)) (node (node (lf 56628540153895) (lf 918844282260521032) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966972615) (lf 693635708220522516) (lf 14966972615) (lf 14966972615)) (lf 3244303) (lf 1008926172358901850))) (node (node (node (lf 1368199) (lf 8486529178191163850776) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 134699569905676) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 101166210138144) (lf 122610245066907) (lf 122610245066907)) (lf 3490125)) (node (node (lf 2214731785) (lf 8486322023603420708908) (lf 2214731785) (lf 2214731785)) (node (lf 14161633475) (lf 134704134553680) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 8781541999571487998020) (lf 1876069) (lf 1876069)) (lf 3539325)) (node (node (lf 12684845205) (lf 8486457137089800208438) (lf 12684845205) (lf 12684845205)) (node (lf 58829979623499) (lf 936849886690279432) (lf 58829979623499) (lf 58829979623499)) (lf 2040053) (lf 954863185621057590)) (node (node (lf 3288670217) (lf 1026930673317609544) (lf 3288670217) (lf 3288670217)) (node (lf 114912724066449) (lf 1071938082556870676) (lf 114912724066449) (lf 114912724066449)) (lf 3244315) (lf 1117015862219309152)))) (node (node (node (node (lf 548875) (lf 1035911484024356888) (lf 548875) (lf 548875)) (node (lf 846773498580123788) (lf 8265123246295321624660) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1744981) (lf 8781532965983954173972) (lf 1744981) (lf 1744981)) (lf 3326251)) (node (node (lf 1155211) (lf 100062672109608) (lf 1155211) (lf 1155211)) (node (lf 1116998273120780440) (lf 134703328296982) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305037) (lf 792724799788285990) (lf 15101305037) (lf 15101305037)) (lf 3342685)) (node (node (lf 14161191059) (lf 8043699245025388494892) (lf 14161191059) (lf 14161191059)) (node (lf 117111747289221) (lf 134706147213400) (lf 117111747289221) (lf 117111747289221)) (lf 2040039) (lf 1035911486239457304)) (node (node (lf 12819095707) (lf 7822338327135587500096) (lf 12819095707) (lf 12819095707)) (node (lf 114912724082829) (lf 6124985642184786214924) (lf 114912724082829) (lf 114912724082829)) (lf 1949886) (lf 109960491778120))) (node (node (node (lf 1597579) (lf 8264961083723387158552) (lf 1597579) (lf 1597579)) (node (lf 12819243183) (lf 9150621008329054142554) (lf 12819243183) (lf 12819243183)) (node (lf 9003002017000365523092) (lf 792724797103849494) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440955)) (node (node (lf 647185) (lf 1117002666804314152) (lf 647185) (lf 647185)) (node (lf 12953575583) (lf 134702925594656) (lf 12953575583) (lf 12953575583)) (node (lf 14967070879) (lf 1071947978161979430) (lf 14967070879) (lf 14967070879)) (lf 3391851)) (node (node (lf 10256632915856673923078) (lf 9150566939844758159404) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 15503794375) (lf 936823494652641288) (lf 15503794375) (lf 15503794375)) (lf 7315693645) (lf 125353654517800)) (node (node (lf 1017911383730471075) (lf 1008911876761583680) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 6375989323) (lf 765688905285763084) (lf 6375989323) (lf 6375989323)) (lf 3227913) (lf 981901276328181844))) (node (node (node (lf 9463472261) (lf 8412634115505134338072) (lf 9463472261) (lf 9463472261)) (node (lf 106114751783085) (lf 1103478674856214536) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769369) (lf 828753601236353050) (lf 66526963769369) (lf 66526963769369)) (lf 3162439)) (node (node (lf 1302663) (lf 1117015860944044072) (lf 1302663) (lf 1302663)) (node (lf 1597507) (lf 1103496269324222506) (lf 1597507) (lf 1597507)) (node (lf 15101313232) (lf 104465953390654) (lf 15101313232) (lf 15101313232)) (lf 3449251)) (node (node (lf 10268868744) (lf 900819988146356278) (lf 10268868744) (lf 10268868744)) (node (lf 114912455614661) (lf 747672310840082440) (lf 114912455614661) (lf 114912455614661)) (lf 15973613744) (lf 1026915282100977708)) (node (node (lf 88859811120685952419553286) (lf 8412670170690432434248) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750412361) (lf 101165002047508) (lf 53331750412361) (lf 53331750412361)) (lf 3178773) (lf 1035947770123173978))) (node (node (node (lf 40134926082057) (lf 864785690750451752) (lf 40134926082057) (lf 40134926082057)) (node (lf 1396180759362191382) (lf 1103496267310956556) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 999920078253867162) (lf 891806189405683744) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260753)) (node (node (lf 5436088337) (lf 7527136367765052981292) (lf 5436088337) (lf 5436088337)) (node (lf 42336097181763) (lf 1103492972131467326) (lf 42336097181763) (lf 42336097181763)) (node (lf 134155788370116) (lf 936857580050448454) (lf 134155788370116) (lf 134155788370116)) (lf 112159246352395)) (node (node (lf 14832279693) (lf 8412697182392592056374) (lf 14832279693) (lf 14832279693)) (node (lf 120410282221763) (lf 855758701897170952) (lf 120410282221763) (lf 120410282221763)) (lf 8121147447) (lf 900825483422728199)) (node (node (lf 783720904639398026) (lf 1117002666804592712) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 123709085524113) (lf 7231871355800711905300) (lf 123709085524113) (lf 123709085524113)) (lf 3211553) (lf 1117018059967332363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379472332187444281368) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719403) (lf 1008922871877861460) (lf 3288719403) (lf 3288719403)) (node (lf 51133264076869) (lf 7674755343157132083220) (lf 51133264076869) (lf 51133264076869)) (lf 3309873)) (node (node (lf 9887652990688889487364) (lf 981890277923356712) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 21072691226) (lf 16442392598) (lf 21072691226) (lf 21072691226)) (node (lf 1810637) (lf 909828290939273254) (lf 1810637) (lf 1810637)) (lf 3342687)) (node (node (lf 1220629) (lf 918828889097732140) (lf 1220629) (lf 1220629)) (node (lf 7822338331541218279556) (lf 7453115184498247565320) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1876169) (lf 94567328481320)) (node (node (lf 10625612834976808763408) (lf 8486421113790339317824) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 121510062301325) (lf 7010429357724455305228) (lf 121510062301325) (lf 121510062301325)) (lf 3187075) (lf 954875276826345483))) (node (node (node (lf 7158066364012550996100) (lf 7379562404179991855128) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040452267) (lf 9150621011627589025888) (lf 16040452267) (lf 16040452267)) (node (lf 1818834) (lf 891806189405683734) (lf 1818834) (lf 1818834)) (lf 3244351)) (node (node (lf 385055) (lf 1117004865827602472) (lf 385055) (lf 385055)) (node (lf 1581121) (lf 16442392608) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 882798991359115306) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 13745439023113) (lf 9150593961442522431532) (lf 13745439023113) (lf 13745439023113)) (node (lf 44535120453701) (lf 747672307484590088) (lf 44535120453701) (lf 44535120453701)) (lf 13503516619794991923246) (lf 9329000488)) (node (node (lf 6778363945) (lf 1035933474525855808) (lf 6778363945) (lf 6778363945)) (node (lf 7449862223) (lf 7305658327697637818380) (lf 7449862223) (lf 7449862223)) (lf 3178765) (lf 1026937269984591883))) (node (node (node (lf 13221601413) (lf 954846691000483864) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 1103490769484300296) (lf 12953460909) (lf 12953460909)) (node (lf 51133398278171) (lf 7231889373497756303386) (lf 51133398278171) (lf 51133398278171)) (lf 3293511)) (node (node (lf 1695903) (lf 1117019159478976552) (lf 1695903) (lf 1695903)) (node (lf 5033746499) (lf 1103490772168654896) (lf 5033746499) (lf 5033746499)) (node (lf 7181475939) (lf 114361558040656) (lf 7181475939) (lf 7181475939)) (lf 3187075)) (node (node (lf 101165338624136) (lf 8265060179407863906358) (lf 101165338624136) (lf 101165338624136)) (node (lf 114912455614601) (lf 7305676339897124077576) (lf 114912455614601) (lf 114912455614601)) (lf 203417570787410) (lf 94567060553772)) (node (node (lf 819750800901554310) (lf 8412697192288196706376) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396576851988690042896) (lf 81369766215700) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3162391) (lf 1117012562409111563))) (node (node (node (lf 79791760605869320014209030) (lf 981879282806915112) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 105015642841255) (lf 134700106776596) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321755) (lf 12348751904) (lf 6510321755) (lf 6510321755)) (lf 3342675)) (node (node (lf 14026940557) (lf 8486367059599694495788) (lf 14026940557) (lf 14026940557)) (node (lf 55531042054213) (lf 1103492972534120516) (lf 55531042054213) (lf 55531042054213)) (lf 13208400238163494748198) (lf 774702707851493400)) (node (node (lf 120958896783500) (lf 8486511180285328752694) (lf 120958896783500) (lf 120958896783500)) (node (lf 981896882577490058) (lf 8781532959386884407304) (lf 981896882577490058) (lf 981896882577490058)) (lf 25233924214) (lf 1008911876090232843)) (node (node (lf 95668988559498) (lf 954875278302806092) (lf 95668988559498) (lf 95668988559498)) (node (lf 1728595) (lf 747678907909849108) (lf 1728595) (lf 1728595)) (lf 3195173) (lf 1117019160754192486)))) (node (node (node (node (lf 1335429) (lf 8412490000317058220056) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 9150611997831264501844) (lf 3154468903) (lf 3154468903)) (node (lf 12544200349672429731860) (lf 8781587009179482718228) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3473717)) (node (node (lf 13758505101) (lf 105560230330408) (lf 13758505101) (lf 13758505101)) (node (lf 1548461) (lf 134702523695130) (lf 1548461) (lf 1548461)) (node (lf 1576312102422429726) (lf 1071957877524906022) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3514795)) (node (node (lf 14295408787) (lf 8412670155297269645356) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172896167501956) (lf 828743704423596040) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 59930565173291) (lf 109960223064104)) (node (node (lf 319523) (lf 8265096213702441074752) (lf 319523) (lf 319523)) (node (lf 990904631520952460) (lf 7674512144379207122956) (lf 990904631520952460) (lf 990904631520952460)) (lf 3318163) (lf 981896878281670732))) (node (node (node (lf 73733) (lf 864774698452910104) (lf 73733) (lf 73733)) (node (lf 1450033) (lf 1117019159479009382) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 12348751894) (lf 53332287332425) (lf 53332287332425)) (lf 3440961)) (node (node (lf 1187979) (lf 1035944469373550632) (lf 1187979) (lf 1187979)) (node (lf 106115691421881) (lf 1103489671985922086) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332287299617) (lf 909828291610361904) (lf 53332287299617) (lf 53332287299617)) (lf 3359091)) (node (node (lf 48929945346057) (lf 1035922479409578028) (lf 48929945346057) (lf 48929945346057)) (node (lf 44535120453641) (lf 909801896485847048) (lf 44535120453641) (lf 44535120453641)) (lf 1958095) (lf 819749699509993516)) (node (node (lf 10773348923201055637508) (lf 8043699260418551283784) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 16040730831) (lf 828759097855049740) (lf 16040730831) (lf 16040730831)) (lf 3293453) (lf 116555346771979))) (node (node (node (lf 188423) (lf 8412724187497681911832) (lf 188423) (lf 188423)) (node (lf 12282388643) (lf 1103503963624030216) (lf 12282388643) (lf 12282388643)) (node (lf 12765570287955625000986) (lf 7453277323980437848090) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195211)) (node (node (lf 1140957193) (lf 7822239236948668891180) (lf 1140957193) (lf 1140957193)) (node (lf 15235326147) (lf 134702926594110) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 891817185730150462) (lf 15369789603) (lf 15369789603)) (lf 3416479)) (node (node (lf 14698143899) (lf 9150503894947532996662) (lf 14698143899) (lf 14698143899)) (node (lf 13490495625) (lf 7305703361494888349704) (lf 13490495625) (lf 13490495625)) (lf 1859795) (lf 1116987273641295883)) (node (node (lf 8486322024707295297670) (lf 8412724213885960978504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027448525) (lf 891794094777696276) (lf 14027448525) (lf 14027448525)) (lf 3293463) (lf 1035951066443415563))) (node (node (node (lf 900799099506311300) (lf 94565113888808) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 104465887019174) (lf 1103496267847827476) (lf 104465887019174) (lf 104465887019174)) (node (lf 6510321741) (lf 936857579513495584) (lf 6510321741) (lf 6510321741)) (lf 3178841)) (node (node (lf 936845489248239752) (lf 7822320301741961707564) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 117111747289283) (lf 1103492972668338246) (lf 117111747289283) (lf 117111747289283)) (lf 16040911015) (lf 864774695634010119)) (node (node (lf 2214846491) (lf 1026920777712959542) (lf 2214846491) (lf 2214846491)) (node (lf 44535388921869) (lf 8781541966586139164680) (lf 44535388921869) (lf 44535388921869)) (lf 893021) (lf 918844284475113544)) (node (node (lf 3020251149) (lf 981896876067078220) (lf 3020251149) (lf 3020251149)) (node (lf 14698586323) (lf 7231916391796985692180) (lf 14698586323) (lf 14698586323)) (lf 3227943) (lf 819738698689347608))))))
set_option maxRecDepth 524288 in
private def p25463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37866f080708b5f16bc3638615049936e60748db882e70a6c105417182e6161c0b84e3b843603b415c82489c4b07841254ddb81da38926c5c18900c209a46ed460b8212017c30546638c72198a2f2c6d70bc9357604380e30402011404b45c381da02346ae84bf1b16170a71cc103026a04a271bc0910322389a71ac51b05151a4e03384ff03b117261978438817b02f42e486b70d26126a683c0931a0d346e0298d1a9c670d5c21c4e31877a153a717c5c9017935761d28d5c9c5b009c00f8e2b86b201fa714c0fd0776036a713c0fd0bf70ef406d409b8bf6026a2eac6b70ba9389615c81968ca7022c2cd45c7817a171c36386531bf9388e32785aa8b3f0174046859f1c0137e616b8df8839f073c05e4d6d843e35b2710c1470331387e328865f8db2197a70ec0930456036a1bac09506e9386e02e80bd0b861b5c2d58075000a1b0270cc25901b5385e06d808f02ed175e6c585d69c2b02f42e185c70dae1b1c2d5865300e6001c1914379812a0de2709c66907b53846033822d01b5383e1a283d49c1b37040cd4e09831202247044e0b84d235fa704c1091c0f09a42cd4e058076026a2e5c0bd0b96380e34a86b90a7538061d2805d05ae0cfc1924dff813a084a6fdcdfb017937f602e833f064d35d66ba80bc9bf7171c6df80748b9b173405e412b80ba04ec0954df98a420daa6fbcdbf0cd935c62e180bc8d8335c40e646038dbe1b042ab45bf8b7e180a6f6c05d03c637b26facdbf0c2937ce02e803f00e537c609d80e703ca08646bf4def80ba37b601f80709bd70ae41264dab897a0f6a6d2c0a5042135fe02e8da50d2a180c0e58011000a35fa6d2c05d0b66177c6d541cf9b4a073a6f4c05d027604ba6c3c0bd1b0e066a6f3c1f904b937962ed85e69b1b005c05e8d8d0b31192636386488cb318e432c4de384fe0a322fdc5fb017917162e280bc9a4f02f41ea8d270b8537460498dd09bc337040cb4ddf80ba037c04b80731bbb36fc2dd4ddb821204a26ecc117029d18b636f862c9baf176c2f84dc59b8a18f26eac6730c721702306c60d0b7f1a542df4dd38d9a18fa6e8c1a5046607da6e7c5771b9b160436586df0db9184e30982649b0306d4474460b9b02182a343c6df0d0d372e2b785768d9b1b3c3664dc98b9602f26e3c3ed09a119e636f86789b8b1b7c31682968ba3174436c85ac9b870efc06d46078dae181a2ffc6c70bfd37062f88dbf8d8e16ba6dcc06103ca36e26dec05f025536ee09d81968b37017c2cd4d5d81e202f2315c6e90c55184e6ae85768c131824309824a9b7300f403845b98db216e2308c611049534262ab85811a121afa6d8c6d90c1136966d285fe9b4301846d845fb8b861b5c2db45a381c60804125459f8cb202f42d185cc8b2f17ec30185970b3e16ac32b8da09b6f171c05e4da19b4201d26dac6c70ca536ce30186950cad36c60d181cc9b5f0b5c1944dad8212368a6d5c071000604a2309c6d90c2536a604a83b901b5369e6d380bc9b47368c05e45db8d8e176a6d3c5db1b4b1b1c2e34da38b9234f4094459b817a171c2cd85db0261185e2cf86169b43001c1924d9f8dae175a6cec04f1b37144403f4d8580be36126ccc05f007e039c09d8d9780e235ae05e8d6b0b5517a635b85e89b2b0d3c18c4d7b9af617ea6c9c1870251364636b85fa80f7019403d464f8dae193a6c7c0bd0b8e166c32983229b1b1b642e24d8b8b2e36262f681989aeb35d42e54d879ad617b26c2c1091b0702f42e38d818b36176c09545dd8bba1adc3004d7f825201c46bec5d71af71b5c2d54d798bde35de36c85d09adf024c6b74d33812a34ca6bac1cb1ae7167c30146af8dbe1aba6b8c603017a167c2e54d6f846a07ca6b6c1a30395184605e86111ad71b5c2e1408180ca020268fc0531a3d1b6e36d858082c702440b14d69864210e26b3c53d0b1d18a62b58305092610a22d4c5a90c5106a60d381a90ac9353e14e84971a9d169e20f85798cfa15e42d386d29acb027c1d04d638ada15d26b0c41f1abf19f42d3862104c9354e6a9862a9abb1b2c30dc6df0c35169636685a50c7e0aea6adc11704c935662b3857d850615f26abc1950579355615e826d0c76189637486249a6b15ac1fe8495024610aa30ec4950b110cc613285811a6a1872175c33105d51b0e36185568d0b1ba43424d538dd21b226a8c6cf0c39094e12d825301b5353e04f81769a9b0a742c441ef846a07ba6a5c23303e1352626086cd0d9e1a6a6a3c01d00660c5a692c2e11a49351604a83c105c20de26a1c24b0bf61b5c3084d418536162269fc6551a7b1adc2ee4d3b866613e627c85649a73033406980369a6f16043528d358d9e1b82699c3c306f134c61e580da9a5f157c21b46918dae1a42696c06506c201fa695c5670af934a6032835f00fd349e36b86689a4b02541e083709a4713242c44d19812a0b6c68c4d21877601a41a782d90665347e03280fb06ba01fa68ec06507760d5c1994d1b80ca03ec1ae807c9a330e2c1dc83709a2f160415d86dd0dbe18f268ac56f089e15e2689c4971a230a7c2c44d0f8ab60a74686c4970b11342e23d83670a5611742c086851a131ba436d4d07846e07ca682c6cb0d471b7c3514d038ab63406247858899ff11ec1b3846299fb112c2bd4cfb8ade15e2201c401080600da67cc2a3052933de0d2823303bd) (q (ReplayFast.packedGroup 6 0x360e02f8d8299930b4c1688cc89df7085c0d081fb03d93be606c80c703b2007c03f4eed87823bb26d3c1811b4e04ba77bc18f046a0ad234dc47d0d36130231fcd510c7d3bd624b80a502f53bce24884ca9de312342144eef87fe10a2776c2e106653bae35286b0863f02941094315862a008418f4ee98ace1622773c0f7014d3b9602b839105b60c5a771c67d0d893b8624383ff08553af62948ebc9dbf19e435184eb0aaa107276ec3ff085d3b6e1fe842c9db31a3c35685269daf0ff42154ed58c5a1faa769c30d09dd3b463f58ecf8c5e35441324ecd87fa12542144ecb8d9615d234dc6990d3619e4366841f0aa615d2764c125085d3b1e26f84dd006d3b16220841f022e05ea761c3ff08d93866202846e9ba7094470c47338e661a3634687f38c6a1fae044808b0531118e23c84628fbf150429f80db07e613323e8c54101b51d4e6e982bc8e671ccc3ef84a50ea6132a3ddc12308551e8e356868e8ea702240468475090a12343dd47338ea61ccc24b87a30a561fca3ddc7d108c61eea3a9c7330ea61fac29487f28ea71ccc2b48589053e1d4c29687f28e673b0c23a847d0f7615ac2c4829f0ea606d43994ec38112022c760c6db0c560a6275fc4ad0b213af6046808b1d713aee6e685749d73135c293446387f2118a75bc08d0762190a70bc4971a9e0a7470b4e23864a388c03a46d980be1b6469f81309d6b010c02f80e1012e1b3c2dbcd9f0b6d331e248817a9767388c0394b3f967e33341a38cc4967f0cec1a08cc6962f2c5c59f80df17652c5e07380e1162d12ae2558eb3880a11b273dc0971cf60662758c0f91a53014c6944eaf831609a4094460983f61822756c2090b110b9617282e30ac93aae1348d8b0bba072a16ec2dd062d3aa61dd83329d4f049c752c49502ed3a8e1fe84288d131acc344845c9d4314fc2c64e9f833e37b46bd81ca9d3b0d4419942c5858a162274dc4a50b213a666ee80989d2f0d2403985b50ce60f6a74ac0f91cb13a4e16182b49cb3014472c4e9188ee19da747c2231b6d3a3606c83f49d17064c15a4e8989261622743c22f0326389a742c1931a6118a61fe86289d0712fc1ea4e81853e084273fc4f1066539f60cc80991cf716e42f74e7985ba0c6a698c23d1a6139de2e985ba8c17182c0f645e58bca0572306c0ed0086183273ac5810c6a0a52739c387013134b607d8d2c8c1b07f43064e719b3e392a737c4bf033139b61dd83f49cd705bc0b685889cd3099c28a828a9c5338a42d54e638c8617342d586591cc5399e2d885f3033139961a480769cc701d4730c0070645375e25d81991bae36f272fc04f01e634b272dc0ef1cb5397620d811a9cb712fc6c4c6431b1139660a5807a9bcb36f46f2815c9caf17542ce4e5584ce0ad2729cdbf00e9394616c83329c9f0ad411e858c9c9b0b441924e4b830e04246de4e498086025a723cd3d1b793916342845c9c870adc1454e418bb604aa71cc2b7056938ae0bf803d1bc138a66cf812a8aaf09ac2d485569c1f03dc1ca80a69c130b6418d460d812e18340f64e058bb636f2304c217034218240f642df8b02190415e42dd85be0b742b24df980e235f46c94df1894a16326f5c0710b56367c6de4ddf8d8a1a7426046678cce1b126d9c5fd1b5f16e404b4dab8c0234f40984d9d8276364a6cdc5db026136666d983249ae300ec04b4d3b821204c204dc08701351b0603086c0839f01840e746e980d234ea2cfc3ad0b3d165e03185968dcf06046cc46e581d6383a371c3a91b551b8610d8dea8dbf02346fc46dd844a382236cc3af1b5d1b5e0438dde8d9f060471c46c780ca3672361c0651b351afe0348e2a8d7b01a4714412b830204aa35dc1811be11ae60438e0480eb017403a407180ba01c2039c05d00e501de02e8076839701840e541ed811607b20aec08902b90c960318324812f021c04b4369811a0da2191c06306450ca60318328864f018c19341d180c207420e6c061039904c602f8130825b017c096412f80be04ba094c05f02510266043809886d702341b546b38d9e1b0a313c6cf0c4d1a9636786a48d3f1b7c35f46818d8e1a022e9c6c70ba5190e36b8d708b2b1b5c2ca46418c86190231ac6430c69188e32186228d3b1a7c34e468b8d3e1a2a33ec69f0cf9199e34f86668cbb1a7c32e46ad8d7a1aca355c6bd0d59199635e86648cb71af432d46a78d7a1a9a33ac6e90ce918e637486aa890718e424143fb8c720fea35bc6390d751a5e31c86968ce718e4339464d8c72193234ac6950d71168635b85a08d071adc34145f38d6e17ca2ccc6d90b31191e36c86468bef1b642fb45818dce1602362c6e50b011afe36e85808d1f1b8c2c046778dc216022abc6c50aad19d635f855689071a3c24143fb8cee0fea2d0c67507f5005e2d080168b3b167400b45998b32005a2cac595002d3786073805d1bc138fe11a81f69adb01846b64d938212017c6c94e3d81e6013c03d4d4b8126352a0f7c09303dd0dc604a8370814f023c05341d780ce075a1b9c09506e50dde04a837683bf019c0ef41db80ce076a0ecc06703b1077603381dc83ef024c0fb41f1812607c20f9c09303e507d604981f4885715ac215433380d20cca03ec06500f9020e032808289df15a427744318ad610c2216c56b085910a62b58428885f15ac217407f80ca01fa67bc06719ed) (ReplayFast.packedGroup 6 0x6e43ed4fbd83721e227cdc72b1f363ee628d871e9f3710fc7d887228ed33e6c7dc850f0ed210fc7d887b89f7313c40e38769087e3ec43b34f9b8a1e146c7cd4faf8a1614647cd4ce183721dac0e387e898db34ac58e828502663c3428d8c6c995f07840f18b6098db019c032851518da2d3c656854d0a8e00fc7b58c8f195e079c074821d1f6e01c2636c5150a1e019467081e318d9338603487190e62072467085471f7615347d78fb919993eee0348065170e13cc5be4fb981d23dac6f68fb79bea092a7d7c71f0052006419d84f319da33d67d8831a99c301a46248cef04d213cc670858b19e93e9e7d38fb11f5d2c7658e8bf69f4f1c2c3818fb1087e1c1a636cb8300ce01947dc8b4e97ef14547d94b1d97ee019458e8c6d1f6e2e0c5a18fa71f7307842a68b609f6f078c3958fa7098a30b434c81371e8931b67d8851b1f5d2c7600c802518363ed458e4c1b80ce01945a78c35027631b25fbcd2b00ce01940128019050e306c5e58b4f186a14547d9813717ee3ed67d881269f671bd40dc870c9797009400c8fb1024e2c743858707087e146c3814b1d80ce019458e8b25028a2f2a58ec06700ca04fc09c8b1c983734ac14182871836144e2898fb180d23eb61fe84388a273eb42898faf0e161c1c21f87029f5f3ebc22384430f0d3ebe3d8844d0f053eb67d08fad0ed2110c3dc81c70ecd1da63b481c70fb93eb639584430e45306e6958c1b00ca2cc4141828700d2009400c843907fa049c590850f1f42343e09a8b42983734ac141828700d2009400c8d0f189210e41fe8127183604dc2878fa09a1f034c06080690a360fd468784389f431bd47d086fc96532da409e8b2897bb2f3c5ee8b1f00ca3eae09a8b2897bb2f3c0328b3a979f2f7409d8141179d2f765ee8137185136ae6d581d09f53009400c81269f4f1cac0ca871c9deb0a7c77a4fa58f0e1c0c0ca87709f4704ec0a08bd49f43071c3874f9f892a125c18b4f9d891616227cdc763038e1e2a7ccc06900ca078c5b14cbd80d201945b181e519793e5e03382ab04f9001e2d88655067e0c8c00380729f2b35f40974d5584321b022cbc597039906260c381891aa93e4e168833906453e460cf8f8f844e0732729ce530cd93e3602780f300f934e669c83329f170f241994f8987223e1e16d83709f0b08740718db688cf119c0b1466186d214dc34a86609a77061c69d4f8380be06346e44f81880e0ba42b24f7f88d234927bec21f03a13dee0c58130895712241b684aa9ef3061c08481351bc93dde079807e9eeb07b430786b70a6d3dbe7b785649ee70a7c0bb8cc71ee304340b14f6f878a0ba41b94f6d8d1e1ab42914f6b837a06d43964f6980ce076401680da9ecf1b2c35184ea9ecb14f42c64f638a660e227b0c3fd0ac93cbe2978f2e9ebf01440404f4f9e9e09927aec4d709d535862a98d609eb712442664f5385561642797c2f509d53a9e14f80a5041d34266428c970a42327a3f8c4d91a11008e0118f531e5e3a9c3f847f78542163a3f8c761019600b43fd81eb03ae024c39e87f10a121fdc0e38c849eb308045dc47f18e7a1d840db87f09ea73a9c6954f4989aa3422797c0231d4e34ac3b64ea5891e3d221f1c3e309a1345633e841c8df7023c015801b0122049c0bc402380461bea3d3c4970739008e06680cb0192008c0478091053a05dc0b88e1708ea045c13286230b021d3629987a68e7f023c0488ea48df71cfc37d87450ade0a747948f530e991bee39f808f01221bec24a8f2e8df7125437d808f01220a7479481790e9a045c68a8f4d8d963d1630d82649e5f0a7409181789d4f3a9c7a28f2f1e763d327abc2a11d353d5613286230daa15d27a6c73f0ade0a747948f4d0e9a1d147a9c47d088215d43658679011e02440bb81710916045c20f87489ea314ac3ad4f4f8d4e187a7a6c08f012212540bc812305193ca614e8f288b930ff42e44f4b891a3b5a797cea71e5e3d125a8c1e303c22d427a4c095011e0fa41ce47a78a5a1e9a797c29d019a032c0648023011e02441468f2902e205dc70b8117024611d424582650c42188c33e8f491e5e1e6420f879e9d4f0a1c14e8ea69e9314cc2c04f478886107e1fc841e9e83025404884871e813d1679d8761036a1cf27a1c11702e13a9e047802b0036024475381709e830ffc2384f3f811e02440bb4f3d807601c279dc29b1e73023c04982109e6f0a1c6954f358d1e1a9c27547a38f461492799c0950122101425684728b5315bc13685750b521b52798c4a509953cbe3d084410f313cb63d784410f913cae14e82c69e53023c048849102ed3c9e047809102e13b8e771841c9e4b08cc0d281d89e47015c0534e75917a22c417a88a4835b14b40f58e74835706ac0d685649e43022c10b8dc89c3f0a7c773436b875a0b5c1948e1f06d51656030819f0b293a7616c8e9c9e3f0ec416b84f306513c761b983790912386278dc13f025d3c6625c849c9e2f03d410380a69e2b34142bb4f1386fe0df45cc4ce985ea0d9c6744bb397660c8a788cba1027e2e22787c2891a553c36034843a9e170f242c64f0980760dfc04c4f078a420da26d7c1fd1b5e36e2782c69d0d8939760258e5c8a73148429c4f03812608d406d4f018ba6046a2e8c347083617440394eff822212b40b14efd820604245c545d18ba2046a6d7cdaf0b59))) (q (ReplayFast.packedGroup 6 0x7ac67c4bf580d2157c21e4bf38ac610f21a5c34b17e312647864bef81d2079410c8beb8c86360c2d5800300e12fa6580834515e92f9e15f82b497c7068c3604be19cce01c25efc21f1b412f6e0f18e9e97b3123c18b434b86962f562528f0c97a30ce45af4b858bfe073258bc1e11aa91f761fe8ef08fb700a400c856b0ad20c6a3e3c025003215ac093476788f2107a3abcc79067e31ea1a5cfb10eae0d2c28987e300ce01943d884450ece2d3c3e38b75066e0bdc5c187dd0fb51f1e1a585130fc61ec422280650ece2e14176857b0d9619e42118479095a1f1a3eec5470a123eec3ee47678696144c3f187b1088a1d5c19f87668ebb124c751475786962c5c7d883cd0a261f8c03480650f6211143ae8756962f0d2c28987e31f621ec4222806900ca2df43b3c06707261caa3aec69b16f91d5e034806719561d9c654469b83c61caa2dfc575069b19d4364434b80ca12dc1a585bf069a2c8232ec6551b6a34f46db800b1b790d3625b834c8b7f12dc289844b087e3ec43e044c58abe10e21a6c0d301820cd41a584c507ea0f3c28985bf1f5215ac24985891d460bb4186829f069a39da2dfc34b098a15341e78513024616fc225843f0f8116fe0338065169e2d840f0869a869b112c2bd834d0cba1b4a262c3cf0a2601942df8b8286970d2c1a08e230989196e1128e0a898b0d2c1a083cf0a26019c39c839383c6079c656854d191d0d2e1c985130b7e0f3c289806900ce33bc65585470a9a33cc666822703ca1ce40348067195633bc2a68ccd03ca03a462280d1019e15ec36886d30cb61a741a584c5008204ec0c086bb1c16099c6f08e3919bd16fe225843f089a1f04091871287270f3c19a851301a60304034839318260fd42a38c150b7e112c21f87c10e4f124c76b45bf80d2304c2a68c0101d21c9c2df8587072e2e6c10982010eb916fe0348c130a9a30040338bf103ca16fa393c03f00ce01a45f8822706f62f44609805b0af61b4c34e84c5027606046f685ab0b5a3adc2dc8c1101320e3c5cd45bf8e7215ec36886d30cb61a741a584c105da11f423b87231dba1c9a1c9c3cf066a0cec1a085bf0726019c5fa8bd50a26078c3ab8c050dda1ce42bd85490da6307c34e83b5044e1b9c2624757983a019c5fa821901d2067c0f18bd517c63e8c0c08ded1c1616ac6058d910b1607342798c1e8b7f00a400c856b0ad20c6c53e439381a603041fa85470726019c5f78c0f09e6089c1da837b01a2009c2df8c0d05ae198429081f717f916fe0338bef0a9a2ffc0f280e9181e089c1bd80d1004e0e341c7858917320a7c0f88bfd03fa36842df86b887270dec2a6838b072a0e4c2c48757053e2c5a5e9cb8d179b06045c4475780ce2fac5c7829f00ce2fe45f980d1004e07c45f481fd0a421d5a58bc05b162e2f646038be718322e9407481e5043204ec0c0808d075a00ec6cb4b1780ca016c1da8bcd162e2f845e98c03173a04ec0c081e5010e00ec5ef4bcd89e6089c1da80d100b6009c04682d70cc214840f88bcd17222fec5ed803b01be079409d818117bf01c46df8f848d371ce434d8722979701a40338c950a9a32f25a6cd9f02510f3e5a6834917960f3a5ebc5690b112dbe09d8bd68b9701a4615813717bd0f4e24486f2879f2d341a283490b960f3c1e9833516dd0826104825c970f09a41128da696df01a4014801919ca320467a8069188a06040338cab004e139c0f1803f1bda067c2d585ad1b3e17dc095812f037e002c13481f90dce337c10f81ef19752d362e5806900ca2d3425f8b3c969b172c032806916f91fd605283a08b97172c0328337067e0cf45ba47b9830e3612379c0cf004a058a2e5c02900320cd47d8831b0a120cfc19e83cf07a6144c670806500ce2d3c5988b6f0b163eec3dc86f30fea172c2bd81810da61a745a64b6f80ce01945a7819f1662016c5b7858f031609a4112854916c207843768d748b97019c0328b4f00b62e1c7dd82270b9539de3ae81bd0fd9388e7a6857a97bb026473b811a969b11f42614015802a0014711476b824e155e0328bdc8a3316ac32783228a27155c5a685190a261c0a28ccb4d0a323ecc289cf9b0ed6144c6784f9b8aae3ee279bc119084533c60f18c1a8ed7155c5a6851300ca34ac3b58b430a363e923b5c065004a00643b586f51f62049c391811916411dae6ac806700ca2d3c5988faf03c22d841618b6f04d206e43b54557969a144c2ab806900ce33c419f8bcb1956078c37a4cf1866a01a4032802900322df419b8b750a2a33d2670c06900ca2e1419f8cf0979701a419f8c45027632025a6c5130aae3ec46958285169a1c8c28a872d1f7201a4032802900320cd417b831b16ea0cfc6724b4d80d2019c58e8b4d067e078c6554b4d80ce01945a785150a1e3382289cf9b169a3cdc6ac851317952d365a68fbd0a363e9a7dec2851a552d3628d8b4d0aae0344067806900ca3ef419e834903c22d7c2a482b50b1d3ef63b181c70a1e1e2a636c51506352d362ab8767163b146c28a8fbc8ef306e43bc47b580d2019c0328b4b0ed3079c646476780d2019c032833d06922d2a2abc06900ce01946958b1d050a31b47cd87690a2a3f047e18557169a32a41a0851b1f621e0a2abc50f07ee151c2c782a11f621d9c3dc87b50ae213542ab4fc380d210e27e0cf9b0a2a146c7de843f1f7f) (q (ReplayFast.packedGroup 6 0x53c21d849907a612841e787db01a61bcc7a143d38e16144c2258712879f0ce408b806700ca3b6c5a48707088a1c4c287870f09e6151c5bb42098696040c02d8117066a01941e98b43029e06041e783a7075a2e0c6de8b811f62176410487070b722dd4179804b0e0a2cb41c78b18879f0f4c032834b022e053c3758b430b2a01941a58117029e2d0c02d833517060cdc1e78b750e162f6426845958302019c0328b4f020615345b08219099b03b46c143d380ca343c1a540d381a6030400c839507ea387c5ec858885e306040818dbc85df06140cc4241831a36f2104c029003207c61c58d191dc20c5a067c3f51e960c5a02dcb15069601a403380cf18ea31a40f88c7100b608240f180c100d22acc19a80d318021c8424883f50e560f4463f420980d22acc24b8c0080b701a4615810300ce31a408b85cb007a0cd402d802900322ec404380df041216ec04c837b1bda067c2d685991aee0bbc08d8c79081e0c5a104c0691762037c0338c69022e172c6df8dec83e30d2c0678b1500d230ac08181170b96019c6348db90b5616b42fb8d770b7203a401e83350236103c0f88c7f041231e417982f101322ec42ca808d0dde0e3c63e420980d200a400c831706f60e5404c8bb083e3019c0348c6903ca0cd406880290032009c1e683450eae0c6c273819f037e07e40fd81f118dd033e58a80690482033c104818118860d246224209962a0d2c0a0806900ce0f4c6548c431996040c10443d3962a0d2c0a080e7007a0f3c0cc85f11b7e302c03840cf962a039c1a5803d00d2019c1e983cf019e325461e81811f322f82067c3d3079e2c541a48345019e0d2c0a080e7007a045c19a80d1018201a401480190dc2040c0c084cd058606642f8825d0ba63bd408d840f062e33921e7c4b7079d13360678b1507a60d1434d834b066a1b84081814101ce00f4266840f023617542d88dec899b0cd41a58b1507a60d1412080cf0d361b8408184cd056e06040a080e700d2045c06880c100b600a400c825d0a923bd418b8be919b6339c2c4822504d20eac2488da3079e1bc234dc069066a019c014801915821a6c65146e180d200a400c8a9118821a6e7cf8588899b050401e818103c637821e9c241162a0d2c0348c4302820f4c0348067180e32a21e9c1031c5108267148db8819f2c541a58141019e09042c384cd096e039c01e806904120f4c03885b10be606640c0817f18450f4e14e829f01a20304370420989421bca067c2410e2a0f4c1a5811702e20f4c2c38585162a0d2c06783cf0e56302c1628208819f0504073803d01a2033c03480671952310c631818103c637846fc82b704ce09a415a8cdc87a72c54034816907a62f141e7806700d21a6c5db471584822c541a58141022e01a40328cd3029a0f3c38543d3869605a41e98b15028200f438a83cf00ce01a465480d10182009c14f829d03e232e43a5825d19951d2e0a080e7007a36ba38ac18101ce03440608e7b17c207e414e86e184ba302a1e9c06918862ea41e780d100d2009c14f81f10e9607fc61b4241962a0d2c19a80d3018201a40338241030205fc0c28c331846311c1e986f3094605a41fa837b0dc10f4e120818100d20614623817f18462a44691806915220cd406980c107ea0f4c2c44241962a0d2c19a80d301822d8c1fa82410e2a2b5c686811715ff160c0bd4ad781a6030419a83f5028201a402d838f072e16245488aff011a15342a38ad7160a0ec45f7471581a6030419a83f5162a01a41a5806715821c545db83970b111c5603480671866040c06980c107ea0dec01e871484830cd406980c116c60fd41bd8b1506960504073803d01a2033c034806700b609045bc854d0dc230cc5db8c8d165a065c2dd82b70572176c6508e550d9d1b862a681e30282039c01e80d1019e01a402d80710b5616b42d98d9f0b72185c5968ba917821b3c3708219049a099c71c8bc28e2b2cb472085ba8483034c060833516c60fd458a834b0282039c01e8bcb0b6217cc0cb82b7007a039c0a08bcb0b560e541c7811701a201a40338065004e082460586ed0dea3bd40a6871503e230341208c0f03f6321a607c14101ce3dac7348e9e981b01a40338c8d187233140818cc90b29082606880c10411302e0f187b49797161c2c280d1018201c45e58c0b058a08225b1cb1506962d8c2f88dbf028201a40338c0d1866040c7024c0d8282301e0738dec96f32c541a5814101ce00f42f88dbf00e217bc2dc85850b0e2de404b81f91796301c605cded0f69301e06880c1058a09725bcc06900ce2edc6dc854d17812d8e25b8b15069605040738198962b01a4032834b16c62c545be43cf897a0f3a5b6c043165b038404c4b15866a301c2078029003201a4032841b16e20c5c21f8b2d0272040c24b8b7900ca01a458a8117167a05ec0708b6c96f30cd40148019062e125c033806900ca2d2c5968a571dca0e545bc8b7b011a0e946008b5f043203c46c181811679301e0328069165a04e408b814f0e0e2f9e24a8ed68f631ec422587c097b300a400c848d17b12db60328069165a0604081806716960344067805b033217c42ed86cf1d5e099c5f38b6c97bb010c0708bdc980b157c2174431892610c2601c2690d752f8609d8be09803034406082c51d5a09725ffc29f17ad2ff62e6867307b12fee0cf81ca97f3) (ReplayFast.packedGroup 6 0x113c2bd4faf888211f460345bf8ade16fa7d4c52912593916298852912451a8672286a090ef06e443b4fa388fa37327cfc4d70a493e6e23e8477142118fe31f826499e706d44544cdb887e33ca48bccdb122d3e6602a81269f1f11344ea4f8581ae0fd27bec5350932163267fc3c306e92ec608c8d5f17611a6e1e8869a88c30d9c67f84610aaa3dde24c85230a6a16327b9c48b1dd13db61798ee29ed7125c7744f6787860dca6aac15902e927ee0da88c893e311246aa46658932164220ec9fb13e10e261fc8367087e0bcc1e8841d0712199433d45798ade15e27b0cf610a6614ac4744f6192ba14b446e45798af21bba7a8cd490ae93d1e7a385330a56248a7a3c9f70a5a24324f8cf4708fe11dc4f84f4793e611ec5074f439e8614ac29689109e87280c299893493c7278c7624f19888211142248844982315bc2b689668147125c0518c1093c7110c22389e29e2b25ec21f89509e0b15bc1354ed99db2267a778c24505753b6622589869d93258c222894c934f11e44d34ec590ca213421f88588e07016c3814eb987d60e72756c4dd09dd3aae1ba8e9f87860f142c641798122023c0bc4c7b98f60e7a73dc11b1af206626d6c2db06e5356e02f8dac8d37113434d442f87ee356c217493f87a624fa1bbc2db06ed10c608b84309cef11fc23b89fe9ce711fc23b89fc9cd306f40dc88789ccf136451d4e5589c61592720ca2d08ee28d271dc1bd037222020a4c06f029138ae715899308f6269a715c47708fe2642714ca0108f6288a43bc1bd10ed341668285749c43016418c4e15836a232a698c5291a61375e295852913e925864b0847712c5373648d8477123916962d285769b7315b46e74daf847e153a6d3c5291e2a3d7268ac5310d3d33ce17b8cf28d533454354486f837a06e44374da187d6359624b8d649a6f34dc7ae4d8d887e0bdc20e4d858ada3aea6bac3f91dc5358617c8ede99e733cc33d841c8feb0f943fa49fb88f2120423e89fa9aab04646644d4b888225d2698c52d11e934460da88bc8847357c2114d0f89021a3a686c5710ce91a6e0ca869a99eb14d47b64cf38d4e3d72670c56d0aed337e2208eba99b714a466d4cdd8cee1a943794a0781fa097248bca070a6214bc48b4a07927614cc5034cdb8a5a14ac48942e985d20b6c2774cd389de145c18b4ccd847e082a665c441199335847aa4cc58a5614a45004cbd8a5614a45044cb987720dca656c52f07a530ae2958c2a99530b841e0837299430fe41a54c8d89ae14a47b64c8789260e2c1dc842908020ffc1bc4c37818a031c61b4c7d812a100c214842b05b6047c01b4c7b86f20f7c1d04c7980660de2187c493061e3b2263ac29b1dd130561518c1498e3016c3c8477180b61dc2637c05b0f1931b607d807e98d300cc0108126989315a46894c4782320992622c5291d7131062208c410af5310e17483789883125c36586791d890d2e26c856d069530f61e28237186d30e629a87f6986f07dc01a8378986b0f14619cf8106f130ae26c8ed89847102408a4c1f804e03440fb4c1d84aa084a60ccf4d19f530563a98cfa9827095c2a74c1186220e82607c05f1b4d303621f844113d11e0e02d8782981714a426b8ed8980f37342bd4c0185162ba2330c3b10cc12fa62488f7297c3038473d4bd9830a375a548c0eb1521175e07385d6800f03ac0034bcb880a10da5e2c0e71c412f0e1d48f189783064c77f46d9831a1b625dbc2251d55183610b860c8b3f03ac2cf4ab3811e2aca5d8c4791e8d2ea62b58f60970303947394b17828238aa371c0ef0dc51b7e1d686de8daf00ec36b41a7834e2c5a3fac4970fe91b1e07986c68d9f017c36746bf81f21afa35cc0df0d71119e0c884668ab313ec2ac4b798a663d425b1c04f1eed00562798014965f0f2c11b80da965b0aac2c74b2b845a077258cce150002003c5d94b1784e6076a58ac56304f52c4e6be80728b2f07ec71d4015802a165a582c1a31ef910d620284ad08692b5e2568e1895830be417b88a288cf044c2334ab380ca03cc6984a91869212fc1ed47e3833e08940e547db87fe11ba04dc0e50756026a3d8c4e3006d1da627e8f8a8eaf06946a5446b822611ac0b1474b83c61da22ebc1870276175c6ce4727892234422acc5590abe06a4390c22d03b11c562fb85fc8e17022408481871b191bde029835f00f91bce29784ea87a715b426a8f670aed0d3626a834b869a15da104c70b00d21104389843b0932144a069c4f31f1d016e033820900b60d2c0698341186a019419f8c490a9a30ec0f28117029e30b40a086f481a7019408b833516620cf419c8b2f1656034c2a68b13164e0f4c78680651662291408b8d23029e2c8c0a18201053e1bda378c49702f51bbe23c83f908391bae0cf8b168dc316942bd469b9e0a131a2e5c55b087913360c084cc8b2b125c1cf43cf84ce3bda1c9cd3f0651034e3ed80d28413016c1048341069604dc19f811700ce01941c9814f0de9082602d834b022e0194104833d06720f3c5b9859507a70cd4014801907a63ec418b459580b6082419c833d00ca0f3c5b9834b0272045c19a85950b9600a400c8f4b18d9172e0328117029e1c4a2cac20900ca0d2c09c8117088a3d2c0a78706879f0d2c10483cf00b50f4e034843b0e4e126428987b1087e11143f143cf8272045c19a806900ca)))) (q (q (ReplayFast.packedGroup 6 0x217e2ad843906b2217a858c64f0cfd42be2ad843890c310e4107c58506b21afc5b1820e90bf045c2c1858516c605ea1a6c34d028a050c08b85830b0a05ec71e8a48869b0d342b38569100721a41fdc1b910250d361fd834d0ad606e4403434d888a0fec1a684118372200a1a6c3fb10be10441a6851110c1217e2c18dc687f715a42b588550882217c2c18f30802f0b541fd8016869b15b41a650ad868e0d2457c50ab84320732854c5b916d9429e26a8f34a14b03ac81d4d378a5234da3a9c56f0ea5428e2598ea0a143287c6068a34a13b111484e509f93be30344e7509d8896284a84dc5690ad63822848c0db03224242430c4410892218284cc55b1f85414e0259052a12f07ac14c4ccd854633e415d81e9199918762b5829f0c393b7e76f8ecaa12b124c1868428a12712d42c85005880a4012124cc3b03ce092273dc103030239ea811c04f2045350e1fe84368af311042bc46a188f20fe426b82f90de60d9c35040e38402038c6a150918b0a160c0ba4015876a0052847c23703ed42062b881c71f7d30fe0dc81b511c91e3e290878e987700fc8404b299652051c09d8c3e964f2c9c0a3813b18752c9e593813d16c142360f29038a11706a40ec5089853a05da843c3c308d23e1a842c1a50d2509266fa8248a10713ec2b2508183ce01c283fc5b10d06114a83ec03b00e541ee1dc8daca0f3022c0448baaa0ef19342e04fd3853e3f4a737c0ef1cdd41d60d2823303ad41ce02881269ecf28c450d844114753a0e19e8e8289470b6c7b3426f80be01841374485890a128c237507184760772837c48715ad3ede0748fb700e941ae1d283d6903b0f0c1b8481ba0d62074220881aa0db249449b8443104941ae2278449123941a62048438a0cf0a6c12b82c89db312b476c5065947a14bc506506385a601342ce4dfb80ba37ea830c5011d39417e1d98f92a0bb0e9c7c945fb81f601940c985faa0b7024c11980daa0b30eb416b8322a0af12ec0c28bc48ba300f42e85055831a04c2829c2d10672414620d82fa8b6f2db42db86cea09f0a047cb47db890e1f6a332c2a10cc941360748074a09713bc38650498b6201ca823c47d199541161da819f01a5410e24a8d4ca083124c214503f80d210d281ec0670ac209ea3c3c61b0cea1a7c23a842e8e571e1c3954fbf854609aa3c3c05b0f0e145c7df47b5847e07843da4fd9980a13ba003c3a7000d0bc609a82f08b2b02942ca4f9f8a523f623ddc4950f753d762948f9e9c9314a47ae4ab383262aca70cc0e11c9138162428e189b4704e47024b8780c22e1a6ccc05f1b4506260bf81888cbb017c32e40d389e63664069503b868a010403950398c0216c4038800503992ece09d8007067e34f4095801300062eca81bc0890f7140d623d8676a067123479850318b1a08f42c845938a96164a3a9c7530aed1f4629f87d0a05f0db423644a7894e3a82816c2af055a036a60ec09d183940ae0298080a053015c02c8170873f023c04a839ea04f024404a8470a04b10e48058436a04703cc0534ec988f212043cf4d7588f235d2663c29d198d25ae764896a880712542018428966309840b144df89be2cc2810c211042609440fb4fab8f06016c22087869c33128470c4bcf82ce3b5a58fcbcf16763eac58f501f83f60aea265c4a10995407626f84eea03707ec14a4a05940a286423f89f8940b11f42408a049eb33d646584b6f812a2dba80cc2a3052d405e0b1810d0de1405606080d104b9404e202856485d30ba41b9500f81b2403a808c1eb05293e160618f84a01f031c12e4b81808e2e02630c0c501b20fd42a74be5831e058a5b7c2db006d2cc600f803519a52c865988be516de2c82616cdbd0016190a604c25704252cc66048b31028230b2604c135026e2d0a58bcc0918c2326c5b48c7703c62c5a806c52103d9401617383709ddf12547774ec99d92112c802500b878e0cca1b7c36f073140267b38470a00f057c2375005929225342208950a00722bc461843f119d40067f985649fff040c0c08d8289a31244268469b88fe1a6a7fec1b511b13fee0c9843a9ff333040fd8cb29fef240c22088fe9feb0cfc4384ff384be3fca707c0571c1d3fa64858937087e249276cc4051fd12d6e76c8b5a9fe7098401b4ff1877a0fd27f7c05b0e3d3e3e7c78843089e27327c7c449088221125f7c06117dd131e0ca847f07a2131a762cc9b03c62da24f1c9e31d8a3e3c50c4f158a56264a1c4c52b07113b660f381e1168931f624a8c7c936310241308564931b12542018037023e10aa3d3c0a50f4d25ae78a896a931326244c689a5087e26c24c4ced9088a11044c44ccf999e330415c8c7696b7322c0f18b5a9633018c58c4fed80b2049a7f5c16302e13fa6245846c9fcf233c0e38a3697d3036c04e8be89fcb02741074fe3803200a40328069063a0d8a7f0cfe1088a112440b4fe191fe114440d4fdf9fbe1114224884a9fbf274c22888569fbb016c3a0452783d20d942934fdb852209ea7ecc4d70a453f5e17683d29fab12947b24ef3894a3bca7e9c4911dd13f3e17c8fce9fa3129c2c94fcf85ee26fa3efc4910fbe16327e6c49508553f2e08b842a92db11e44b642eb85fe0baa7e4c25305993f1e1d582231c5d280e23d8a028f63045c19844e189c21ec27e2c6730be93f0623e88b89f7714c429489429f67) (q (ReplayFast.packedGroup 6 0xe9c25f833d07b500e60ab80970b0615742c2856704ae083c148828b026609fc01c8a451482021c0708f3f0136296c2a48a61044e16da04dc0690ab63a1c21b403982ae083c74a854d03f2175c13d8039069a29d201cc06103f206041a68a630a923ac435f8a8314fa00e411383870135218674284368baf29c454b8eb5150109ee5378a7f1d6a2a52107c0970b06157412c825703f209ec5288a6b15163ad453d805100fe2ba46e3835706a62b9c1d08ae1097e0e1c4ab415782ae081c04b855d04ae09ec1078a5082af055c103854914e6153404b856704ae0a442eb820f841e42ba2ebc133148a293452d808b01de16de1d58c0e841f013c10741578a92081c04b855b14c2013c43040978ace095c04b820702ae0a44145813304ce175c13a85b701ce15342a48a6d17b629ce10f822715a529b6073805d15722a1c5368ac51592022c0c08d3d1f8d29b654386cf1b3a29e40b28a9a8b6f055c12b85670516175c13a8267052204cc04b820715562aa410f8bdb01d616da2ebc2570ace055c14582670522025c103806b029e05945368a9d15122b4455585d7097e15345674a6d812e01ac2b3825702ae0a440a7816514da2abc1498a9894db025c035856704ae055c148828b029e05941338a6d151a2a8457985d7097e15345784a6d812e01ac2b3825702ae0a440a7816514da0a4c5534a6d812e01ac2b3825702ae0a440a7816514da0a4c5424a6d8306025c035856704ae055c148814f02ca0a2c1338a6d178a17c42ed8f1a94db12fc149854d1549299e04590b894cb0eac74b45f98baa17e235cca8b153e2b2c2ae82b504ce09ec6c980671c22177c3e883a31d421a5457683c321922b920abc09704f215ac12b81571f3218fe867834d15d1055e55680e7012e081c56581a100ba04cc0ab81e3157a15342a4806715ce2bb41d5863f0b5637cc81d8335067e1ae4570463f8446022c0fc86070c8607b40be81850a4211bc57583c315c9055e0998aad012e081c565803f047e055c08b8165153e0a4c0bf8de10c7e0aea0abc06b02ad1ae684d8ae28b6f153455a4097807e095c2db86b901d6025c03985ab1b3e29b453585670516099c5328a6914cd29b62db809721a529a60c0812e812f1ae407585b70b0a00fc2b3825703f204cc148906b012e16ec6da8dbf00ea078c55e8549219a140457684f115c60eac19346b98ace095c35c81330522153457346b98b6e07e436b90d08b6f161410882790b0615a42b3856b03f20cd42a685490a3a13c435c8a6f161629a456280670a02069483a8b0104ce0cec57c831506f60e745b7805914fe2a542db8ab494d3037c01f81e31b663e4235cc5670ad20cd428e854904ae03ac1a4833f14d21ae4536813305222ba2536c5670ad214746f68ac70a022c0a35cc349068a0cd42b4856b03f216b42dc86b906f60c5457d4a6989e241ac5398a6d0266140453481e31bda35ec7c850d383f21b5a868c54d14dd41ae2b3829114d5418e1698bb786fa17a429083698cd6197c1b44a5f8746064423745e986fa41aa237c58504b2374c70e808f042109e62b3825721a209e408e829084f3297c13c80e7155909e6012802b08de374c1d190d11516043454f81870112297c08080310b0616141288257155a04ec13c8177040e2b2c15a853f04ce2bb41118d9888df297c545846f02762ab2237c0d721a22a2c0868a9f030e297c02e81010066007401885830ab6094413c819315d611bc54f80890b0615a42c2856b02ee081c0528acb063a0dc40d08ae115ca418c22d85e884f32a2c2ae827915be075c55e81e3033e2eda868c2570ace434c14890d115d1434e09990d114be01ac0808257007e30041338153152e434c0948d3d0b62435403980eb0a9a2c2286aca5f006600742b4856b066a0c6c2a68afb068a2c22869c267016e02ac0c58bdb15e609d45634c018ace3002868ca5f00d6095c1a6814f219f159c1488a7a9d2f03ac74b4a5f803a297c35f90aea1230d3453c4a5f94be153452d4a5f84ae096400e90cf14a2291413385690266040401985670ad6292452f8335063614742a48181025229542788a610bbe0cdc6b98a570a02292c113819f03a1297e12b82592122297a528c56705162942848c01d023a433a52fca4901de15a412b8259003a00cc012802b0ad6094452f854914c20eac868866b07ae0dec18e8a5506fa29641e19090a1a3298452180330aba156c0fc8db10b7238645208207149a088c0d081ed0a42296469984690229297e52480ef003a433c0998a5f0dc612f433782ef8be60bba867c07b219537566ea83d6a19b3c9410850cb8ace0a44528509b80ae426a864c2230a71431e6c1865d218b004c19150c391c606f44ba50c181ee0e5c7f850bf81f242f6029807e9d9303e40414e818922371a6a9ccfb1aa633e23e4c493061a0e7a3d0c4910b111e7e3e487a108ee1e7a3e4c47b08fe1f223d7c08f01263a023cccec90f5e11ec3cc50bb86123a8a85cc2211b3142de6da90588bd317a40ae40cb8196032401182b49e9f0a7c8104e779b6a0c92131c0350066098a602c493061a30147694d059e9e392260fc2110426307c70e4a279a0a3922501ce771406289a85ac4ad0b1937766ee86b89cd303ac0748ada9c2b39a442fce1512610d361a6811710be053a83fd07f00e542ce2ed85f11cdd) (ReplayFast.packedGroup 6 0x2e345c48efd01ce37aa5bacb8d034a2e445888d9d007e039c03885b30c2e165c5ba4d9d83ce2dd26c9cab9172530b613390751722088c04580d503ae007c0ee817d018630b403f8a87066a2e6c1da8d7ba18e03bc1b08b9e985b2c4437383b51859303e58880e7172e05f406a805d181e099c83a81dd1722140427f81e717362e945c983b5154a36fc6f9833f1571303e58880e7172e035453181e7172615245d282291a762e6c28081d91e4a2e442cc808b17460edc6074d3b82fa08a41da8d278cba303c045800f17220ca42788f249a3b36745c54c77a0ea022c5c84c378a962e4a616c50117352b4e1118ba5042e2e4c27f8ad294eb29d45c84c29843608a45c98ba501fa0efc7084c1789e237f25f1d07517212f2604d86730bc12e0e1d3866d1b6a3e4a1c9c23901f62e340c08d1f00fe2e6400f82d103b213c41c9812e96eb15245c94b6f974a0eac07884f1042a2e2402f818b16762e3c1198b911c063c8259dc18b00be09a45868db70b3617fc00881d0961b002c0068daa961708e44f18b8e95e30854116822f171e2e5c0d1826903a2177469d4aed974a0ed41db83b117362e8c5ce84ad1a892b9610681fb03ce21c256fc21703f6092a569c0f916222e3407e8b9f01ba03145698b8f15ca2b7c0ec4aeb9afa37a2572c0dd01f22c4407e8b9f171a2b4c5c780c515d62e6c57281d895d72e3407c8b1101fa2e7c06e8bb295cb037407c8b1101fa2e7c5c68ad3171e00d409d8181018e298c19983350b322e846f98ba3097e16ac348849c95bf298c1d383a9173616645d14ad3811604ec0c0821f03c61b9c32d83a907562e5c5d1858b17492b3e09d8b8890a7085c0fd8e390491195e0c28b8c84ef0d545cf40d388ce01a40c983c71e06037411a8a6301a62e4c07c8b11027609dc5c78bdb04ce18067498b9484ef41d479282770a07140c2b240d3878e064c78180d3173a11a461b40d39742017c09e85c2819f033c5cd80d31f2213c44298d1c81a7180469e812f1b7a09a4084881a819f034c07d822709e60ed432b8f1f109e0ca45ce8b99059e0ee41c58053019d195e32a86571a7a35cc6de81cd80220732069c33506ae0d745cd8b9905a20ed442780d30caa00447234acb83c22b262a68b92955f07845c980f9171a01840298b9900421da45d28227155e2ae62a68b9e955f2e240c0808302662e840778aaf068612fc1d58b9d078240dc5c58ab507aa0dec7bf9005086d2ad633686690bb630b2557c3a5011a03bc1ac8d2900fe2e6478980210ed22e945568b8f00c2089c5d08b89097e0d0c0c08d26955b0d642808ef906652aae00d8095017e2e7403f8361173e0d645508b9a9553019407c80da954f060c10d8642954b022c1108db695432a6407790b70cda026c5d04a9f8a922e9254ec215042e086410e8b91171e42145d24a9b87960f145d18b9d011a2e340c28db71b6a416454cc33d17412a365c981e701e20874792824b151707ec5c84a8987562e92543ce2d018e0d6401a8501066517ee1d985fb17452a160758074950708dc1e28373006a07da53fc1fb1c4929f65cb8a7b83162e2253cc33f076a0c9a35bc5211df6183c35b90c894ef088c7ba42e79d3e0b9c202837894eb41d4539c275172929be0458be294db2e44535cef71715278e27983b501e22e845c6809b067a278c3364a6781e2089c0f28a5f867e0052360c38b20f517ee1d683a7173a2e7c04a85fa8c23086403086c10c2206740d181f903de2e42529c6950ce129365c680ff03063a145cb4a4797123c447054a4185722e5a4f1cdb5064d21861a08ba090a70084696484f89e60b441da832890373b3c14b481986a21da204ec29f013a05ea367c0db0fa238c475046b98d722dd419f8cea8d730cdc19d8b828c7f278c7c78f1908a2112c4294609903e175e299884e8b6f14bc40c4599886606a2257cc77167604fc614446f827e05140a38bc884f312bc13c43e581ce36ea1ccc3a91d2d09ee40d906c84f3122c8034259892e0e620f6c1ed182e0e0c5cf41ed870e0df45ce415781d6394c2f4409781da182201cc097007229240ab803914ee0d3455b41578072096472c8aac8073025c13c85670ad6096412b803904ce0a2c528806502ae0144839807f02662a2c19a8c01030207b457380ef097e39bc2fa86730dc6026c1ed83dd15d62b8c1d183a506f611bc572820f895e34920f6c55b1c65055e12b85670072099c1458a7b069a300201cc27904ae07b410781570a9a00e20abc56b20e6055a01cc1ed041e00e412c825104ae054402887af04f6081c0b283e515962a7c1498ade87cb05440b2805100fe04cc2ad83e506b216640c986b88b332a2c5738ae315962a7c5758aed01de0ecc04582230f710f96033886084f7161412c86c32199083e04b825702aa432a0f6c039012e16142b3855b04ae0a44145827503da053c529820f219a140421c420f840e29340b28293148d07b62a68e9504ae159c0f68a7503022a04148813314fe42cc09741ed9d2a159c12b8291026600e4145827500ce07e41a68a970bae2bcc02f818102061b3c1038b630bb2178456883351b6219cc04581a1044207b414980490b322a9c167820f161203bc3718a6714be2c32107c54b07ca32e45878521160d00e604b803914962b1c55e8e952121055e2b382910c7d00e601c90ae8137))) (q (q (ReplayFast.packedGroup 6 0xaa431b8dbf1875370e0c58dbf00be07145528b910b56002c3218225171e13fc7924db3831604ec01f8aeb02fb07140be80729b3b0eac1148db680c301845c8808b0b5629f43214c2d83ca41325e6cb9b066a2e845c186e294cb2e645cd82d1074e018c04a8335038a01b41e18549174a2e34532806501f22aa47088e1d045e2e3c5c88b9709e6060c73b8aa494cb0f341b14a418d2e19645cc8a4120ba2e6a520c335097e07145208ba3075206141ea837b149b2f346924a41973212fc1ac8a4116222e94020814714c9290619a84bf038a0f341e48069047e0d6427e8e9d162203fc5cc8147207616c42da85f30ce6305c04a8a4d1d0a29040cd4c17838a0f345ce81ed074a0f5235fc3c900da08c4554801b0d7d170e09e8061030a08642e14bcd88aa126a5e4c2311b852dd6073814700e5171e32b833f038a0ed40318223011638bc2e68d3d0cb22dd42e384f3171e2cac1338b89218a41522e3c08b04460ed403181c50b8d2dd603181c50b9a196460b4acb844640323bdcba101f60ef432d8b9b171a0194036877b17263ac45558b9901b63844168833904622e3c5d28acb20891dee68f80fb077a196c5cd806500da2e64168833916ea2e7404a80db153a2e34076823f171206045c383b5174a08ec11b8b8f172208340f0877a970f19741914b758cb62e6c5cc8339153a2e34076808d075a2e240c090c68ef707ec438465b8cb60084696839b80421afc5c98a9d171a03b41708b9d011a0b645cc8b9f073607b41d28ba1097e0d0c1ea877b0cd22f34321465ba016196c53ac501171d29a60368215043a29d232dc3c7171210cc805806d14c629a45cf865b038a13f43748ba5044e40dc77f8b8a94eb2aa45c9465b94d22e7c1d5865a94d3033c32dc769174911ce6b98b04819f2e345c481811596033a1eecb89041f0e4c5c6406d841e2c4403683350cb62e7c0618ba1217a0d0c5cc420f80da196c5cf817d86922e8203dd03b173101b65d0806d171e196c5cf807b07522e8c0c98b9717122e340c88efd14d22e6c1d28b9d038a12fc09e8eaf0bc219cc1ee837b041d01ee32d8b9f02fa2e3403d8b97031e064c5c48efd17460e4c6de85e10ce61b8a03dc65b173e071403d8b8900da2e3c32d8b9f038a0b8e1128b3a83932a7c5c941c581de2e3203dc4f114d22e6c03d8b1106b22e345348b9b0cb62e7c0368b8f01ae030c1998eed00420b641718b9d073601f40468f1302662e245c38b97031e064c5c584731746116c4df407b94ea01b45c78225039207145cb8f111b3a01ea53ac4f114d22e6c06b8a7516273a745cc4a759e22196c5cf806d171e01840be8041207630b42d581c71b3e190c0058129171129a65c48ba1171a196c5cf80ef179204f40368b8f14d229d45ba47e384d21f8a32dcb8d00da2e3c2a68b93043203b432d8b1106c2030c5898d8b8266020a589c65b16220d840368b8f1b162e8c6d98de10112002c5c5818f17122e5c58982691bd5362e5c481911716064c5cb806d171e09a46c58deb8bba37aa6d9c3b31b662e6a6f5cb9700da2e3c56587e29bc301b45c7806102fa38bc69e8b89171a01b45c78b131dfa063c5c38b96962705f46de465b8cb62e5c0c78b8d17123bf45898dbb9a7a04aa589c65b172e064c5d18f111712063c77e8b8d01ce2c4c6dd8b9b1b662e2c044806d171e01840be8de11c5d36ce1db83af174a36cc5ce4de180da2e3c10c8ac89b77196c5cb818f171602240c98ba317123c440368b8f02fa0ecc5f78ac896270cd41ad8b9900822c4c1204db385c21da232dcb891e22196a6d5c5471749196e0368b8f0cb60794564465b80da2e3c0be865b01d22b226cecd7d00ed30b6788806d171e01840be8d9701122e2c0c78c2c9a3b06ac0fb4c2d948e2e5a5bac269172d2a1e0768b8c94eb05f40c78dab17110c960748c3a80f7063c5c68d1d171101b60368b8900f62e941928b1116ea3c446168b8c864b2e245c6839306490c9e5398b96864b29d4133807b174a2e2406180d5150e2e6c19284f103b2007c01a832700fd2a1e06a8a871af714040ec4b75971201b40be8b111e222e340738ba11e3634f42d88dee80f73674061801f16ea35ec03d4b75971a2c445c4813b16e936ae77e8dbc9af729d4531815104e635ec1728aac9af705440998b8908762e6c53a82751af606947928d9d09e20c945d24d7b83222e2c69fcb971a530a4c5c84a7594ea06440b84a7581aa075c543843a80db2e246948a75162201b469dc13b171934a606180d503ae007c694813300f63c445884d2981aa077428080d503ba13fc5cd80d503ae007c061806d00fe41d45c8808b02fa2e941da8223066a35ec5c64a7594ea13c45c684ff0a022e945cd8325072704f45d04325876a030c6948b9904ce2e341928b9f06c20e4c5cb8d3b181f03b45644325876a0b4407783371a760c945cb8655031e064c69e8efd20aa2e8a53ac0c301aa07640ee801f006a099c03d807f02660c9e5c68d29155a0d845d08b9917362e7c5348d3f20b901b606a806d03ba2e245ca8275064d01b65c484ff174a14045cd83b5162201b45ca8a750a1e0a2a53acb11172a079c5c982c3064f303c5c6406d97362e94278817d04ce04bc2f08659064e0ca4036800f00263664114822314ea2e5a6cec0d50d252dd6588817d007e36745ba8b97031e) (ReplayFast.packedGroup 6 0x44434941d7830e2e2c0028b9b08aa11a436f8b9c805700ac1168b93150e2e2411c8b97031608cc5c8808b1c3500ae0c38b8b022600cc00e8025005600c453181d703b213ec80042bf804a00ac03680dd038a036c1de8b9e84ef001424c81871716044c21e420f8062022c6f041df8726360a0c3c1df041e2e945c48089000a2e6c1938025005601b41188deb030e036c55480fd16222e345cf813b074e1ee20c3c20f174a2e240c38089000a2e6c02f832707460f141df85cd173a2e7c32c827683bf083c5d28b89030e02240028b9b00be0c9c5c98a870b36173432c81df078a0efc5ce8b9f04ef0b5c54c832283bf2e4c5438b89030e0c9c044805f0b36173434b81df171e09dc5ca8269172e099c281820f174a162c5d18b89030e00cc0368a63093e127422a845b173a0dc415a82bf171a162425e838d173d166e5c481df171e09dc1348b97041e2e940028b9b0766162c5d142779726140c0ef8b8f000a2e6c5c4859b172e09dc2fd8b110d762e3213bcb93150e09da2cdc503150e077c5c78b890dba00145cd8b89004a00ac03683a3074e036c5cf80fb1622300c5c645039a7e083e0ef8b8f1712061c044800517360ed410786eb1725083e10780051736077c5c784f3171208ac5788b90841f00145cd81df171e13cc5c4806d0a06166c543820f172609a43008b968b372e240ef8b8f000a2e6c1da8187064e022402f8dc90d2a13cc29d4503800a2e6c1da81df171e13cc5c4818701120c9c08082670b36083e0028b9b17120404012802b00da03740e280db173e0ef41dc8ba30db22e720efc031041e077c54387211725077e0ac820f03be00c4705827683bf00145cd8031076a2e9411d8c2303bd083e018820f047229cc0eb420f981e2e5c27f820f000a2e6c5d283b504ef2e24044818702020c9c2cd420f84ce41d4694407b87762e7a002cb891b362e240028503171e2e541348b9704ee2c44107807b09e2099c193806d0bba18447498b928c230c9c543820f00f613c413b8b1103ca29bc5c88b89000a09a45cb82670c22185404482b714d518565438611049a00345c286148bbb08bc11a8b9317222a1c0f28a6e8a07140403d427780f60cbc1ee865b081210da107cb890a062e5c10782768a0701ec0028b8904d22e3c2828aec84ef09dc58883a3004a00ac036850301b608f4576450386b203ec32d8b9f07522e8a13bcb890a0634ec13b450380f6140427e8b8f174a07941d58d9284ef02bc05c807b09e22e2419381011b7a34f481c8a7483db2e5c7818b90825b2e24012802b00da07b203dc03300f60ccc096827683db3a1c07e8b971c2209a45c7412d806601ec199833517120f340e28503174617745888f11025a02e40c38b8b06a22e6481d85b50ce60f5c1bd8f7f03d904b601985dd16223c440e28b89020236f40968d3d075616c45d2903b10322e622eec03300f637f2281c1c5006601ec19983351712017c193818d0752083c5c68ab50dc504b6019807b06660cd45c4832702023c446de8d831a7a0004824407b97120c9c08083a3078e0f041dd8ba3173a2e7c0c6808d038a0f746c1400597120c9c080800507460f1c1e083bb17462e745cf818d011a07142cd4005803a01ec0028b9f025a31b4588412d8a062e4c543803300f60ccc27883271e2204b469e908d14e9140e0028b9f004a00ac03685dd01fa2f245764005806601ec19984f117120c9c0e2850317462e846cc8b11151204b478883491726177c69e8c171ae616c45c78073000a07426ccc65b027a2e32544cba1064e04b42ef8d3d1e2235cc1a485b11c4a37bc5c74503838a00cc03d833309e210245c483270202298c0c683a90b3602245868b8b171e0444281407b9b3234f42d88a89162201ec5c78c1717260d545cf8f111c4b2a1c81d90611731305e018806d0bba08b4712407b95122c446cc8d3d0b62177c6b98335064e37bc03d8b93015e1772544cd990bc219cc19a835706a62e345cf8b99174212fc60b8a411726177435f8a8880f70d541a88f1100f62e7a6f7c1e5185a00140e54d99971236646cdc181171904b65c481011e2204b26cccb89020204c22eecb8900be0c9c08080331b3208b4117822b171e2e5c5c8818b0116366c6db81c5173e0d5419984f11ef617745824d9997120c9c0808033004a00ac0368a6301b62aa406e8b11171a04ec0c081291b3234f404480010b622e2c0398111022637ba712c2a9174a14140ec4e1b864e0404018859b1c17099c0ed4c2384c2308a69fcba5047a08dc69f4dfd86b20cca375ca8709e61baa6f7c3350dd12c4e70d8dfb09e201045894ded87862e72607c1c5173e303c5c64deb804a00ac03680dd038a036c1df8b9e9bc307dc5c8469394c6420a193cde1042a00c40eb8de10d262e9411483268d27378410a80310d2537865c7821f1722085435ec03103ed0e6625c8398817b017425c83a9038a190c33486e5182e0dec692845501790cb6531859917462e845d281a51722088c04583ab038a00d400f832d066641841ac8b99162201745c48f11031a35ac81d436987560f345ce81ed182e14841698368865b2e945c880c707820cb45ce85210c6e01fc588463789720d246f889e085530eac1da83b1173e2e6c5ce80950d7901ae5c6818104ce037405f8b9300da01ac09d80ff172a09d45cb8c290572)) (q (ReplayFast.packedGroup 6 0x22c10f8bdf0bfe35cc0ad815701b60e8c1e38ba303473e0c5c441579722025439a81571739056e5c8808b038a007c588805d046208bc5d28b9714fa36720abc4fd02272e942908736820301041a2815681a715340698b9b003e2c440368b9f02022e440498e1102262e3a080cb9b00c22e7c0d18101171e08145c441019736018400f8b11173e069c5ce8e010ca2197c069806d020238445d2809104461b7c5c5815b0b3d068e0d38b9d1736007c5888b9f067e034c03681a3171e08b47b481011c2214443c78ba48347018400f8b111c0219446d881a3043e167c2a48ba514fa2b2c1178de6840b0e9c00f8b11038a01745ca82c3172e29f41348aa50bfe2c120d3c0d300da02547088b8f173e2e6c00f8b11022715241088ba481a72e6c0308a630746034c2c381a70a9215345d28b9f058a2e3c2ac90cd040a1444284832d173a0b9c0898564865b007c588833f038a38046da866d0bd20f5c5cc837b092a0c52162c01f1622084611381e3003e2c440e28a5e840b41d410841df841e2e320d3c0610a922e9400f8b110a9a2e7c19f81c5201e0e8c02e81a7171e2e541618b8d172e077c0c19075159e2e446f98dbf1549069e00f8b11067e0e8c1138b9505862e345cb81830b3e2e741e18ba30dc6380c33840d39736298c0d380d3201d069e0fc80610746007c5888a630a9215345d28b9f0b1208145c881a10b8e29dc5d185211bd9034e1628b9480f70cfc5424061957215245d2807b171e13cc5cd84f100c23bb45ce83b1011a01a4113801f1622017403681c501a638741e38ba303c600fc32b819d9e22365a069c1c50a922e9403d8b8f09e62e6c27880611dda2e7400f8b111722148405e8b9905b2402c5d18637174102f61d8834520c5018619a807b171e15245d2822706aa0d445cf8b99017a01b40348e1d1722007c5888041173e07145d0807b171e0eac069809501b608bc788806100e5034e5cf8369097e2e3205ec3c707822e8c5ce808d06a22e645d08335003e2c4432b80bc819f01a406d802f066501ee55c84f11e4a2e440368549174a088c1168f6900f62e6c00f8b11074607142e38ba307862e7416b801f162200fc11681d9033a01745318b890e16422c2338b8a80f708b400f8b11045601ea00fc01f01a62e940678b9b06b20e6c3b440cf819e2e4c54e801f173e07145c68b8917420e9c0c0813d067a069c00790c681a7033c5c98a9d003e2e7c0e28b8d1712060402f83ab01a62e6c5d0813d156a026a0d3c13d067a0cb2069c01f173e0eac29a80cf17262a740e28b8d171206041ac8b95034e2e3c1b5808b011a02245c88b9d17163bb42788b3b172e034c2c6436b86b22e241b58ba31b322e821b5c01f173e07141d58b8900be033c5c98a9d171a06042e68697172a069c5c784bd17fa0dec1b58a4d17390dae0678b93003e2e7c5c48b8d0b862e820d3ca630a022ab40d382e4819f2e34555836b019e2e921b5c01f173e2e3403686bf06d62e6c5508b9c819f3ac45cc80f9171a2aac00f8b9f072601fc6c58021174212fc1a180cf1736196c55684cf0719033e00f8b9f17420d0c1d581c5171a2e240c0832115420b445c380cf08750e4e7588b99003e2e7c5c6835917362f345508ba314ca2e72067cb9d078629a200fcac9003e151c5d2836101f6362c03f8021155a033a00fca9d150e151c5d2836117122e3407d8d8b0ef62e8c1db8181173634b400f80530cba2e6442782d1171e0ca42788e0b1a4d0e364538aaf171d0dae1e2823115510cb60c08b86864f0e9c19b8e4c857f2e6c5c7821900c607141d189e315362e9213bcba5078a2e741e58ba315320b5c0468063038a0e8c0d28b91042e195c6c7422b84560f24139c32d1af508ae115806d1ed104be03683c7025e08b41158f68825f0f1c5318b930b322e247888e250b56367c0ed81d904ce08e4097818b172d09261a38ba084572cac5c680fd173e083e5ca81df84ce09d45c48db3172d075e0f28a871b7e3c4403b4187973201041a481e502ae2e742da867307823bb474e8a41171904c65c4818b148d04b61a08347173634845cc40cf819e2e3a080c23b09fe3da2035c2d9103100ae5c68b11005601ac61b402b815601b401582311c4d02ae002802d003600bc04a8b9d075a2e6c27e83551a7101ae03380ab171d00ae5c68b11172600ac1d1806d01b602ac5c7858b00d60402089c273172904065cb82b9162204ec05780bb09fe092467b8a8a8157300c2c58b96805708ec11e8b8f18062e5a002c033000a2e6c0c38b8b00560e8c1d983ad17462e74234837880572e34015820f04ee2e8c15f8b89064e04040c081de805700ac5c7800517362e2419381130156075c5d284f316762e5c117823517262e440f08b0b17be2e7c30286591e3e213c5ce8d19173102ae06c802b171e09dc5d1800517362e2408080ab038a2a1c5cf8b93025a08c41158131174a2e442ef84f308e5075e0158b8f17120c9c080823d046e2e5c5c8818b04d2194a089c02b171e09dc5d1818717162e24193810108d22e74046811303ae2e9411e8b970316381a0ebc113030e2e2c13b8ba308d22e7422a802b171e00145cd8b89064e13cc59d836b172e148411a8b908227036413b8ba31712040405581c5150e2e7c5c9812d046208ac0988ba51722176432f81d6805700ac0c38b8b0226) (ReplayFast.packedGroup 6 0x44e03b807b173602e45c4801501ba007c588826702262e3c09683ab074a2e945ce82e1171a04ec40c8b9915d640ea096cb89002a007c5888b9f01fa2e3435d8b928227099c05c8b89002a037400f8b1102262e7c07e8b8d172604ec7ca8c3a822701ec5cd801f16220ea41d58ba3174a1414097407b9712007c1d383b507662e7c015cba500562e8a03bc07700f62e3c089812994e62e2400a80dd018a007c58881dd03ce2e4c07e8501173e2e345d98b9a82272e2400f8b111a762e246cd807700f62e3c089801501ba007c588805d007e365a089c015000a01b4045808d01122e445ce8b8b034a07bc0b18465013901ee5c4801f162234ec03d801501ba044c5c98129056e16bc03d801501ba007c588807117a60004096412980f601dc5c481291b3604b60898b931712007c5f78b1082532e2400a80dd003e2c44045808901622e445c583cf1afd044e03d80771712005406e801f16222e340c08d7f172a099c1618113011602245364113971200545c6818101ba007c588805d17d501ee00f81e3162101de5c4801501ba007c5888b97171a04ec03b8b8f04d22f6a03bc07b172601dc5cb80bd803e2c4401f801517122e3409d80fd173e062c06e805d20ea2e445528dbf02f901ee00f8b1103ce007c588803f17122e5c0c5801f1622017400a80dd00f60672055c01f1622010400a80dd003e2c44788807080f701dc5c48b97003e2c440f3807b171e09a438d407b98ee01de5c48b970316005406e801f1622099c03b8b8f0156002c03d8b9f01fa2e345c9813b025235f461d40ab9712062c00a80dd003e2c4402e86430bda01ec5c4818b002a007c5888b9f01fa2e345c982b907c901ee00f81df162101de133801501ba007c58883dd17b5018625e849c802b00545cd80ab00c20f1c05e406182262e7c00a8b9b00d2007c588806100f62e3c0f28a8700da04b45cb8f03172201dc2788bdf1b2216ac5d08f111cc901de0898b9f002a2e6c00f8b1100c201ec5c781e5150e2e84788834900ee3a740c3412d94f602ae0898b9f015600545cd806900c201ec5c78219003e2c440f28a8700da055c5c88131173201041a2812d1bf616ac046800d1b222e740e583c11e06056a098c1571722024c0898b9f015600545cd806900c201ec5c78219003e2c44543805d00da0b640988db7011a2e741e08f0301b62e5c11b8b6f002a2e6c0468b9d07823a72098c1571722024c0898b9f002a2e6c034806100da04c40d183331e06036c5cb823716dd068e030807b171e0864543801f16220174055801517360f045ce808d0b9a1a5c0898b9f078e2e8c5e18ba082af044c5cf80ab002a2e6c030807b171e086400f8b1103ca2a1c02e808b14de3c846db84f10d2a36fc0968b9905b204c47768f8b173a14e45d24131803e2c44030807b171e0cd40eb412d80820d14542411397a6044c5ce808d002a2e6c1dd80ab00d2018403d8b8f0432007c58881e5150e01b40968a6f026207b2096c06100f62e3c10c8a8702262e74046801f162202ac00a8b9b0776079458984f1025a2e82098c0ab00c201ec5c78219003e2c440f28a8702ae073a089c015173604c4278807b00c2044c5cb80ab171e08645438b3b1711044e00a8b9b077601a400f8b1100c201ec5c781e500da3c0c5c883551dda13c43608bdf1732364402085ab049230b2055c11301562e7a098c3551dd9044e0898ba300c201ec5c78219150e007c58881e502622e5c00a8b9b00d20eac1d28ba5173a025474240ab95da044c5d1806100f62e3c10c8a87003e2c440f28131172e00545cd806901563a12089c06100f62e3c10c8a87003e2c440f28131172e00545cd806900da0ea41db83af173e2e945ce823d1b5102f632b8ba2802b007c5888861017a2e7c030807b171e086400f8b1103ca2a1c00a8daa817b0c84030807b171e086400f8b1103ca2a1c0368a67057e0cfc1d38ba502262e44049823701b62e246cd86ed0179044e5e9807b171e022c1d3801f16220cfc030821903ca2a1c05ec05d1cc501ee0308a87003e2c4403d82331722044c5cf80bd17360cfc0d140bd834e044c5cf807b04662e4411d8ba501b20184543801f162241842808b991dda02f45ce41a780f601841198b91150e007c0d38b10822701ec1198b9100c22a1c00f8b110226069e19a81a3807e079c03a85b30c2e2b7a089c07b04662e4411d8ba500c2068c5cd85011dda044c5ce41a38346069c3608b9c834f01ec1198b9104762e941da86b700c1068e00f8b1117320cec03d82331722018411f8ae4822708fc29080d3041a07ec43f40d3803e079c588407b80ce018400f8b1100da01ec5cf8da9173a079c03d8b9f00ce01b40698ba3077a416c06d8b910a8e044a069c07b173e01842a38ba50cae0874543801f1622017475b85ab1e2230ea03dc061003e2c440698b9b034613c427f8ba5034e079c00f8b11007e01ea0d3c01f162216ac3278a788347034c5cd8061047e007c588806d007e079c03d85b30c2e2a340ec82771ed1034e28082730a0201b41e48f6880c3007c5888b9301a62b245cf8061171e08b4280822a82b72e5c0abc2691711018600f8b1103c62b245cf81c51726034c034806100da055c70e83a3078e0f041e48ba3173a2e940468f91044e35cc0d1415795922e7c0e28b9301a601a4030806d1722))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c2b6820904e208cc2d281e703c22d1a119c0bb00b600a41048271050a31c438f878b19c21b44355856d036a1d040688065004e163c29a8549046631bc0fb84d9041613d40b481e103c62d441498b34841300a40338209054209fa104c0bb00520a14638805b0e3e19943c58ce10daa190436886ab0d9618b42b681b90f1215a4099806700ca169415e82470486079c3da81e1164a0604104856507ee016c1a5878c8413099c26984f5076a14ec14b402980b609f438f8029036a3f72014c05b04fa08243c8805b0e3e016c034802900323ec414f84c51e1a10e424c85131a0606e46698788865b0f5c1f6832c86d714bc1b5432d8a2e3f8a13ece350175082627f80ba82a714bc26a8cdc817702ec0a986931f621c1a0a9c0bb1a56019435b811717aa054c395806900ce1c4c10484e909320cb42b7856d0dfa1c3c13e903d0b16141a196c47d1ea215d436586d30cf21a1c34e903f0e120fe43778ebb05da0e14196870489d311f40348699087a2fd437e83f7080a15bc67d87090d9615e434f860305da13a482546b79a5602ec03286b702aa1c4a35bcf0d208e1294395469980d2019c58a843c8d2701940aa468180ca02ec0aa87028177019405d467f96ba2f445b046658ee2145c3bc871c8cbf079c5a7465b891a371a32cc2b32125072e0e5902d0b1d195e7248eeb1f3d194e14f820a8ca3148465f46378ba23fa230ac58515fd184614f82128c03021c0468bac8a7702246ad440d8bfe294c1d5821d0a75102e2b2840d081600da2ffc3ab07b517ee2978ec0828304ec0a08bc68bbf024c59745dd8ad63a22281c5031a5d17462228441120517360b8817b09162f922e3c03d01ce050403845c39112224422088848b5f3eec49e852d1479167e24c8d0a8a8705642a141298b0e04a20a4c44d0291166e7a68cfc8b330b642cbc49f06651566220876689871a6431e81951aae199426145439b8a0af229cc28b02a11416047820c8a07402c26244fb89f617c227fc573051513ee2ed8e4a89c306840cf8c88899f037c79e44cb9abe1d9a260cc531896313461086bb166508965098529142d08861128221190912be2ae85631a39127e2598f0a878b05fc1e242738a5e09ca24ec1811bd1026e077809a891311f46c64473853a3072230c4910995117e26490c088b7037c83e417384ae05ca20fc08720f10fc623d846087cb040c6d143e388fa336a1b7c48906dd0f7614d8c0887af123c1f143d3896e3e8a1c4c47907110f3e12f8e5487930d3c73643c581c206621dfc1fd1ae10eee02b82db07220c621d1c18f1e050e6e09e8bd8817b02f435c8341067a0ce45b940bd817a0e6c1a3834316f50e6e671834916e102f605e8ce48727049408f84e0871b08e40ee437785b236521b5c47f05f2110476f418788820fe43628d750d16061c22e436988fe14bc34f432d898211741e6836504b10c9e2568487086a32a476143218a7a2cb218fc2a120cd0b9e2588ea0858b196419342bf853e3ba20d3c29d034d0aa614f831e83a7074c0d7428987f2107c22f8277822e3552139c4811ac109a62408f6c817b02f4677424987a60bb467086cb0f0e1b22071c1e101c508f6294853111f108de27181f68467423c106422b84c60b92113c5291211087e6338c3102762d12095c4d5025508461fe8ed708520164107c31905b210e2102c56f1b9d07be2568bca83db011c17d90770131077e23e8cde83af094c03641cf874e2eca0e6c1810331072e81690930fa107262a1858c802b0ec400a41c5838a22d473a81c505e622a20e2cac11ce9069e14082c6815f114c33f86810c9e17c419180b9015e06620d2c3b309760c8c85884528347393c2c8419d86aa39b20c3c37d0702377a0bed0571b822dd20a1c1431cde35e472e415b820a17420abc17700aa05d2098c1311672078c632413183ce078459b412f8326359a096c52f0a5227fa095c2f90de5044e08988c5022615b451281b90a12288a089cdf10a7a044a094c3a1073a0b6c1bc41138ada28942b6856f12e2129474d82b30f9e1f4c3ef40d387720e3c1ba40bd8d720d145be40bb965212ba05bc3fd2129027617687f480f70bfc216407787220dda036c29d059100ae0c78170803f0e3c7738021197100561698f06800b0014133807b171e2e24015801515a62f8a002c01f005600540028b9301fe08746d5400580f62e3c0158b89002a00145698b90800b02dc5cb807b171e01dc5c4801f16222e3409d801501ba001403681a5013a2e2c01f8df8816f005407e8b9f00ee2e2400f8b11171a04ec01580bb016e0374114803f174a01c42d58dc3169902760f7816309160272055c14f051101ee03d802a80ef00ac03b8b8f00f7086411381c880ef2e3401580bb002a02fc00f8b1100da01dc5cb821b18522e4c5cf820f017901de01580bb025100ae0698077003e04b400a80ff00562e745c6807b17362e245888113171e02ac2d58d9f1b220fc477684f1039a04aa015cb89003e0ec41d7802a81572e340898b8f1712007c588813b025a005407f8b9300ee01ec5cd80dd00e202ac0018b991a4213c46dd908c82272e2400f8b11027604b45c98113002a0374062806d187616cc30b812f1722165c4298b96825f16cc30b812d1726005406e824b03f21d5a069c12d01a62e4a096c077002a031403682a9153d) (q (ReplayFast.packedGroup 6 0x374a196c0191c2d0bfe00c8e8485bf006474342bd803238da149c0191c4d094e00c825281b7006406d4037803200da014c029095a3b647b28eed08690a2676c8ca9086909ce139909684fb00642c882b30fbd09ce0ac8ad6844f0aec0f4823f1d4d04c677185531d75019624082f906d615442a986a90de5016e1398eca8053016c0148065012f0a747b54065826200a42b3805b1a26019c0348065037a11e41fc88ed1206143c5d88907102e025c7de88da812f135415185711a1a3d24359863b0a5218bc0dc82bb057a025c14a406999e62412014c029139e089c0de88fe8053089c01489d700cb06f44804029844e01a40148637037a30344ef402984fa019401481bd121500a67d7802884fb11e44f48905180e14b44f3422780b6061e689814f80720aa2060c1f7211e08d42c7406980b6019e2478f3080cb14c4113405b80b6159c0348065138e26fc4de89c300ce15f44a3406788f20fe4033850f1389019e29484d700ce15c406085350b1e0a840a7406580ca04c64e781b91149019e26c806680d301a44e181b9114501a602d80651396273c4e98131130e0d9c297847b030e3ef44218069094a27340ca868f0db630ac16f86ad0d0a0a4c1f84187930e252433b862721022292098c50f13a101a6098858c80cf15c435986890d623dda032c05b00ce01a403289da80d30be4297848100d2429c28789ea80cf275c1fc80671eca126468589e680cf275c1fc848113ca279c26c80670b3e1632033c3670a5633d202dc06700b626f20a7c4d70d6618bc06085210529030635986b11eba07a40f5817311f9016e00c89bf08f2270c3bf89c90a3a14f47b28d670542064c4e385290db618ac02d856f052a06b44a381e911fa0ac4851829f1ba63f9406d406780ce275c4e58fcf090234dc4ed406788f60304297806713a627541b386c50d1636e44e88f65093211742a98dce80cf019c7b284990a5e1a847b2849908f627bc0c38fd513c104c629a8c8c80cf0be4297847b00ce429c4f540c188f6273c4f483f913ce14ac68584991eca27942b687f080d30be4033c3670d423df432b406585f2120469b405b99be37c44e04029837a240a013c2ab1e55009617f90408033006402d8fb90032016c58e401980d2009c01280191f69009e01380690dea155c0328069026200a403382c3018215746f14065804e01a439c86f50e56113c0328b2080d3009c13e8289004e00a403480650e563ec434982810e460cb40a7844108fa10e408b83f70b4d09f613e8fee8263009c0148065026205540a787390502045c1968612826300a414e8131051a0aac164432d8ade1c62153c52f20690a2601387388273158c21c4131853a0b32013c02718e204c409c8133004e0a343404131805201a403384390ac604c209cc0290272426414e87a0827304e47d880270052016c144904f0ec50a263c18fab1e1a00a4395847d053a33ec36586870cf215bc02d84991ea240fc3c283f90dde0a2422e849706fa1df212ec1170c2504e63818027a07e3ec4153813900ca009c3ea825d0c3218846a886850cfa37643e083f908ea1084786849908ba125c33b83810f51097613282a700ca3762013c25d00520a9c140813917e2009c1b18dcb065a125c3cd4363892e1d92196c27d02720a9c5f880270d9619e43958065092e1e540a781170ab1009e19681b5004e1d1a196c2a7027209f4395847500d201940a78439022e0fdc6658d0b0f790a9e153825d02720a347d8903f0e0e1c2424b870507f200a47a984991a161c42153c27d207e3ec409c84750e560a9c3e084970f2a113c603852b0f790a9e22181191996132c3ea425d804a006412e81331f621daa12ec27d0272161c39580291f621a4c38387130882125c24587050e120b1c150825d0dfa33ec36586c90cf218943778f0505f23e84286870c84bb3e5c014424583c2292a0e1c1c3054e09aa09cc029053a42642c440c18052030400c829d198e1c9c09c40278052009c104c1731c7e419a09ccd01014d04c6155827e81a3121c76e402981a208240328131065a00a45b04131826208240f28029098904c60688c1b0709034601483850412019c03280bb82622c9c0a3813d03c22c92014c0290176153428b8dc70cb6123c7f1402981760e1410480290cca01a403380650e560654068844f088604e43e38131202a153428d829f06c61f04213858881a319941c2872b032a0824032824481770e14104802900b6019405d8fa501a209166788b4281a300a47d340bb81a200a405d8fd3052103461c282090cca0344060806504ba3f741228b271672309c09f8c72898b0e141048067098a04fc0f18c8e898b019c0f18c2e870b0e140148bf688df36442d58c2c87af0e9c191420384060b7a1c2c029052202ea104c209070a1ce209cc06508de2c8c09c8b1a870b146c7f742338546407c67c4209817615cc1488029841208cc05d8029050a0e1439c872d0e6233842b684d50d9219d41fb8fc2870b00a405d8285070a08240dc87ec870b0e14013802904121994068806719c215b436a864103723f0c2b1827f05423bc42d2874f047e0a7c0fb820a870b082411981b90fd10cb6033806503ce07845a7427d8cb60cb2104c5170411091e2958dce84671444104c05b0e3e06e43c48509005202ec1428c7100b61c7c332806700ca) (ReplayFast.packedGroup 6 0x227c24281b511f10dbe180836e890b01a42b785750d96186c24289b30e0a311c4d1448580d206e444f406980d212143ff86bf036a205235fc069090a1ffc14f81b910621dfc603852b0f2220a2242c76300d21e142bd86cb0c361214296852b10da23743ca8497061a1424217834b11cd121624286bf0f2b06d43bc88de8d7f1de444244858f0a12148198c070af61b2c36481b50a12239c471856d09b211fc3c3830d11b91216603857b0d9618b430d86cd10da099484b811702b2301428488830d7e40d423f834b110e22241fb84848f0b30fc44581bd10d91d8e3b180690e0a1dfc3c2852b189227c44a94791892e2f5a3c2c763180e1dfe14f847517ad1d8e03487630c3a06e43bc89648ec715ec36586af0d46222c29484d71c920bb434f8527110611fc3c188888cfb122c5eb44138ade16940f08f04851f3e347af817a80d33bcc3c2877f082615cc14785090cfa145c034876319362cac0ee8239199d01a62b9828f082614242b785750daa190436486250d96186c35f84d91a1a099403487911f7d01a61fb856919a210543c480691ff221d23c8d02b0b322da466a84f319b215242a38d071ff23fd466b467d882602dc33e478f824a047c262467d8826145c2b984950a121dfc147867d0ec6326c3c6cb2b03ba41c4630467d8ade15d4365861b0d921afc26c8d0d0cfa09923c4c23f0a921fdc15d47858ade15d4365861b082615cc14785090f0a145c3c4876319361e2e0ee90710472163a3c4c895188e20023c2c77f082602dc3b58c07064e38aa3bfc56f0aea1b5432086cb0c5a1d942b984130e0a0a3c14f850917ae061c26f902103b638f40b7816b162d1d8e0f181e116d23b246604705853e168624a8bd68afb0794382441388261d8c2b785750daa1904365862d0ae61d942be8fd51d021472209c56f0aea1b2c3518e4909ae14a43b18c070b42104c3014765853e333222bc56f0aea1b2c3518e490d5e14a436486250c5a186c75d876508ad1d8e3be877f0ec618744d0477f8ade15d436586a30efa1abc29484d71c920bb4293877e8f073004393477f9c920bb42b78ecd0372225402d88928efb21bc44d81b511e91dee25084368ef30464711477188fa430a3b5c52d0a5623ba3b3cebb03be269a3b2c52919f61b242b7870f1d751d8e2b785750d96186c623883c8eaf1abc31688f103d63454622847505320d9411645a1840a15bc2ba86c90c4a1b2c357862d0c361a8c22b8e488afb15f45fc881e8afb1adc1518d571261115e0268ebd09ae15bc13281b30b7e09bc16a81070b3a168422b9018896b12d42be47418a521d022fbc5f7037d1d3e4b281bd11bd1d1e296852b11b91d0626b8a270e730bb4293473188fe0812396c0ef0c5d1cae26c8d0c8bff136c343406588820192078c0f10bfd0efe06f83be8e3f02cc38f40618752018238dc0ef0e35073e07381ce821f109408746018112180203dc40100f51c8e23e8c4081c70864071472180ba365a0adc3a5176d05160a2815a8e3f02c4586471d81da2a9a030c18500c1085e10b8a7e8e370e9c74145958ba23fa21f1c52907c5149e27f85270b2917467fb85d10896247238cc7190892111441b4719907211444c34713940639247398e288e231074603470f89ae369c20986748e1b259423e897488b324c423e891e85332fe40f5829908b22672385c96108fa25b2384cf9b1425055e4b4909711bd030e06181568e0f18ec45d847f11611b7e36f8441089e20aa2c9c59305911c1610c8fb68e07157c2b081148dfb12d42c646f58ade15b44be46f3851a0e1614e90a30396030c1c246ed935a11f44d046eb8cae12b40d142538b16094a36fc82f0892258a32dc6370cb6280236ec9770882259a36cc5691a991b4636889570902258a368c47f08fa254a367c40708711036078840c8d8b1b14472852911d11b16296853112fd08f611e8d3113651b06722891f0a5a287235fc8d5111a21f435b889c8d7726dc29688f68d73124c75c46b783d6354a359cb3104fd1aae240847b12350f4e1e98dcd08f2249a0eccf2503b11aa624a90ba8d430ac42a0858e845b12b4759410f821e3fb20ecc1d9045a082a34cc8cd08fa22fa349cf4308823d1a344c42117511a1e26e85028d0b0fac1ef80da8d030acc25485908cfb0fdc7e5466585fa10d232dc4811425055e14e848b02be055c05390888caf101413c415582a20554090807e8c7711f424088b288570ac406d4393892a157c1c9842a85033d4c1e58b2c804f0a04013463788fe11f44fa462f826a39ea2cfc59f13d1189e14f8579814a125c0bb41f5929211244134069835607d2014c069005206e42bc887080d300a403446218ad6410a26acd670a39092626a856d049100a630e802888231044423445988b231122efc4950b4f1ec476b459f837222ba2bec4b301b515e60de88a88ab30aac065848e839312cc0e4455797ca424c0b1455384ca14ee08b8ef48a271a7c26144ff853e3692129c4a90592096c12941cba146072a129c25308ba3f4200cc0190bbd102e00c840a872700641c943a380320e8a0ebc01903ad072e00c81ca89eb00646d444e980321b3a265c0192001131600c8ec688070064201448f803240b222ec0190fa110d600c898c884300647f943f180322fa21c2c0191f910e0600c8c7c86d7006478143638032))) (q (q (ReplayFast.packedGroup 6 0x301205bc09d002e01a405b8d350ee21d3a085c11b054a07d205bc09d00b6005c0348573021634d405b870c821734d42bd86cb0d5e1a8c2bf870d09ae1ce4724409d813a147c02d80170ae6042c62488e30a5a301c6e7896b0ada143436e410b8a3e027400b85730216070c6038dcf12d611042868c108387005c29688df0a121bac4738ca111c1042e14f809d0f22016a04ec51f002e15cc04e8067016f06e42e1409d8a3e016c00b857b0d961a7c29486c512ca14ec664405b802e01a405b805b002e147c085809d0a56005c6e7856d0a121b72085c01700b6147c603852b0e8e254c14f8bd70a12122c4ad8ca112a9016e00b806900b602de69a86d0813b254c220895680cf352c4b2405b802e016c2b9851f0cee1b342bb8c070ada25ac28886dc80b714a42958958809301243014017802e016c2b785770d961b5432086c90c4a18b411988f9036a227a02dc60b002e0a7c2b780691a6a268c04e8067048e3a044cc89b31316111402d409d802e02740c38998813b15bc00b80691a6a268c4d784410aea1b2c33c829f00b626cc28b898b17ae0bcc24586ef1355012626984ee802f070c034801703be02dc2b7809d0aee1b2431286cb0c5a04cc033851700921bac1368dcf0a5a174431682a3203230540bf810a8093070c034801703be02dc033856f013a15dc365862d09ce04cc28b86eb04da373c29685d1009109b65fc83d2821718b42b79019090a09b408583f91bc909765b18b4483bf01a400b80671a6a02740e1856f0aee1b2431286cb0c5a186c0ef85290a5a1b04498826508820a8c80c8c15090a17e413641df802e02740e180670ade15dc365862d040a09bc0ef825d17f224c212ec56f04ba115a137c069002e019c69a809d038615bc2bb86cb0d5e18b420c84770dd6246c14c8a108387005c2b785770d96186c2a9409d802e070c05b809d0ae6145c03389890a121bac2b7826f0ece14b435d8ca111e509be478899f133a14b423b82048387027411e80170ade01a469a80670aee373c36586c90dda1c3c3ab409d813a312400b409d802e01a42b78d3500ce09bc2bb86cb013a26b44d489a107f2070a04ec6af0d4615cc3a08e49013a2622137c29f1e72195c25583630551005e7798016848f12445eb401784de005c2b780691a6a091c2bb86cb0c5a0b5420c841317f2244220ccbf912390b562b785770d9618b422082d517f22432137c0691a6a005c099826f0832161c22284130a2e27022c3c56f0aee1b344f9852b206a041c507441980d204cc00b8d3504de112c22082d50a2e26f216ac52b0e6109be2b785770d96186c1378cc5040a0b541328419142509be2208dd7040a0b5431b4247802e01a469a856f0aee091c36584411e2a09ba00bc0691a6a161c00b8cfb0d96186c13285a90dd61c422d4ccfb0d9618b47a382a32032305424285a90bf30fe47bc45e5854216422dfc1c71451161e14f801719f61b5432086cb0c5a333200bc0691a6a005c3b5856f0aea091c13786ca802f01a469a829f002e15bc2ba86cb048e09bc2958bd7091614244c88ca1132d09be34f81df0902264a123c99f131e14ac23f8dce83671ebc1b18dff01b5041e14f867c802f147c2b780170dda091c4ca40178ade15d436586a309ae14a4275804d0d5e3af436486251d7638ac22a8c19036616fc137870f020e005a28fcd3500d10976294825d1b4d12162b78484891b1c247cd8479144512166a9851f0c0510a62c38fd8882f3d043cf44138a561204102427b96ca2dac2908b528213120448840498ade15dc365861b04ca012436486250c5a1adc15190191aa6104c1368109034206fc2fc811a84bb105c6e741c3853e070a0fac5e50b9d070e052872283830ffc80487da80d301a40fa81c110661144224844f129e25a44bc8629091a1f742e4895d21760bb44c08cad12fd07060fa80690386070442b8fdf08823a0443141f583ea0974034827b105611144138e810dbd09ee12e81f500d209ec05b88290a5602dc41483fd092a3b5c85d8117104e0cc4225847b105e1dec416427b84ba07d441883fd092a3b5c242842883eb01a4228825d04f61b7c74081f484f701a412e8451089e125413d90332176253213dc069092a0974228844f206609ea263cee11dde121608b82ed1a0909ee4ba894d0a5217247518fd712ed09760e084850ade01a412e85770d9618b413d8bf91d023f8213dc56f0aee1b2c316857317f209ea12ec1c30382097403441c3898e070a16ac56f0aee1b2c30d82650d92189413782d4890b1214305c56f0aee1b5432086cb0c5a1d9216ac0490aee1b2c35784d71d7a369c0d98603020e0b5472b8e5c898f01a42b785770d921894151826d027a1d4a242c0690386187412ec8390e321104740883a838701a4224844f03821c64740899e838312542b7825d1dad06262b4872680d301a40c4888f1b0201a40c48833111e06e43bc897f0e0a25a20c4c069090a20440c481b5104506260348485107e20440fc856f0aea1b2431286cb0c5a0a8c80c8fbf1aa6070c13681890382182a242c4c7090a15bc2ba86d50c821b2431286cb0c5a01a4119c2330546104a119c23310fd131e242856f0aea1b4c34e86cb0c3601a42a98c470d7e1e0c28b8705142e274c26389f68d7f15bc2ba86cb0c36311c034861d143a06e4460448580d2) (ReplayFast.packedGroup 6 0x2d0419e8b42867f0cfc1a08c82872731fc59e834919010e0671d830f91a606d449e42eb853a1e42144c19306d5084680d85a4841f1254108419f88fa04642218f45098505ee10c81e117f5038e0cf80e303c242aa0bbc17b02ee043483941619a22247a092c057204100965f384951d46109401284e7024a1444107409382c2308a012c02507261cfc14f8288804b0ff401282eb061e024c27f8288861f0c3c2b584cb04f9009664383fd061e12541c0827d004a15ac1e74381811e02541ce4035806a00841c0449f88661ba2247c5291a6e1a3c17686ad0a4d1126247844f089222ea247c8070882202a1d9c3a506fa1b92120cd9f0c9e0ecc86282408903010403990a501ce31aa05dc0bb04d90cee5ac8cbb067632da0ddc1bb0b520ce45ae44739f020dc222bce3d0ba2020a228c0c51d190e862b38d1286231a141d0430186020c4421044358372235a216c8cf08fa230a214c429117611e4462442988ee3f0220ec29f1ee5082614d8208882f225423e889887e706e41f94403837a10060dc84c487e706f443f43ef900a0be440343e7837a06e43fe428d851a0c2e092830b08590f8651b847f14150e162238f3682a712040a941098b26042448e432d81f60e8217bc2b30d090b7616e8706859b0bdc17a898e8527024c282428d8cca100a13ec0cb002d096e1f38d64804b009421a4231896240ba08ecc7902c5032e03380cb092e3cec6a080a50552095477a9089021a0e1424782308197019c24b829d0b1215cc12d82cd051a0a4c06582af055a0cb41c28559013e1bc408e827c870b12cc1c2432d9a9e0cb425a8385893e172a12dc29304b6428c2ac4293853a0b24140c5490b1d09f60f78162846316442c7819104620a4c0b184690739030e0618b0284ef099413b829684a70f842bb41d79b9e154479a4069890e01a20e9c4e303a50096200802482b70b4c0ad41a78a7e075a061c33b15f5019e03382ab20ce019c14083210556069c12980c304fa0a2432c81d6851306e40de871684fb012448b8e151ce6301c6e7844f0a45030e14e80c30916075c7a086fa80cf019c102c2571e760796239806d055e0792033c2530092019c144820480cf019c0248253122e14f437a828904f9019e1298049216a019c102c0230ae60e141468d35083a245c0dc81bd040909f670a8e731b9d019e024857304a642d40118917070a0a3469a841d00ce301a129cdf11e520a741298f29053a3d6c1f9827c840b081443643e19b4e1b2c36482ed0f0d0c4e52e81e715b90b9e0da891285bb06e432d427188a2115a07fc3ef00f203fa123c5310b9907661318f80837f182425285b6822b0a747ce40498a12145c0248ef3048e15cc173861d17fe137c0df84ef0abe158426e87af053e4084050816b02de045401b41bf8c3a09c431f861d09be0a7c0fc826709ce0764138902b05222da47628c9b007e03042708cb3037e1c546b642718c3a137c5ff829f0ad20304810820b01422d8c0b782dd029a1524138858e85cf3bcc17385a1062613bc21483e1022e105c275833086270c4c173c2e70d0e13ba173c2e70ad216646a382e98872155c2b1902905b90b9e17382e91db1105611f86e087c3157c3c7842c86270ff41819024813b0c4c181809c858f350c7d6900b0bfe0c0c27742478092091c2a48b2c83a7097c0e9424780920aac036420985560b1a024c04907c2005a024c01709be08240248509048e1b447b0851e8093012414f85a1002e012426f82088093005c02483e1853a1682024c50907c2091c20e856f0aee147c30986cb1e8e1a4c33c855505da105402443e189161b6400b4247848e0a7400b427d87c209f22e8c0f90425133e6ee84ce8aab15547a386ef121e14ac49645318a5e14c443945cd90f614cc45a44c590f211f443a440b926a14a449841af898a06bc20545c3805a00bc27245a98e962d2c0f08b5e86cf282451683671479164e23f847d1219161e0f581ad18721e8a28fc51f180d15fe65e90648aeb06ac060451f8a3e373a0a9c2f902a515567a385330a5a1bbc4ff45539a0e35bc2c745238ada219a28fc56d0ade1b72033c20500cd13a684f909d214112ae25584e9143d13ae3a68b790e8513a617982f7141112ae17a82f713f1129629885d6890b3e7c733852285cb0b9421c445794260bcc500445185ea0bdc4f941df83be34220abc34502ad106620c88130896202a20cc451089a233a209c1511f190b562e682c88533125424b831484fb123c2c9427b827e30c2137cb4b06722d22136ccaf0cbe323a126c059063508ce18a80bc838708640e141f581c2361a0f2c2ad09d1077e0ef81e504f5077e6588651198507060e08b4e838703a40f28071849a37d403841c1994e0cec655419b81ce066a0ddc1e7167d055e19d8c6282171a3c35382f709d6155477140b7894a09f204ec4c50d1101a61ff81c105b611c202dc1e70e41005e779801700b601a44ae818711d206d44474069802e016c4bc80691a6a25a4220806512fe02744a782f30a1226046b186cb0cf21bbc3758972813b01a469a801700b625e44b480650a2e25fa02dcef3016e005c034857300b634d428b896a80b7027400b805b016e070c034877f0e1611542bd86cb0c5a186c099810b08fa238c0da88888217237c4a28157037609940f58295020a042a0e1c0690246)) (q (ReplayFast.packedGroup 6 0x103c07c8c9b06720694633418b81fe00d464b833519260b4c20780f91d4605bc5da804707060bec322864d0c9e16d482c845b192a0d5c5a2403582c20ee407f8eef006a0dc207fc35b02c201141e48c951936109c02c80f9157a3e1422884f5192e162470f8bb501fe01fc5a24161808a0dec3ae8395060a01645da807f01f22d142a68c8b16b6080426741099c96313a07fc34105ae0eb428c845a81fb152c64540dd81ca375404c4061870e07b2022c04501fe2ed2022c061193a319c07e8c99097a0ea412a80dd02120f5433585b9008a0262084c0fd19320e1c649810901fa3264063837b06fe3e1c64b410988aa319c07e8c9900c232741d480dd097a0614618849b0d2e17d40cc813d193503fe07e8c9900c2327463384bd01ea322c0798b4504aa03740638c31043e07342f885ed0bea36fc1208673090232540788c931d3a13f464f406181fa32640308c9301f203fc5a290a50b5616c46cf85f3193630c40848c910316319c25f8bc481ff03e40308c9301fa326406e80f3176a319c64d8c31097e0dbc2de85f3039903e6633836d1935018607e8c9900c20eac1d38161193d018664d80ff00c22d1413d81ce80c301842b1825501fa326407c8c8b18ce12fc21c82d906a6402c278858b081a327a0e7c0ff168a30c407e8c9918ce04242f08673152104260308e4b1782313a07fcc671922073c5a280f90596326c0e78b4501f2322c15c821b030604245da825501fa326425f836d010e07d43ba876f01fe1bfa0e7c18302122ed412a80fd193200ec64d84bf03372dd42d885f31789042612a80fd1932037407980f5168a322c63382b90306326c0cd80010211066e25f81471c1a2dd2030c0fd1932018416e8bb50336324c0e78abd07560e9c1d28c9f192a325c21983911edd073e64d8307168a319c0a380fd193212fc74b8c67060e2d1407e8c99057a327c1548c95039e30c2154c19b05510af6001800119360c1c5a282dd176a319c0a380f5191608742668c308213017438e81088337326c1838b4505ba2ed4633814701fa326425f80f51916018412a84810b6216d42f9867301e2327c15e80b903360ae42c58c9085bb319c1838b450076326c030825501fa326425f8b75028e16b42d885b90be60f1462783b719260d3c1bd837f05b90ede1838b45193600ec12a8b750b5a16e41b7c0fd17023262183c0f3176a03f464c830719260e1c64d8c67097e095406e8b810b7a17042f9867307aa02e4737836d827a30c2183c307192a01840638abd05b20d4c24f430781e62ed464d806101fa32641838c9306da0dec1bf84a3192d0db607e8c99074e319c64d82550e3619b43358db50b7239840798bb5069f037404c430798ce03cc5da80fd19320e1c5c1871a85d7313c16ed087192d018664e8c6704aa03f464c86e30cd21a4403042bd84aa03f464c80dd07b50aa60358c9284b7017c618425581fa326464d8349168a03e4645833d192a0d0c649806b193e08741d58c67097e03cc5da808701ba30c402f813d03023622108c3470682324c0b0c06b192903f607e8547193d03f664d80fd01f603dc5da8c6702c2324c5a2803b068e2dd410885ac82c303f4645821d01f62d1402e80f7176a00ec0438c6701ba058464a83b519360d045ba85ab0c86093e0c08c30842316e46ae8c8a82c30d3c16c8d2101fa322c10e80fb168a03dc5da803b010e319c64d814702c230c410883b1192e0e2c68c83cf08aa313c7bc85091c422fb2108c18101ba2d6c390416181f62d146338c9b028e03f4645821d00ba03dc5da808701ba327425d83b7030a36220afc58d1d16163a084c6691521024e08481610a2a024c0da842c82130424214815f0d3212b47b2415f8ada15dc365862d01260424214815f082e0844118c2a11d7d057e0af8161812607e42018e1508fa05820afc4750db104260da80938126042412d8c4904621232049c0930212096c05282a90ab61844052829d04aa093c2bc815f057a0db460f42a9822a024a12dc09308ea13140dc86d908b10426049810908ea0afc0338a0481270fb40498a0500920b72049c093053e11d415480390b1108c60dc8428844f14ec71141af8546089a049c10907da100422c843507a611d404983070a1a096c1cf83e105d6005c1a583f704f208c4051c6a101b5024e1f68435002e11d41f683d3021210d420084590b2a14241f08e23022e15a4350855305d60d2c1fb902704f2422c342836f0146108404981ae886b249423e893687db159c1f6843508ea0afa21acf9d07a50fb614f8515098a06e422c43e1926611f449042eb926a11f449142af855e424a09bc137099d0af624b87a7057a11b214dc01713760a8c4c2423f89ae123a0c4c4b105d612dc14d89b9096206244c182a3044e0f8450584b303d106262588187147e282c29584b1053e0a6c4dc81890d420f840f482a10b1e14fc32c81b283d3160431a8d17052a08fc0f48652844f3bd408b82650c32186c315863d044e0a52175ca37031306242a384d083130bac2a783ed03121472175c0390e4d0a6e25884350c42288414d85690f4228dc0838a2f05d6282c28b89ed071228fa21ac435147512ce2958a3e8963235c0da8940894b039c6c44233846600a2221c5150051109601e8e96879f11a440e41b18b7a06c470c439381163a3a19fc393067e) (ReplayFast.packedGroup 6 0x30c2057c00717da00f464e8193008a026c1de836b190a326c5ba85ad0b7202bc5da83bf01bb153464540af8b56181c0c98045077a0dac6428061011e0bfc16f8d091df6322a04dcc9b000e2fb407c8c99097e026c2128b448137004c5da8c9b193212fc0778c9d00c2325c0038bed01be037464a809b19260df405780e481370d7c04d40e586fa414a04dc01301350376022808f05fe327c0c98061192e0f1c06e80db06d608541178c85191603c4338815b0d2a324c29b82d906a639fa06fc007066a104a06ec061008a2acc0c9836b1a11026e5b18bb480e71c9c811406180e6324c633800717da326c0308c4f020a05fc0a18109193101ce039818b1769018604d8c99193601cc5da8061193a0f0c2348f891926001c5f6841b009630c463384bf0e5902be324866d0e35018604d8c99193603e425c8c67030a03bc0cc85f50ce602bc64980610dc502be07784b901f206140cc85f50ce60d0c371409b80e62ed404d8c9d071e0ee464d8c6706e612ec0038bed01f20b3c16d82e11926325420d8339015d026e1c7846903220f3c019816280e7326c0038bed01f2319c0398013193a0ee404d8c4f08d23464649841b1862040c5ee837b06e9026e6338109002501ce1b28073000e2fb40218c9b01f201140708185097639f4009819906f604342f88c931b6a417c64a8357013501ce5a280df00e5026e1e08d2508c20fd204cce5f176901ce64d8c97000e2fb45a2803d01f201cc1cc8c9880e7326c0038bed168a00f407c80450772026404d83f5066a01cc2d5864f06b6011464d8c9320be067464a409b800e2fb401e80f906f60e3c1c58bb519260d1c0754099968a026425b8c9b000e2fb401e80f919260d1c20d907e81332d1407c80450a9a0fa42a38c8b16b6327c074821d064a16cc30b85a304962ed40fc8f2280c30cf40918c9480273264072800717da010c07c8c9b0132324c1a1841b170201842dd80131e01026664d8c9901ca001c5f68043008a026c16c8127192e0dfc1d2809901ba170419a83490ce62d141ec80530d8612e48058c9c824f026c0918c9b1932001c0228c67097e049c5a2805306a601f60a8807c8137326c64c800717da010c64a833d074e03741bf8c9705b6319c1d3800717da010c19e80dd06fe325c1bd80e501f212fc04d866f0be606641e28185189e0f3c64e418b800e2f9c003818b00ae0e4416d85170639062e5f38ee482470cd40228123217a062a091c33505b60f047768007008a06346928465024632641fa85091e960c52091c3cd066a001c0918ed700a60c5a0c6c335008a0e2c85e812283172d140c58335031a0e2c091418d9dda34943ed85090629062e19a804519360d2464c8d19071611a47028ff082fb30c40038bed0206017c021808d01f20bc42ec8d3d0b7235dc5b6811b06f60e0c2078c9300a60d7418b82cf036216720aac2f1186104260848c9a821b0b6c029835d03e104260bf800717da04146188109168a039c1f281450bce324c0ae84551a310426003815118622fb408280f91a36324c72e8e710b9d029e1bd837f062e015c5da405581f204346184047a14a37dc1d9403580822dd2003cabd000e00d45da804500aa011c01a8bb5000e05b455e8d00808f1c9c053403b9a3e2d1201ac007096e011c6498035168a319c01d8c990212049e06f80f908b6049c2d882ef193900ee0aa8c4f02ce319c01a8b45008e324c02c80071936024406f84b701f2011401d8165192a0d0422d85ad0b6216e42f9819920ae060c64e8c91077a0e8c16f8c85077e322a0b2c49117ae0dda01dc03b01be2af41bd80991a4616f464e85f320ad05566338035168a00ec06f80471926016400384b701f20f142f885ef1b7e16e422d809906f6134464d8341192a34842848376824732645a281098692326a01ac03509a2001a05cc181039a05542f64035800e011c64980b9008a12dc07c835d1a3630c40918c67039a17c42ed80350211058664f821d1915011e02380b981c2319a023cc9b1862001c02381610caa16f405c8099192a0dec1c18ca9192d058600384b701f217cc086c1cd18cd02e61688339008e12dc07c905d0646416464c80b9076a325c64f8c67039a2f842f785b90a960264645837b03fa2a0c64240eb88b6037c74c400781d6001c19a80f9021a2ed41b0854d168a322c10086d6821b2af473540eb9932326c0c5810d1926326c64c8007066a03e463380eb06a6325461883a703020554334809a82ab193c6cf8323002636f2075cb451932319c0758c9d021a324c64d8007066a03e40938bb502ca313c0bf8e6f0be2176c0b0412781de03e401d845b0b5a16c42dc85f301323c241e2837b05d503ae6188c991936001c19a80f9031a049c5a280eb1b3e36f4633800302f9049e24c810d1926049c00340eb866a03ac1d484b91c25049e1a9843a821b319c61881811932326c07c8e6f0bde16e45c08bb502ca13ec6274007800e34ac64d863f008a055207fc54d16b500d602c810d02aa049a003c0f9006a326464d800701fe073c0918844839f00d464c818b193503fe02283430692324c5a2805900fd001e19a8c9b006a326420780f9008a0ff407f8c950f763b3437b8b45000e1a0c229818b897e319a0b0ce4b186103fe1a88ecc806b01140b080ff192600d464b82d3031639b47f88c9d192a)))) (q (q (ReplayFast.packedGroup 6 0x146c03e852f0216201a05ccd37102102be40980ad007a2034402852f0012187440383ef026102b601e8009007a203411f8810807b3bcc28a80ad007a1064354807c807b204c056803d10263d5408b8c05009100f62b6880f09b600f2056c8130092204c224809318921ff4284880f1b0a14b440840a788c2202202dc03f00b5026e20382e481330a7416a4091853e06ca041d093034d01f6221805480e73b24036406389220a74774405580aa22bc030c0490051015602a8ef3114d015625b88af00c2124c0148509061a22ac2b685770d961b2430d842f00a9018645788a7114a024c2208c0700523124438852d1159015e01f846f02f5015633a84d30079013e7f3897a80970a0c104404787fa0a32022cf8d010640ac19640438372232201eced3009100261f3800880773e340bb40358d42196434240218d42153c17b858e8033071c00340138042284c28a8a1904fa004c50b8019133e28643d98035044a14ac4f986a10a12163c50a82a1056615b42d286851b5d00d650c80931b9e15b450a85090069004e00c899f1432024c0098dcf0ada14f450a4013942e004c48e82250ad2142450a856d069615dc1fb86d50aea190414f8789041500d65098021837222ea00cc013123a00561559066802706d445d40118a1e1e2a004c81f036a2032003cc6701f200240c28015193203bc25e81990be200840048015193212f40778013176a006464980350022018464b800717da0b64053840f186218bc01e825c806b00540048c99097a03bc0308c97075e061407c83d91f8a0662010c01519323254010833d193500860308c9705ae36d400a83d719310066008801500262ed40048c99097a018464b80f9008e0972008c009002a326425e80ef00c2325c1d7800717da0cd40088c9300960b4c1be83d50cda19248288c9a8023006464a8335002a002464c84bd030a001c5f68353193600445a24019866a00540048c99030a018464b80f905ae326c1eb86550be639ba00ac02100c2325c00a8c9300120ebc0c2808d193600d45a2801900c2325c0468015192600241d78185004200d45a2800717da106c16980f9066a0d5c0d28c94804315342a38160802b00240c2800717da03e461882f10bb634f42f885b1002a02b40cb8d1f168a00842e34015801230c40038bed0206005419a8061192e0ebc0c2808d01f2360c26680e7191642fc5a240218486037200acc9b001206140038bed097600ec008c03d033500260308c97000e2fb464d8009075a0ec464a8c9f002a00445a2803d16ea16ac6cf81548023018464b8009075a32541d28c99000e0d5c0088c930033001c5f68c9b0836018464b80f9186205440818f8d00e62ed200acc9b000e011419a8211168a1da4010807c8023054468d40099936002464f801104222d1400a801301be2ed200ac009193e326c0088211168a018464b804f02fa2ed2008c009193e00546488183193632740308c97011a001c5f6804500222d1401e80e716ea02442d8821b044217cc6458019008601540c88bb5097e313c1038c99028a383c64940118012327c00a8c9100ae096c031821b191615340038bed193a002464f8045002a324402b825b00c6088400c8191189e04146188183193603e464c8013097e050c5da80b91926004464a405781de03b402b40638012327c00a8c911936060c0308c97011a190c2f680f91bb639bc02bcc8b0a963262021c18301f2004c6ed80fc8013005464881831936018464b808d000e2fb411480091926015c5da804301c2004c031803b012301740484063800e2fb402b8bb501c2005464882290306326c0308c97011a018c5a2805d1b6e0f946184063866a001c0048c93008a014c03e40578012324c64d806300ae037c5a2405780ae01141a4834119323254707839507920a7c0b24063802a324411481831936018464b808d000e2fb40318b4500ba00f407380919ad62dd2031c009192600546488229193632740038045157a004464a8063012232641de8e0f072a0d7414f8d2307e902460c18061192e023407c8e5a80230d4c2094009802a324411481831936018464b808d000e2fb407c82ed083600d45a280110012018c64a8073176a013c048837d19323b6c1ab87808123018464b82d3000e2fb402580f905f6192c2ea811a80e70e0c5ee401180c2325c0468c9b002a32440c18229006a2d140038bed0022013c5da80e1070642a42e2404f866a2d8a008c061192e023464d80151922060c1148035168a004407780e101323262008c061192e02340c18229006a2d14169800717da106c02580f91b6e171475b85d30c9236c42f682fb06f60e0c5da804f204607e46ed8e5d1916004478b8acb190900d602e834701ce35ac01a4015993632740308c97000e2fb4022819301360ef41b58c85015e324c025841b05a600545a2805d068e039c01a85ad1b7e191c17d8383176a023c17f8c9f049e0e4a00ac00717da326c0578c93083632740308c9701f2011400a8c9f15660bfc5da809107062f740828c4e802b001c0578c9d0326011404d83bd06d6005479382de802b018464b8c850a42324c0038bed008a2af4645836103423bec306860f176a198c00a837b00e60fd2057c09b007632740c9804501360ef41b58c851936018464b808d000e2fb407c80e7015e084464f82231ffe) (q (ReplayFast.packedGroup 6 0x3084099865c801b00142bb856d0066001400582b7002e099c00680b301120234043808b1756316c62680771a8a034c0e88c5718b2317416286048063001400582b7002e15dc2b687330112023404580d501b20ac42a281d50d66021462d4001800a002c15b80171ba2000401880d505621aca018cdd103ee12bc0188be504fd00066e8800500160adc00b85770ada1ccc133809d03e608dc0008d45187a141a000c1f9001a00040598089011a1804628820703a2317c2fe81e10bed0276002800b056e005c2bb856d0e66099c044808d01b215140428c510e3e3092042cd451886141a019c0050aee15b439981c9011a022c2ab811120d200cc2048d45065e2b34374400b800a002c0658005003e002c1908ce10e65002e77987770016007e76a86ca80170014005857b0e02110469a877280173ecc002cef3000a002c3af801f0fae1a34044808d08c618743e1401f89160014005875f053e1f94044808b1da2045c77a87ab08fe3b042978bd70fdd002e00281b50e75001604e8ef3014a159c0608e9f000a002c2c890310aa6007c0ec8f1c803f0acc04280db04ce0224045841f18aa03cc07a82750981002e005858f000a02940608553083e3a7c2b3808901163afc7c48ecd1896007c61a82631a65007e0458089083e3a7c75f8f8918ae3ef471e8b330116022420f80a9016a02c4059801f1a8a34cc62c815718d2050458c400b800a02940608553083e3a7c2b38085032612b47558c331a66027c2158262800b02942a980c101ae3a7c05280e7000a11a40c8811c800b3a7c2b380a90016021c045859120622ef40c782b501762e9c08e8f9d02ce00145d7813507361be40da80ae81cf159c23a8093179e1622060c0a50112023404580c10aa6316a060c0a50182035e2b3816902d61622060c08d010e022c2a98bba814b0234043808b014a107406080d7177618042c890310d7a2f9206bc0d7014a030420f841d053e3dac07340d78182107461e858c8183107405280c101ae0644300862706e9030620e80a5074233fc046808701162eec30081630062030205dc08701160a145dc40a5883a0294075861d0126022404580f1017617ec3ce40bb8112023405d40f18112022c2fd879681d7022404685150f961fac319861d0d16118c3db40e79a4a159c5f9843d08e6035c23540bd9d7a1fcc35a409d811a022404e801d0fae18843e180bb8d1a118a04ec09d053a3dca04ec48b0ff21fac31886ad1d7a1b643f7409b804a24ca04cc2ed05f23b3448d408184560cca031c29f2146018a039c73d00321db2023cd350e0a01cc1fe856b0136011c2e18564808f026476682fd07fa0c2c5f3811f0ad600dc0d48047010201cc7ed40478ad6026403983fd01361c145d485c3008e06ac0b9409b8b92026604c807317521c141fe856b1f5a026c27c84e4813701cc5d4809909c6140a04cc0730ad6026a04bc2650c3e0cc4353871281030a7c24a8ee880e73b34039825f04c20204047803705b23eb2040c25f1e9d01ce12f829f0249018e1b18212805b018c85180811b5a3b640318081005a15a427689b1013a01cc28b82e88103145c2ff84ee80e7142485185170b323ab41994063805a028c04f802d0d42196434280a3214615a43c88d6509da0c048098128805b018c0168737030e06d43ad402d80c63ccc03987c9005a3cb43948e23036a045c77a8748805b018c03985090f92023c01680810e4a06d47a7874481030fe41a58735036a061c3aa40738a2a1cf40da8c490ec1018e79985170a2a142403180490fce1f643d6879307120b1c3e2406380921fea015ce3d02ed00766958287003a00f4015809700e6020408c85150a36018c03e81c50c76029c211408180e6018c009407381e2083c28582c68057146c00e8073012e14546958287007a01f422684b71ab2083c18a81c511620f44675854708a2143c0158ced03ba22fc7548ca709e63392039c01d012e11f46958287007a0464207807d089a14540e28422803b03ac69582870a2a146c04b820f062a00740398081005202f42a6806c8103146c28a850f0056020428781b901cd00762878d2b0a2a02646ac838d05860a1c00e80bb10ce06f441040999a560b0c28d850f0056020463a9069087602640b783dc81f315c431c8d0d09ee0fdc6b440eb8a36025c07c801d0a2a083c18a843b01fa03aa04cc06d0132162c22f854e81d713c469582871ab201b41c6858b0b5202ec13680ad01d613cc07740fd9a560b0c14040f989e200ac2cb40818ed23aa4609402b9ab2159c11586ce803b146c14e8d2b050e38f40398f5f051e0204015848b003a3faa078cecd06a23eb2077c1c104de0d1c1a08ca281d703ac673834116ed03ae19c834716fd039e0da893881cb0ffc06883bb08e1038622e80db0b1e08bc2a740df83c62d9a06ec5490b1e08bc0af40c5818a40c412885410a9e132428d8ff081732cfc33f40a3a146196405140ad9096104428a80ad0052213428488490ada373c296852b102e312442040ad9de6024c30e8817036a00f2053c44d088e004a01ec03d101a002440880a7098e029c056880908f60a7c2ee8804814f02b4403809308f2029a056c0af017202b44098ef3089102e601e861d001102b628d803d101a02b4402807d05ea02e2057c03d015a02bc28d820f015a201401e880d015e) (ReplayFast.packedGroup 6 0x13c01c855b0872016402ec54f00d642b202cc0010ad6159c2ad84390ad213a402c819d01ee06f4039859480b300042b585670ad202a4274404f948a00e4527805d0002151c530821d00be02741de804f096e12841f48a4906ea03b409e818114b20ec4045404f800200a402c8a550ad2159c2b584e9009e12ac054c1bd029e1652039c0390b0a084a02cc0010ad215ac2ad834d08720164521405d800200a401c854f14b60cf41a18a5700d62952000ca5d013a00e42b4856b215e0f1c0008add15f60c5484d82d91ca20dec538824d152e2a0405680a8800300e456e90af00520d14584800100ba3bb41c784f10a0229c40718ac680bb42bc01483451612000454b8547161e08741f5837b01d215a42b38b0705a614741d8809d078e13c42808661158e14841718ad105122bca000c029068a027485783c700ba126455b8547161e2a5c10e813b030201cc25b84a106ea2c1c1d8800080e715a42b3856b0956024c0398270815f00a42b4856b062a030c1a3834115e902b6280809880e303a403840a9840204da052c03915b6293c0808ad8814300e4189409d8ab610da04cc09903ce091204cc039149e078c55d404d8072293c1a38ad4807f00fc0268a54812306d4494405980b2382201cc0390ad2159c2b5807d804e0e02014c4430052003413e807c811b40cc013407d8b3e01f4003890a80fb06d403e4085804e287c0428965012622f42878a1b038e06d448f83a113ea287429584d901f21b6a042c027143e3ef40138a1f010a356404d4085917a02140da891e810b21540098195117a0a7c042802908ae01bc0538b42810b009c28d8a1e80cf003413e4027804e09f2027c4450119009e01380498d420122013c023004e024c02386cb001a1a7c48b823d0d82013c205844100ce020e29483f280cf1d4449d80671ace14f415084150041019e49c834b07f207bc494404f837a14b40da88d08093428c32c8090804f09f402386cb004e1a8434084a70121009e23080b71d4a1e64275869e801f3d6400781fb177d008e15780670092013c04180270045020e14e8d4f013e405a039cd490af5013e03380490c4e3dc477a40278c42009c59682ab053a019c24b86fb010501262568f53019500de15b86eb1de6025c80188c300fa062446483f9009222dc01b82688093025c77980931892220404c88d8800f31240068006806f22dc29588d8800f1454102828b1de6142428b878d006e001c85f8b630c21001e02485170a2a14247798073000e013c042873d053e084c2a486fd00c502160038189038e03fc4a8895f07a2037a039c0490a2a0a7c5eb816f010900de04e85090a2a01240c4901d03b6081427784dd051601cc14f8bd7014205ac0b78703006d027680e8f4e8137026c4d08515005b00b400b89a4805b3bcc04d802d1341026e0dc8894813313640184097812e0c0c756409787fa142428b9024811b112c00940479de615ec2bb856d005a011c0468013088a00a42888a3103722332046c02d0af615dc2b685730882112c01485111ece06e445f4047805a15ec1fe8047011a112c22780290c5234d47668fcd037e0bb408b8327012d0236023802d0aee15b442f81bd0135000600084a480b7000402d408b80023622044c0010999021e00086e6810b2c7c0a6800480c3018443b4081825e3d92030c3a100c101965b1821280c3018400a83350ace428c14f8f391dd2143c06280651f7a01dc07083631bfd01de851909301023fea032d0a3012219640194061802a015619a80551f0a12a42a3858c80ab0cd4779805501ee02fc031405587ea3fc47504033803a3c3a00ac015006600a428d8043808628b2019c51708862772018c52d0b0d00562b980310066018428489d90ada019402a8ce10d92189400a894b038e0c7c13540618062145c01940238046072a019c06100661ca40dc87cc80c3009c065403380660aac0418b2c806715cc379403180ee01847408031009227f45118e73145614ac6e7856d0a2228a2018c085037a04b40dc80310c3a024c6e78c070066044a042c1bd002e04b401886a10d021ebc25383f080ef01dc0148629030e3a040498085010e11046038089125214b45154089837a3ea2043c91b037a2842042ca23037a249a03bc517189201964808573036a0152019c4410c3a22e2018c92d121e00c404c81d68063135c23f86ab0226094a00fc1950232007c2f18148803f04647a2400f83fe3d62005c46114690016401800500163124428400b80162174779886508ee0014435852b0db60a7c2d0885907f2142401681890e5620d2005c3fb10d2002c007811704ca1864315886b20de18740ac90971049003e2308865090e03441768309061a02b4428822d0c3a0f4423f8365104a3d8c299866680170fec434800b1892001600288248017122c1fd886910a221ac00581071049002e23080930a56160431a8272800b06d440940019de6000400f80310f4a001400582b7002e06f43f0875900ca003a018c0bd0001007e000801f1d7a1ac43528e4905da1d74779808d0116024c605401f800a000477981bd0eb21f84018801f0af500c6002800b056e005c220800f808e1efa006cef30059000600f81ef000a002c15b80170aee15b439985730152003c05a80b101660224045800103a600c40068d7b0066315462c82910652))) (q (q (ReplayFast.packedGroup 6 0x544cd4061802a233a02fc0150e79017600a892480b7005449b4059802a23ea02bc0150ec1014600a88ea809f005445b4047802a2202021c015114100ae00a8890804f00544614005802a0014006800b037a01244a14005802a00ac14d8005000e009a002c015000a00ac4dd800b037a250c0c3857f03d1001600a8027002a3bcc01589bb1472001423f8985035e2832015c01500561fec12b81e480570054013cffd1285009614e8023892e005a002c015004628e400284770055008e00a87fb016d001600a8a39000a008c0248015001a16ba011c01503d2250c006804e800b005423a809308ee34d4001800515ae06542a14015804e0054033861d011a385200ac0270c3a008c0da80670046009c0288629005209f400a859b022e01ec0128047018e010c1bc4047802a1d4405140258ea200940514043804e18a402386cb0c5a15cc02182a109a9010e14b81590085014613e80470d96005448b869f08fe0b9a011c027002a019c011849500a222d423f85a70c3a091a028c067002a008c314802904fa112c02382270d961b3443d862d11a214b484b8e9102b241bc00140239de6005403388ca802b009c30e801480230044001401584fa011c36680510d46009c24a80151e82000c01182a7037a1d0a011c08f005e31ec0de82ed1c921d6a00ac27d002a01440418022804b027c35c4023837a009c01286a300460bb46d080a280a7125400b83ff01a209e40b683108047392449f401584fa011c36680510c36139c2b98917002a0da481a80030046099200ac4e7122e009c012824900290146365804704f9013685183350c3a0a7c79c83630742019402a82328047118408b845500a2008c013827d008e103c06886cb05da1a8c3168053126228cc4d6852d212e4044152869f02b204140ae804d0bd60dec2414053837a392449a4051926e013e0de800a809b01a4068402b8462000a005c02b2066002a015c02b000601340028a351762287c028804d146a00ac0018e41009d013669a8a1f0056000c1fc8ef3146a01345048a3d0afe0d9c1c48d0b1a1e00a424c86ad0a22163429a8484809b061c187402b809a101400889b5091611842568ad702b21794015881b1f96024a026c04d0b5d00ae68b86db0b0218ac311829504ee07ec14f893c8017287c25b800b000611e47ab802b127a06b451e40518c3a16ba027c8691762177c50f404d853e00e2021c48b01ca05c2020c041008607ec65a83410675010e020834703f60cea020c04103f62d6419c8b56808307ec5aa403f81de09b40f081ba8003000403b403b800208aa01cc0011f3900ae0008726803f000473c40178002162200ac1bd1229004600081148007005c00e80170006225c0dc802a8007005c03080391a6a005c28a803b002e145446380150006024400b85151422231c19a8267074227f402a83150022143c17983d10b7e3292001c01f0006005a01cc01700c2007c15b8f0e803f3bcc01c803f0082005400b88c7125218747de8a11003e216a020c515002d00fe4938007144500ee7798a228073005c28a803a802f00e400b8027012e01044b780470d961abc316861d125200fc51581eb0a5a136414a8c390a49010601c80270c3a025c0de8040807f00e4013861d007e00940de892a807f005c01c80270c3a025c01f89a912de24a451480471ace1b2c36a82a10c5a190480d82ba802f00e401f8267002d01064968039007e005c02386cb0d4624a472482ed09ae186c01380151e5e243c2188264807f008c01c403b836a231a01cc043000e27ec497402b8a2a26a2001c51512dd0006000800301f60d840008b6300fe014430a4003800600e42a74003805600045b18001000600ec0a58614807700042c185850ad600ea015c09d0796000c00080390b0615742c285670b160b24015814b00f214e40ba817904fe064411d80da805700042c185850ad600aa001c00300020d6485740038a8e2b9c01f8ae300062ba201fcae7005200fc19b8ae0807f00042c185690ad6014c18a831b05b62d8c1ce4003800201ac1ac8ae1068600a2000d0af000200e42b485850ace15ac2888041000600e42ae8585007e0b2413f8a50807f00041aa80390a9e162c04e400380020d54000809d0072153c1a8832b00062bec58480a1020200fc58340038006000419580390a9e027401fc58b1d7e34ca001c00106a2013c0268039000239a419a803f0cda36fc001809900e9013e2c1856b1e62024a026c001007214442b485850ace15ac020cf25041601f2001c0390006010456a8af9157e2bdc54783a5043204fc0448ab0807f00e40008e69066a159c01f809900ea16ac6cf804f014a015c2f4804d158a2a540a3849d0386099c7218ae680af000419a809900ea16cc30b85ab1b22367c5498ac3027e392c02b82170fc6070c5518267159a2bbc15b8ef6809f000419a80391cd200fc04c80750b56364456a8af9157e2bdc54783a5043215f43f1813f010e080c038404d80020cd401c8e69013201d42da86730b5636442b48567014a17a45628a95043215f43f18057027e01c40fc8753070100060268059000200a40278341069202bc1f48b00809b0004014804f068e15a42b5805900ba0fa418a8a8f013a2ac40c0804d0a8e2bf410e813f01d20f1c250837515ee0ec402d405d8072017202cc0010052) (ReplayFast.packedGroup 5 0xf405385128007001400686a10016146c0148515001e3bcc0088085092a3ef400a872f007a1a6c0ca844d0a26000c45a4015801614547de80050a3600a400a902b00120654226806f16850056005800d1de614540088ecd010900460dc800b000a0034350851b0052003c0de88750e2e12547de803d032a113434d851310e6000e23b8035000601140298599067d003602480051de6002c28a8e15033e3ef4004400b8002001c0068072800f01240004005800a00440078075002a001c0c3861d001601940a9802c802b0004002801100b2003400a401180020aac596854900d90016008800500960002002c0110c3a061c28d8029000a0b3414f80390006026c1fc82bf08ea003c7798001002e12241c28fbd1075005e33d86a7037222740958892800b004430e809b0a36145415f8299030e00a477989ad000a10fc17983d100aa33aa008c0010a2a35643be400580ca14544ca4001800a00cc002851b002e003c00081a3003610e400880050a36003c00080170346119c00c8b6302e100660028017002202ac6954011800a146c00780010052005c28a81a30036013400c878b1a560074779814b027210e401485530242007c1fb8433007e02e40208010803b005c00283fd0f763c3a00dc03b2015006606e8017803a0012008c87510fe21e41f1887a800b003c3c58005030e0042002c005002e025c0394017801e01d426c8ef30126005c0188046802f00440078075036a014400c80250515004600780750022013c034801700320a2c10281b500cd005e007878a8023005c003851700523bcc04b8005001e137c0ed801b004206d402d801100b9008600b85170052025c0028ef300c2009c008c3890021006e0038517001e01d4145801b006e010a00dc1b50032014200bc00b0a5e01cc01081b9040a00ac02182a303d1003e007853d002e142400d854f1eca3bcc2888ff101ee02fc040806280433bcc30e80928037143c03940178a22428c00b85090a1e02041b18072802f00a40078ef3003600bc04a80bf019a0fd479980030a1e1424035800500e2002c18c83d119d1003e0c38d67001e08bc00b853d00460b048078a07216a04a2007c53d0a1e142400580810a9e003c342805f052606dc02b400f8a7a143c040854f07be359c1f5836b0a12002c00b82ad0d420a2c007820d0372011a00bcd67010214f404785090a1e002c36380770042153c3428397071e005c1568239046a0a2c00281df037a0a7c0234077811e359c7b2822f01ea12d200ac1bd001700540054037802a00da03ac015031101ce00a838080e300543d6406b802a1f9a034c01512bd019e00a891880cb)) (q (ReplayFast.packedGroup 2 0x125c002803507d60f7c064839f019e3ef4793810f08710016003800b0a2a000c48b851b001e00142cc8eed04b1001600580070a2a000428d8029000a3bcc70a8d2b050a00240ca833e8007000400585151de6003400180130c3a3852001c00d0016146c28a80051de6000c15f861d08ea02147de80290372) (ReplayFast.packedGroup 1 0x16001c00080050a36000c28a8917092e3ef40224005800e000435080030016146c28a800f122e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25463 : (runProg 6 (evenMask 217) (s25463,get4 s25463 0) p25463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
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
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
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
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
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
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h18 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h107 h108 h116 h117 h118 h120 h127
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u82 := (R u18 Z864 18)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4755 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u18 Z1088 18),Z5732,(R u18 Z1088 18),(R u18 Z1088 18)⟩,⟨(R u121 Z2117 121),Z7121,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3503⟩,⟨⟨(R Z191 u84 84),(R Z5071 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1426,(R Z6154 u108 108),Z1426,Z1426⟩,⟨(R u62 Z2365 62),(R (R Z7470 u80 80) u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3727⟩,⟨⟨Z387,Z5250,Z387,Z387⟩,⟨Z1744,Z6634,Z1744,Z1744⟩,(R u116 Z2649 116),Z3999⟩,⟨⟨(R u7 Z710 7),(R Z5499 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1930,(R Z6870 u108 108),Z1930,Z1930⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z4473⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4779,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),Z5781,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2161 u58 58),(R Z7176 u75 75),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3569⟩,⟨⟨(R u78 Z290 78),(R Z5125 u84 84),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1553,Z6258,Z1553,Z1553⟩,⟨(R u107 Z2428 107),Z7598,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3775⟩,⟨⟨(R u78 Z477 78),Z5272,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1765,(R Z6744 u108 108),Z1765,Z1765⟩,Z2735,(R Z4146 u84 84)⟩,⟨⟨(R u18 (R u1 Z817 1) 18),Z5611,(R u18 (R u1 Z817 1) 18),(R u18 (R u1 Z817 1) 18)⟩,⟨(R Z1976 u118 118),(R Z6897 u108 108),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3327,Z4528⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4838,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1184,Z5954,Z1184,Z1184⟩,⟨Z2254,(R Z7265 u75 75),Z2254,Z2254⟩,Z3619⟩,⟨⟨(R u71 Z319 71),(R (R Z5153 u84 84) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1634,Z6422,Z1634,Z1634⟩,⟨(R Z2475 u64 64),(R (R Z7693 u28 28) u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3835⟩,⟨⟨Z557,Z5305,Z557,Z557⟩,⟨Z1827,(R Z6788 u80 80),Z1827,Z1827⟩,(R u127 (R u120 Z2860 120) 127),Z4206⟩,⟨⟨Z919,Z5656,Z919,Z919⟩,⟨(R u71 Z2016 71),Z6985,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380,Z4582⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4884,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1277 121),Z6026,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2319 u61 61),(R (R Z7358 u28 28) u108 108),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3668⟩,⟨⟨(R u7 Z336 7),Z5214,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1698 65),(R Z6538 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z7787 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3876⟩,⟨⟨(R u78 Z632 78),Z5465,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u116 Z1863 116),(R Z6835 u108 108),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2962 121),Z4248⟩,⟨⟨(R u18 Z971 18),(R Z5689 u117 117),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨(R u120 Z2064 120),(R Z7076 u80 80),(R u120 Z2064 120),(R u120 Z2064 120)⟩,Z3430,(R Z4659 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4760 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1116,Z5741,Z1116,Z1116⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7133 u28 28) u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3519⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5095 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6186 u75 75),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z7574 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3737⟩,⟨⟨(R u1 Z398 1),(R Z5254 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1752,(R Z6674 u108 108),Z1752,Z1752⟩,(R u120 (R u116 Z2693 116) 120),Z4018⟩,⟨⟨(R u7 Z719 7),Z5591,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1945,(R Z6884 u75 75),Z1945,Z1945⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4490⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4802,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1149 7),Z5823,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2183 u108 108),(R (R (R Z7192 u28 28) u75 75) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3579⟩,⟨⟨(R u7 Z302 7),(R Z5132 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1578 u63 63),(R Z6298 u80 80),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u127 Z2437 127),Z7613,(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3782⟩,⟨⟨Z514,Z5286,Z514,Z514⟩,⟨(R Z1791 u43 43),(R (R Z6754 u28 28) u75 75),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 Z2777 62),(R Z4160 u84 84)⟩,⟨⟨(R u65 Z853 65),Z5626,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1986 7),(R Z6910 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3339,Z4546⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4844,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1203,(R Z5970 u80 80),Z1203,Z1203⟩,⟨Z2258,(R (R Z7283 u75 75) u108 108),Z2258,Z2258⟩,Z3635⟩,⟨⟨(R u71 Z324 71),(R Z5170 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6446,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2482,Z7712,Z2482,Z2482⟩,Z3858⟩,⟨⟨(R Z572 u28 28),Z5444,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1836,Z6810,Z1836,Z1836⟩,(R u120 (R u116 Z2911 116) 120),Z4224⟩,⟨⟨Z935,Z5661,Z935,Z935⟩,⟨(R u71 Z2022 71),(R (R Z7038 u75 75) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386,Z4624⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4892,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1358,Z6050,Z1358,Z1358⟩,⟨Z2336,(R Z7416 u80 80),Z2336,Z2336⟩,Z3689⟩,⟨⟨(R u7 Z340 7),(R Z5218 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1704 65),(R (R Z6554 u28 28) u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2566,Z7803,Z2566,Z2566⟩,Z3881⟩,⟨⟨(R u78 Z686 78),(R Z5469 u117 117),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1894,(R (R Z6844 u28 28) u108 108),Z1894,Z1894⟩,(R u126 (R u121 Z2996 121) 126),Z4342⟩,⟨⟨Z1023,Z5696,Z1023,Z1023⟩,⟨(R u120 Z2070 120),Z7095,(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z3446,Z4674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4764 u84 84) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1127 u82 82) u118 118),Z5762,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨Z2140,Z7152,Z2140,Z2140⟩,Z3545⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5100 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6206 u75 75),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7588 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3750⟩,⟨⟨(R u65 Z430 65),Z5261,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1757,Z6713,Z1757,Z1757⟩,(R u120 (R u116 Z2698 116) 120),(R Z4034 u117 117)⟩,⟨⟨(R u71 Z746 71),Z5600,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,Z6889,Z1957,Z1957⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z4506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4807,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1165 71),Z5838,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2188 u108 108),(R (R Z7217 u28 28) u75 75),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3594⟩,⟨⟨(R u7 Z308 7),(R Z5138 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u127 Z1597 127),(R Z6318 u80 80),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2441 127),(R Z7633 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3805⟩,⟨⟨(R Z519 u43 43),Z5292,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u107 Z1805 107),(R (R Z6760 u75 75) u108 108),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u62 Z2790 62),(R Z4170 u84 84)⟩,⟨⟨(R u26 (R u18 Z869 18) 26),Z5636,(R u26 (R u18 Z869 18) 26),(R u26 (R u18 Z869 18) 26)⟩,⟨(R u7 Z1993 7),(R Z6939 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3355,Z4562⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4857,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u120 Z1212 120),(R Z5990 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2262,Z7326,Z2262,Z2262⟩,Z3644⟩,⟨⟨(R u71 Z328 71),(R (R Z5179 u84 84) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1663 1),(R Z6478 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R Z7744 u28 28) u108 108),(R (R (R Z2506 u80 80) u108 108) u128 128),(R (R (R Z2506 u80 80) u108 108) u128 128)⟩,Z3862⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),Z5452,(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u116 Z1847 116),Z6818,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2939 57),Z4232⟩,⟨⟨Z943,Z5667,Z943,Z943⟩,⟨Z2041,(R Z7046 u75 75),Z2041,Z2041⟩,Z3413,Z4631⟩⟩,⟨⟨⟨Z162,(R Z5061 u84 84),Z162,Z162⟩,⟨Z1368,(R Z6086 u108 108),Z1368,Z1368⟩,⟨(R Z2346 u125 125),(R Z7437 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3694⟩,⟨⟨(R u7 Z344 7),Z5237,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1714,Z6582,Z1714,Z1714⟩,⟨Z2613,(R Z7827 u108 108),Z2613,Z2613⟩,Z3947⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z5483,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1919,Z6856,Z1919,Z1919⟩,(R u57 Z3033 57),Z4422⟩,⟨⟨(R Z1072 u117 117),Z5709,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 Z2075 120),Z7100,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3471,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1135 7),Z5772,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2149,Z7162,Z2149,Z2149⟩,Z3563⟩,⟨⟨(R Z269 u14 14),(R Z5120 u84 84),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R Z6234 u80 80),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨Z2401,(R Z7592 u28 28),Z2401,Z2401⟩,Z3759⟩,⟨⟨(R u26 Z456 26),Z5266,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1761,(R Z6727 u108 108),Z1761,Z1761⟩,(R u116 Z2706 116),(R Z4130 u84 84)⟩,⟨⟨(R Z780 u14 14),(R Z5604 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1971 u118 118),Z6893,(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3319,Z4516⟩⟩,⟨⟨⟨Z35,Z4828,Z35,Z35⟩,⟨(R u71 Z1172 71),(R Z5848 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R Z7241 u75 75),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u75 75) 107) u108 108) u123 123)⟩,Z3613⟩,⟨⟨(R u7 Z315 7),(R Z5149 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1614,Z6402,Z1614,Z1614⟩,⟨Z2459,Z7668,Z2459,Z2459⟩,Z3824⟩,⟨⟨Z550,Z5298,Z550,Z550⟩,⟨Z1820,(R Z6782 u80 80),Z1820,Z1820⟩,(R (R Z2849 u56 56) u63 63),(R Z4182 u84 84)⟩,⟨⟨(R u26 (R u18 Z879 18) 26),Z5645,(R u26 (R u18 Z879 18) 26),(R u26 (R u18 Z879 18) 26)⟩,⟨(R u71 Z2007 71),(R Z6972 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373,Z4570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 Z1224 120),Z6006,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2304,Z7336,Z2304,Z2304⟩,Z3651⟩,⟨⟨(R u71 Z332 71),(R (R Z5188 u84 84) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1689 65),Z6510,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),(R (R Z7765 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩,⟨⟨Z599,Z5458,Z599,Z599⟩,⟨(R u116 Z1854 116),(R Z6825 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z2951 121),(R Z4239 u117 117)⟩,⟨⟨(R Z966 u84 84),Z5682,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2054 u56 56),(R Z7052 u75 75),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3424,Z4644⟩⟩,⟨⟨⟨Z185,(R Z5066 u84 84),Z185,Z185⟩,⟨(R (R Z1390 u75 75) u123 123),Z6118,(R (R Z1390 u75 75) u123 123),(R (R Z1390 u75 75) u123 123)⟩,⟨(R u62 Z2354 62),(R Z7461 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3708⟩,⟨⟨(R u71 Z366 71),(R Z5243 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1729,Z6610,Z1729,Z1729⟩,(R u116 Z2642 116),Z3983⟩,⟨⟨(R u78 Z703 78),(R Z5490 u117 117),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1923 u117 117),Z6863,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4446⟩,⟨⟨Z1076,Z5715,Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z7106,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3493,(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4756 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u18 Z1089 18),(R Z5734 u117 117),(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨(R u121 Z2119 121),Z7122,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3505⟩,⟨⟨(R Z192 u84 84),(R Z5091 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1427,Z6166,Z1427,Z1427⟩,⟨(R Z2370 u14 14),(R (R Z7479 u80 80) u108 108),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3729⟩,⟨⟨(R u1 Z389 1),Z5251,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1746,(R Z6638 u108 108),Z1746,Z1746⟩,Z2655,Z4002⟩,⟨⟨(R u7 Z713 7),Z5501,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1931,(R Z6874 u108 108),Z1931,Z1931⟩,(R u126 Z3205 126),Z4474⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4780 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1145 7),Z5817,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2162 u58 58),(R Z7181 u75 75),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3570⟩,⟨⟨(R u78 Z291 78),(R Z5127 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1554 29),Z6270,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u127 Z2430 127),Z7605,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3776⟩,⟨⟨(R u78 Z479 78),(R Z5273 u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1787 u43 43),(R (R Z6749 u75 75) u80 80),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z2740 u61 61),(R Z4150 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5613 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6898,Z1977,Z1977⟩,Z3328,Z4535⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,Z5958,Z1187,Z1187⟩,⟨Z2255,(R Z7273 u75 75),Z2255,Z2255⟩,Z3620⟩,⟨⟨(R u71 Z320 71),(R Z5155 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1637,Z6426,Z1637,Z1637⟩,⟨(R Z2477 u64 64),(R Z7696 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3837⟩,⟨⟨Z559,(R Z5308 u117 117),Z559,Z559⟩,⟨Z1829,(R (R Z6789 u80 80) u108 108),Z1829,Z1829⟩,(R u127 Z2868 127),Z4212⟩,⟨⟨Z922,Z5657,Z922,Z922⟩,⟨(R u71 Z2018 71),Z7002,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382,Z4583⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4885 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6030,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2320 u61 61),Z7378,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3670⟩,⟨⟨(R u7 Z337 7),Z5215,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1700 65),(R Z6542 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7798,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3877⟩,⟨⟨(R Z651 u93 93),Z5466,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1866 u108 108),(R Z6841 u28 28),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u121 Z2963 121),Z4322⟩,⟨⟨(R u18 Z973 18),Z5691,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2067,(R Z7077 u80 80),Z2067,Z2067⟩,Z3433,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4761 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1124 u82 82) u118 118),Z5745,(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R u121 Z2126 121),Z7140,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3521⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5096 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z6194 u28 28) u75 75),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7578 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3739⟩,⟨⟨(R u1 Z405 1),Z5256,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1753,Z6686,Z1753,Z1753⟩,(R u116 Z2694 116),Z4022⟩,⟨⟨(R u7 Z722 7),(R Z5594 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1951,Z6885,Z1951,Z1951⟩,(R u127 Z3257 127),Z4494⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4803,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1158 71),(R Z5824 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2185 u108 108),(R (R Z7195 u75 75) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3589⟩,⟨⟨(R u7 Z304 7),(R Z5133 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u127 Z1586 127),(R Z6302 u80 80),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u107 Z2438 107),(R Z7614 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3784⟩,⟨⟨(R Z515 u43 43),Z5287,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u107 Z1793 107),(R Z6756 u75 75),(R u107 Z1793 107),(R u107 Z1793 107)⟩,(R u62 Z2780 62),(R Z4162 u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5628 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1987 7),Z6920,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3351,Z4547⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4845 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1205 u56 56),Z5978,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2259,(R Z7295 u80 80),Z2259,Z2259⟩,Z3637⟩,⟨⟨(R u71 Z325 71),(R Z5172 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6454 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z7713,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,Z3859⟩,⟨⟨Z586,Z5446,Z586,Z586⟩,⟨(R Z1839 u52 52),Z6811,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u120 Z2914 120),Z4226⟩,⟨⟨Z938,Z5664,Z938,Z938⟩,⟨(R u71 Z2023 71),(R Z7040 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388,Z4627⟩⟩,⟨⟨⟨Z141,(R Z4899 u117 117),Z141,Z141⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z6062 u28 28),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨Z2339,(R Z7418 u80 80),Z2339,Z2339⟩,Z3690⟩,⟨⟨(R u7 Z341 7),Z5220,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1706,(R Z6558 u28 28),Z1706,Z1706⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7808 u108 108),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3895⟩,⟨⟨(R u78 Z687 78),Z5471,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1897,(R Z6847 u28 28),Z1897,Z1897⟩,(R u126 (R u121 Z2997 121) 126),Z4346⟩,⟨⟨(R u29 Z1032 29),(R Z5698 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u120 Z2072 120),Z7096,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3449,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4766 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1128 u82 82) u118 118),Z5768,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨Z2141,Z7153,Z2141,Z2141⟩,Z3546⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5116 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u29 Z1461 29),(R Z6210 u75 75),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u126 Z2391 126),(R Z7589 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3754⟩,⟨⟨(R u65 Z431 65),Z5262,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1758,(R Z6714 u75 75),Z1758,Z1758⟩,(R u116 Z2700 116),Z4042⟩,⟨⟨(R u71 Z751 71),Z5601,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1961,Z6890,Z1961,Z1961⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4508⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4809 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1167 71),(R Z5839 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),(R Z7220 u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3595⟩,⟨⟨(R u7 Z309 7),(R Z5141 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u127 Z1598 127),(R Z6322 u80 80),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R (R Z7648 u28 28) u108 108),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3806⟩,⟨⟨Z546,Z5293,Z546,Z546⟩,⟨Z1814,Z6767,Z1814,Z1814⟩,(R u62 Z2792 62),(R Z4171 u84 84)⟩,⟨⟨(R u26 (R u18 Z873 18) 26),(R Z5639 u117 117),(R u26 (R u18 Z873 18) 26),(R u26 (R u18 Z873 18) 26)⟩,⟨(R u7 Z1995 7),(R Z6940 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3357,Z4564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u120 Z1217 120),Z5994,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2264 u43 43),Z7332,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3645⟩,⟨⟨(R u71 Z329 71),(R Z5181 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1666 1),Z6490,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R Z7749 u28 28),Z2507,Z2507⟩,Z3863⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5454,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1848,(R Z6819 u28 28),Z1848,Z1848⟩,(R u57 Z2940 57),Z4235⟩,⟨⟨Z958,(R Z5668 u117 117),Z958,Z958⟩,⟨Z2048,(R Z7047 u75 75),Z2048,Z2048⟩,Z3415,Z4632⟩⟩,⟨⟨⟨Z163,(R Z5062 u84 84),Z163,Z163⟩,⟨Z1369,Z6098,Z1369,Z1369⟩,⟨(R Z2347 u125 125),(R (R Z7440 u80 80) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3696⟩,⟨⟨(R u71 Z361 71),Z5239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1723,(R Z6586 u108 108),Z1723,Z1723⟩,⟨Z2632,(R Z7829 u108 108),Z2632,Z2632⟩,Z3955⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5484 u117 117),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1920 u117 117),Z6858,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3071,Z4431⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5710,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 Z2076 120),Z7101,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3472,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1137 7),Z5774,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2151,(R Z7163 u108 108),Z2151,Z2151⟩,Z3564⟩,⟨⟨Z270,(R Z5121 u84 84),Z270,Z270⟩,⟨(R u126 Z1541 126),Z6242,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u43 43),(R (R Z7593 u28 28) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3760⟩,⟨⟨(R Z462 u14 14),Z5269,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1762,(R Z6733 u80 80),Z1762,Z1762⟩,(R u120 (R u116 Z2709 116) 120),(R Z4131 u84 84)⟩,⟨⟨Z783,Z5606,Z783,Z783⟩,⟨(R Z1973 u118 118),Z6894,(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z3322,Z4522⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4831,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1174 71),Z5855,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R Z7244 u75 75) u108 108),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u123 123)⟩,Z3614⟩,⟨⟨(R u7 Z316 7),(R Z5150 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6406,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z7669 u108 108),Z2461,Z2461⟩,Z3825⟩,⟨⟨Z551,(R Z5299 u117 117),Z551,Z551⟩,⟨Z1822,(R (R Z6783 u28 28) u80 80),Z1822,Z1822⟩,(R (R Z2850 u56 56) u63 63),(R Z4183 u84 84)⟩,⟨⟨(R u26 (R u18 Z881 18) 26),(R Z5648 u117 117),(R u26 (R u18 Z881 18) 26),(R u26 (R u18 Z881 18) 26)⟩,⟨(R u71 Z2010 71),Z6976,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3375,Z4571⟩⟩,⟨⟨⟨Z88,Z4877,Z88,Z88⟩,⟨(R u120 Z1228 120),Z6010,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2310,Z7337,Z2310,Z2310⟩,Z3656⟩,⟨⟨(R u71 Z333 71),Z5210,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1692 65),Z6514,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2535 121),Z7769,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3873⟩,⟨⟨(R u29 Z615 29),Z5459,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u116 Z1856 116),(R Z6829 u28 28),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z2952 121),(R Z4240 u117 117)⟩,⟨⟨(R Z967 u84 84),(R Z5683 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2055 u56 56),(R Z7070 u80 80),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3425,Z4650⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5067 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1391 u75 75) u123 123),(R Z6130 u28 28),(R (R Z1391 u75 75) u123 123),(R (R Z1391 u75 75) u123 123)⟩,⟨(R u62 Z2356 62),(R Z7463 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3712⟩,⟨⟨(R u71 Z367 71),Z5245,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1734,(R Z6614 u108 108),Z1734,Z1734⟩,(R u116 Z2643 116),Z3984⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5492,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1924,Z6864,Z1924,Z1924⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4469⟩,⟨⟨(R u18 Z1077 18),Z5725,(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R Z2105 u43 43),Z7107,(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3498,(R Z4716 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4757 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1104,Z5736,Z1104,Z1104⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7123,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3506⟩,⟨⟨Z194,(R Z5092 u84 84),Z194,Z194⟩,⟨Z1430,(R Z6170 u75 75),Z1430,Z1430⟩,⟨(R u126 Z2377 126),(R Z7568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3733⟩,⟨⟨(R u1 Z392 1),Z5252,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1749,Z6650,Z1749,Z1749⟩,Z2658,Z4006⟩,⟨⟨(R u7 Z714 7),(R Z5504 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1936,(R Z6878 u108 108),Z1936,Z1936⟩,(R u126 Z3206 126),Z4482⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1146 7),Z5818,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,(R Z7182 u75 75),Z2171,Z2171⟩,Z3572⟩,⟨⟨(R u78 Z293 78),(R Z5128 u84 84),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1556 29),Z6274,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7607,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3778⟩,⟨⟨(R u78 Z484 78),Z5275,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1788,(R Z6751 u75 75),Z1788,Z1788⟩,(R Z2741 u61 61),(R Z4152 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5615,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1981 7),Z6900,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3333,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z4842,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1193,(R Z5962 u75 75),Z1193,Z1193⟩,⟨Z2256,(R (R Z7274 u75 75) u108 108),Z2256,Z2256⟩,Z3632⟩,⟨⟨(R u71 Z321 71),(R Z5165 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1643,Z6430,Z1643,Z1643⟩,⟨(R Z2479 u64 64),Z7705,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3841⟩,⟨⟨Z561,Z5433,Z561,Z561⟩,⟨Z1831,(R Z6808 u28 28),Z1831,Z1831⟩,(R u127 Z2869 127),Z4216⟩,⟨⟨Z924,Z5658,Z924,Z924⟩,⟨(R u71 Z2019 71),Z7017,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384,Z4584⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4887,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6034 u75 75),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2330,(R Z7412 u80 80),Z2330,Z2330⟩,Z3675⟩,⟨⟨(R u7 Z338 7),Z5216,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1701 65),(R Z6546 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2556 u117 117),(R Z7799 u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3878⟩,⟨⟨(R u78 Z683 78),Z5467,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1871,(R Z6842 u28 28),Z1871,Z1871⟩,(R (R (R u121 Z2964 121) u123 123) u125 125),Z4326⟩,⟨⟨Z976,Z5693,Z976,Z976⟩,⟨(R u120 Z2068 120),(R (R Z7078 u80 80) u108 108),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3441,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4762 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z5748 u117 117),(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u121 Z2128 121),Z7146,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3524⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5097 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z6198 u75 75),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),Z7581,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3741⟩,⟨⟨(R u65 Z418 65),Z5258,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1755,(R Z6690 u108 108),Z1755,Z1755⟩,(R u116 Z2695 116),Z4026⟩,⟨⟨(R u7 Z723 7),Z5596,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1952,(R Z6886 u80 80),Z1952,Z1952⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4805,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z1161 71),Z5826,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2186 u108 108),(R (R (R Z7198 u75 75) u80 80) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3591⟩,⟨⟨(R u7 Z305 7),(R (R Z5134 u84 84) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u127 Z1588 127),(R (R Z6310 u28 28) u80 80),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u127 (R u107 Z2439 107) 127),(R Z7623 u108 108),(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3789⟩,⟨⟨(R Z517 u43 43),(R Z5288 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u107 Z1796 107),(R Z6757 u75 75),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u62 Z2781 62),(R Z4166 u84 84)⟩,⟨⟨(R u65 Z856 65),Z5632,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),Z6926,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3352,Z4548⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z4847,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1207 u56 56),Z5982,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2260,Z7320,Z2260,Z2260⟩,Z3641⟩,⟨⟨(R u71 Z326 71),(R Z5173 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6470,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z7714 u108 108),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3860⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z5447,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R Z1844 u52 52),Z6813,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u120 (R u116 Z2923 116) 120),Z4228⟩,⟨⟨Z940,Z5665,Z940,Z940⟩,⟨Z2030,(R Z7041 u75 75),Z2030,Z2030⟩,Z3390,Z4628⟩⟩,⟨⟨⟨Z160,(R Z5058 u84 84),Z160,Z160⟩,⟨(R (R Z1364 u25 25) u28 28),Z6074,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z7419 u80 80) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3691⟩,⟨⟨(R u7 Z342 7),Z5235,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1712,(R Z6566 u28 28),Z1712,Z1712⟩,⟨(R u116 Z2589 116),(R Z7814 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u78 Z695 78),Z5481,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1899,Z6849,Z1899,Z1899⟩,(R u57 Z3020 57),Z4364⟩,⟨⟨Z1046,Z5700,Z1046,Z1046⟩,⟨(R u120 Z2073 120),(R Z7097 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,Z3469,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4769,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1129,Z5769,Z1129,Z1129⟩,⟨Z2145,Z7157,Z2145,Z2145⟩,Z3547⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5117 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z6214 u75 75),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7590 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3756⟩,⟨⟨(R Z436 u75 75),Z5263,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1759,Z6724,Z1759,Z1759⟩,(R u120 (R u116 Z2703 116) 120),(R Z4122 u84 84)⟩,⟨⟨Z777,Z5602,Z777,Z777⟩,⟨Z1963,(R Z6891 u28 28),Z1963,Z1963⟩,Z3317,Z4514⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1169 71),Z5841,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R Z7223 u75 75) u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3596⟩,⟨⟨(R u7 Z310 7),(R Z5142 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1600 u93 93),(R Z6330 u80 80),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7660,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3809⟩,⟨⟨Z547,(R Z5294 u117 117),Z547,Z547⟩,⟨Z1818,Z6768,Z1818,Z1818⟩,Z2825,(R Z4172 u84 84)⟩,⟨⟨(R u26 (R u18 Z875 18) 26),Z5641,(R u26 (R u18 Z875 18) 26),(R u26 (R u18 Z875 18) 26)⟩,⟨(R u7 Z1996 7),(R Z6961 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3359,Z4566⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,Z5998,Z1222,Z1222⟩,⟨Z2295,(R Z7333 u28 28),Z2295,Z2295⟩,Z3647⟩,⟨⟨(R u71 Z330 71),(R (R Z5183 u84 84) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u1 Z1668 1),Z6502,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2509 57),(R (R Z7750 u28 28) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3864⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z5456,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u116 Z1850 116),Z6821,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2945 57),Z4236⟩,⟨⟨Z961,Z5670,Z961,Z961⟩,⟨Z2052,(R Z7048 u75 75),Z2052,Z2052⟩,Z3417,Z4642⟩⟩,⟨⟨⟨Z164,(R Z5063 u84 84),Z164,Z164⟩,⟨Z1372,(R Z6102 u75 75),Z1372,Z1372⟩,⟨Z2348,(R (R Z7446 u28 28) u80 80),Z2348,Z2348⟩,Z3703⟩,⟨⟨(R u71 Z363 71),Z5241,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1724,Z6602,Z1724,Z1724⟩,⟨(R Z2635 u52 52),(R Z7845 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z3978 u84 84)⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z5488,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R Z1921 u117 117),(R Z6859 u108 108),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4441⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5711,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2078,Z7102,Z2078,Z2078⟩,Z3475,Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4777,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R Z5775 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2157 u58 58),Z7164,(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3566⟩,⟨⟨(R u78 Z287 78),(R Z5122 u84 84),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6246,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7594 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3762⟩,⟨⟨(R u78 Z467 78),Z5270,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1763,Z6735,Z1763,Z1763⟩,(R u116 (R Z2716 u84 84) 116),(R Z4138 u84 84)⟩,⟨⟨Z811,Z5609,Z811,Z811⟩,⟨(R Z1974 u118 118),Z6895,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3323,Z4523⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4832,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1175 71),(R Z5858 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R Z7250 u28 28) u75 75),(R (R u107 (R Z2241 u75 75) 107) u123 123),(R (R u107 (R Z2241 u75 75) 107) u123 123)⟩,Z3615⟩,⟨⟨(R u7 Z317 7),(R Z5151 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6410 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z7690 u28 28),Z2463,Z2463⟩,Z3830⟩,⟨⟨Z553,Z5301,Z553,Z553⟩,⟨Z1823,(R Z6786 u80 80),Z1823,Z1823⟩,(R u127 (R u120 Z2856 120) 127),(R Z4184 u84 84)⟩,⟨⟨(R u26 (R u18 Z882 18) 26),Z5653,(R u26 (R u18 Z882 18) 26),(R u26 (R u18 Z882 18) 26)⟩,⟨(R u71 Z2012 71),Z6979,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3376,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4881,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1229 u84 84),(R Z6014 u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2316 u61 61),Z7338,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3658⟩,⟨⟨Z334,Z5211,Z334,Z334⟩,⟨(R u65 Z1694 65),(R Z6518 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7777,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3874⟩,⟨⟨(R Z621 u14 14),(R Z5460 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1857,Z6831,Z1857,Z1857⟩,(R u121 Z2953 121),Z4246⟩,⟨⟨(R Z968 u84 84),Z5685,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2056 u56 56),(R (R Z7072 u28 28) u80 80),(R Z2056 u56 56),(R Z2056 u56 56)⟩,Z3427,Z4654⟩⟩,⟨⟨⟨Z189,(R Z5068 u84 84),Z189,Z189⟩,⟨(R (R Z1392 u75 75) u123 123),Z6138,(R (R Z1392 u75 75) u123 123),(R (R Z1392 u75 75) u123 123)⟩,⟨(R u62 Z2360 62),(R Z7468 u80 80),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3713⟩,⟨⟨(R u71 Z370 71),Z5247,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1740,Z6626,Z1740,Z1740⟩,(R u116 Z2645 116),Z3990⟩,⟨⟨Z705,Z5494,Z705,Z705⟩,⟨Z1925,(R Z6865 u108 108),Z1925,Z1925⟩,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4470⟩,⟨⟨Z1079,Z5726,Z1079,Z1079⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7110,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3500,(R Z4751 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4758 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R Z5739 u117 117),Z1105,Z1105⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7127,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3517⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5094 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1439,(R Z6182 u75 75),Z1439,Z1439⟩,⟨(R u126 Z2380 126),Z7571,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3735⟩,⟨⟨(R u1 Z396 1),Z5253,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1750,(R Z6658 u108 108),Z1750,Z1750⟩,(R Z2665 u123 123),Z4010⟩,⟨⟨(R u7 Z716 7),Z5588,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1937,(R Z6880 u108 108),Z1937,Z1937⟩,(R u126 Z3209 126),Z4486⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4801,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1148 7),(R Z5819 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,(R (R Z7191 u75 75) u80 80),Z2180,Z2180⟩,Z3575⟩,⟨⟨Z296,(R Z5131 u84 84),Z296,Z296⟩,⟨(R u29 Z1564 29),(R Z6278 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 Z2435 127),(R Z7608 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3780⟩,⟨⟨(R Z490 u90 90),Z5285,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1790 u43 43),(R Z6753 u75 75),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z2744 u61 61),(R Z4158 u84 84)⟩,⟨⟨(R u65 Z851 65),Z5625,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1984 7),(R Z6905 u75 75),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3337,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1199,Z5966,Z1199,Z1199⟩,⟨Z2257,(R Z7275 u75 75),Z2257,Z2257⟩,Z3633⟩,⟨⟨(R u71 Z322 71),(R Z5166 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6434 u108 108),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2480 u64 64),(R Z7708 u108 108),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3854⟩,⟨⟨Z564,Z5443,Z564,Z564⟩,⟨Z1833,Z6809,Z1833,Z1833⟩,(R u120 (R u116 Z2910 116) 120),Z4222⟩,⟨⟨Z926,(R Z5659 u117 117),Z926,Z926⟩,⟨(R u71 Z2021 71),(R Z7037 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385,Z4622⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4889,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,(R Z6042 u80 80),Z1341,Z1341⟩,⟨Z2334,(R (R Z7413 u28 28) u80 80),Z2334,Z2334⟩,Z3677⟩,⟨⟨(R u7 Z339 7),Z5217,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1703 65),(R Z6550 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z7802,Z2560,Z2560⟩,Z3879⟩,⟨⟨(R u78 Z684 78),Z5468,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1879,(R Z6843 u28 28),Z1879,Z1879⟩,(R u126 (R u121 Z2992 121) 126),Z4330⟩,⟨⟨(R u18 Z982 18),(R Z5694 u117 117),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z2069,(R Z7081 u80 80),Z2069,Z2069⟩,Z3445,Z4668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4763 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1126 u118 118),Z5761,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2136,Z7151,Z2136,Z2136⟩,Z3525⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5098 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1445 u84 84),(R Z6202 u75 75),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u126 Z2388 126),(R Z7584 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3749⟩,⟨⟨(R u65 Z422 65),Z5260,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1756,(R Z6698 u108 108),Z1756,Z1756⟩,(R u120 (R u116 Z2697 116) 120),Z4030⟩,⟨⟨(R u71 Z745 71),Z5598,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1954,Z6888,Z1954,Z1954⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R Z4500 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4806,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1163 71),Z5830,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2187,(R Z7216 u75 75),Z2187,Z2187⟩,Z3593⟩,⟨⟨(R u7 Z306 7),(R Z5136 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u127 Z1589 127),(R Z6314 u80 80),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u107 Z2440 107),(R Z7629 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3803⟩,⟨⟨(R Z518 u43 43),Z5290,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u107 Z1799 107),(R Z6759 u75 75),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 Z2789 62),(R Z4168 u84 84)⟩,⟨⟨(R Z859 u82 82),(R Z5634 u117 117),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u7 Z1992 7),(R Z6934 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3353,Z4560⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4853,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1210,Z5986,Z1210,Z1210⟩,⟨Z2261,(R Z7322 u28 28),Z2261,Z2261⟩,Z3642⟩,⟨⟨(R u71 Z327 71),(R Z5176 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1659,Z6474,Z1659,Z1659⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R Z7737 u28 28) u108 108),(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,Z3861⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5450 u117 117),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1845,(R Z6814 u108 108),Z1845,Z1845⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128),Z4230⟩,⟨⟨Z942,Z5666,Z942,Z942⟩,⟨Z2035,(R (R Z7043 u28 28) u75 75),Z2035,Z2035⟩,Z3412,Z4630⟩⟩,⟨⟨⟨Z161,(R Z5060 u84 84),Z161,Z161⟩,⟨(R (R Z1365 u25 25) u28 28),Z6082,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R Z2344 u125 125),(R Z7427 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3692⟩,⟨⟨(R u7 Z343 7),Z5236,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1713,Z6578,Z1713,Z1713⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z7823 u108 108),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,Z3931⟩,⟨⟨(R u78 Z696 78),Z5482,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1902,(R Z6852 u108 108),Z1902,Z1902⟩,(R u57 Z3022 57),Z4421⟩,⟨⟨(R Z1070 u93 93),(R Z5703 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2074,Z7099,Z2074,Z2074⟩,Z3470,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4772,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1132 7),(R Z5770 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2147,Z7158,Z2147,Z2147⟩,Z3550⟩,⟨⟨(R Z268 u14 14),(R Z5119 u84 84),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R Z6218 u75 75) u108 108),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z7591 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3757⟩,⟨⟨Z440,(R Z5264 u117 117),Z440,Z440⟩,⟨Z1760,Z6725,Z1760,Z1760⟩,(R u120 (R u116 Z2704 116) 120),(R Z4124 u84 84)⟩,⟨⟨(R Z779 u14 14),Z5603,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1965,Z6892,Z1965,Z1965⟩,Z3318,Z4515⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1171 71),Z5845,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R Z7231 u75 75),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u123 123)⟩,Z3609⟩,⟨⟨(R u7 Z314 7),(R Z5146 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1606,(R (R Z6334 u80 80) u108 108),Z1606,Z1606⟩,⟨Z2454,(R Z7663 u108 108),Z2454,Z2454⟩,Z3823⟩,⟨⟨Z548,Z5296,Z548,Z548⟩,⟨Z1819,(R Z6780 u80 80),Z1819,Z1819⟩,(R Z2848 u56 56),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u18 Z877 18),(R Z5643 u117 117),(R u18 Z877 18),(R u18 Z877 18)⟩,⟨(R u7 Z1997 7),Z6964,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372,Z4567⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4864 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u120 Z1223 120),Z6002,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2302,Z7335,Z2302,Z2302⟩,Z3649⟩,⟨⟨(R u71 Z331 71),(R Z5185 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u1 Z1672 1),Z6506,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2512 57),(R (R Z7759 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5457,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1851,Z6822,Z1851,Z1851⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z4238 u117 117)⟩,⟨⟨(R Z964 u84 84),Z5681,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2053 u56 56),(R (R Z7049 u75 75) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3422,Z4643⟩⟩,⟨⟨⟨Z166,(R Z5065 u84 84),Z166,Z166⟩,⟨Z1378,(R Z6110 u80 80),Z1378,Z1378⟩,⟨(R u62 Z2351 62),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3706⟩,⟨⟨(R u71 Z364 71),Z5242,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1726,Z6606,Z1726,Z1726⟩,(R Z2637 u52 52),Z3982⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5489,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R Z1922 u117 117),Z6862,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4443⟩,⟨⟨(R (R Z1075 u93 93) u117 117),(R Z5713 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2083,(R Z7103 u108 108),Z2083,Z2083⟩,Z3489,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),Z5777,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2159 u58 58),Z7166,(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3568⟩,⟨⟨(R u78 Z288 78),(R (R Z5123 u84 84) u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z6254 u28 28),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z7596 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3763⟩,⟨⟨(R u78 Z473 78),Z5271,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1764,(R Z6738 u28 28),Z1764,Z1764⟩,Z2726,(R Z4142 u84 84)⟩,⟨⟨(R u18 (R u1 Z814 1) 18),Z5610,(R u18 (R u1 Z814 1) 18),(R u18 (R u1 Z814 1) 18)⟩,⟨(R Z1975 u118 118),Z6896,(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3326,Z4524⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4834 u117 117),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z1182,(R Z5864 u117 117),Z1182,Z1182⟩,⟨Z2253,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2253,Z2253⟩,Z3616⟩,⟨⟨(R u71 Z318 71),(R Z5152 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1633,Z6418,Z1633,Z1633⟩,⟨Z2472,(R Z7691 u28 28),Z2472,Z2472⟩,Z3833⟩,⟨⟨Z555,(R Z5303 u117 117),Z555,Z555⟩,⟨Z1825,(R Z6787 u80 80),Z1825,Z1825⟩,(R u127 (R u120 Z2859 120) 127),Z4196⟩,⟨⟨(R u18 Z887 18),Z5655,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u71 Z2013 71),(R Z6982 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3378,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4883,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1276 121),Z6018,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2318 u61 61),Z7347,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3663⟩,⟨⟨(R u7 Z335 7),Z5212,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1695 65),(R Z6534 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z7778 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3875⟩,⟨⟨(R u78 Z629 78),Z5462,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u116 Z1860 116),Z6832,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 Z2961 121),Z4247⟩,⟨⟨Z969,Z5687,Z969,Z969⟩,⟨(R u120 Z2059 120),(R Z7075 u80 80),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3428,Z4655⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5069 u84 84) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1393 u75 75) u123 123),Z6150,(R (R Z1393 u75 75) u123 123),(R (R Z1393 u75 75) u123 123)⟩,⟨(R u62 Z2362 62),(R Z7469 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3725⟩,⟨⟨(R Z386 u80 80),Z5248,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1743,Z6630,Z1743,Z1743⟩,(R u116 Z2646 116),Z3997⟩,⟨⟨(R u7 Z707 7),(R Z5495 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1928,Z6868,Z1928,Z1928⟩,(R u62 Z3191 62),Z4472⟩,⟨⟨(R u18 Z1082 18),(R Z5728 u117 117),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨(R u121 Z2115 121),Z7120,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3501,(R Z4753 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25463 ok25463)
