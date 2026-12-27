import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s38620 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490135) (lf 828759098391920660) (lf 155653)) (node (lf 88859811084653856798556166) (lf 15033171979) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 116554004594746) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500509225) (lf 1044912087619141644) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7527046280383705464964) (lf 94567060045835) (lf 936838888755429412) (lf 7527046280383705464964)) (node (lf 7449468971) (lf 8412580074508629049372) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 126456722931776) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056439) (lf 111060070252556) (lf 2056439) (lf 2056439))) (node (node (lf 116558702747794) (lf 1026915282100977708) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638576115755) (lf 94565113888808) (lf 34638576115755) (lf 34638576115755)) (node (lf 136354006204616) (lf 1026932872340865100) (lf 136354006204616) (lf 136354006204616)) (node (lf 2007229) (lf 114360215797796) (lf 2007229) (lf 2007229))) (node (node (lf 6375596055) (lf 13422878792) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 11543199788) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1144034160576118874) (lf 7181492323) (lf 7181492323)) (node (lf 3178789) (lf 828743704692031500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3490145) (lf 792716004097916950) (lf 1204363)) (node (lf 25841543503907) (lf 1144040758518464614) (lf 25841543503907) (lf 25841543503907)) (node (lf 12249124504285601153036) (lf 1026940568519524410) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 58830516477995) (lf 1130496975293464602) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433735) (lf 954848892238331932) (lf 828759099868315690) (lf 1433735)) (node (lf 35737416622121) (lf 8486421093999130017820) (lf 35737416622121) (lf 35737416622121)) (node (lf 981901281160872082) (lf 9150539933640156676168) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147495) (lf 9932881940) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 112155286781963) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 12885426216) (lf 69823216705567) (lf 69823216705567)) (node (lf 137453651968154) (lf 8265123246295321624660) (lf 137453651968154) (lf 137453651968154)) (node (lf 17249067257) (lf 96768432144426) (lf 17249067257) (lf 17249067257))) (node (node (lf 106113677910173) (lf 13691347020) (lf 106113677910173) (lf 106113677910173)) (node (lf 15369609349) (lf 954857684774584364) (lf 15369609349) (lf 15369609349)) (node (lf 128108474425509) (lf 139653278580836) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244337) (lf 7969714092754625363980) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1351813) (lf 3285391) (lf 855785094605422618) (lf 1351813)) (node (lf 26941055131661) (lf 85767678656540) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 17046683706) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 1130507971215212582) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 1144000076319801372) (lf 936853188446388286) (lf 11879587985)) (node (lf 1466419) (lf 1035913683047989276) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 136352864600136) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956300009) (lf 127553416003606) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 18143888236565) (lf 1105978) (lf 18143888236565) (lf 18143888236565)) (node (lf 1441187619047604256) (lf 14227767336) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690001951) (lf 1026940568519524438) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 12752191550) (lf 3514795) (lf 3514795))) (node (node (lf 2886000675) (lf 1144030862645379156) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 123156845821996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 16845586458) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309887) (lf 855785093665898508) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1663115) (lf 3187075) (lf 8560262115688654241824) (lf 1663115)) (node (lf 130304007577741) (lf 774704904928591900) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750395977) (lf 1026926274868330560) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007735) (lf 1130517869235929162) (lf 1007735) (lf 1007735))) (node (node (lf 14161207443) (lf 1138728) (lf 8560226107782356140102) (lf 14161207443)) (node (lf 12416508055) (lf 9371954881531346681884) (lf 12416508055) (lf 12416508055)) (node (lf 66526963769429) (lf 1117004865827684428) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007723) (lf 91270202834976) (lf 1007723) (lf 1007723))) (node (node (lf 103914654638221) (lf 1026926277485690944) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695649) (lf 1117015860944044072) (lf 141300197695649) (lf 141300197695649)) (node (lf 12986944728738600517712) (lf 1117019159478976598) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408153) (lf 13288325190) (lf 3408153) (lf 3408153))) (node (node (lf 55528357437477) (lf 1008926172627337306) (lf 55528357437477) (lf 55528357437477)) (node (lf 14564270279) (lf 12885426234) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 16443326538) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 7969687075554907602964) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3473755) (lf 1044936278552674324) (lf 286739)) (node (lf 127005338427555) (lf 1035953267681312868) (lf 127005338427555) (lf 127005338427555)) (node (lf 120410416439491) (lf 116555346772026) (lf 120410416439491) (lf 120410416439491)) (node (lf 136904835915977) (lf 1103469879568367636) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253959) (lf 1138695) (lf 7305676356389798494246) (lf 253959)) (node (lf 11879702699) (lf 9371810766343270563868) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 139650862661696) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 84672327663636) (lf 2056419) (lf 2056419))) (node (node (lf 5838659603) (lf 11543085067) (lf 5838659603) (lf 5838659603)) (node (lf 11585104751532957909018) (lf 112155286781992) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 52233044189259) (lf 126457528238156) (lf 52233044189259) (lf 52233044189259)) (node (lf 69826975096895) (lf 130852890460196) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 12819112095) (lf 112159246434380) (lf 12819112095) (lf 12819112095)) (node (lf 15369576643) (lf 8412580083304722071596) (lf 15369576643) (lf 15369576643)) (node (lf 15504007363) (lf 125359358771296) (lf 15504007363) (lf 15504007363)) (node (lf 3227943) (lf 7453160222693544607756) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3391845) (lf 1044936278686892054) (lf 1597587)) (node (lf 58827831861283) (lf 16643981319) (lf 58827831861283) (lf 58827831861283)) (node (lf 15906480331) (lf 1144034160575987770) (lf 15906480331) (lf 15906480331)) (node (lf 109412288176132714901618730) (lf 1130496975696117792) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695919) (lf 981870486713761803) (lf 7674755355251759988778) (lf 1695919)) (node (lf 35737416572945) (lf 9371864809538799108124) (lf 35737416572945) (lf 35737416572945)) (node (lf 12544200349672429731860) (lf 981894677043822664) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 7986798679) (lf 87970996813846) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 9060401210) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 13422362664) (lf 12953575599) (lf 12953575599)) (node (lf 6241869901) (lf 8412724220483030745172) (lf 6241869901) (lf 6241869901)) (node (lf 17249018049) (lf 111062083518506) (lf 17249018049) (lf 17249018049))) (node (node (lf 123705863938193) (lf 116554004594699) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026932878649868420) (lf 116559775957036) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15638241445) (lf 139653412798566) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 7305658327697637818380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 581639) (lf 3359091) (lf 8560262112390119358490) (lf 581639)) (node (lf 11068262641749675245580) (lf 1035913683047612444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989319) (lf 109964048269376) (lf 6375989319) (lf 6375989319)) (node (lf 69826438324271) (lf 1130512369530224682) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1543675923) (lf 94567328481320) (lf 1044943977549987910) (lf 1543675923)) (node (lf 1466515) (lf 1144000075715493916) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 8265096220299510841420) (lf 1777753) (lf 1777753)) (node (lf 136905775325369) (lf 91269800181786) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51129505521677) (lf 136348770959418) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691421857) (lf 125351037157416) (lf 106115691421857) (lf 106115691421857)) (node (lf 105784551419033653416149022) (lf 1144034160575987798) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244301) (lf 14497022040) (lf 3244301) (lf 3244301))) (node (node (lf 15235063971) (lf 123154362794070) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 126455380754476) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407277777095) (lf 16845668388) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440961) (lf 7453376395475658784780) (lf 3440961) (lf 3440961)))) (node (node (node (lf 42334217805837) (lf 3416479) (lf 828753601907441700) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 954848888547131420) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12396576851988690042896) (lf 8412697187890150195264) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007715) (lf 1130534363923857512) (lf 1007715) (lf 1007715))) (node (node (lf 1220629) (lf 139647305891880) (lf 1044943972181196870) (lf 1220629)) (node (lf 12819259543) (lf 9371981903129110954012) (lf 12819259543) (lf 12819259543)) (node (lf 8120901717) (lf 8486484170782192386124) (lf 8120901717) (lf 8120901717)) (node (lf 2056411) (lf 111061412429856) (lf 2056411) (lf 2056411))) (node (node (lf 846764701413228684) (lf 12886007872) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9445602264933595545760) (lf 1144039658134208552) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 141302345441489) (lf 139646433312854) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195163) (lf 13556760650) (lf 3195163) (lf 3195163))) (node (node (lf 6778298373) (lf 14630838362) (lf 6778298373) (lf 6778298373)) (node (lf 128107668906183) (lf 13422362682) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 16846028880) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 7453205263087864905748) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3211615) (lf 8560262109091584475156) (lf 1106053)) (node (lf 26940786663461) (lf 15301959780) (lf 26940786663461) (lf 26940786663461)) (node (lf 981896882577490058) (lf 123151745466426) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 128108541542600) (lf 138001058529300) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187975) (lf 85765799510027) (lf 891813892429758502) (lf 1187975)) (node (lf 11745452199) (lf 900805694495195164) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 8043699260418551283784) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 93468420816916) (lf 1859763) (lf 1859763))) (node (node (lf 86871553228934) (lf 1144008871808172043) (lf 86871553228934) (lf 86871553228934)) (node (lf 12953559197) (lf 125351036928040) (lf 12953559197) (lf 12953559197)) (node (lf 104576584825608357357961290) (lf 9372062994310682837068) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544902398014) (lf 104464745218086) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1318945) (lf 981896878281670732) (lf 1318945) (lf 1318945)) (node (lf 14295867593) (lf 9371810775139363586092) (lf 14295867593) (lf 14295867593)) (node (lf 57731139264549) (lf 15033253984) (lf 57731139264549) (lf 57731139264549)) (node (lf 3457321) (lf 7305604284502109274124) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3539301) (lf 6051252716781923729434) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 17046757502) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027432077) (lf 15301640250) (lf 14027432077) (lf 14027432077)) (node (lf 7315742765) (lf 972865488697360416) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 1026906486007955484) (lf 101166881685552) (lf 3288473613)) (node (lf 106114751783085) (lf 8412670146501176623132) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564368595) (lf 9150593976835685220424) (lf 14564368595) (lf 14564368595)) (node (lf 17114783975) (lf 96767089967126) (lf 17114783975) (lf 17114783975))) (node (node (lf 120407194837147) (lf 119856096297018) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117023) (lf 112157300195368) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321693) (lf 125358553464916) (lf 6510321693) (lf 6510321693)) (node (lf 3187075) (lf 12349472816) (lf 3187075) (lf 3187075))) (node (node (lf 1008894837821505680) (lf 1026937269984591883) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1630279) (lf 1026915279752052780) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 139654620758136) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359035) (lf 7453250294686092181516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1138699) (lf 3252619) (lf 7453250305681208459296) (lf 1138699)) (node (lf 97318390292621) (lf 774704901707366428) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 9150503900445091135552) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 138001058758704) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422773267) (lf 116553870016523) (lf 972891881070067792) (lf 3422773267)) (node (lf 169328146415636) (lf 981870487788011548) (lf 169328146415636) (lf 169328146415636)) (node (lf 5973401685) (lf 9150539935839179931724) (lf 5973401685) (lf 5973401685)) (node (lf 136904835801273) (lf 108861986488346) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 88521223397525) (lf 918839886428602432) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691323553) (lf 1008926169741606952) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 15033172054) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 108864402407486) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 126452897726550) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 136350985551916) (lf 1646665) (lf 1646665)) (node (lf 128108608413863) (lf 16845717546) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227975) (lf 8560262104693537964044) (lf 3227975) (lf 3227975)))) (node (node (node (lf 95118293082253) (lf 3539325) (lf 828759099465662500) (lf 95118293082253)) (node (lf 8707709976289488437388) (lf 1035913683047759900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 8412724209487914467392) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 87970325725196) (lf 811059) (lf 811059))) (node (node (lf 5704491029) (lf 918828891043889196) (lf 8560262138778398425162) (lf 5704491029)) (node (lf 855785096216887446) (lf 139648446742556) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8120901705) (lf 9371927886321861476428) (lf 8120901705) (lf 8120901705)) (node (lf 208915397443676) (lf 127554087092256) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 17046683688) (lf 5033746499) (lf 5033746499)) (node (lf 140752589619408) (lf 8412724223781565628506) (lf 140752589619408) (lf 140752589619408)) (node (lf 3375389) (lf 127557308317776) (lf 3375389) (lf 3375389))) (node (node (lf 94569074278532) (lf 1117012563684425818) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 981896874993221690) (lf 128107668971721) (lf 128107668971721)) (node (lf 57731273498697) (lf 2056286) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391829) (lf 6272631656766815633428) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 747680007824130070) (lf 1597573)) (node (lf 1333091880732508196) (lf 15435874315) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 44535388921869) (lf 704570) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030211084331) (lf 1130496975025029142) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1302667) (lf 918820090991050763) (lf 7674737338654227218470) (lf 1302667)) (node (lf 16040452263) (lf 918820091662532636) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 9150503904843137646664) (lf 14295916739) (lf 14295916739)) (node (lf 2007269) (lf 108861583835156) (lf 2007269) (lf 2007269))) (node (node (lf 5972959253) (lf 105562444922938) (lf 5972959253) (lf 5972959253)) (node (lf 35738356244527) (lf 139646432919592) (lf 35738356244527) (lf 35738356244527)) (node (lf 104576584825607806998102042) (lf 1035944469373567060) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106302) (lf 118758396592166) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293661) (lf 112159515033676) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295834757) (lf 8043699245025388494892) (lf 14295834757) (lf 14295834757)) (node (lf 1603338648727339044) (lf 126459138850916) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440941) (lf 8781343810401557757964) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074117765) (lf 3359083) (lf 7969714100451206758426) (lf 11074117765)) (node (lf 94569476931722) (lf 85765799608348) (lf 94569476931722) (lf 94569476931722)) (node (lf 1695823) (lf 868410) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 1103500666968145956) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 10470088732) (lf 891809489551409200) (lf 5436219409)) (node (lf 97318457409680) (lf 9371900838335818137628) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098997070630109332) (lf 126457259802696) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1693419988264484952) (lf 111060741341206) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 981871590655615114) (lf 125353654517818) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1581121) (lf 981901273039798312) (lf 1581121) (lf 1581121)) (node (lf 53332690034775) (lf 1144030862041235540) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 114361021104176) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453062800) (lf 14227767307) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687899719) (lf 981879283881033772) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 9933119508) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506491) (lf 8781415867995595816972) (lf 3506491) (lf 3506491)))) (node (node (node (lf 614411) (lf 3449251) (lf 8560181050895361425440) (lf 614411)) (node (lf 103915728511141) (lf 774704903586414620) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 9150539929242110165056) (lf 16040714439) (lf 16040714439)) (node (lf 131407076245678) (lf 1130517868430622782) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12013707411) (lf 126452897726504) (lf 127555697705054) (lf 12013707411)) (node (lf 12416606359) (lf 8412724189696705167388) (lf 12416606359) (lf 12416606359)) (node (lf 66526426882121) (lf 1026932871938097228) (lf 66526426882121) (lf 66526426882121)) (node (lf 9187586568371679461560) (lf 10335535130) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 103914386186389) (lf 105558888153099) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557171361) (lf 1144034160575987752) (lf 106115557171361) (lf 106115557171361)) (node (lf 53332689952801) (lf 1117018059967332438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326223) (lf 127556100358206) (lf 3326223) (lf 3326223))) (node (node (lf 2751766563) (lf 136348502523990) (lf 2751766563) (lf 2751766563)) (node (lf 57730333810761) (lf 954868679756480570) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726941383) (lf 2056376) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457353) (lf 675621314274443284) (lf 3457353) (lf 3457353)))) (node (node (node (lf 112711552835717) (lf 3441023) (lf 891813892295540772) (lf 112711552835717)) (node (lf 4228259887) (lf 7527136358968959959068) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 9371954901322555981888) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056437) (lf 96766418878476) (lf 2056437) (lf 2056437))) (node (node (lf 117108525670547) (lf 94563771711499) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107989974287171734) (lf 954857684640038952) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 136904298930377) (lf 123158993305676) (lf 136904298930377) (lf 136904298930377)) (node (lf 2105589) (lf 12349374500) (lf 2105589) (lf 2105589))) (node (node (lf 2080595991) (lf 109960223178824) (lf 2080595991) (lf 2080595991)) (node (lf 1728707) (lf 954857684640153644) (lf 1728707) (lf 1728707)) (node (lf 1153045214162190496) (lf 9371972930014716657754) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3522845) (lf 15570108510) (lf 3522845) (lf 3522845))) (node (node (lf 1026915284114751620) (lf 1026943869403299936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50032947060803) (lf 112157300195386) (lf 50032947060803) (lf 50032947060803)) (node (lf 57731273269289) (lf 16846274670) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539285) (lf 6494019607249497178132) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 891813891221798932) (lf 286725)) (node (lf 10847144907794660253702) (lf 15033524320) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 99740291233317385855918090) (lf 981901273039798330) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13282196222757368004680) (lf 1103464382010146836) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7527046286980976582794) (lf 9060171787) (lf 972867685774458916) (lf 7527046286980976582794)) (node (lf 4228243495) (lf 864776897476165660) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 12885770304) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2023651) (lf 114358605185036) (lf 2023651) (lf 2023651))) (node (node (lf 116558232961156) (lf 94567328989228) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576050203) (lf 11543085096) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354476007624) (lf 125358016593996) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941693) (lf 118758262374436) (lf 1941693) (lf 1941693))) (node (node (lf 6375858207) (lf 13422911560) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 1116987273641410604) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 136354072559706) (lf 15504023779) (lf 15504023779)) (node (lf 3309861) (lf 7305577262904345001996) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3514795) (lf 855785094336987158) (lf 1335435)) (node (lf 32438747504683) (lf 1106026) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124504285802504204) (lf 119853881704506) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 109412288176133265261609034) (lf 1130507970409906202) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695879) (lf 85770967367708) (lf 7969786166841337839658) (lf 1695879)) (node (lf 35737416605737) (lf 918820093004709916) (lf 35737416605737) (lf 35737416605737)) (node (lf 1744981) (lf 1008916274136924232) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 127553281785876) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 116557292929082) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 1116998268757737512) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1126020317460381850) (lf 8412697198885266473044) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249067233) (lf 12349423658) (lf 17249067233) (lf 17249067233))) (node (node (lf 123705863954589) (lf 1117004866834595916) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674885) (lf 8043735273822407524396) (lf 15369674885) (lf 15369674885)) (node (lf 15906676963) (lf 15435907174) (lf 15906676963) (lf 15906676963)) (node (lf 3309873) (lf 828752500785184780) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1105927) (lf 3309935) (lf 909828290133966874) (lf 1105927)) (node (lf 24741897609229) (lf 981870486713860124) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1144050653250650170) (lf 5302214727) (lf 5302214727)) (node (lf 69826438324327) (lf 1130512369261789222) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14027071633) (lf 1144000075715018763) (lf 104465953439806) (lf 14027071633)) (node (lf 483379) (lf 85769021210652) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 139651399532616) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956299961) (lf 130851950936086) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 18143888236557) (lf 475147) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 1117009263874179112) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364451415) (lf 119853881704534) (lf 69825364451415) (lf 69825364451415)) (node (lf 3383707) (lf 13289062470) (lf 3383707) (lf 3383707))) (node (node (lf 11208532131) (lf 119855827861590) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 125355869110316) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643271) (lf 16442982432) (lf 128108608643271) (lf 128108608643271)) (node (lf 3350935) (lf 936849886958714892) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3219847) (lf 8781623044573571514400) (lf 1155085)) (node (lf 103915460010125) (lf 94568469331996) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395921) (lf 12885606464) (lf 53331750395921) (lf 53331750395921)) (node (lf 974947) (lf 138002266046538) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 136348502523944) (lf 972886377472131142) (lf 12013756563)) (node (lf 16577405095) (lf 125354795368476) (lf 16577405095) (lf 16577405095)) (node (lf 6510288981) (lf 1144026463994560588) (lf 6510288981) (lf 6510288981)) (node (lf 1007707) (lf 96767761055776) (lf 1007707) (lf 1007707))) (node (node (lf 103914386137229) (lf 1035933476472012864) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197630113) (lf 1144037459110920232) (lf 141300197630113) (lf 141300197630113)) (node (lf 12986944728738600517664) (lf 1144040757645852758) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3490073) (lf 127556637229126) (lf 3490073) (lf 3490073))) (node (node (lf 2751766533) (lf 1026940568519524363) (lf 2751766533) (lf 2751766533)) (node (lf 15638012103) (lf 1116998268757737530) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 16845979722) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260747) (lf 6272613642368306118676) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3490139) (lf 7674737328758622568468) (lf 548883)) (node (lf 15503515811) (lf 1035953267949748324) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 14227767354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835899593) (lf 720657312494387220) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385055) (lf 85771235426332) (lf 8781415882289246978086) (lf 385055)) (node (lf 11879702695) (lf 7527172387765978988572) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 9372062987713613070400) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 87970862596116) (lf 2056403) (lf 2056403))) (node (node (lf 5838725143) (lf 11543863340) (lf 5838725143) (lf 5838725143)) (node (lf 11585104751532957843482) (lf 116553870164008) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 52233044189211) (lf 13691076684) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826438225983) (lf 93469628776486) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10671579287) (lf 112155958018059) (lf 10671579287) (lf 10671579287)) (node (lf 14295867587) (lf 864785693569187884) (lf 14295867587) (lf 14295867587)) (node (lf 15504007331) (lf 9371972933313251541088) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 6272586616372495335436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3424613) (lf 855766398881218582) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 16644104312) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980237) (lf 15033172026) (lf 13758980237) (lf 13758980237)) (node (lf 1941613) (lf 1130507970812559392) (lf 1941613) (lf 1941613))) (node (node (lf 7600842271574581133446) (lf 981870490002604060) (lf 7969903260431649685546) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 954848888681562140) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522515988) (lf 119860189937736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 17114800375) (lf 90170020102166) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897477251082) (lf 5771837451) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575583) (lf 954875276826345512) (lf 12953575583) (lf 12953575583)) (node (lf 6241869853) (lf 8486511196778003169364) (lf 6241869853) (lf 6241869853)) (node (lf 17248821441) (lf 118758665027626) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454621) (lf 981901273039798283) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276696379524) (lf 9150539918246993887276) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15906676901) (lf 9372063008604333998182) (lf 15906676901) (lf 15906676901)) (node (lf 3473717) (lf 828755799320117260) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3391859) (lf 7453223284083444187168) (lf 1237127)) (node (lf 11068532859376786292772) (lf 85769020833820) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 9150485886046581620800) (lf 7449731143) (lf 7449731143)) (node (lf 69826438291535) (lf 1130514568553513002) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1812111379) (lf 9328607272) (lf 1071965575314260038) (lf 1812111379)) (node (lf 3422855189) (lf 8265123215508996046876) (lf 3422855189) (lf 3422855189)) (node (lf 53332287348821) (lf 8486457149184428113996) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 93468823470106) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10478164982626875818004) (lf 139647037456442) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389105) (lf 126450683002920) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424664121374) (lf 1026943867054456918) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3260685) (lf 1507422) (lf 3260685) (lf 3260685))) (node (node (lf 11476983971) (lf 123151745466379) (lf 11476983971) (lf 11476983971)) (node (lf 1035937878814244998) (lf 11543593004) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407277777063) (lf 16443031590) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506497) (lf 7969903243938975268876) (lf 3506497) (lf 3506497)))) (node (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 828755800930730020) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 85767678803996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12396644407632502292496) (lf 981890278997311552) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007699) (lf 81373255860236) (lf 1007699) (lf 1007699))) (node (node (lf 172051) (lf 94561892663307) (lf 8781695123058330501190) (lf 172051)) (node (lf 12013854871) (lf 10469851164) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769417) (lf 981896876067078220) (lf 66526963769417) (lf 66526963769417)) (node (lf 1007725) (lf 114359947362336) (lf 1007725) (lf 1007725))) (node (node (lf 846763051944411276) (lf 12885426187) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595480224) (lf 15435874344) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 123709622460577) (lf 16643981398) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277083) (lf 127556905664586) (lf 3277083) (lf 3277083))) (node (node (lf 88255274378863047984037892) (lf 14630469643) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564335817) (lf 1117002666804314170) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 16443441240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 7674566191972782178324) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3244383) (lf 7010456384819777716246) (lf 1138821)) (node (lf 57727112241189) (lf 1117018061242564708) (lf 57727112241189) (lf 57727112241189)) (node (lf 981897982089117834) (lf 125351037157434) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1117020816129425608) (lf 1130488178931875862) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302673) (lf 85771235573788) (lf 1044936279760633894) (lf 1302673)) (node (lf 12819226795) (lf 109961632350236) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 8265060189303468556360) (lf 6107586627) (lf 6107586627)) (node (lf 1728691) (lf 96766955749396) (lf 1728691) (lf 1728691))) (node (node (lf 2214780949) (lf 1144008872681259052) (lf 2214780949) (lf 2214780949)) (node (lf 12684992669) (lf 7114014760) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 981901273039814740) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304358887615) (lf 108862791794726) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 4362346527) (lf 1008918475777507404) (lf 4362346527) (lf 4362346527)) (node (lf 15369609417) (lf 900814489246040108) (lf 15369609417) (lf 15369609417)) (node (lf 59930430971941) (lf 136354475212896) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3408231) (lf 6272613645666841002010) (lf 2483134469)) (node (lf 783720904639398026) (lf 17046683659) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323533) (lf 1117018059967332410) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 137999447474208) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957261) (lf 1035913685531148316) (lf 1044936280431722544) (lf 5435957261)) (node (lf 106114751766673) (lf 954848890023739420) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307530389) (lf 8486529204579442917448) (lf 119311307530389) (lf 119311307530389)) (node (lf 2089207) (lf 12349259798) (lf 2089207) (lf 2089207))) (node (node (lf 120407060603027) (lf 123154362794042) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325167) (lf 13690830888) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 9150611997831264501844) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 104465416306736) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453079196) (lf 1035944471588290644) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 47833655337027) (lf 11543429164) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 16442818572) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391803) (lf 7969759128750899150860) (lf 3391803) (lf 3391803)))) (node (node (node (lf 106507) (lf 3375481) (lf 101165807943712) (lf 106507)) (node (lf 95119232770189) (lf 7084324429206577840156) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 9371864829330008408128) (lf 16040730831) (lf 16040730831)) (node (lf 140203773452463) (lf 134704671424600) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5570256915) (lf 9060401192) (lf 114361558089808) (lf 5570256915)) (node (lf 20669825044) (lf 119857237147676) (lf 20669825044) (lf 20669825044)) (node (lf 53332287348809) (lf 9371900864724097204300) (lf 53332287348809) (lf 53332287348809)) (node (lf 9445854497302812360920) (lf 111061009776666) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 88521223397517) (lf 954868683179196480) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 119853881704488) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332690051105) (lf 1117015860944044118) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244303) (lf 114361960628286) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 1106006) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 139649520484396) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 16443113520) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260743) (lf 828744804740546580) (lf 3260743) (lf 3260743)))) (node (node (node (lf 112710479126669) (lf 3359103) (lf 7305703376888051138596) (lf 112710479126669)) (node (lf 1433647) (lf 85769020981276) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 1008911876761583680) (lf 123709085556937) (lf 123709085556937)) (node (lf 679987) (lf 90169349013516) (lf 679987) (lf 679987))) (node (node (lf 172037) (lf 954857684640038923) (lf 972891875030270032) (lf 172037)) (node (lf 1107989974287270054) (lf 94561892663336) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622493385) (lf 8412724216084984234060) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105595) (lf 91270471270436) (lf 2105595) (lf 2105595))) (node (node (lf 2214846487) (lf 1144019867529101376) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 1144050653250650152) (lf 5570617411) (lf 5570617411)) (node (lf 123709555343520) (lf 123159932829786) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391773) (lf 14496284760) (lf 3391773) (lf 3391773))) (node (node (lf 125355869642914) (lf 1144034160575987719) (lf 125355869642914) (lf 125355869642914)) (node (lf 1044953874766045382) (lf 1008918473160097850) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 57731273498665) (lf 16443572328) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424597) (lf 6493992585651732906004) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 7453250300183650320406) (lf 1204359)) (node (lf 1333122667058085924) (lf 15436177510) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 51132458688525) (lf 136347495612474) (lf 51132458688525) (lf 51132458688525)) (node (lf 59930564976683) (lf 137998776385558) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1433739) (lf 954848888546885639) (lf 891803991993270310) (lf 1433739)) (node (lf 16040583343) (lf 8043699236229295472668) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 954873077937373256) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 111060607123476) (lf 2007253) (lf 2007253))) (node (node (lf 153937533648916) (lf 109960223064122) (lf 153937533648916) (lf 153937533648916)) (node (lf 35738356244511) (lf 981890277923356712) (lf 35738356244511) (lf 35738356244511)) (node (lf 120410684874907) (lf 116555346788436) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153061709118619838) (lf 11140841510) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 4362346513) (lf 13690830855) (lf 4362346513) (lf 4362346513)) (node (lf 15369576581) (lf 112161729380396) (lf 15369576581) (lf 15369576581)) (node (lf 1603340847750594596) (lf 9371981942711529554020) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3457325) (lf 6272613637970259607564) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1155205) (lf 3391851) (lf 7969732114849716273178) (lf 1155205)) (node (lf 95668988559498) (lf 864776894657396764) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465227) (lf 136347495776314) (lf 5436465227) (lf 5436465227)) (node (lf 15906676909) (lf 1103509463061299236) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805715085) (lf 10469212171) (lf 972874282844225584) (lf 10805715085)) (node (lf 864788446912544912) (lf 981870486714236956) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 13422641224) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161192) (lf 114359276273686) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 981870491076804746) (lf 126452897726522) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 35738356162593) (lf 1008922871206674472) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 136353669906516) (lf 69825498701915) (lf 69825498701915)) (node (lf 3318163) (lf 118759067680816) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 14228217940) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 119858310889516) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798918) (lf 16845537300) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522875) (lf 828759097855049740) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155211) (lf 3473785) (lf 7969903254934091546656) (lf 1155211)) (node (lf 97318390243469) (lf 8043555121041219354652) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071971074416656582) (lf 9371900858127027437632) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139654017433774) (lf 138001460740158) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 14161191059) (lf 126453166161960) (lf 1071984267011932264) (lf 14161191059)) (node (lf 12819308711) (lf 8486511165991677591580) (lf 12819308711) (lf 12819308711)) (node (lf 5973401673) (lf 1035940071327055948) (lf 5973401673) (lf 5973401673)) (node (lf 9445854496202495295672) (lf 127553684439066) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 103914386186381) (lf 105562445103168) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557105825) (lf 1026943867054456872) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332555800609) (lf 1144039658134208598) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211543) (lf 111063962566726) (lf 3211543) (lf 3211543))) (node (node (lf 3020202019) (lf 139647037456470) (lf 3020202019) (lf 3020202019)) (node (lf 12101532535098593321030) (lf 105558888153146) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 135805726941351) (lf 16845881406) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490121) (lf 6272586620770541846548) (lf 3490121) (lf 3490121)))) (node (node (node (lf 112711552966797) (lf 3506559) (lf 101166076379172) (lf 112711552966797)) (node (lf 7449485359) (lf 7822284264148849655836) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 8486529200181396406336) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 12349177868) (lf 2007267) (lf 2007267))) (node (node (lf 117108525670533) (lf 94567328825388) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107989973884518550) (lf 981879282806915112) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1117015867454554312) (lf 9150593979034708475980) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 2105581) (lf 104464611000356) (lf 2105581) (lf 2105581))) (node (node (lf 4228112411) (lf 109960491614280) (lf 4228112411) (lf 4228112411)) (node (lf 1859779) (lf 981879282807029804) (lf 1859779) (lf 1859779)) (node (lf 1859683) (lf 126458467762266) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 15972810846) (lf 3178785) (lf 3178785))) (node (node (lf 125355869642884) (lf 1026943867054456843) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979623499) (lf 13690830906) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 666609718919331852) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359063) (lf 7305676346494193844244) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 936849887495585812) (lf 548869)) (node (lf 10847144907794593103878) (lf 1144037459715145824) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 1008922871206674490) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835916005) (lf 1103466581033435156) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7527046286980775231620) (lf 112159246352395) (lf 8560262117887677497380) (lf 7527046286980775231620)) (node (lf 7449468967) (lf 105563585773596) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 1144019866924957760) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 11543085063) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32439015923739) (lf 1116987273641295912) (lf 32439015923739) (lf 32439015923739)) (node (lf 1117015867454554312) (lf 9150611993433217990732) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 1153058959936815292) (lf 11006623780) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10805829787) (lf 1144024265575612488) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 7822284272944942678060) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 139652607492186) (lf 15369789635) (lf 15369789635)) (node (lf 3162407) (lf 7969660049559096819724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3539297) (lf 891813891356016662) (lf 1597579)) (node (lf 58827831877675) (lf 868363) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432139) (lf 14630469690) (lf 14027432139) (lf 14027432139)) (node (lf 109412288176133265261609002) (lf 1130517866014703642) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433759) (lf 85767678558219) (lf 8560081977201117233194) (lf 1433759)) (node (lf 26941055115281) (lf 112160655638556) (lf 26941055115281) (lf 26941055115281)) (node (lf 51132995624981) (lf 13422477384) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523800679) (lf 130851816718356) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738740763) (lf 116553870163979) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696719620923834398) (lf 954873077803057192) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6510321755) (lf 119860995244116) (lf 6510321755) (lf 6510321755)) (node (lf 17249067201) (lf 104465013653546) (lf 17249067201) (lf 17249067201))) (node (node (lf 123708011454623) (lf 1117004867103031372) (lf 123708011454623) (lf 123708011454623)) (node (lf 1026937276964864194) (lf 8412670155297269645356) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 15369789605) (lf 1144040757645885542) (lf 15369789605) (lf 15369789605)) (node (lf 3375413) (lf 7969732107153134878732) (lf 3375413) (lf 3375413)))) (node (node (node (lf 188423) (lf 3342703) (lf 1044936278955327514) (lf 188423)) (node (lf 59926403964965) (lf 1008892084880736284) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989323) (lf 900825484362317888) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 138001058709546) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 14027202705) (lf 1144000076588236828) (lf 1044939579503476798) (lf 14027202705)) (node (lf 417811) (lf 10469687324) (lf 417811) (lf 417811)) (node (lf 103367511432038939215151174) (lf 9372062992111659581512) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775456473) (lf 87971265249306) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 15944730714125) (lf 1138746) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421881) (lf 1144030862041055272) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364418639) (lf 14630469718) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178765) (lf 13557497930) (lf 3178765) (lf 3178765))) (node (node (lf 11476967587) (lf 119852807929867) (lf 11476967587) (lf 11476967587)) (node (lf 127007486189767) (lf 9150611975841031946284) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608643239) (lf 16845635616) (lf 128108608643239) (lf 128108608643239)) (node (lf 3375425) (lf 1044936278015803404) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42333143965709) (lf 3375485) (lf 1044923081460269088) (lf 42333143965709)) (node (lf 130303739076749) (lf 9150359765465805717532) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750363153) (lf 1116998268757917760) (lf 53331750363153) (lf 53331750363153)) (node (lf 974931) (lf 138002668699728) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 136348770959400) (lf 8560262136579375169606) (lf 14161240211)) (node (lf 16577405079) (lf 1035913683316555804) (lf 16577405079) (lf 16577405079)) (node (lf 66526426865737) (lf 8265123241897275113548) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007675) (lf 12349341728) (lf 1007675) (lf 1007675))) (node (node (lf 720662262378037388) (lf 1035933476740448320) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 7121298999747529801888) (lf 15301640232) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 12986944728738600452128) (lf 868438) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522841) (lf 130855172161606) (lf 3522841) (lf 3522841))) (node (node (lf 6778331173) (lf 119853881704459) (lf 6778331173) (lf 6778331173)) (node (lf 119311039013063) (lf 1144019866924613690) (lf 119311039013063) (lf 119311039013063)) (node (lf 8781695141208057757862) (lf 16443375696) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293515) (lf 828750302298767380) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3539291) (lf 891794096388620308) (lf 548899)) (node (lf 15503581351) (lf 15301927012) (lf 15503581351) (lf 15503581351)) (node (lf 927853687049044106) (lf 1144030862041055290) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1117020816129425608) (lf 1130496974890811412) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590002182) (lf 774704906874748956) (lf 828759099599880230) (lf 81605370723245044590002182)) (node (lf 12819243183) (lf 8043681221830785957916) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7822338331533634011208) (lf 6107619411) (lf 6107619411)) (node (lf 2056371) (lf 90169885884436) (lf 2056371) (lf 2056371))) (node (node (lf 10256777031044682629126) (lf 1116987273641295879) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11585104749883086422042) (lf 119852807700520) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909905995) (lf 136353133035596) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902529118) (lf 96768163708966) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12819095707) (lf 112159514869836) (lf 12819095707) (lf 12819095707)) (node (lf 15369609411) (lf 105564659515436) (lf 15369609411) (lf 15369609411)) (node (lf 1035953273856082082) (lf 1035951066711900256) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408169) (lf 828747003226963980) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7158066364012550996100) (lf 3457381) (lf 7969903249436533407766) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 16643981323) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 1035953265466703930) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742821) (lf 1130514567882424352) (lf 7315742821) (lf 7315742821))) (node (node (lf 1187857) (lf 1008892087498440732) (lf 8560262121186212380714) (lf 1187857)) (node (lf 11215841098488869093392) (lf 8043735265026314502172) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1531274456545771540) (lf 9150566955237920948296) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16712130791) (lf 91269531746326) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 9328836666) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114341567) (lf 981896874993221672) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 123159530176596) (lf 6510321749) (lf 6510321749)) (node (lf 1157564758855778496) (lf 11409276970) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 123708011454609) (lf 1008922873824018516) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276964814980) (lf 9371900847131911159852) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 9003074085041039229092) (lf 16643981418) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506485) (lf 7010528436916257636364) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3424627) (lf 738678306127511584) (lf 1368199)) (node (lf 11068532857727317475340) (lf 10469310492) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 7822338327135587500096) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 1130517867088445482) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570207763) (lf 105562176487464) (lf 972888582535184458) (lf 5570207763)) (node (lf 20669939748) (lf 8412697168098940895260) (lf 20669939748) (lf 20669939748)) (node (lf 48934106603593) (lf 954875278302806092) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956185273) (lf 96767358402586) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10478164982626875817996) (lf 139647305891898) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691389089) (lf 704552) (lf 106115691389089) (lf 106115691389089)) (node (lf 105785658228184424395685918) (lf 1035951066443415638) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293453) (lf 15570763880) (lf 3293453) (lf 3293453))) (node (node (lf 12013854883) (lf 123154631229526) (lf 12013854883) (lf 12013854883)) (node (lf 1035941177416278150) (lf 1116987273641803820) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 135805324288199) (lf 16845684774) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522881) (lf 909804096851623948) (lf 3522881) (lf 3522881)))) (node (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 7969759141945038684196) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 981870486714007580) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 119859653066816) (lf 114912858317001) (lf 114912858317001)) (node (lf 1007667) (lf 82472767504396) (lf 1007667) (lf 1007667))) (node (node (lf 1946329107) (lf 94567328596012) (lf 7969930299621600002122) (lf 1946329107)) (node (lf 12819161239) (lf 1144000075715657756) (lf 12819161239) (lf 12819161239)) (node (lf 6510288969) (lf 119860458373196) (lf 6510288969) (lf 6510288969)) (node (lf 1007709) (lf 118757993938976) (lf 1007709) (lf 1007709))) (node (node (lf 846764701413179532) (lf 12886040640) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 9445602264933327044768) (lf 868392) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345441441) (lf 17046683734) (lf 141302345441441) (lf 141302345441441)) (node (lf 3293467) (lf 118761215164496) (lf 3293467) (lf 3293467))) (node (node (lf 125905692565667) (lf 14630871130) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 954875276826345530) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 16846094424) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 7969714097152671875092) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 693636812295585814) (lf 1204357)) (node (lf 57727649128487) (lf 1144039658738401380) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 126450683002938) (lf 1679437) (lf 1679437)) (node (lf 136355080093896) (lf 1130491477466808342) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433745) (lf 864776899690758172) (lf 1071957877524906022) (lf 1433745)) (node (lf 16040452267) (lf 9150485866255372320796) (lf 16040452267) (lf 16040452267)) (node (lf 6107586579) (lf 918844282260521032) (lf 6107586579) (lf 6107586579)) (node (lf 9224480056518695862450) (lf 12349243412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972877333) (lf 105562176487482) (lf 5972877333) (lf 5972877333)) (node (lf 105565801250972) (lf 475176) (lf 105565801250972) (lf 105565801250972)) (node (lf 104576584825608357357895706) (lf 1008922871206690900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310388927) (lf 111061815083046) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4362346525) (lf 1008918473160097803) (lf 4362346525) (lf 4362346525)) (node (lf 13758963845) (lf 109962706092076) (lf 13758963845) (lf 13758963845)) (node (lf 1603340847951945826) (lf 139653010145376) (lf 1603340847951945826) (lf 1603340847951945826)) (node (lf 3195179) (lf 7969687071156861091852) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3457383) (lf 828750302701420570) (lf 2483200005)) (node (lf 783720904639398026) (lf 1144050653854679160) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15906480269) (lf 15435874362) (lf 15906480269) (lf 15906480269)) (node (lf 7315693613) (lf 792723702625468452) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288604689) (lf 85769020735495) (lf 7305766433879904206896) (lf 3288604689)) (node (lf 864788446912544912) (lf 116558702215196) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916693) (lf 125357748158536) (lf 14295916693) (lf 14295916693)) (node (lf 2023655) (lf 104463671476246) (lf 2023655) (lf 2023655))) (node (node (lf 711654513434574986) (lf 123154631229498) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 17114325151) (lf 1117004865827602472) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 126458065109076) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 108863462883376) (lf 3219847) (lf 3219847))) (node (node (lf 8265006124671624773776) (lf 14227767303) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56629748359235) (lf 1116987273641639980) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 16845471756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440955) (lf 765688908775505932) (lf 3440955) (lf 3440955)))) (node (node (node (lf 221195) (lf 3408249) (lf 1044936279357980704) (lf 221195)) (node (lf 103915460059277) (lf 7527046286976412385308) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 954868679890862144) (lf 13893198023) (lf 13893198023)) (node (lf 139654017630414) (lf 16845832286) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 10134659219) (lf 123154362794024) (lf 1044949475108126800) (lf 10134659219)) (node (lf 12819308723) (lf 9150566931048665137180) (lf 12819308723) (lf 12819308723)) (node (lf 66526963769431) (lf 981896874993303628) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 114359544709146) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 103914654638235) (lf 954868683447631936) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744801) (lf 14630469672) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332690018385) (lf 1144037459110920278) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 118760007204926) (lf 3260687) (lf 3260687))) (node (node (lf 8338730055520019054755) (lf 704523) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874311) (lf 9372062976718496792620) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 16845766704) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342663) (lf 7305586274501646270484) (lf 3342663) (lf 3342663)))) (node (node (node (lf 112711552868493) (lf 3383707) (lf 7969786163542802956324) (lf 112711552868493)) (node (lf 3288719403) (lf 10469457948) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 123158187999296) (lf 114912724066449) (lf 114912724066449)) (node (lf 13651140118577370775602) (lf 91268860657676) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 696341) (lf 954857688331354156) (lf 1044953867785846872) (lf 696341)) (node (lf 1107989974287270038) (lf 864785690750451752) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136904298930389) (lf 8486511192379956658252) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056429) (lf 93469494558756) (lf 2056429) (lf 2056429))) (node (node (lf 4228128799) (lf 1144019866924613643) (lf 4228128799) (lf 4228128799)) (node (lf 1630403) (lf 864785690750566444) (lf 1630403) (lf 1630403)) (node (lf 140752589619360) (lf 9150593986731289870426) (lf 140752589619360) (lf 140752589619360)) (node (lf 3440925) (lf 127557845188696) (lf 3440925) (lf 3440925))) (node (node (lf 1026915284114751620) (lf 1144034161180262490) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 1026932871938015290) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 16846225512) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473749) (lf 828752501322055700) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 7305703369191469744150) (lf 1335431)) (node (lf 1333122667527872548) (lf 1117019160485757030) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 12249124504285802504266) (lf 139646433148986) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 61030076801067) (lf 1130491477735243802) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695883) (lf 954848891969896476) (lf 8781541983078813581350) (lf 1695883)) (node (lf 1450033) (lf 8265060165114212745244) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 8265096218100487585864) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 114359142055956) (lf 2023543) (lf 2023543))) (node (node (lf 153937533730838) (lf 109955995090955) (lf 153937533730838) (lf 153937533730838)) (node (lf 69823350956091) (lf 1008911876090232872) (lf 69823350956091) (lf 69823350956091)) (node (lf 137453652033738) (lf 14227783764) (lf 137453652033738) (lf 137453652033738)) (node (lf 1153061709118554302) (lf 127554489745446) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6510092321) (lf 13691314252) (lf 6510092321) (lf 6510092321)) (node (lf 15369674957) (lf 9150503889449974857772) (lf 15369674957) (lf 15369674957)) (node (lf 1603340847951945764) (lf 15301689444) (lf 1603340847951945764) (lf 1603340847951945764)) (node (lf 3178801) (lf 828750301761896460) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 7305658335394219212826) (lf 11074183301)) (node (lf 1417261) (lf 918820090991149084) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 139646433312826) (lf 5436465223) (lf 5436465223)) (node (lf 15906480301) (lf 1130496976098770982) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 10470121500) (lf 8560262124484747264048) (lf 11879456909)) (node (lf 105564995960976) (lf 1008892084881113116) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 1117002666804592712) (lf 52232775720983) (lf 52232775720983)) (node (lf 206716307161176) (lf 118757322850326) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 981871590588432522) (lf 126453166161978) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223028272) (lf 1026937269984591912) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690001999) (lf 139652204838996) (lf 53332690001999) (lf 53332690001999)) (node (lf 3350935) (lf 11811930160) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1117009264881107028) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 9150566939844758159404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 16442900502) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211583) (lf 7969786150348663422988) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1269899) (lf 3506553) (lf 909815091967901728) (lf 1269899)) (node (lf 130304007577765) (lf 8412490002516081475612) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 981890277923536960) (lf 1712209) (lf 1712209)) (node (lf 1144045712428351662) (lf 1130514570432561222) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403111059) (lf 1105960) (lf 972881979425620030) (lf 10403111059)) (node (lf 12819308695) (lf 1008892085552283676) (lf 12819308695) (lf 12819308695)) (node (lf 8120901719) (lf 112157300277324) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 130852219371546) (lf 2056315) (lf 2056315))) (node (node (lf 88521223348365) (lf 981890281211904064) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 1035951066443415592) (lf 106115288670369) (lf 106115288670369)) (node (lf 53332555735073) (lf 126450951569494) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227927) (lf 114362497499206) (lf 3227927) (lf 3227927))) (node (node (lf 6778298403) (lf 139646433148939) (lf 6778298403) (lf 6778298403)) (node (lf 1477237858288402505) (lf 981890277923356730) (lf 1477237858288402505) (lf 1477237858288402505)) (node (lf 131407143297191) (lf 16443293766) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162443) (lf 828747003763834900) (lf 3162443) (lf 3162443)))) (node (node (node (lf 6346382602072256233604) (lf 3539327) (lf 1044936279626416164) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 864776896133988380) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 125357211287616) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 104463000387596) (lf 2007251) (lf 2007251))) (node (node (lf 85771907383428) (lf 981879282806915083) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 1008900880973791272) (lf 16711688377) (lf 16711688377)) (node (lf 123159866671304) (lf 9371954907919625748556) (lf 123159866671304) (lf 123159866671304)) (node (lf 2105533) (lf 108862657576996) (lf 2105533) (lf 2105533))) (node (node (lf 6375596059) (lf 981894675969933323) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 1026915279751823404) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 9371981937213971415130) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 130857453863016) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 1035951068658057312) (lf 1368103) (lf 1368103)) (node (lf 58829979607107) (lf 1117004865827602490) (lf 58829979607107) (lf 58829979607107)) (node (lf 66527500738601) (lf 1130496974353940492) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408215) (lf 7453250299084138692628) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 548871) (lf 3440987) (lf 101165002637332) (lf 548871)) (node (lf 11745419427) (lf 1144037459110920203) (lf 11745419427) (lf 11745419427)) (node (lf 120410416455883) (lf 1035944469373550650) (lf 120410416455883) (lf 120410416455883)) (node (lf 128108608659657) (lf 693635714730115092) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 253969) (lf 9060401163) (lf 8781695104366632828964) (lf 253969)) (node (lf 7449600047) (lf 9150449837458353291292) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 136352327729216) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 82473304375316) (lf 2023603) (lf 2023603))) (node (node (lf 116558702747780) (lf 11543830572) (lf 116558702747780) (lf 116558702747780)) (node (lf 11585104751532957909034) (lf 1144008871808172072) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1794139) (lf 9371972922318135263308) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 127554355527716) (lf 2089087) (lf 2089087))) (node (node (lf 10805829783) (lf 954875276826345483) (lf 10805829783) (lf 10805829783)) (node (lf 14295834819) (lf 8043645201829859950636) (lf 14295834819) (lf 14295834819)) (node (lf 15369789603) (lf 8486529217773582450784) (lf 15369789603) (lf 15369789603)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3375461) (lf 909828289865531414) (lf 1335443)) (node (lf 58827831894059) (lf 1138794) (lf 58827831894059) (lf 58827831894059)) (node (lf 114912724082829) (lf 1117012562409111610) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288167125515646877738) (lf 137999044821018) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695903) (lf 85771235803164) (lf 8781541985277836836906) (lf 1695903)) (node (lf 35737416605713) (lf 9150503880653881835548) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531274456747122770) (lf 1117002666804428872) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 8523800663) (lf 84672461881366) (lf 8523800663) (lf 8523800663))) (node (node (lf 85231410240267290920763402) (lf 116557561364538) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070832476190) (lf 109956934729768) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241869909) (lf 9150566961834990714964) (lf 6241869909) (lf 6241869909)) (node (lf 17249018081) (lf 108863060230186) (lf 17249018081) (lf 17249018081))) (node (node (lf 106113677893777) (lf 116557292945492) (lf 106113677893777) (lf 106113677893777)) (node (lf 954875284611940484) (lf 954857686116761644) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15906709733) (lf 136354877866086) (lf 15906709733) (lf 15906709733)) (node (lf 3391797) (lf 8560027917512914272268) (lf 3391797) (lf 3391797)))) (node (node (node (lf 319495) (lf 3482023) (lf 855768597904474138) (lf 319495)) (node (lf 26941055082509) (lf 1026906483658653724) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 8265042170506912530496) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 1130507971483648042) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 94560953106443) (lf 972886383511928902) (lf 1204243)) (node (lf 1466531) (lf 1116978477548617756) (lf 1466531) (lf 1466531)) (node (lf 103367511432038939215151126) (lf 8043735291414593568844) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775456441) (lf 90170288537626) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 136348502523962) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421873) (lf 123151745466408) (lf 106115691421873) (lf 106115691421873)) (node (lf 69825364418591) (lf 1117012562409111638) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195149) (lf 13960151120) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 119856096297046) (lf 12013838499) (lf 12013838499)) (node (lf 927851487757353094) (lf 9371972904725949218860) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805726957799) (lf 16443015204) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408193) (lf 7453340366678639755276) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42333143932933) (lf 3391869) (lf 1071944679627145248) (lf 42333143932933)) (node (lf 6936768500368374268044) (lf 918820090991296540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553310987325458780586000) (lf 1144019866924793920) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974899) (lf 1103512766159634536) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 139647037456424) (lf 8781623065464292442182) (lf 7748434236364146507923)) (node (lf 12819259559) (lf 126454307012636) (lf 12819259559) (lf 12819259559)) (node (lf 5973385289) (lf 8412697194487219961932) (lf 5973385289) (lf 5973385289)) (node (lf 2089211) (lf 108862389141536) (lf 2089211) (lf 2089211))) (node (node (lf 846764701413228692) (lf 105562445267008) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 9445602264933595545776) (lf 1117018059967332392) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 12986944727638820388896) (lf 136347495776342) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162395) (lf 114362765934666) (lf 3162395) (lf 3162395))) (node (node (lf 6778363941) (lf 14630469639) (lf 6778363941) (lf 6778363941)) (node (lf 128107132035271) (lf 918844280247222330) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 13959651408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342667) (lf 7305631310497920057364) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 936830092662407188) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 15301640203) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982156300426) (lf 119852807929914) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136355080093924) (lf 134702523645972) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1187979) (lf 774704900767711243) (lf 7305703377987562766374) (lf 1187979)) (node (lf 16040468655) (lf 8265042150715703230492) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 918844280918343752) (lf 5839151171) (lf 5839151171)) (node (lf 1859795) (lf 91269397528596) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 1144008872412823596) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 123151745237032) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 139651667968076) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902529086) (lf 12349390886) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12819095703) (lf 981896874993221643) (lf 12819095703) (lf 12819095703)) (node (lf 15369674947) (lf 9150449846254446313516) (lf 15369674947) (lf 15369674947)) (node (lf 1876069) (lf 126458870415456) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 7010456379322219577356) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3506533) (lf 8560199059796312801302) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 16644137080) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15906513101) (lf 125351439925306) (lf 15906513101) (lf 15906513101)) (node (lf 7315742797) (lf 936836691678330912) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731789) (lf 1008892084880637963) (lf 936849889374634032) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 8265096193911231774748) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531274456747122708) (lf 123158724870216) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 2040055) (lf 93468555034646) (lf 2040055) (lf 2040055))) (node (node (lf 87421711769747) (lf 119852807700491) (lf 87421711769747) (lf 87421711769747)) (node (lf 140200686117039) (lf 1008918473160097832) (lf 140200686117039) (lf 140200686117039)) (node (lf 6510321741) (lf 9150593983432754987092) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 127554758180906) (lf 3162371) (lf 3162371))) (node (node (lf 864779649745649808) (lf 1008922874092453972) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026937276964864132) (lf 1008900880974135340) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1892455) (lf 17046683754) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 7305676342096147333132) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3539315) (lf 8560027928508030550048) (lf 1630343)) (node (lf 97318390292645) (lf 1144000075715117084) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 112163071557696) (lf 14027448523) (lf 14027448523)) (node (lf 13503584176538181550126) (lf 138000118562858) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1812127763) (lf 105562444922920) (lf 1071967774337515594) (lf 1812127763)) (node (lf 20669939732) (lf 8486484144393913319452) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882133) (lf 116561923440716) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956054201) (lf 12349292570) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10478164980977407000588) (lf 900825487650652224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744825) (lf 136347495612456) (lf 141300197744825) (lf 141300197744825)) (node (lf 105785658223678075989245982) (lf 123152416637014) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3162383) (lf 15973417070) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 125353386082390) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 1144008871808679980) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805324288167) (lf 16443064362) (lf 135805324288167) (lf 135805324288167)) (node (lf 3547567) (lf 8781559983183671934988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 8560054952304818077732) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 1008892084880883740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 9371927879724791709760) (lf 123709085573325) (lf 123709085573325)) (node (lf 811091) (lf 84671790792716) (lf 811091) (lf 811091))) (node (node (lf 237589) (lf 864785695783780396) (lf 972888576495386698) (lf 237589)) (node (lf 16577454231) (lf 136349911810076) (lf 16577454231) (lf 16577454231)) (node (lf 8120967257) (lf 9150566957436944203852) (lf 8120967257) (lf 8120967257)) (node (lf 893021) (lf 10738188320) (lf 893021) (lf 893021))) (node (node (lf 1302559) (lf 1116998268757737479) (lf 1302559) (lf 1302559)) (node (lf 9445602263833815416992) (lf 16643981352) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 141302345375905) (lf 1144050653250650198) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326235) (lf 13959413840) (lf 3326235) (lf 3326235))) (node (node (lf 125905692565637) (lf 1117012563415990362) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638143177) (lf 112155958018106) (lf 15638143177) (lf 15638143177)) (node (lf 66527500755045) (lf 2007134) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375445) (lf 8781370836397368541204) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 7969714098252183502870) (lf 1335429)) (node (lf 57727649128485) (lf 1144039659006836836) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 7114244154) (lf 59928820162635) (lf 59928820162635)) (node (lf 136355080077512) (lf 1130494776001740822) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695889) (lf 900805696709787676) (lf 7453376409769309945894) (lf 1695889)) (node (lf 12819226791) (lf 7822338307344378200092) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 112163608428616) (lf 14698586323) (lf 14698586323)) (node (lf 2040053) (lf 104463537258516) (lf 2040053) (lf 2040053))) (node (node (lf 5972959255) (lf 105557411708939) (lf 5972959255) (lf 5972959255)) (node (lf 1564735) (lf 136347495383080) (lf 1564735) (lf 1564735)) (node (lf 104576584816600607743361050) (lf 1026937269984608340) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061709118619886) (lf 114360350015526) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 6509830173) (lf 1008918476045942860) (lf 6509830173) (lf 6509830173)) (node (lf 15369674953) (lf 9150485875051465343020) (lf 15369674953) (lf 15369674953)) (node (lf 13134568226422340206628) (lf 9372063005305799114848) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3309867) (lf 693631314737446924) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 7305631313796454940698) (lf 10000375941)) (node (lf 95669055742090) (lf 774704900767809564) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062963875027697804) (lf 1117019159478976570) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 134702523777060) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436088337) (lf 10469212167) (lf 7969885249331675054128) (lf 5436088337)) (node (lf 105564995961004) (lf 9150539909450900865052) (lf 105564995961004) (lf 105564995961004)) (node (lf 14564368533) (lf 9150611991234194735176) (lf 14564368533) (lf 14564368533)) (node (lf 2039929) (lf 108861718052886) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 125351036928011) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287591070) (lf 116554004594728) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6241755165) (lf 14227947604) (lf 6241755165) (lf 6241755165)) (node (lf 3227907) (lf 111062486171696) (lf 3227907) (lf 3227907))) (node (node (lf 1008911880453079184) (lf 14228185172) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 47834058006599) (lf 8412697176895033917484) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808365639) (lf 16442884116) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473723) (lf 8560054939110678544396) (lf 3473723) (lf 3473723)))) (node (node (node (lf 352267) (lf 3424633) (lf 7969885240535582031904) (lf 352267)) (node (lf 130303739125901) (lf 7822194192156302082076) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 116561118134336) (lf 16040714443) (lf 16040714443)) (node (lf 139654017630382) (lf 134705745166440) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10403094675) (lf 125353654517800) (lf 1044953873154637912) (lf 10403094675)) (node (lf 12416606375) (lf 9371927859933582409756) (lf 12416606375) (lf 12416606375)) (node (lf 6510288983) (lf 1008918473160179788) (lf 6510288983) (lf 6510288983)) (node (lf 9445854497302812229816) (lf 118757591285786) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86322065875085) (lf 105562176667712) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 1117012562409111592) (lf 106115557171377) (lf 106115557171377)) (node (lf 53332690018337) (lf 15301640278) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293455) (lf 12751454270) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 1138774) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 918839882200645690) (lf 57730333745223) (lf 57730333745223)) (node (lf 127008828350631) (lf 2007224) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408201) (lf 7674521155976508391444) (lf 3408201) (lf 3408201)))) (node (node (node (lf 95118293049477) (lf 3408255) (lf 8560081973902582349860) (lf 95118293049477)) (node (lf 3288719399) (lf 1144000075715264540) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 9150593972437638709312) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023669) (lf 93467883945996) (lf 2023669) (lf 2023669))) (node (node (lf 5704491029) (lf 94567060389932) (lf 8781695132953935151192) (lf 5704491029)) (node (lf 1107986675349635222) (lf 900814488306286632) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 136903762026697) (lf 1008918473831350348) (lf 136903762026697) (lf 136903762026697)) (node (lf 2056381) (lf 96768029491236) (lf 2056381) (lf 2056381))) (node (node (lf 6375612447) (lf 954873081225707592) (lf 6375612447) (lf 6375612447)) (node (lf 1663171) (lf 900814488306401324) (lf 1663171) (lf 1663171)) (node (lf 140752589553824) (lf 125358956118106) (lf 140752589553824) (lf 140752589553824)) (node (lf 3490077) (lf 130856380121176) (lf 3490077) (lf 3490077))) (node (node (lf 125355399856260) (lf 1144034160575987723) (lf 125355399856260) (lf 125355399856260)) (node (lf 50033081294923) (lf 1035940071326974010) (lf 50033081294923) (lf 50033081294923)) (node (lf 66527500754985) (lf 16443621486) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490133) (lf 7305658332095684329492) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 7969786155846221561878) (lf 1597575)) (node (lf 1400875) (lf 1117019160754192486) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 1008926169741606970) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 61030076604459) (lf 1130494776270176282) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302663) (lf 954848888546885643) (lf 8781559997477323096102) (lf 1302663)) (node (lf 35737416622125) (lf 8412634117704157593628) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 116561655005256) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 118757188632596) (lf 8523817079) (lf 8523817079))) (node (node (lf 153937533730836) (lf 109960491499578) (lf 153937533730836) (lf 153937533730836)) (node (lf 69823216705583) (lf 1026926274868150312) (lf 69823216705583) (lf 69823216705583)) (node (lf 137453652033690) (lf 1117009263874195540) (lf 137453652033690) (lf 137453652033690)) (node (lf 1148555360443678910) (lf 130853024677926) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 87046201075363972919820304) (lf 13690830859) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14295867525) (lf 9371864818334892130348) (lf 14295867525) (lf 14295867525)) (node (lf 15638241507) (lf 136354743648356) (lf 15638241507) (lf 15638241507)) (node (lf 3211569) (lf 7305631306099873546252) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1220741) (lf 3457387) (lf 7453250302382673575962) (lf 1220741)) (node (lf 26941055131685) (lf 954848888546983964) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 16643981370) (lf 6376005711) (lf 6376005711)) (node (lf 130307430383788) (lf 1130500274633703462) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 14026940557) (lf 1116978478555529244) (lf 909831590682116158) (lf 14026940557)) (node (lf 105564995944592) (lf 1026906483659030556) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 1144024264971468872) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307046488) (lf 10067099670) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1286173) (lf 9329000506) (lf 1286173) (lf 1286173)) (node (lf 175926223028256) (lf 116555346772008) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701911) (lf 1008926169741606998) (lf 69825498701911) (lf 69825498701911)) (node (lf 3449251) (lf 127555160834096) (lf 3449251) (lf 3449251))) (node (node (lf 2885984291) (lf 1117009265149542484) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 8412724198492798189612) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 16845553686) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277119) (lf 8560081960708442816524) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1400971) (lf 3539321) (lf 972865486751203360) (lf 1400971)) (node (lf 103915728511117) (lf 8486276978811053899804) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 1008911876090413120) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712428351662) (lf 1130517868967493702) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12013723795) (lf 327691) (lf 8781560015069509140550) (lf 12013723795)) (node (lf 16577454265) (lf 123155772080156) (lf 16577454265) (lf 16577454265)) (node (lf 53332287332425) (lf 13690912844) (lf 53332287332425) (lf 53332287332425)) (node (lf 1040507) (lf 90170691190816) (lf 1040507) (lf 1040507))) (node (node (lf 103914654638229) (lf 1026926277217255488) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197695665) (lf 15033172008) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332287299617) (lf 15435874390) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 118760544075846) (lf 3277079) (lf 3277079))) (node (node (lf 3020234789) (lf 1008926169741606923) (lf 3020234789) (lf 3020234789)) (node (lf 14027399367) (lf 105560230330426) (lf 14027399367) (lf 14027399367)) (node (lf 135805189808295) (lf 16845946950) (lf 135805189808295) (lf 135805189808295)) (node (lf 3195211) (lf 7305604288900155785236) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7526974222789667537028) (lf 9060024331) (lf 909817290991157284) (lf 7526974222789667537028)) (node (lf 4228243499) (lf 8043645193033766928412) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 1035933474525855808) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007219) (lf 108861046964236) (lf 2007219) (lf 2007219))) (node (node (lf 954848892909928580) (lf 1008900883591462956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16644571321) (lf 1035922479140667432) (lf 16644571321) (lf 16644571321)) (node (lf 136354476007636) (lf 8486529206778466173004) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007277) (lf 111061680865316) (lf 2007277) (lf 2007277))) (node (node (lf 4228112407) (lf 1008916276754251848) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 94565114003500) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 14630600794) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 6272559594774731063308) (lf 3244321) (lf 3244321))) (node (node (lf 10846892702916925472774) (lf 15033491552) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 1144026463994478650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731139051561) (lf 1130514566540247052) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424599) (lf 7969759133148945661972) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p38620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce6116808d23a21e5239ac8610f250fa6030837708250a966fc92251bf2486416e82a51b7e02d4023827b23ca489c6e88057011a31ac3a887530eae1cd439c873b0f2a1e244219221042a37d413d91f1054647d46f1861f0c9a16bc2dc8ddf23da0bf408b861507d237b28fac6e90d121a041fa915b243617ac2dc91f4a3e3070402b86e90d121a04116861f1bc6456c2f591f0a443070402b804704f608f4116861f2442486a913c05f052608dc11d91d704a6009c0dd921d238e477c911c0551b8147863748e4b22b63922635c04704f64782152d2191bf2371416e827b0dd206248e4834d012a026c0548293035e04fc91282a523ae01ec8ed840f1bc6488c6e88dc12256187c63582a916a5488e8f49222a44b111c225921a854b472414980a90136011c13d86e9054a0fd420992110052471c8f4808d0ea61ce43c48dd124360704910c5b904090a961528de2a41321443c442a5827e4724149818905ba09ec02c922123b6482430f82a5244736fc6e080cf24450a963748dc122562d4c1528bb8a447011c04687510e6a37043b4912b0251488602c804704f6487c04687510e6a1e546e8805904f6070430f822d048236d290fc0b11b6948761088dc8a4371ba46f1915b1bbd48668f28dcca3d7011404691eb0219485e16681cf0611485643a87b0a427030c2b581b6a42302c48f391c31b69483e05a8dc4a41b0b34905d1990d7548268df8dd0a40f05cc0bc8e1c8f3b218c3a342ad8f3a0ab288dc6750de2446c42452058e861c428e2c675238a209a101c08d0ea61ce43c48202a407218c3ca520183560dba8fad1f51b4547fe0b88143011a01b48fec74f10c21d128e1c44f23851cf6046873d0eb147ee3a9808ca3f302341df87530fa321443e84e43808e012472151c380b61ba48e151f782ba06ba8fac225186947ce1b884c3078146ee02e91baa3e31b9c5e48bcb0c862f4a3cfcb6d044a2c52155c06b05561d1c431879ea3df113c055475d90a21d728f6c6e71912320c3218c80a3d71d7442887528f4702343ab82af0e761e8a8f4c05500ae38828f3c0b91bd146de02d815d236d1dae420876aa3cb0b6c6ec4aff8dce2c04583864315fd478e0f28d4aa2a7454c15551e1811a1d4c39c87892379477e13b804723bb02343a987390f1207fa8edc15323991e164308784a3b3218c3b451d78dee1bd48e9c26d04e2017c14991d2a3ab09c48e9c1c5047547464318750a39f0624373828d06a20cda8e6c6e92397017409c51c98dce06241a68336a38f06348d551c590ea21228dfc05f237d470e213840e907721a441d51c1851a02f415c478b8f16023439d8756a3771ba48dd51bf852608da0f9c1f3002e07ea045c05d237502260458089237b07040ff51bb81ba04f28dcc2ab0f3b02343ce88610e9d46de01b807ca36b12dc08151b3809a0a5c0e1820ea363442435c51af809e0dd41e551ad803200ac0f8474390e61d0c432c8650de146ae37491a980ba04f2885c69f2215469e37991270ae146160538336839f46143d841cd839a073c34a51678622459a8d2c69709ee182436951a389521fdc35e87418e8221728d0c69b0e09467e29881970ac54676091814aa3371a7c8c55175a2ea1ec28ccc8550f4f21a43d3473f90ae1cfc3e4833c8e630a7419e44698e621fac234518f8d520ee426245658de215948c78866a32f1abc34b872905fa1b5a8cad13f00591f163a187c4a327067419f51918fe2463e434881ca31b066419f518b8dbe1c423d4c7a9067e462639f87c8a30f21cc8c2c8750f49460e16791418de245043d4484d909a19d28c0c7750fe721643f94803900621d43b8517f8dce1aac38c517d8f5a047c3b1c7410ec545ee26d8f5ea2f3202c41187b88fdf1fbc8bbc875100545d643a8852a2e706ac2bc47fb90ea1fea8b8d16b0d2945be3ba916d90b21ea28b5c027005216328b4c073035205a28b3c1a700e605a2119c293046545961488234903f1584242c85710b2207a23dc47b012e12128b1c7210da94586266915f8912129a8aec01500520e9a896c37d2259456e030845506fa104a8acc0d501f9455e8ab8f6d07aa3d7a36dc7270db5455e8a58f7107ae3d728aac0fd004e07da8a9c78510c21e728a8c6e70e4a453e1878704a29b025c05381b0a2970f641e98f62a293013c1e3475f8fa621043af5147809e11541e485cd8b86173434a5145813a028c01651438de220ac8a0c85910d544fe0e381c90d2944f60278455078d44ee3688504a273036c250480f8d5a1b620dcc861101d06ce0dc8093036544de34b86daa26b1a5c35586d6a2670304898c35d057944be147865ca25b018422a840a8adf15bc382512b9bc6143c6f851298e561c12892c06106ee4492893c451009e0f7c1ba83c8a24b1094227840aa2471bc419e886710d21f1a890c3130e09447e1888704a23b14a437183fb0c5e14443788803223721d44325119852a08da88bc6bb0b2e445642a882990d220a2889c68b0cfa444631e8704a21f1b8c29483fb0a2d443623884790155442e35d870f2213214c883c87510e5441635184dd0d79440e0728136a203440469684cf1aa1440626a84e11a3943fe24c849b005943f635e90fb8cce0b3262fc63116d9311e29286e30a7212342884c45988a135426c8c46988b31142758c5ea1f3319463b84d31895) (q (ReplayFast.packedGroup 6 0x37e42238dcd008e1d4a3b4c5090d021a242f586e90dce37346fc8ddf1c2635f46f845099b82034c3b484590a12376a3b4c28915fd142602a85091c36034c02f8289046e08f4933824f043e390c72487688f13003c94387488ed3378c3a9cdcd1bd237246da8283006610640598709a3fa01ba069c0d30a13396c4218e2281a71a3434080d305f50c0638483010a11034e6e880d31b821ba46ed8de31bf20c0c30f8e131845034e3a980c1051e1a34340913105e5002e3ef87950ed2143c37486dd0dce37346ed81c10606002c06982308ea7386c3c48c1f1c4a387405b87531cbd307e72f8e1b1ba21e243a98e271c56307c71980b71cc938ae73080b71c59307e18186f30aee143c60f4e279cb202dc7154e1f9b8a02dc6f44e0d8156008408847898f1209fc13e8e408f13389c723475388b2390c21c91e9011a1d4c3aa885110821e243df8e0d1c3e025c710c28f0579387e19c84591c8638f41918e211c3d38f622c8e431c82388614786e703824a5c1024e0d8ea2218c3b48e471c963884727850f1c19143657a8af3063a2c1a284c50d0a12446a3e2c0bf02d91d3e8dd87c488d30234234874e9c4f0a0c71e4e1b88a6397a421c17f0306386c8dd8e268eaf10e4946464f811a1d5c40b88430e16193a6bec70b0b7235f2956c6e90dce0c0c3858c28a557023495487509ccb114c7324c1f8dd21b9c6148c1f0a7e303a72dc17b02fa396a93dc27d237904b60a1927a81a730a4095812d07fe186c31087090a6e034c068911aa553218c3ef52a780be0a24055440f80c2103a952c0bd01554a8e06081b09c1b028c088817b0152027402a8027018e035411d812d02520c0c70652a1817a499294fc6e908270184209528f96d62db43218b70a4cb013414580aa87fb0a641fe4e5f8dce4992635c17b00aa31aa72ec09701520ae2724d29f1cba392421d928f1cbd4a7e221843d1c964a3c7304e3f84f20a0c71f529d8c8630e294dc61f060630e2933c28924cd4a6604b82bca52f16bc32b5295847e021a949c4570cb54a4614d865aa51f114c946c6e725170a5432d52898986303a3acc75901194a1e4288736a50b12dc27e4e29896e1412706ce2902823832941c093014a0ae293dc6e90dce1c2c2878ad687fb1b9c93d400b84fe0c0c005800d025a0ff41185281898647aa93fc74f01190c9e18183268f171e2c100527d814a196a425c869109619d28f0c03d01f90c8e18183229c9b029c0528afe93971bcc02b805300b238a46fe8e4b23c2470c26185771c9a15644e5527b8bba197a93cc0a5057949de14682f2a3a3003c04691d10e651e5e40b8796a4eb012c088818f05e549ce1ce81f2849f071412752718152120a3e0c17b00aa1f02935c04b01aa49aa937c1c504d949b6025926b830e04423eac7c30fa949a61a582bca4cf016c1288236a4cb0a3c32d47c18646049c3e088170ed947f68fe808ca4c700e412981c503e149863a8808ca4bf0174063813aa473017c91c424f80be093c11c525d85b60daa916d22d1bd905be01e816ea4b701040f8422b860608aa92cc525091a14e428952578a72362a91dc0c1247549560c69253851a0cda91dd1bb0d1a1a048e7923b05f549460529242a49f015c115413980ba1bdc374828b056a024c05e8139249b46ac06b816ca4970a8c1a1518980ba1bdc3748015007a00e409d813d030a05b23c7d1890f1d492618e833ca48f0a2411d524590ee1ece43487b2a487024c15e5235817a48d2920c6d105fd48fe06082bc878f013c2288375078d1d363cb88170e9948f605e825b056948ee14582bc8fdb215c3e4473d8e7a1fb291cc1cb052208ea91bc0ef01ea2aca91ac25b057148ce35d92318de221544348866a45f1eac3c8c8470f2148b66df81171b8948ae24584e90a4e468a3a0c7410fed48a62428562a44f1a7c35d480590d22012912c3e708fd488608a8dba90af216442b52198eae023290bd1cf23ad2006400882310f51fc643487f0a40f0b0c1674b8b8dce2dfc5e7831d17151f16346868105f51ec63e287b08e231a9c29f8710a3eb0b0c16651f180ba08e411b8027014a46aa8f6c18523b546ee0c591baa3bf017437480d702ae04ea8dbc0bb236d454e373829b1c2b114c32d487390ea21cc8cd4087810e3762709d12b1b8131ae06791ea9773114c0554b0184ea09dc71e4087810e486257fc6e70cb51cee06b91c682df070c0f84089812e196a043c0870e760a6c8e491bf241e05bc00a91c723d20b746e88089243a37146df803d03f7044c6dd416fa37e05bc8e391e90e760a6c8e4920f010e37440448215243a37d42d481fa81130a6c37381c10112477a0b7c73b05361b9c0b788c7814e196a0b7c0270e760a6c8e4920f010e09dc02386e7066e0ce40f8921d118e46e4044c4390cb5021e39d829b239209dc8df86e702de021c57f833705ba0ce463591ab004e00540f8921d22a602223c9c2c3242d1cee152816f0dd21cec5dc8b0116fe085490e81251bea37048d58027002a16a40fa473b854a05bc6fc81fd237e1ba434486810e762bfc30f82dd18d646ac013801503e248743c94c6ba40e384c0b88e1495ff05bc714817102e638848dd8e188e770a946fc91bf05ba472404d80a91ba2187c39d479395fe17ac8ad8de28e7705bc3748dbf1bc605e42098dc1005246aa152c29d0549) (ReplayFast.packedGroup 6 0x14c155470980a61c223c5c0470f15080e023820290d31b7c9024867815e47fa431c37d228d08ae02b822a90c30a0c6354859888a47ca428c6df221521362f69156908f00f48aa4845988a43e23c9c6e50f25210601e81f08c531b8431446278dc2189a312c6e10c49188e37086228a331b8c28c45158dc61452288c6e30a21049e02a812683ff011c0ff406f80a601ba116c057045904a602a8128877f01241df406b80a601aa200c05908010ef602483bc878301241e0412b80aa04aa102c047040908060238200821b011408643ff80b20ffa201c059080501b6029806c8463015c118440580b21012386c6df0e190c1e37283068a2f1b8c28b45138dc6144a186c6e506190c2e372830a86131b94184470f8dbe1c3a117c057045d20fe42c884c8fff21643ff482b90b220aa411c86910cd1dce4348772801f214400747dd90c249fa397c8610e5d1f3e43087dc8f9b1f3c3e647bb8f9e1eea3d7c7cf0f5d1de63e787788ecb1f3c3b2482190462082405c82310151fde41187f68fb7208c3ed477790461dda41cc847107d20d642388348fd3211c3f447d9908e1f62416c84710591cde43a8736903321d441c47c38f86211240bc7c310311e0e40b8782902b210440a473390c61cca378c8710de121ae43786f090cf219c378484f90da1bc2424c86b0de119d642786748e6f212433a400f8e6e003a399c733001d1cbe397800e9c2f011c93d47bf82e21efa6bec6e324b11c4636f871098df1ab48d24c1f80be4592119c05f04652f7634b91628db71a5c36d480f8d2e203a205c0610815021602d80848103016c04045ad8d3216b2206c061081910460308410841f0134107423b80be08ea11ac05f046908de02f82368473017c11c471f8dce1c7a38ec6e70e391c6637387188e2f1b9c38b471b8dce1c6a369c6970da512e634d84b88a3f1ba428f45218dd2148228ec6e90a390f2602783c880ff016c03f407d80b601f2041c05b0105044602581108dab1a5c36a46d98d2e1b6236bc6970dad2e4602e9102826f017409b413580ba04d209dc05d0275148e37485228797013c1e543cd809e0f325c5c05f248d210e0bd8842970f0df489e47e78e461c123efc6390e091efe02a80cb0282049a3cdc43108fd1e563d58769908e1e6a0fac3610e0a18e40fa47558176016c03f807d035e1d5431e8767861e09a23aac0bb00b601fc03e81b1035e18f413191288ea318f4134474f8e560c3c88847478ad606ca1e7c04f079d1b76368850286db030c23f436586da1bf41b246218dd22b4a284c7c30fcd07ee6ec800b051a1b9c1a59243066d04e64308766811b014c0588247006601aa005c139001607ec6f18ddb00b206148e68151027e476c8dd8dd51b7e487c6da8dbb04f201140bf80310a1201ac3a388630ea20232284c23d04820c068f88dd083f7376c6f181390e9e48e437986f706d6002c8dd8dd51b7e371419d830103f5023604684451be10c066e88dd50dee1ba436e86e70dea477c6da826d04822e2c5c38b9116ea186c31083011be104e600591bb0d1a1a0409c82f506ba48ea09cc1391bb50ff61378325817a0af209ec029075904e63a7828b2472002c6f18dd1027a37e409c80c5057a111c13f91bb1b7e01146e2817500b20c940468113015e36ec8ef8db4827348e46e8861f088e09fc8dd8dbf008a37140ba8059051637a470f808d0ea2218c3ca87df064a04e411e822d001a06fc2008dc9083248f46da43258eaa21043df827f1b8a05d419c83250e1637c209ecdc502ea01641459239009a017437486e707fa386c3b485090b5e197c10780a7004e04f23a7c74f00152d6606b802c81a701140238e16801737046ed8b590606002c91c80d317ba3762069cde301a637e25eec3fd1bbe1ba41708dbf1c264a246f84b59801648e46e84aff81820a2c15c49f3830e02aa463c35d1bb11da614586e70b96195a3a9c1c303ed14266e88e1f1bd2377c6fa827f087601241b883d523f10ff622c83fc8647017c88c400b9b82002c6ed40d3a5363742005cde30ed21d4c19180d31bf237540058df1088e38fc0bd868d0d02143c38582fb030e015428480bb035e06dc09f815d0aa236ec2a580cb103204a43e1876e8a131ba437389f30a12487c04a808d036e1d542a88841102a152a3b4cde301a60c8c0058dcd1bf2375419c80470ed2384c6f8870b0dd21b9c5ac926324391da62238dd51c7e05ec02a8df1243e1c2c046875510821efc192475381a6375437986f701a60dac19186e90dce37e46e28e131be20cec3858c6e8a13017c37b86f523aa08da191c32300160a5437388c686471bd437b80d30016017c14a82370476071413883230176007471f817b00aa1d5c055845308b2390c6ea829500be08ec0e286e71b9a479c90e929704050c8e069800b00be0a5411b823b038a08f43ab8e3f02f601546ea8dcd1b8a483c90e8047067646e2127c0a724f9002e6f180d31ba2375418186e901a638fc0bd80551b9a384c6f88047088a002c43187510f0e1ef4046824f17ba0aa48de424f82f60ce4191412d8eaa0232069cdc11bb6378c346868105f6093c06981870dee37e47098df11b8a4ab46e8926702d204b46da424f9c9a034e6e08ddb00aa1424069805f051208ec00e8237047a499c127817b0ed22bfc3a98de295ff031422880aa8ea7))) (q (ReplayFast.packedGroup 6 0x5329d7c6b10e2d4eb6395914ea5d71abc30886d28feb1fd4255866f0ce6166c9bd82ce8feb1fd43fc882d0f5e4baa9d5c57f0b294ea6332866726c54d5e359832d26ad4e9e3738df90536195a9d2c69f0d714e8e337859a8847213c3f48422a5b745b441592db059d4e86189863d00f609b28b4c47700e645a43818436a73f0e241cd802c827b005409e539d807602129cdc6ad27331ca436a53978a6a03c49b25395848e3eaa9c9c27d0fb94e469868562a71f11cc2bc538d8fee129a9c5c533250d266631b89989f033f947ee81431f014e2642a87a7240d4e1e16793858f5e217c35e53838c5e240a9c0c5370a5626429bfc05b00be09b4133863b26914df62cb937b905a1eaa9b8c31100b601749b85379a2da47d21fcc3f707f247429bbd14123e94dd642a93738f4e47d246bc1df03ce235a7f1c57f0b2d3f6e030805d0a413dfe02f8fdb1efe050c0a28fe29eff3f6c02d805f1efe05047cd5371835605a24ccc63113314da602d8021002601749b4536f87f614429b6c4e326d7122c2545369820605aa9adc06100ba4d6a9b3c0ef01ea22829b2c48909a212a29b1c4a926c30b3c9afc7af0ff14d7602d805d02d14d6e24b8522a6b3004c01181f0a6af1c9438d53558b821a529a9c30f00b6004c02f802322a24d468fe826e8c4b18c4112830d0c4a4d3e41c87b6a067213c41685949fb7016c02f805d1f1640cc0a38fdaa69b09b49a5c09b011e0af29a4c013004607da9a3c6e510454d16513863112154d0e2fe88e0a6831b94998533f890610da99ec2c323054cee3a084a8907f20fc43c53398136023c15c52c7a58e212299bd2e5094d3e860a28fa085230a440e5820ea66b0a2c994533380760202998c631044a2194997d215060d4cb637c86f303a307440e98694a657015c13a9218a653070c10752e7a5ce0c4c03f5327818a1202397c047037a1cba992c0c126470d7415a50ef80b211143ee505d816202d4738505ba0ba43bc2ac905aa0bb15542af905ca6431a94387531f81824c760c480aaa63710a438253198a3e449285ac35d069a42d2182c6e5060a212a1ddc0cf02f2011493091fb23d61ccc90483bb04094c5e19f87c70f921e9c42b90fca62b17ec65c53138bea17bc65a487390e6214a988d1150d754c3e2bf859aa477010487c474d8a1e0ffa006c241001908c601e8102801b01ac3a6924e800f111c30f82810166106403687450e6a1f3c2008403000e003491d812504614c36410886aa617017c14980aaa613038c8d453078f8e0cfa982c04100594c0e3918716a603162497fc6b50d29112e22585b1077d4bbe22a92ee857f098405e8080856f0afc04a82b6a5fb45b43e452fb80f605b293dc31724f54be62be8596a5ef122426584a8a5eb158c410887aa5e71ca4382410781ae04d2080c107002a0402978c4f525bd4bbe1be83c8a5db20ac41e52eb85a20ebe338859a874b0e9400c83aea5d3109423d52e7817e0202972c7f710d54b8e29d92e18a4a158a96fc49709714b763169258a5b719c42ca45198a86146296cc31d06154b5e39585708c4f213c41c8626a5ab1a3c2d6804106f20e9a3dac7b522da481a8d1c4cf23454b4e0d58368a5a31fc429f92cf903a1582966c58700594b2e29d8514a593015402c92430916201c963c7f309514b1634f86bca5870a4c19b52c18d321f7a95ed2bd059d4afe2c38585005949fe298927ea57b199c35e52bb892e147295cc6850a39490e2939242a56f1fb419f52b58352068c05552b381ee053a958c4cf250d4abe41c884ea55b0c5c19f529b8de2198435e529790ca0b0c90a830ca51b48c435c48098fd22022944c2c30619496602c805724b14a1e91886bca4ff0154029927d8332053293ccd7d24f2201a93dc19106d149e642b86bca4b315fc313524788ae1962921c48b0a2d48ee02c84470fb9487e02d80bb0155481600a81f0a08f0dd41f09148a05700ec03f5015807a07da809d01302f240aa809d01520260604823501582fe05ec0c19014a05705f40bd902aa407011426188590ebe04328ffc14700d547f634c81f6a3f3114c32c51f78316037409a51f3851a0ae28f4c0d7030a054409a51e7826a472c072851ca3b70ae48eac0a908fd473606091cd23ed17662b781b28ba7174c2ec8694a39b46dc0ae803704c2041c34d835aa37b1acc38b51a5a4f206ba1c0c38106fe1a528b2c37b074d0d6e1b1835b0e09458e06282bca2af009c07e515586ae1c120ffd20903fd451e2928848a27b0a3c15a5135851e0ae24f9c04b13e544c605281aea253031423f511986a20a3491f5111831206ba885c30302f6049a881c041074d43e61bd83aa85df0bbc17486949ccb0b0c1834e61a3ea073c1834e5f805607da72cc7c70679393636886169c9709941318704869f0d3c3824e4986ea4522723c02b0751390e36885009c830a6c32e4e3f86ea0f3a71ec01d03e109ae22c83cc84cf09ac38182669c670a6c38983369c5b00e405d826302c201f2715d1430b35389e2d483aa9c4b0b7c34a4e238b5207ca70fc0bf0862020270ec375075531ae37887cd067d0dee1bd83790d29311601c8265086a020243ac17d0fb921c6390913490df21ac4108560855709dc10880b10066091c155486d818611f23dec0d502211d5601b815d0ea90be690187bc85e30bc434382f88557) (q (ReplayFast.packedGroup 6 0x1672a27c0a30122513aa23d44727f95186384810b11ed517e4399226a8bb3d0c7a483d31e8d516e12382aca8b308449e854578d561b4aa2ac04d04ee09d478554538142007411e823528a239cc11f8e76a8a309041238ef4a89f10bc23f5295a52a3742a26c63b0c2d512e00d80110d36040aa24c0a3003e4a7c0fd536b8a4e4daaa23d4431d414e169c29206a88b007c00883ab0c720e9aa21c01b002246d2a20c31311fd50fe1e88616a87b199c167543b87a24f5a934c04d1d1e0284048828304ee3a5c9348e92a873120c74e4a1d943a180446c54378afe18b42cb54358b0616b29f5d3eb1e3950ce05080910c2e18ec15c51dd84ee010c8ee54318afa165281bc5a9202917a63d382d28bcb17a434185e49f3f027c04881b69f23007c008869b0d320eaa713c01f0022389a714c5a927b1283628e8136936f26dc81b81451f3d26de0a381411f21267634c87050c7226724a7c69f0e1913ae466894f09d6134c4ec494f809e26dc4a78f5e936f23341e983d514561afc42a87f1141a26dc296916113a5283650688cd08c226741e88a23873a185a506c8cd14560f541e986bf10ba208442a882908c226741e88f75283e38a47519431073a283408985630dde16542bf8a22a8630f541e98f7507a2233427d519b863a466aa17c6850d260beaa16c37107fd50ae04f801b235150a642a94278f4e0b32a12c1e523e94e269c486bea84750247458e6b2833050c7445409a81239c40a28ec4a813051c0a08e6ea7bf20a40f386350b39253e1e888cd0a05246e04f8091036e4fd2442c05300b2221473d842b1e89233604f80912812506446686d11236253c0db84b727e9253e1e880a10122013400f80111e1e0eac46e85a9057a4f7a48dd409119a1b44a0c809f01220134025801b002206dc9fa80e905e2040c18b84f71236253c4fe94218f52481aa09c04f1e860f547a6523d891212ac3f8881d12bf14b42b148cd92be027ca0c8091036e5024050804d0096006c00894131d823ab475489fd09ee040c4668e87042a084c44e8eb11d560ad412c923d02d9504e04f9419012206dc777895f28320244a0480a1009a006c00889fd022613dc0818ea31d1e233410a82bd1d25257ea09895ea83f013c0258ec107aa3adaa0ec04f1de20f54773541b809e17e41dc8f6297bb1aac5ee5419a81250543688f4aa82f18ec8a854158d5e0bf49cc5413809e3d84a08c3d51ef1503e0fb940d8c761c12a05c0f5095d50267b988dd12be11740278011003a25fc1f9940b0c1607dca04540b88ba013c1f9860b141950260f2804f00963aac9fc8efca80f084479d5405a6f60b32a01ce8d022a3aaaa00ceb1022a3a4a9ffc04d00963ab402681151d1d27260268ef292ff25fc4e484ed12f125fe26b84db12fd4ff69fd89d292bf274c4af93fb809e012c7b98ebf097e3d829fcc4bf13a54fde7a481171d654fd67728e9500964fce0898eb2a7df3aec0898e9ca1a70bf40db495f92be4f5c7b749ad813e02440db8311036123560258ebf1dde044c75048cd91aa0674466495f92be434c4d693eea1a71b441f890d2a7e3196c2f453ef8142027c026804b05e21abc9cc8336a7db1f3443e53eb84223cfa9f4c63d03f14bee18992faa7c31e9c16749fd92fe06744a7495fa7c21b449f482fd12bd27e62da8e8e92bf1aac9f589fd12be013c026819d12fe4f5c7ae8f7113f23c5a4afc0a30122253c241804f009a3d747b8895f1e2d27f604f8091036e028c4b1c4831dd5257e2da85ff12c64f744af49f98b6a17fc4fe93dd13f14fae04f8091036e2354466819d27ae3baa9f4d3e1135b13dc1f589aca7cf3b8410a8ee2a7cb028404882bc9203077c0f28900924703d449153e3a6be481a4d6c09f0122006c00882fd036e040c77593e3135a06744a953e381ea3a729f0c6ab17ba4f841f88f46a7c3028c04884831e8d4f7e77c82111e614f76027804d27b7160c2f353d9802200740fb53d78146024424153d5809a012c19682f0a7a703d497b53518e024d429e8c2770f154f3e0c58110a79b11641e4476d8ba24ca2093c0a7012e06da006c0cb028a04a2004c30304821db40938001001200323b6c76d0ed61e5c3a5822b000601aa006c27500194f2e0bc80cf02194866022818124314f261c28694a78f03649e2c01701f94f0e048808f06ee00fc01653c184fa08123e1c03f07520eb425b83f28c9b1f0c32653bfa56e1afa9dec1ad08ee15da9dcc313269f05a40b680d72351206622b83850819189639186a10d461a744e989d71abe18946a2871b0e2e0c5c19983350c82194460c80ab1aca2064377934f092e347429a853327794d3e33386630a3e147409083f506124d3c31148198d461adc40c862d0c5e355c66f84770ae20e741c985009033199c33086630de221943dd88190612188c09083f50a41189635086a31abe4ee418b8333066a30644eb89d30e461a7438b86410ca202ac31285290a564ef666f8ac508ee4cc695a85768c4b359433386610cc64cc45d993bd19be18f431253bd8cc2198c1fd862f109e20e431153bb80e610da9dcc69d22d31c8c38d462588ee359428391690c4a2ecc03a93b787d210da8b4c5070242048c56283e922d14ed608882faa76703bc07a8ab0913b03bc07a889c9c1b012c70653b190aa20a42ca4cff8afe160467f48039006) (ReplayFast.packedGroup 6 0x51f4382524f821651947774f9586be0bfa0ffc1bd04ee08440ff91549c8700c41e88e431f291d7600f80a3253e105404f80910ada4c6c1ac81af027e055403687490eba4f2c08681811db13e561e88f91288a007c05180631f2a4a7c00883a7249e1054059805307aa10f4050809f01220134021801d283a3c742b6931b28220d640c081af027e0c4c03682350e8a4e4c797524f87a2141436886cf283a26b43824f9587a2117400f8011074e511421b4993a61a159a275c10b1f2a264c4c484c309d53e5623089fe9e4715a43824e2780aa014c02b80a1013e006c00e8e271cde39dc11a83130269389e02a80590122004485a92e7084e3b4a622c86124c122e692787972655097ea2480a1013e024400d835f0e0a0aec189825f026a502445c48f7a892028c05080910da2458ca1984830c2e0ae434c93ac9147128434a4885828e05047ca434186824fe40854789a85e12e21a0c10b28ca3dca141c46b05060d0408a8f488683012c759428380963acc085947f290611ac6eb80e927ea376408583d1013e02443e98f47087a504c1418ef90682246c0d7856d1e9606043c48415110a228c38294450b4e13d430b48a3827e013478780a1008600740b083131cf608d4059806d28ee3c8a3c4c56d1bae376405180a1003e004400e83a7075212c42d389890e0a05840aa83131cf6147c47b82350832102c1218f28868301342358f0f07a203a49fa87d31e8e0a0c77c81bd2826520c00f80110f120d041d485a729011e2623580e927ea06ac07788a2868311ac20a8885019203a49fa810b013e024402181b1027e520421a84291cf63d14059806d06e21e22141c46b188a39ec0299483009a3c3c26480e927ea064408583d1013e0244021801f002210f41ea9413016616a471383a9082a4fa448d81af09ea04fc7a5895713b201b40c086bf0e8a217c3ee87cd04ee0a0c1a053e980220f4400f94130b520ea400e93e91bae3764a408011003a4eb40fc5481809a11ac6eb80e927ea376402589ad29021c12622c04d08d6375c07493f51bb2027c048804b1889520e026846b1bae03a49fa8dd9013e02440258031006a39ec77c8c459c5a3114382856d036e52061aa82f0a8ff130c7a5546b884a11fa0ffc1ff0e91511e04f8091002206bc0d8807d00fe10d49d65443886a0ea2a0dc24700d54f5e04f80911f3e06bc2b6932382c21c124bfc55112fd47ee4bf88aca16b027c00d815b02691e6e05180910f3538f60088e3c840b0d7c15a410b809e11ac7a1810b040a3b9c027804b1c2f044c75b497f8ab213aa22fc14708bd218602b81c10e65117e057806c840b013c1028f5f00963adc06483d11c2e117c9eb8f5c88bf3e7c027804b1d6e0d347a8817f009a3c4c1ae8f3504ee25fc05c845f23d621840298ed102a639fa22fc45f13fd385e02782051ebe15ac0258eb71ec20604a3f80c912fe06ac17f497f809a013c789804b1d6e027c04881af03623d841ae856b03023cd47ae8277017210fc44391ea840b013c02581151d6d042e027804b1d6e510c02794471eba25fc235804b1d6e3d0c6ee8ddf07a2007c008811302163b9c2b68f6128fe51ac38282050c7a18ec1d44205887e01340278f130142024470b820504ee0a0c79a90b505750816a0d804d009e3c4c0508043003a47ec90482052645506e050804f003a015c991c2351e4d385e0508091009e02e49918f34840b070413e83d11c2e08142d78615283551fe0278f5d1ec210fc2b6804d1e2637746ef83d10142027c0488043003e004400e84f5288a0e9c382841506b206bc09f8161062639fc11a8053006202cc0368f2728ef4e4c3a2546d8e0a51ae1ac82fea88f25fc027804b1d6e11aca2381131dcd511e027804b1d6e15aca21cf61097a3d7a4bfc04f08d625fc7a150d3a1a615644ff50d389d627fa4bfc04f00963adc1e8809f012225fc7af85030226434c77351cd80a609dc05887588eab47348db82570ea946d613b91b4a873028c04f804b003e006c3748dbf253e46ac2618e13138546d613e8f20a2ab091c03747d38ad64f5a235d46d07a2004400f846b074e12dca219447009651aa235d46d003600448da846a8e7b012c0bb81811d5111aea23944328da11ac39e91552872130c0c085510892028c050804d00863a7474794811d461094218856b0b6a3a6c7358e8b10b202bc3e987d1102a47ec2a682850e0e196c7525439a88e510ca36947708d6455426184c90bda1b441ee87d910b649a635f89d8a2ab012c743473d88d60f4439e513ba86626769f2835f86be455239ec0a3012250e2235d44728861124a3b946d07a20f54751947f073a11ac2a8913a88d752041ce926900963a1c0c08dbb082a0f44050809f0122010c23580b701723a2c749913b0ada0d7415a899d062606ba235c73d08d5520602980591cd610ac74d547fa88651dc1ea8ea328da1b44a1f547d86b205540d7547b8e821afaa21d46d2886013c74c54798f5e0b4aa3bd46d28ee12dc74a54778022006c0818e94a8eb1a8c35e54738d764664167546da88e013c025946d1ebe519475e546da8da511aa38c0a30142007c94f946fa392002aa36c04f009651b475b84bd13a551b625d89d2a8d7519474354698e561c141ac8574a8cf02840488f9127ae458ca2793ad0571519626189d28f1707043c55463a6f6)))) (q (q (ReplayFast.packedGroup 6 0x134426b84dd1a5d04760d893ad035d042e350857d27621aea066c52f083d032608580c9019a012c6df83d1009a3af475683d307ae3aec76094671d623afc25d8e291d56084446940cd809603246df828307a2027c048804d003e0044066811d027236f47568ea90fa61e047cf81b11d760ce41ae813f283e3ac47148eab0e0a0aac2d394431cd904e6064804b019a50ec8698eba823b03344d6804b0192042c23583d101460284048804d008600747568ea9023a04e475d847d0f3610542128e6d1d7200c4221837108be1d143e783ff0a0e50ac753886704fa08ec75741398192012c0268ead0506042c235843d283e25fc05b8e291d5600d40de81391d6209dc1008e6d216a07fc7538313028222b2100c97f08d6051c123944123f504e63808703009636fc4ce40cd819a012c0648dbf07a236f41008f230f36389c736804b019236fc0668dbd02160a0c1008f230ad63afc39e84491d5211ac1e8809f003600c4057814704063b04102823d062647fc44e81350e8a12c475381392632003412ac50f1d710816064804b009a3ab408585b5089236f46df82830142024471e8eab03d60814758420380960134756804311ee3ac413b92610f3a506c0358eab047a38f2100c3d1289d07fe08e80910096010c00890b5010201f4753842b02c2032c75c8ea906e205c48e8411d8142012c00e805700a63abc736825504690336064804b1d76507c0668e291d55033602580c91d760f441418dbf02163e44a0f86d108d644ec75880b907aa10f40268ead0992010c01a81bd0422238c43f88d304ee0ee41d986a327a2080435c878710a6217439987fb0ec6033408e8177098d05fe0a9807e819307fc1a08283040611ac085817f01920f44141820306821f4c36885ed02fe132408583dd0fb2216c7b784c324d1097e293848b094d03261e880c901d23bac3cd88f71ce23b8c82e804d1dc209dc02988d503021124940420382fe0f441a08283021611ac074804d03fe0ed41dd820304be13ac77085b513a2130c46a44eb87a201343e98f170b6a287212fc3d109d6097ca2794651edd13ae05180910ad21e044b1425f87a2007c008825f07521ad49ee425f8b5e0f447c883bb09d61c1425880e9009a010c3ae8ee11dd61e6c2128e711dd2235412f844310b2060477187d523991d76051809f0122007c3e98359035e4f5c0aa872f886e1b7628f84128777007c00883ab07764f7436485008ad315a42b68eea89d751c46e243bb809a0ed41dd85b51e2e1f4c77043bb81ea26ca101c6c907a213d446684c30406273c1da85ff11a50ed67b887d31de1080e0518091009a0e749ee847d13a23dc42da8f1683ff044c23541f58e1a442435e417f88d6044c0bf41eb837a51620bfc10b07aa10f41e88341050607fc0f5817f0dba50720bfcf910122007c00894711f3e26b43c0817f07521c142d3863b01023a120bfc34d06ba51c47c8804d002200743828435085218e431e8e751d0a39e473e8e8103ea1b4430680b904ee05fc02c8e730b5e084410141eb83fe042c1ea83d11f220d04141846b03d651c42b683b507763a14a23843503564f5a1ddcf910da238a41dd85a70c2d0eee3689471087a027c048804d0e0a3e541ac81af27ae0c4c0aa8e751ce639e4a298e6f006a06f405c827711020eea1dac3410ada0a0c1e8810b07aa3e4400f8011074e0ea427a84eb076a3a12275d47101220044a238081035618ec9eb43b586820f4400f8011074e12c41d4828328e2042c21e8f91009a38a42d392e70e0a14747ca835928564f5c7378e751ce639e402a8179037a084405c91dc83d70f4421e8f910122013400f80111dc23714a0e8e710da244ec77180b904ee0ed41d480810b1e16a411e8edf006a06f410881eb1dde1e0c261888724310ed61e8941d0da2185c1ce850083ff042c1e8834108d6032414180310166390c27583b509ea1cbca0e8ee90832288c6e2804d1dc20f447c8801f00220ea42d385a91dbe07fc4ce8ee28e5f13d41e88f91003e0044a38856d0e5e0ea43ae85a728d91d761ea8f6b2822106426189888e5f02cc031805307aa10f422e80a1009a010c00e8415086e18f411a872f1e3a3dac797941106e209f4430818124c11cbe02980a1009a010c71491330e5e3c3479e8f371e4246d40c0837118891cbe021945528a251821dac3d11f22007c008801d076a51c47cf89ad0f020d74382872f0752105431e81f51c9a02cc1ea804d1e3a3cfc0ff8f068e5f02cc1ea804d0b4e16ac78e8f6b1e7e3c1c20c81fe876b0f4400f80111b8a5074368875d0752169c1da872e8ebb0e743c244eb868211ac08582831c860f447c880a3003e4a7c3ae924f09d60e7447889ad283a1b443c248f18e0a1b3c3c08785a87e5072275c75d09d51e061b08f9e8e5f00441e8801f0752018c7c8941d0b5244ec76f82711dc6091c47f846111e10ed62c7805307a23e4402689ad1dc250742d48f951dbe3b8c0de82770422091c0f587810f0a1cbc1da8200a49f028c00f842908191d76235810b05060d04059803107a23e4406480a3003e493ca0e941109861d74206524f868211ac08582831c8613d400f80a3253e12c4059803107a23e44064804d249e38a42b692e7082a10a43ae8f9509863cf478d81ff1e094b9e00f80a3253e3e4404f809100220ea420585a70a3e) (q (ReplayFast.packedGroup 6 0x201a9e4c721279153b66ce85fb197553ae6ce8635179542d685a86610cda4e1aa74d227222f445c42a8671284d539e3339404a9cb18cc435484d909a1afaa71c197029553863ba877922da1bc433682cea9bf4dec97c4eff8a623bfaa69c1df29a5511629d944495fb079c0f28afca9bb1ad4a6dc58b0d2953660f381e51609535e2a1853b1aa55356347868529a9352634f86a31a91535610585eaa503066494054d38d3e515a88ad1150d7153461bb94cf807e0ea285ad2871092199c85a54cd8d7a075c42654cb83be2d6a9d5d4a712fd4df69be82d283d702d40f553a58a6e2912557d3a50a4a14ac55753a59a4214c4556473f8e7e1aea40fc81f27494c4631693112755528614e94a08fdf149c3f7538da71a20ba57ac1e703ca2bd2a61c5352985450e8a193aaa99303d425454c781ea515a87dc7af21f553163199336a987149c2968acaa983064498b54bf8d424a1aa5ec6430d4a1c32a5dc48b266d52e62a18d4aa96f149c299852d19c952d607a93b080fb02ec03e54b389920fcaa58c6770cf6178259ec1df167952be9b084aea95b079458354ab8a7e1c32a54c3b90bea136435e885b106a16ea8e6c5810c864732966c5ad07424b32a53d37b05a5264e0ce8992a94b1ad417b54a390d61fdc3cd54a183220d0a9e4c6ab0e2d0e0e1c193c8a8f351e4378549f8b02190c311549d8f5e0b42a4dc45701555266342851ea92f115c2f5549589c2524e07b93b0a923523ca488a970a5e2abaa48c5310a6e3322a47c5330a5a14d454e548d807201fa626cc4d0a6e29eaa45d37b05a1521641788310f5e1fdca4282d0a91313849d8d3a92761521e34f86a31591521633984ac98cf1a8c6335483870a1632a40d1990d7151f60f292f8a8ef113c206547183ca2cfaa36c7ad0f5e1fdc378866b0959519e359871a9c5338a4256523d8a7e48f2a32c53f272151861be845508195166370857f0c5a450c2cb46278c4e283aa2bc84d0d79515603090ff09720ddc07c802ca8a71a9c2a18868a8a30184a27c377005951260cb8a80890b158c24286b896b3018425c837716b1511e0148412a88b14fc6a05443861e47faa20c0d701f950fe3908e70a87b28c4a1dc9ff0a7e274a659c6a3196550e60138029047602a420953cd814a029c9e654338526063419b52cf900a4b3aa15c0e9240d50a60909288a83f00a400c8102a83b009c8d4447588ea02aaa08c01f2821506e34b87270e0948ae07a922aa82703a4090816aa823028c20953af8e464eba989c6e10b021a844259312a7f312246a2471f8d661c7a0e7c1cf1cc94fa6372933ca7bb0c7491391751cc94f5e3fb882ea7a7481c8cc9226a7a3115c14a93cca79f074c0e285aca79b08ec0158412a27744ec43c53cb89c24f062728caea30f461c38753b18d7a4e4e42a93838f4e1fc471e536d8ce612a29a8c0c309054cae0eb931fa8521afa98ac6df1f414c4e42a86baa61f208c424885522da50f435d52e5a5ca12b2986c6d11dc94bde35685e0a5e745b416952e78c8632e2965c6431b1d4b263218d34909b17a442a446b909a11aa3f7c48b24861fbc25352af808207da94bd2fd06854a061a187ed0d7545fe244917e903745dc40d5269803207da92cc6770e0948660c2836aa2ab12248aa5203803a028411d51ff8d2e4bca8fdc0a5036d477694481cf23e921ce43986bca39b0ee42dd46298b02190c31451bd863a30628dac53f0ac546c62f585e30c1245228d1c0a10059467623984f90ae145fe07b91558d46468a8a5c7af059d44ee42b9226a1a72bbc07b8d3aa16b45b41675039830a02aa7d0c82310aa489a7cfc31d0f253e5636f882310aa4e927c8c28905793cde2578f2fa6be0b4a4bbc0c912ed3bfe0cc814a9d0b0254049823b004e04d2738c6ab0e3539be0cc8c869c9b137c27084cb194d390e575862d15c5189e370862d0c4d38f62548e298ce60b3a713c6e5252d189e2bf86269b571b7c34f9286996f48c435f4cb389aa4a1a4cec8df1339002613c8008821717bc0854c458dfe4d423aac6f50ea90c9e0c0920284ff09fc1934c1f8066455252ec52d27a5288e293936c943b18b49d549d18bde4c524e7c28d263d1466246851893671494965422b84fe08aa42cc04910b12626147913292ff18b4987496381ba4f3a47fc52d25ed23de29392c891e31ba409d80292396029c209818d0015237e0278ddf287237c23c2c7250f09234e3909456915b18dc9c148878e4245fa442c5250a5e263a440c377081921fe02a805725111da63b48a2490cf3bfc1088f368ed3219c370862b1212213c02980570ed209340ef88de90cf1b84315863b141e4abc92c4861853a0daa3eac4f30ae11f4e0d585768f3703d49b2478789ea1b5a3c2c32d0e3907862f981e10c6a4be23c1c027002a07da3c0c6910bcd1d7634982f68e7b07049e047098a4e1c22399c7331b3a18cc68547338c5e18b468147098a6a14cc54d4657910a3e8481c46558d521a8c3538daa8ae7031406085728ad31ad41e544eb8d6a160c2f0446b9ee2452c7ba445f996e4c4c659443d892e147a20fc0b308821c221ebc52b23390eee34a837b076b162c01643418d3e46c438642ab8b924f32141c1cb183d0816072851b2351080e8de8336840308040ef81e514b9080651b81e7148d07fe32a80a90cad06f601d807c8273) (ReplayFast.packedGroup 6 0x37540438db4ac1f0b0cb0641e383c647d286ec1df21b9507637286e1187930a637186e518514e5631b863117f1428e10f8e64a1430624af281b6a0db1bf40b6506ba1424e548354fbda83a08d27d9c52d16893e967d290a31f7a090c83a4fa59f4a08fc1238fb29f4b3e94120906cac1b0c74184560b9baa002c94a8dc896132c242998b0a856b023c04d82b4a71704cc9c55609851208da926c705249a05a2183c225060d11f6049847c810f46fc04382411ba156860e3925aa89f06348d45205804e48126b3cd472b42359a39dc8df02d205b402e95ff01ae1cec01f944f0015581e74f96059d7a580e0898eecac030a4c11d5295a37e4a52affc02b004e1ba48d491c7014e57f694f800aa4eb49d417b47a98f520b326b0c6551ac157ee14b820eabf30c7419f50ddaa6a4bf48fa433ba0be437419d90baabef127c8a2c51d0a3e10340999144abeb04c428f55f38d0a5412af8c6b52bbe1a52af7c19d2495264e297899298b3316477c552789de549aaf6c521094157ae0ef91f4abd30bdcaf3c0e10d29579604a8093066d578e1ea8f42abbf0b1caef55bf809a0284adf55e18a3a46a270fc03b1c3d45d68ba86be98b3316479855df859200b2aeecf1b042a3cf2aedc299041d442634f910883eb1a7c0fa52458266148a185c31d231649141854c379876190c61b4c5984223c3a502ca0513ea14e44ed4c5598aa3162aecd0ff005a03e425c55d780f610daaeac69305e5574e18e8306aabb138caae55d1807e040aae7ccc308c2343aae5c6af2b95573606c80db0d2948f607a923cab970b2417955c983120cda89dd13b1e61571e8fa831d039d57160db8164926724cc29f8928ab874dd491345118a761442ae0c1330a3d56fe025809f066e0bc2adec6a319c54ee695a80ab00e24ee29c5c49f0a3d358e3508d62a27708547874c65899e4e2a4a7d13b129d31666328c5898ab13a462a55b5ab6e56d2addc49d081956e66b684d919854df60f3937cab6f133c6a24d1b89d2346a62ac4dd18a956d626e8d129943328427384d1194d35a669d84d11ad531962688c64997f32fc26c8d68974313a426e8ba0ab6713a4ad94d1b89ba346aad9c4dd1a39328668f84db1941518ea3182ccab631a7c3518d6ca9d3079ca744d618d4a3582ad7c11105fe0bc2ad6c6170bc156ae17f82f6ab5315fc31155a78be2369aad2c52918d5568e2fd85fd165156861fd8ce0a7f3122c9fc4861862e2182acfc6b50bc5567636f86e11a71566e6928529199d56662fe8b20ab2f4b4443248018d4e20043865595a7da1c3aac9c6ad0e4e13e4ac8c6090da533be39384f9271d334667785270a523342677cd270a6633baa45c47708de02aa4bfc1e7291625faa8ec6e10a525472a73d4e70b2d0ed62c483b490032004263558f8c6a562aabcd5791af921ce34f8872967314b459c558da80a25faac5c1e72b1321241d7c82b22da0ebc166527989aa49e245cc2751171561e05c827b0559554e0909552ab0b06747765583a6be12b2404d2d10f491076404841cab0315fc37084890e6e209c4bf557f8226131aabecd730a4e34b2965d2cb1b2952b60f394acaaf714e46b655798242059a8b3d167057155de27194ff81ea4db642491830fe64db2a75d4eb0c6218b45e1424d83ce53fc12655758a5a2ea28a1c6e12285555e29695569a4714b42928d229fc7079c412d4051fc51d963b28824aae71b8c3708d7eaae34bf4167556f8f4e1d8223ac46d08e955b60f387f4aad70e041e7536181ea4d82ab4c16702d200dc081556781ea3cdaa57c0f5295d328e27384d11945559630588d2a2131af4884870ea4f31a8c93c447d814e11f2ab1c0c3036e029c24052cf8226158a288c525259e1442ab0c44f081d4b468bb851289bf137c9689160a783005c9e0555f8dc61b84675555d9a3a134c64f555b88c2327aaacc317287d288e07a93611445264e2308992aaaf14946925555804e00ac250555381d2059aaa8c53319f1553eaa1954d807605aaaa5c52f199d55263208716aa8f03d4511554589d252d2958c6a3256152de0749542999352dc664554382ce05ac05d8080aa83005c01583a69a434bfc32c4cc9999214bc2928cc6999333242948d20aa7f199499b52ff8d32160c97f4c8d991a14bc64e4d818dc23602a9ed29b0f5e0b343368667250d54ee69b8631175154de25390fd8ff21fdc3d7885d21f951eea3d84aa9aeb14b42938d74aa6b0a8c19e533f80b60184047809d267d4f0601381029c9b4f0472684ef0272347a9e0d537278254d2a9cc5251a4d54de68a8d2f09b23272a9accb1099a354aa99c53f0a763512a98c11105e154be207952d88ae4f22a95c18902cd54a60478099036e4d72a93c4dd09e2328aa92c0c91301548e02e805b02d554860b3816b017606da94dc85f2535547e05f8482aa3b21948bb910eaa370e7444055199b5e18c45e954f5a9ea18bc3188b9aaa2f11846555515873a33b24c9c4ed1325544e2308cbaaa2335fc3188bbaaa1f181436c550d8d0a12c4369550b83be0b32a84c6311781541e10595058bce178ca81c45922910d0629f84d50681540689f81f0a9ff4bcc3cc4d818dbe1b8c6c054fd8dc652eaa7dc82329f31f1c1a14fef83663fba91ec4cb247953de29f919ea9eb342c31b8bcaa9e714c42978aa2a9e30ddc20854ef8ffe))) (q (ReplayFast.packedGroup 6 0x462a46cc32b06c91f9602094508f2f1c9c27c86d28e6b556419f44478b7216cc864440396da10063178b32845f061402e80c323dd08b60c2813480df054c0c281350036487a003c63d056d000e30f827b088e10640038241000a000c200822d0f2e1f92003c4190482187c13d80b9088e001c03787450e6a1f3c11781230805235602f805b04ce2322466c44306e20ef2065c0cb02e204a21aac35506921c12460d67b0f8d042608489d28b6f481c2a9d35f11fd11a618b871a83eb07942ce410982124d5c08481f508d227fc26b80c9009616dc2ac8553033a27f448a936112a613dc4b884c102260fac75d47c18a5a4d822dbc1f50122027c0db804f0b6e024404f81b700963aa22dbc4c31dcd11a6234935713fe135c04f8091036e16dc0ce89148b6f013c02585b688d327fc26b809f0122013c025846926ae06dcb0284c112e206742dbd0170986415a260c6a3270911a6234919712d111a64ff809f01220ce40db958483eb4fec466810909fe027c0489357036e12dc46a4109898204243e0846913a613244ff947510a6441c42a87a70d6e013c026804b09fe140c2db853f0e2207d418b864105f61a442f5893b11b247d40f283971411130608487c108d2274c26489ff28ea21543d386b709fe140c26085b791ce252c8fa81e5072e2852260c4c928ea214c88386a3009a012c36f853f0e2207d418b864105f60b04b3a804f009a012c84d90190b6e130439b44698f8227fc46089d9119a11a4b3988e38036004427b810288d323044ec88cd0f8227fc23480f5121e269a234c8c113b223344e189db021223344ff809f012211a417e8957036e06747454469809a012c17882f708d20c5c34989330a3e04843da8308918323043e0810913fe24a451a8503128223540268f4b06ba238caee83ef1ef1250604f8091036e2352494c09f13fe024446689c30a7e24a40db8973033a03244c28e8b09ee03d44e0492991be013402582fd27ea0bdc4d686930a3a493c8ff48c18f8227fc00d80110206230451a890f89ee59ca460c8cd14551f063e08a30910714b4a4447c1a8764ff2234c2c3126504263578109228a042423489d8898f4fb4afc446989ae27fa084c10908d21f0404f88cd098e27fc04881b7033a0bfc82947c18d5e11a44ff86b31469131e4ff8971119a1aac4b9853f12ad11a6084846912ae042423484c713fe14fc359897288d3131c23486b3138511a64ff84c702121a1428f812108d206644ff869d0d7a21543d987a70f8214fc35988c1110656fa3e0c7c1270e24a2234c4c713fe1a7435e885f0f9a0cfc18b84690a62243c3e0c7c1063a24a2487c9ff098e14fc34e86bd10aa1ecc3d3804d00961acc17888c11107243c47344698d3a27fc35e885f0f9a0d0c42e88210ace02e4021833f04f2060c21f868510aa1ecc441851d0192028c00f8469082a1032487c6770d0a252c28f91f52bd604840eb81e5121e4a2450a83130c76087c4ce8268898f131c04f81090d6e013400d8873062e56ba3e0c6b313b5131e0848091013e06dc4ff86b312e6067477741098d3a27fcb38943d0d662504a4c810913b627d4292848d220a2154429885d0f4e1fec41084c70ac6044c903894a821352644a0943d13fe59c44e9887303ea0a1c19c869d13d2441442e8821233e214c3fd88550f4e149424692790ac6131c0848113240e1f02a4cd671228b13bc4ff494193fe59c427796792ce21a7435e88550f4e027ca4c801b026a2504b3886b70d0a007c008801d240e03a425c850307224512b3dc7b3270d59e6a1e96710d6e13fc7b95677824635f2b3ac04f1ec216e47bd543d8d6650f2441c87f11054e1e1618308940b13bc9c349c393fe281429f853b138559ce0648984ace31abc515498592f214fc4c24a35946a14fc4ec566f91be027c00d8705062204d2b36c535095d59ae0898ef0acd3013402596678d221a0c17b56658dca0b0c39b56639e1e16e47a1533ba6761ae2b30c53322bd597e3f8915eacbb013c026804b0d6a588cb2dc69105f5596635a85eaab53074411d47558dfe1d5213fc17b04fd530e31695a88fa71cac3e94aafa9862aba60fc0b1183d39c63908e70ac3f18ecb0f541d8dbe50721fcc05907f14a5e94b9206acaf0acc15880aaacab14a442456538e4615da9b0c79b05864d82b28c03f22ba03fa738c6ab0e2e0a6c738564f81de481ab26d15d2ba1592e2798574ac931ac43298718ac8f03dc90356458a664582b21c03f074d59061eb963fa2de481ab1ec2c3270f03bc9c3563b880e1472b1cc52b091603c4254918107ad0cbe198832f015555c6ab895f8ac6f06642988562ac6b36b43178d0cac6709c413782b1047558c601d803f02c9022604a8088ac5f0174030852289bf14b426f55c580ba016c04780992b8958b6161831d0f5158ae0b28093010116162d68585074d53f629394fca347026c8d1562982263ac28e7d1cf0015589e348868305e925ee26e84f112f5358634f8d608bb7176c34a5625862206ac0b64c8d991a14b42998c92ac471ad42f34cb38a5e32cab10c497093646a2b0fc58703da16b29e7d3cf0475587604a91faac3706148d4561982da05a406b8230ac2f06240b24d63814e103c00546558caa358ab0ac53f10dd461e18e918723e9584e17286948497089412556119dca4fce9f98e94810f) (q (ReplayFast.packedGroup 6 0x44be9ad89f0a257027404d88d30cb544a631c92cca22f1b8431785371045445637386b129b543be50e93111062199c8a550df84de09c490192a6a13f445450e509d8dde3b662fe8ed88fcf1b9c3f34a6f8a5e14dc53742c5863a5654afc40ed858a03b4167509b8a62208a84cc31d118257e2834c69920d1425e07a8d3aa11f20a4846d4270ce2166272fd2650bc52efe0208e5f07552bf657e94cb177d41f68f18b46a0d3096c0f950578ce20b32829c6990d2e185a40ac69705fe375a213c427017e2052791c6351e4540d60d58574a03347142ca501788560eb27eec3f31fba3f9e218902a9fc315f48194fdf8c5a450a7eec0bf07e53f6635a82fa9f530b0c112830c9f3b0794ae14f8d8d3644827c2c33502213e0e34d8f2985e60bdc0c795e902213c8e0f389409c8f005c7234ed983ca250276bc63b0b593b4e9f58f068007426484e908f00063ea275bc3ad09e60ea2757c6f70dea09a4b054e9b8e0605a263cc1c320292e4e34f863529d12bce3748704958f2df40f28af2942b57f41bb800a93fb1a7c9884405891a4dba1fbc9fd07ee1012504c0d701b6147a4fec1470809216634295d48eb305d405b8758902f1c6c0ff47d9852a08ea3dfc45107991e763ce907d21660844849479d8f3a085c109908c8f3b41c410a9068865f1c94197871a8eff15c406185748efb14d4411477b8e4e13d436945ef98c646f46b6454d8a9a425c2d8909e8a9b16d42d990de8837106c7c145499f0a3f840a18fec88373f9c0a18fde880b3e740a08f8c87ef051481a427386ae09cc5b7435786ae2d942f78b6a86af17dc2fe8d9884e7367c2f98da684ab17fc6cf400183221cac50a800084473ac408b8f3a844310541d441bb9e06045c755419f841e0b8c0e6412d804a0ea2095d5cd01f9032e89f901480d7033c0944031862205a2007c1d1046900060c8872b0aea12c42798001015e04b403196250062154419c81130322014c395869b0aee0f1c0078ebf1b7e3adcb088177009211240cf877d0ef647643ce87dd00d6032c753812b03763ad414382791d8627d42298356837706348f3412b847a36fc22783572c5209e41208eb51d5e0b7c5c940cb9d7e0484065931904a9003e279872b032215dc1e384b1000202bc09680310aa20ce4029869b12c64c640078171033e1df43bd91d90f3a032c3df806d00d606ec11080490fba04ac7a2850f1e9508867b0850f1eb506ee1fb8f6908923d6a095c23d225609cc111812b1e5a143c794412b846a0b940e8400f815e258c0008031025a014c19c85511db23b44769817700920dc40cf877f0efa1dec3ce90ef00d609cc11e80eb001e06ec11082351d95034626c86a30c021ae48cc950a8003064439585770e5604b40319625032200042ba84f31525000622e8191015e018cb12812d0e560ce42a8800112c615d426484f501a2205c0cf877f0ef63a1c75087d103721124261854d158e152434f85070d7a449442d8e9b0fb221642fa83dc81a30f441e38e9880030f441e38e99067202bc09685511d1205c40cf877d0f3a4aa48ec89fd062e10f4750912508923a6c1b8850f080a04a409583ff0002034420d934100d527f60248339015e04b42a88e8902e2067c3be91d90ef6018cb128053087a449474b89fd157604ac1db87dd063e4d5c56b49fd9d42143c74d481782ee05cc7ec44c18a3a05262128a2a825b282426083d118f20f1c0c880af025a04fc0a18b77028e0524395869b1d323a244b18e8702e615d427a8ea10986205c4fe41378a0e04da40bc3d1078e3a6475084490992012402983390aa20d141a58f231d2618ac2178ed71fba1d648dc881700d215346d58ce09fbb09cc13a82771d223a3c0e5823a9daf0f4466f8d6b00d218045d9944d1d4536e601f80fc98f31cac0c88a1497cf16a448a4b9383a208ca4bfc97f1dad04b60c8872b142a04b40a3814313f92056227847e825b04fc0a18b7709820f4450481910e561a6c2ba84b7172604b41ab80a7089e479a096c72b032215d42a88a09098212dc1e883c71726258c09f81471d2e3a6405780531d0e3a84749844904f201240ba812d102a3a84261854923d6141c92f4b938286051c7444ae1875200a407e435786ae2b825bbc8f11b812b86382842f225128d61ef83c689831cac0c884c1142b12dc2ba4a0d86e2110c1df497f822e3a9a260c1470d3636ec57084b9099213cc27a8a0d275a13041ce8b9517d232d4161897f197513060a38b93142a28d42608be6946b01a42608b76941b282457084b909e6132434d8a3518f210bc0a38143027e3a245cb8a2b14192e4e6478069172531e6217862b028e36ec0a48143002a00a41d485a31d12038c34a869d1b724a1a5cbc093014e11fa570c1910e5612c42ba4a35998228c627a91969457113c4404a15972e01a464c4a0983221cac2bb49d9802a27624ffd207170127f69f989631fb927d6b148e9293d3015c02a8f8a93b7169448a49d980520ea24e9c7270af1270e2c186050b592706a90818702cd26b622a837d079d26760ce819714f926164c28c79032e2a224c2c19d032a2b824b9c28f253244ba4b8c44d088215824abc0f527c1254e29a9286929745bc1eb49419282198ca734941a22e1aea49dc0f7126714d49d849298a724b8248ac04103f1243e07484b891cf1a3c28f483f907e) (ReplayFast.packedGroup 6 0x8c02e852b0a5222f44d0816505f200c448582bb073a12dc0fc8fa4853f000c07981db128a0a7c17c934521690a7e9ad89ed0042004c02e80fd117a048c74441db80b60084009805d020626ec0b284e901ea24cc45e40f3800603cc0ed83931306180447041db81e6000c50885fb1306076c1c889ba83b7000c7ed89ed0a4e13a424580f509521fe43d79207128903ce7ed819100060264047841b035e204c07495230626153c408806100b6017c444896d13da26844a2890b0c3603cc075852926ee0a7c1538c6b047e091c0ed831b07f23ec2409cfdb13da26842948a27000618bc85a878189ba275a20dc41b03561e043f1c0ef11791e060098021083606ac07e805f0f020d641ae937f1e4e3a423c0c0130042106c0d580fd1d29106e3c0841b14211e0604c808f036e1f8c7ed81b10622018402d805f0c7609b41b191cf1f1a25144f68a030f0226ea3f1c54f1fb61f840018099011e06c40db87e31405204637186e512611f8e188801300ba13bca5b90b48fc31f844cb852513211f86294852f13c11e061618a228c370d0ca7d87c910ae186a30fc4f30971186e30d8529220a263230dd105138d153e4cc88ad1735106e9a18002828714e44374003945e000c04e802502860f3a181c6fd2a51050e04e8025000645242f694150136023c0a18c6f0df61bf41cb82bd00b6017c011826d1216245415a414388360264047805b0042004c02e81b7020605940a1806100ba148455741438132023c0db805b00ba004c010810302ca4d9c030878102860c0c161861b126a187c49f41438132023c0db80130042040c02d805d02ca4d9c0a1854f058624b4a5189268287016c02e81650dca381c6fd8e0b0286224a3c0c95b12aa4d8448c430380b601740098021020605949b382cf0f5a1e9c3bb87c70c360c0c49a89af26c2273230dc8a711424d84449430380c206647bf8eff1fd20cfc30d8303127d187e0cc8f7f0c363fa22a7c099011e06dc02d805d00260084081816526ce460a2a6c24304823fca20dc003013a009451791492b260f3a0bdc5330a5205ea1e0c63d224108ae8bc85168433048c82141fd8d0e1a442f0400d858655c2004c5ed2829000e00480230136083c0fe800d013a016c010801300ba17b432c8a2f0d5e0f0439387970ef61b4c0818a1b000615ac0b2821904550f0604e809b0cb20f041dfc639077d0f06011809b041e027404784811436000e00183bd1e3d0efe1c9933e8007017c1df80610a9a016c02e85b30b62000c81e43bf877e16cc2d89088877f429c2da908a877b16d47b242f986264d7210cc05b00ba50244fc82f883fb026c04785ed057a50545174009801a026c04785ed0b0613acb1181fd00120a7415c82bd0c765054a1a88e51292075c10c80afa45e47d2004c09d013617b432d8009145e4d1404e809b0cb61b9c00980230bda2f7489582d703e24bfca1a82b5096218e448188fb11ea2e6c37085332945002637386b50d320264047805b0042017c02e863b04ce09b49a986fd062628bc5ee86d305b60b5c8f080af023a4bfc25893671d2e3a4c7358e911d1600247444327a8323a2a17cc9b708350ad602d805f04ff39dc13f8e73047e39e213fc24104863bda115c88b116617e444b42218d0e1e020bdd12f137d0036110800d056a0c9c8a185b50e0e026c02d801300be008c02e85ed17ba083c0fb8ef31e163b2473a81bf048605ec788827f05f208aa0bdc70705ba3ab40bd8f1a864f026c009805f004601742f68a0b143e24f4a0a8965041e236c0fb81e523ea3b1c77a8ef30f4e0c0c10a8e588443003404d80990bda088450f8a21127a505419b8965063a026c0098023041e236c0fb8f1104263bea110c00d056a17b42da82210be6239404d80990046505419b820f11d2232c4648f108443026c04c80231426285c49c9415066e258418e820f1e2105ee02e8ec902f2018478a83710886009400984c30a1e153c40988110fa24aa41de83ff07a20882006c00d0b5e0ad4030817b144e0c9c7b484c313ad0c9e02e83bf0c3e3dec1938edc877f017c02e8f2d1d9505ee0bd809d0136196a006c00d11ae05ec04e809b0bda1ad417693f0801b16bc15a806100b60094009805d1d4e39b475f8eb90a1e11240be8371123e0ffc3f087e30fa21dac1e083bf001a12ec1e88e871d7a12dc1d5491f9d7e018475c805d1d4e143c02d8e6d08323aec48f8fdb13e1247e04e808f004a004c20a83a92b26120246bc17b11ae28ba193c0cf064d235e2f694150132023c009802303ee235c4a688c91272232c48c85ff03ca247cac98935036e067476f48c98026008c0fb805f00ba0c744b088c9119d2536009802303ee017c02e8a17129a23a4464c1e51191235e009802303ee017c02d8e7d1e4a3bec12188d71df6026c0478217057a3cca46bc09b011e0af446a48c99d8e0c0c77a417b945e17b45ee82fd119100260bd81430011232604d808f00b6004c02f802303ee0af413391451dea3c8446b8217119102be04c805b015e39e482e80b924263a0a057c0b1016602bc79c92131dc53cb606783271e59451602d805f04ce3c9e4858a27044a251273bce771dea091c79042b5945e016c04d808f0026017c01185ed282a07dc77e82b51cff0af413342b580b639fc02f8f2704860ad446482171e69450e50985f311c9))))) (q (q (q (ReplayFast.packedGroup 6 0x2092970c53501ee4cf2969cd3d0a5a3652966c19500194aa6164939e9e5b3cb496252a7ac7e3c42952cc0b254303dc53a527d98fa18b46415279861e0bfa821ce8504cd31ce8218c73032a2b72737cd931cde2bba92fc1d71f3d206640c851ca49f0504afc5229a6be0b42439c31d10e5484e5718d312926367a8f7c6870cfe1a3434995a8a3c71a44343868d0d26074491c87d90bc513162468543098947863518ca49ecb030c7b251d78d4e52aa125c6310495101629484049f3b17f47ce513b804e44ea898c68f2261471629a92b2a37b14c493e4443888650b281ac72b206946c62a88a20a27b031489e4087a3ae021a8cfc05b2541276e0e489da9ac31c1c6b046558d6e19528cec7272339194639186509a5f057469749e980a627a2045c18b0115466637386810d1207fc2f384590dd2456c948800aa32b46ac06b86f711e2237c02e80292bfa273c0b6828d25493f9e05f8fe6a2f30b24af4516f861e58ca412c62d1049452e2209586a28b1a8ca5451438d5a46c289dc0152bed44c624e95f28e771bdc39d4fe38c623f8a126c635049944be08a96028cab1a7c32a4ca199363282890c2c729b942d629a9494a14f1cac9de43c7970e0f1c21b50a5817640aa0bfc0bb02fd427e01e9194a11700ec1bb842b07514226227946aa0ef02c4a2d4fbd81260254a278fbd01ae01c23aec18d26150d1e1a383530e09193e342875c8307060c327505d89ea1c9c2b8505781f603e41da5043832e0674541503d853a0ffa80bc20f266a161c2d6500fa45251d27f9c1c50fb13fa610581d49f7f1a9c18e924927da462a7dbc4f509713e9e27a811101aa038425c4f8b8a56048cacb4f858c7a3e327c0d61904e13dfe078933a9ed31a64a064f6588a61d2a799c195220a3cb63f695f88e3b0ccc38e4f278c0a5052792c77f08fe15c278ac0f72cd93c4607b853502953c2e1d283ab007610da784cda70c8636b277fc4530905345635982f31f0a0bda651c7d904cd0a5614a865c993713c426e84e919353276aae8ca3193a136c68a4efb82be0d640d94ef5896e394a39cc0570e713bce06081b69dc300fc25b915d02053b76a5392f89da70bd417b829712993afe2d386108db713d436d455f8abe53e275cc1e51d4f213c378882d0f5e415c2cb4e91a6ea4b12744c52d2aed3a0e26a94749cfb0c743884e79ac42059273bc3f108f529ee07780f514f539ce50f858d22d64f1233ac57d0d5219d272cc2c328c5194635886510e2d04ee28e813a9ca700fca0f83aa8483018c120906a9c170e048a44e07812a44c23a6c6b10e351116222874c9bf705a401b81669aeb00f401c816a836b023c04c81b49a93212433485949a5f02ec01b807e98cb0e041e54bb9aa2e33b22fdc5f10bf22d9222fc45f177217ec2fa8d989773569c6cf4a2783ca289c1694b9f9dbe3b8c1088ee0963f0794161920c90df3df44378f1e90232c7c4088edf1e0a156478048119022084c78d85591e2d2c7e7b88b1d9de215647bc4a3b8626059a513d37b0b3128865108d48944714d407892c6944318946b94a1f8052006407e4a1b81ea03bc55a4a0b81ea03bc55641398272282c27484ef1a29285e030804d0532526a4b0c9611f7e3e9c11f8fb6942703bc5774a118df61c0c1b34a0b8272354c09c84e31a3d280e67686331aed27e629d8d5093e335cca998d8493c3363c29d8da893a3140c1c884fe939b3d2475981151d29271e342869305e926fe395831125a526ee7b98f770e163d524dbc63d08fd1076294862f07f610742024951809a25423c5c27d0f1526be9fb8ee493431a7c96f84c9213d266629a80f727c612ba4cbc7950599264605a82ac92db133cb30496787d612e24b2cd752a7234ba3b7c63d2bad1dae348868305e51d2e14d931c8a130404b084419885653c21ffc31106d5001621f80b30832143c094876f0ed614243a583ff000a01b24b0c961214a090c83b4961848e0904837495d831a585a22fc45f13a233024adc03b28a12556261900e92a3070c48f474f88fe1d3c241494d839a083a49fc6b50bc124b6062892c919b038c07285df8bae177c34a475f821a1d7c46645db8baa176a49ec027047524e616394d529b924d61479357057924c616480e12c2524b61478bb88f7f0f943df4927818227ca06fc0df2bcd247e1bd93048f17015c3c54919a2022dba48ac7b5270d240e71985708b8f171c9aa4071862601c40b648f5aa6a4bf4a8548e98abe155482648db8c6a18cc5cf48d789d213bc69443f787ee3e02465c0ef01ea295a3a9c6990ea5232627f8e52916701041d648a180761a6434d88a0915b00fc08248a186ee405a44bc377075522567a68f0f04263be2449d13b1e9922269f38ef090df084c78448139dbe20461098ee08fc71f8c0ce819714751f8e58e81951489186e749861b1d451e0607181348c370854747454f9da6186c2a7861b1ded195e57a8b1e8c373b4c10b82131e19153e10a8ef28a930c4408044a9875600ac48a441b802e00ac1d543f98c5e547217cc65b09d50a7e14f88ee85771a8c63242a78dca1b8449f429f912a259c4ae895112320894030805b00be01740348fb11f160fec091893e83b7195c2a440f381de42d2001c0030f0203cc15d800303b60a9c14f42bb80b6017407481650fc50a9e9ad89ed0136023c02d801300be) (q (ReplayFast.packedGroup 6 0x1a3c4a395e12ad125a60268b9f0096088c0dd960704224ffa4a3c043120f13cc81a48e38c7a0244008807f2406099a3eec043061e237c008801d23fa503a3adc0430e56237c0268011003a1f74471830f0e0a18ec3ad958691c70284048804d0022007415c81f118b11f76026804b0cfe19dc17b475bacd2010c9ea80a30142013c026825d0cb62254b2c860e864f1d6c3ee88e301de0044021801b027e03f446f8091064e01fc31e8db727590c9e00d813f013e04d40088043003604fc07e8e6b0142007411d826706ba0c9a433c69910cd1f763ee88e38eb6007400891fd0086237c0fb88678c764eb23eec13f2aee0134021804b00360044178835101fa58423afc0ef28e51d6e09f801b002200740f880fd0eb603bc746475b83be241a094c0430022012c4e6801b025226ba224c4f9232d03264bb80c912f2013c025801b0022040c4d14129835603f2021c8e3128e4904acc804311ba3c0cacb93e51e75010e05093e711ba566491f804d0096010c758810d9d5a0844755404381424f9c46e809f2b32500c91f8091035e05740a8813f12d20134021810d1e1a3b2473a89c905520a8402a8179011a1d1478d87dc821b02849f388dd013e5664a01923f012206bc0a8813f009e11241088f351d9a12fc0678179009e3cd446e80c9021a1d7c3ad886723b204a42839410889302849f388dd013e5664a01923f012206bc0a88969009e3bf477b8ec7097e0aa4150805502f2033c8f584491e09500e46e80a100964ffc91f95a70422500aad3c04b2801566600e9525002207dc4a395a711c54f9ea92894711c6012c00e95d52b5e4f9cacc55d5a7ca2374026804b2b7f2e7c11181170376084475655afa02a569e30582fea7b31dec27a868509712606026881390263bc24a3c8dd0142024402682bd0a9e4f6447180c913020244051804f05fe565435783f30f2e251aad2c50708153c6e027804d1e36112478955a38c763e32accc04b1d5204547455597809a084478c52b78dc65952956c4d5201d407e2be8a269fa70c4c03d863d04e127be189863b2835269e261901e928f0e4c24048e3928e238a4d1c0f51fa6400c2619006928f004400d84a3020603d474a48e392d20134025801b0022238c4a381032c2206444f789a6928f56fca9289691346012c4e680e927ee251a4f7c2f1220a0c5c95b4947809a006c4a382cf058234524a3c04d00961e9c3e392ac91c756fca9288e3137a251c4d1c4f30211251e34d896911c6549404f8091009a012c4d789cd27ee06dc0d7815f02a21f9c31582f10c9e0c5c1c8851f128e268c4f786e52b494ab695682f0923712dcae848e381922604adf887111c613e448d559589f20422ac3c1f718b155de0268c58aae31374962554d807e55325c8c497172151b65f4846117f54b96a3682cf0cda19cc972556f81ca550aaaec6ef1e6d53b634d95cd096a427a976c587038616b2857ca1d20734bb4a614fc38dfa059a7d1d4ed1b5902ce02e9038816302c47e180b91f7502c605880b3215d051e7e2814720a9095612a95a3196a18045b24255998209545b7423f847e3e8a914c3ab074e18e4a1a4f159e2a03dc9145559804a57b27c9c05300b23e4aa9ccbd305463222a9ac3fb0fdd548e1518bd0aa3b015c02980591f612a9e5538ab4a17312fc25e90b8aa2f48e413654e98dd253a2a7cc7232c9153a634a94e7893e127401654e18786233401640e78d1e039a553c7090a6e333a54bca97154e2a6438492b0a9bf2bac3178aa4a217476488554dd98fa5664643549da2c602a4a4a4f658e4645a42ba8f650ae119d60f2949d0ce9536e01c81f6a74b14bc9d254d5942630fc64392cd1b61532e36f86e5188552e64cc8d3aa96f36246ab853f1b4152ae3198e26a9534b2c6c854a78506526e8df82f2a6434c84552853119f144d630384ea91f7016c13388fa90eb015443a4781831a1e023a7c0c5226a114c3a78e20a933024c05384828b3315f40f285989b1752e46c55375a6ea1ae2849c1e726ed111e86d844721254d0630993408a9b15347354e25abbe3892a4ac0c5090532c6a9384d719613c267848db09f5f015c0298faea45f48bc10e4ca7aa4e329c2768d52a9271a1c34885e2a91318d43198b9aa9030794a1285f329bd51ae1898aeea8c71acc8b4545b86665922a26ce0b0bd516662f98598a87b0484460543b87261852a16c6d309924cf20dfc1bf0e7150660cb84e32c714ede38193b6a81b065c07792072ade13b408f540981ea4cf29fed481240d4f8633393e0825b004c09653fb8c0e50d23f6c31d0fd94fd669b862f199d4fce3e3846923254fc610b9248a7db02d439c484b8af6212a460c8c1067d4fae0778a84a7cf04649f1c1171d0d4f1602d8266a77b0a6c19b47ed867e1fb491353b1841e0a441458266a6df03d40778ab8a6d7008407e4105987218bc5fd401980520064082536797f618cc618535f944251ca9aec575030e1dfa9aac123254f03dc9535353ac3e4e7a404c1231012481a9a1c1e51cb10a5e4e382970c9d4d0622f90d68eff1dfc0d785749297481c0ca894aa57b0cfc3e387c90f4e215c95e533da7c64daa788c53501ee5384788533b81de4b32073c0e707692fce5f9853114cd4c86297853715bd288e0778535144619cc8c1531da20e4c8298cc6911da54c2e161930583ca) (ReplayFast.packedGroup 6 0x1234abf8928a9db1a6c374849722420e641c88387227600b2a74c8bf22a2340c3158cb2a9cf3a0c42f87cd18621b949548d030e6632caa70c01f1861528629694b4a2130c748844a059b122b8c61882c31aae1a8c5024c2f8dc230baa45c6b50bc6588c1e2865aa8ab0cac0554c939e361a5244bc76f0082225a545cc9315162a32548cc950a6e2a42a28c07707513dfe2748f7ea89b149c2459583240d512e189942180f605a200fc4e9003d50663e692a8a823048421e52b5a56a01ec76f540f8e5606ac1ff540984da44fca6d540383a208e29ffc69b223d260626a8980921f121c48748039006145a198d35706614f9e26e8ca4902f205c38c52c78c564682198c33102124b1c5f48cb5195e2a4c29882c301de248c8c153e5939212e27b2cf650e2d4f569d786b11ec94f2e091910e992714ac29b8c90951714a45454a8f951e14dc2988c92951f2a3c2978a8aa3ab02548ea53b9812e029c0d74edfa5be12e424d80de837706ec76f51f3a3e60da29cfc32d287d4d4e9a9871aa6ab513c8b440df81be05aa95ad2df0972126c24c83a9256a00ec06f5353a576513a998d1a900610cc69ab8330a43f14e42b24c8f81d24aa24bcc4dd191d0cc662492c7196a487c39083310d361b9c5f48caf033a25e41e08b9503ce47d43d387c724962ca24bcc6ab0e4204244bc8c970a5e4b4641193f2a58f487c963833095ef079c57b52c789ea260c95c52bf866653e295cc6ab1eca4f2295ad54d07514aa697d94a11fa522c618988b087fb0ff413449c192c62702920c68f0d26513290fc61704aa480e17f8f4c8f8b424c65887c5015548060c6952a8e8329743a08e82a3d71a8c9195175817a020a2ccd37b0b31004600894ec816700440595129802253a2886c01129c143fe00894e681cf00440734f6580223d9284fc011213d38960088e24a15f00449a950a780224aa282bc01120ad1d76008875ca127004499843b580220ed24adc01112b5247e008891e8fcb00443f2492d802224b23a5c0110e9540be00895f0a05b004495f432f80220cba813c0112cad08be008822ea01f0044aec4f918022522a78dc0112bbd3c3600893b888eb004423a4ecd802244a25acc01116b13b2600894549d8f0044a2843bb80220eea73ac011273d273e00889ce9cdb004490f4cb180224ad2055c0110155329e008910c805b004401649c9802243fa4d1c9a3205926f609092d1104d26be797879a934740bc3689026930314e480749798c66325a4bbc7230ae125a628f95bb0a41237695c930286630cc464f488d832a03bca10433191ba22344b4897706622fa465789538a5a254a198cfdb066125de4bb8979130232d46578a93021203dc65284890996248c96349818a6a14b4547497992ee1b9c4b48be9111a1c8434b83c1196a32bc5ca86350a5a04248494977911a1aac8b4831712d21c8434b8be90dce3124652897715260f045ca90dd165125de29a936092db479c290496997d2327c64b853312a74d8465249478022029c5cb9330911b223466048bf8c7a4542446d35723c2095464f8cb5111a22fc657852d2796042494689238c5a32ea480c33d043e0a749d048bf917e004431287231892260c08486b3260645a418b829b066a522cb298191277e117c328933119762a4c3168952911b223464f48e3a66e1994943488d8212325c660888d0a6621243f9896d1949237e31e9442866300443558e71287e429c198832f291654b429087d323cd0786a12937b03c10a4e11d87d905261c6246ecc9f11be23741d28cb519562fa44718b950a4e0b0c07a81e705a21eb43fb879b1949238e39086970dce0c3c31e83c10fce2a4ca0c8cae91bf327c46e86ab0e42237c2f68be9195603d4a1648df91ba0e945f488df1956149c65a8b950c6a079c0848ea691bf32ac39086970dce0f046248a93032a4d5246ecc9f19822fa465584e9281122fe2678ca4916318f403d826e913b0fec857488d8c6632d23eec6ab09ea1d6e0088fdb1eca4c0a193ccb1194d04a6391857482131b945f440dfac3605b2064c18502a206ba050cd2f02ba0e44080409f81823e42048c20b2b3d013606292648087037c08840118022010c17e804d02520422026c109002213d4aca80c88023004446e404b8e560c44900401f81ea4e12008c0112a4900761088dca80373c5c78082111e710046084804d003a0044193801f03e2028404882b90a9e006c02588bf01ea1d6c4de404b8036013400e801103e2028404882b90a9e17b4025888d113a3c8c1cb88b0809703a4026801d002207c405080910572153c2f680430e560c440d583ff02ce2e7c4b4831702420464279892322ea4e1a00dc04d003a00440f880a101220ae42a7801b00961d6c081809e8eb7010c0d5872b09e6028e1f68578813f013402181ab173e0c443958091002258947468167013e020448086392cdd012e00e801103e2006c44680fd03be3a3200fc0430eb61cac46f804d00961f7400f93ad0cfe19dca2582fb069a0d2c5cf809f809636f4027c1131b6d007e021872b0eb61f74193804b00360044315863b003e0d741a58261009e589408184f30af20fb4b2e898104e600047ba81171cd9013e45f8ed91161007e00f863d0146103431d80430e561f7418780a1013e013c026801b0a9e183c35a88e303560ffc196865b0bd6))) (q (ReplayFast.packedGroup 6 0x5742a45c5831dae58940d58e1f2c354b5e1ab85ed286a18e438186f50c56160c76b86b505f21a6400195f307360e248178f1b291644a473a913922f20394070820d2a9e271c52784c92c060624ae48ca725ad293e52795e10d3e1c24584963d147d586ea1a86fb0aed57ce1ab8639164a57cab0bcb41099e2d32b09cb2b0a6e28fab02c5331479580ea1a86fb0ae957deafb8b25964a13945a0548b8d6a082c048948b05360bcaafbc3570bda50d431c95f38c5652865998b71168214cc6d542f985f20d5c2fa839705f21d0659b94a10e8157c61cb85f4abaf1a0c34886890d1e1a6476980d5022202940c795d68e832d7c3a08b40abdb2dc47488b148e831d045a655df812a40aaabfc20f051609a2a8bc0c10571538688685f71a6a14b46c754a18bee34d4a508d8ea21b2d7c2968b4098bf317c5814eff812a02a424045f58bea2ca42fb8cb88beb18042fa8b6a85f30d5c17c839706ae1a642c18eff05f2000c1cd83891e36440435b84ff1bda17b41f983c5221a1ad42f186b5049e4a440218fd8a21b0d5c34c82f90736000c2c1838922021adc27f8ded205e3c6c1c986b5041600b489495cd01c2443431d89cd05fe0c3ca70835d06c2545c99190a4a21b0d5c77f82f90d6e13fc2f683f307261ad42c186990736000c1c48f1b041644a4a7a820d046a36048808ded205e00b407095cd1992443424392050b5a1c0caa7939d29c2273499295de85f30d5c2c186b5000617b417c961f2afe0e3c1ce95052bd21ba48f2c41123c955fe1ab85ed0d6a1a6435b8e4d09f637b4abf941f06ea0dec9ed82d705d62732abfc6b709f639342f6835705f218ec6f685831dae07bcb0f86b50d32000c0168f1b205e573489480e1139a0bfc18794e106c21c1217cd5270d6e140c1ab85830d6a000c2f682f92afe46b46f69505041657a2abfc5830d6a000c2f685ad0dea496e1d1838f2a0e53a217cc3570b061ad42f682f9235a5414105925a85f3549c35b850306ae160c35a86990bda16b437a8639191a55fc17c837506f60b5c9ed42f986ae17b42c185ad0dea18ac35a82f92a0a48a4054809705060b5c01d82b925fe507424395deaaff17b42c185ad0c724574b2695ed09d6093cabf55ed8bda160c2d6863922ba59341ba82f9014e55fe08889cc869f0d141a74c8d991a1804abf8b40abd3160c1d194e8abcf083432d42f98b061ad4a829149041a0be2af0cdab149d577e6d58fa5266e2eb277fc3570d6e17b4aee8eff2bbe17b42c18ed703de587caee86b50d32000ca4c847b09060e741c680c3005a14147268ded2b9a010cb034eff8bda0d5caee8eff2bbf0e4c240808907be13aaaeec45108a613aa77fc5ed08f618e4a1a8583008207c40488b4581123bfa58cd3b90aed293e5a28a4f13322c62aecc52b0a6e33a2aeac3d51d3953e6aea84a69a9b53e40054d2b800639d2665cd2b199614b429785f7165534ae695957f0a6617dc67a4b379a9a2cdc26a8d2a9a9b13842678d4d0bee2d1aaebc587041e1daa695cd2b0bee2cea59bcd190bee2cdaaeac6730916122478a8aba980b300426a8c04ab7712c434a53bd831a4ef2a46d48d04d956be17b82f525da57eaad3d16b2b99567e35983350e35345e26e84e91a2d566627484dd1a31332e296852f1995565e1c3900eab2b00540404c2f8dca30ba6c5cd8b1ae139ce739812aab0f37ec0408030ab0706841b4557f8a5a14cc59755778a522ab2ab8c58b2a57082c048832303a9549634d86e9092e1a52a7cc1fb010d0fe609183f8a9db515c01654e98d36272481754e1a272581a5acd45716b147968f2800aa9bb0e7c76354db8d1e415c25c4b2784d2536c1364b25964e133c5925457807e12e29c2c5332a89164e1fa92ba8b231144705435786ae1adc12a85910b25241e0c780428b2317f45a6910510aa1e9c42984dd1266241c5a084f30b222c52799cba9044a34da4c0c543233524ce31295b0921f194495f8cb1025116469c2890f0b21241e24480f528ea21543f884aa8b2347d42c896648b271adc2c9827291cf14944c045938d6e09541ab85fd11ce20145af8b4d0a621a8c07780f30b26515a473c3570bfa2d7c5268b4d11ce1d045a085fd12662dc458a86df09aa17f47488593120d24ce373872527fe18ac5b686e1120f32cc1c88b3291cf0d5c2fe8b5f09aa1adc00194dd220a067442e882112522d5447394ed1681239e1ab85fd0e822d7a404c3991e35201627784dd1aa1144e246851286af1adc1398f3306ae4d5c6d045138a5620221abcd57120e0d5c35b825509ba2b8c4738d770a5612342a1957110aa201428981231861239e35a8ae311ce03bc4998d309e67355c35a890715c60d5c63e9105032a217c3e6833f062e45a44838d5715c631f46d08f33186145fe29a917e91cf1ba434d84f325be36e406b88e72b994fc68fa92fda5fa4922483c6b7120e09ca7b2c7231ec9241e0018357120e4afc3288cb10d6a1adca738254920f355c35183570d6e09549f894e1120e34c29f8cb65220a217c3e684dd18fa368461893f11d21539eb299169066a329a502c51d2c761f4c204947686af0d5c6c447fb8416588a1abcb6506ae1adc12a8a050006355c35184d51d0630c442a885310ba1b9416193850f4e1fec41082cd01d2542c0eb8bc329ce31f400f8d310d3653a4a5b94ed1aee) (q (ReplayFast.packedGroup 6 0x578c7a34a9f959a14a454f4c558a56339a5d0c6990c721f9a5bfc6e50dc230e25a5c1df16512cde01d9624954f10c439d8a4e92ef14d42998aa4903319ac2534357810e285217bc2c31e2903ce0798357072e0bda2fac38f201d0bde1ab82f70dce1acc07985f50e83160c00185ed24b5180634c85a52b75105e37286e116fd0cf6347881926050c261898f6885f30a44abf42cb8d42336a07fd5cd01fd03ce300835705ee03cc16582f90bea1a6437386b3082e000c0eb8309062e0ccc19694a10e822a9c1c987231ed20c4c19e47418d661d6ca7384c92981180617c82f706120cd40018333059617d465380f303ae0d5c1c9948b2a7a13244bb42f98bda0d5c35b869905ee03cc184832d082e0b2c2c18333066a000c32886012c3e1acc3738741214e44a41c98f0d067a55cc0eb82f9166e13a49fa4b3790924ddc8b68aafa54a0b4a17cc33d05f11d062f685830c76587c00180ab0d32447c173837b225245942098f9100ea10da300c6b30dce000c8d681f11e36070c17f8f2885971d0459b83570b0617b4165961f082e0bdc3598699000618041c990a722523322300c3570bda0b2c2c1961f2202105c17b8309065a0c5c07981d70d661b9c34c8003191a447c300838d05ce254498b902f225257340c880e514762aba59bc5ed06ae0b2cb0f82f7220203cc0eb86e700062cdc5a58393214e4fd497f84872a6d2d2e1ab85ed0d6e0bdc184832d22020c5c07981d70d6613ec88f860105b60bb49fb9316966f440407981d72a790b2e17b9101082e03cc0eb86b30dce0d5c34c81f1227e121c16594e121fa129c596cb410bee34d2165c0f3082e07c40e1800306ae481481691ad05ee075c35985ed2a0a0e4ca7a82ca86130bdc359916906112a9e90291ad03e2128489f43098e820bdc35991690611105e02080f2867b1c24553430986ae03cc17b86b30dce1a6435b80030bda0104184935705fe0cf4b0f841725fe247c3e4c0e105e9105e35b84ff22020bfc07981d706ae000c2f682c9214e3c6c3f28c8d08f60dd4866953d21a211ac20b8c96867b07c4ad0820b05e50c262c186b30dce1a6400185ed0726447c1c6820b205e07c401680e1138e22fc17f42f9aa7a43f4a7c93f4859744044e6953c807300e401e816c81e70bdc35986e706ae1a6435b800301e617d41c982f9062e0cb4199833529420cf465382ff07360e2478d8b37165a168c34a8f292bf6009c25096532606064432c9317067e4af422b85210f8e1f2416581210f66215c18494750d7a1a8460a4b2d86ae0bdc2fa85ed07262cdc001839b07123c6ca4586b30b5a56bc34782ed12c6147c44a8b4129fa4e145964b37ac2e17dcacc433da9162cdc665953d25361f3419e821716822db437094bf25622d2a17cc0f305ee1acc17c86fb102d0be607982f70d660d5c35b85ed0b5a161c17c82ff0e821dac39192d685f34d5c17b40f38bda0d5c17b86b30dce1a6435b80030b0650d476b862b0e0618e417c839b071240bc78d8fff062e0cb4a958e7521fe573407295732a9e03ccb0b84e91742315455382a322453ffe1ab86990b06000c17c839b05ee1b9c2f68389205e3c6c76b86b71ffe128407089c711c74d5c17f40f3aae6238c55380f3250e1a8c55548e38e12238a7ffc6b3000617b4ab8912885f30d5c2f694350c72160c76b82f72a823ffc19982f8a23f160c9ed83752a093ffe1ab85ed286a18e4aa086fb0b063b5c17b964905f308d42f683570b063b5ca1a82f90c721adc2808ca12c9a3ffc07a911ea9671acc40b4bdf8dca1b845ef54a1964217dc640548b9b4617dc20152d7abb61c626d1cda30c5e34228f2c38f2bd1180662486011641447e5a08601193d3a460ef8ba88e8714bc3a191d6964b0e4c6874a4f8e56447a4e6c9cd2a9634b24e6c52d2aa10bde1ab82f72be20bdc1ab879f8b061ad400185ed072e0e3c1d195051e360e74105952523ca57a22b6c53319d90be617c860119762fa41128b9485f31e7c58142f785ee17dc17c8d351b521a7c2fb801f18690be617b835705f21bd431d8601139a293c69e8d1d175213740ef856c949f0d5c27485830d32000c1cd8389205e03d424384ab0ff21fdc3d7885d240e4b1462049cd993e330c5ca84e901ea534a17cc3570bda50d42c181d705f234f468e84dd0adb3a4460542f9ab6217b427480f5299a16b217bc2f70bea0d5c1c98b6d0802585ca5042f7ac2e2c941ab82f70c560e4ca5042f7ac2e1ad45278357164a010434c800307123c6c2c185ed05f21adc17b82ff0e5615b4b0f912907264eb46f6841107c2002c16d93da8adb010435a81f125da4f6c1ef83e10ae10bde0018b2506ae0e2452780410d6a160c34c82f71cea15b42648dd9205e241eae680e1139915b65278357164a010400182f71cea07c46ec8357120e000c1c48f1b0b061ad417c8699205e573407082f5139a06242b68705275a0c4caf281ae920f0d5c1c482f9120e1bcc6f683eb0aed241e00183570b061ad434c902f2b9a0384b0842f780060e240208f1b0b061ad434c85ed25da024417982f72332241a592ca4f164a075caf64a4f86ae160c35a82f90d321adc00185ed286a18ac37a863925ae0bfcafb839b071240bc78d95e1291657cc1a681a5035a010c7ec820b041a43fc65380ab149e0f14a5955f3ac060facb0d55e181b6) (ReplayFast.packedGroup 6 0x3adab43cb030c6e2ccaaf1c0a7026934a669495e2a08341046c456859f2210dab41cdad0c5a367a8c0d181272d5a067388658ac935924198567f88ae1c5ab3ec4f510e130ee37286e118751c6619191bf0e3159ee0c4871aacf3024c09a5675a396063438d49f593ea3b8a923cd890c6633e2884ca55196d3fc62a68ff091470dec4514cbd9e4a029c3bf48db91b632f25d1cd3d259244246054acf959e14d42938ad294b7296c29a852b17453046a3195512bee0ccc923896c980b301426784e11821303e37186e509ba303aabecbfb0a66302a52dca570a4e296aaabcc2b0a5a302a683d5572af926462268990997b341c31b8bc6993332f464c83fb195959ce2998d02a98b14cca6254e7a472539ab38d5f5015535a6ad98d68803312dc00c5657acae2f4278fcf1f1d45006600c9642a08318d45e050239d8e10da809c5270a6a2aea531c63514c5033eb3880de800b404c8119041019e0012b38c081012646a261bcc37188559be964852d29514b2669e92c91a6d2b5656a8d9ea747213c99b882d274559b604a80970cb92b563198d0c956f2b54693852b156d59ae39386d6acd314ac672c53119c9495e67c84e1199d35e692b8d78acc33c249d3565d86c600c2a44d489178618dc68156578c6a367ab2ac4dd09de335ab26d5a904cd3dae30b8f6aa92b3974a4a56498c1a58cab14c5b521b505ce0b881731b8246ec6df4f6b84aa37d2747c50f1ed53a3674682111d1d575e3168b64a5cf00a41d5509596be118459950918b06575a78fd66b1d8116ce02083a8864f16cc19345b5a5ce32ea2d9d5272c5116c62d885b30b6a432a2d8d0910b6242521dec3bd1e2616c478f54079e32501c78140ff807e03fab21c03f07550ef62d983bc895316a4254563fa2be2eca81cd039286d476e0438366a0ab03148ed400180024152b1ccd6b1b06150c6d85633991a3d32b14c4ed09b6354ab0dc39d08f554ce31c91a093e354cc4f8561384d64f22973d2e719852b5629a852715a955ee2308d0c93e335446ca854313e154cea99957b13e157660618480ab37082c7c1530d851e1962678d14d26a11e363c6821c8ecb1d9408f4ce99de232469868eec959f34942958ab48eb71acc3ad456d8ada566a550ca8b2c0a2b3c5508ad7192247342958aa895af33542958a98959f14a429b8ad7157647345674aa1abb22a82565c52f0a5214dc5654c9199e232448e68ce8973313746ad4a5594aa14dc2948a5a94ab29542958b9894cf299c29b852914d9299e5f8852b14cd581635191b10a5614a454c5603aaa21acc981896d08ae10344b48029026957de3599302abe320a450e4a9d8a5614a454e5301a6020ed481755ed9fa622c414495a8abd33f4c9d0876f038a1f949c59438a49f583c92792069a931aec42a8857105235229a6c05f00b64d326b8c66f0959348e377870899ef33dc69185271ae11f869ad87e0abc735c42958ad8abc33f0426c8c9696a71e0434a4b3196624adc5a955bb8d7e1e4642d87910546077c10e55b1832a5122ad7c2a31765568697d959f9fa6027c458559d872e140aacccec70edd55fe7038e6caa970674830531389124c4a4a3c0a5128d4e963178a5495374e9454d5449950a067456f50c987724322638d54b032a512463855779fb64fda47dc05f11f5131635384c4a3c719fc8f143858d1e0e12766c38d1d991e063438780a2e71cac8b95571896a5782048c58b012155be0c691caa27700a489d55518e46567a7c9c0551f252e2e37b86f5163f09c45c5826e907f1b7c41f45fd8bfa2c7a80bc28b202d090614e8240870b0e1436e53778dca4ddaaa5ca81033a2b62a9bc6390b5954ae27484dd180153e63429240a9e74aec20680a7020e10f2664c0f32ae6332465b4add95ba32da3c0c6930f02147aa73c7d90bc9538601f83aca9a71a541bd84b52c8553363f08cb6a9832a2429b8c52a0ef014c83b54bf8e064cfa7bfc66b0dc256747bf8aec9c03507465b4d13955614ac689407380e605b2694c5250a622b3267bcd231a5133ae27f90d695bb03cc37286610cd61b845398f7f18112b4656e8ad10a522a8a56ec52b0a6e33aa20bd4f315ba14dc67b40698dca1b8420b8e0114e601a45fc54a18356589406b8030a91b1bd434a95cd2add522e2968b5aa8eb1bec37e82688adb149c2b654459aa214bc66f53f78ca21c8c9d7865321253e2e51292dd141d315624685431f152dfe5bf8822953f2a7c29b8c54a7ab33b49e5c62f1afd4e16358875a829b04840a64cc789c236443178cf88e131c249c285370a56331a9d2c52515392ace9d28ab30a662a8a9d2c5350a6e33329c2c6ed0e1255dc54b53178dd23da296bc53715c54af65af92b189aa2d3294dc4f300064f52861c4ef1b2143062778d88a17f42fc55a85311a5942fe296853515bd3f0666f862f1ac925de4bb8ccf0a6e2ad26c5d4451b15001686090bf218641040028fc0a50f0fcc1e183aca4b71b943708b1299a7122c9e54ab999a62ae42998aa899a714d429b8cd2989b313429a853314f128f69d28b2f0a6228f20c1c44d03052b76a798adca1fb584c29a9604a19b0c4c31d90cca1a3523413450cd9fa609c403b8584a14f1adc726433d8d060cf27ffc0bb04d93c5664b85371525339e31e91a09997332c552852915a5332e29b852b19d91e063c09168991b)))) (q (q (ReplayFast.packedGroup 6 0xc44018816b239e03ec07c902d08d53e0e72e838f1f0511ae2358b3723c93fa6aca93309993020c000872b06221a64664863b275a4c5ca78800b06963762664c001010641543e94aa1800203cc550915d19922734a0e8cb7154200048ae8cc9139a2a3a664c63b06221a640d58a4f2d421cec20c800b238e55a2550d4f501e62a844e68e009543020c35b800120aa1cac0d585010af101a60d583112b0d0006041800100d20acc8158aa1068f18ec187826f00be160c35a869907460e3c78d92392a4a53c40fd8346954301a431d830f01060acc815826f0562550411d4a8faa8a4fd2034d35700d200042c180832c122cdc54793391bb24792547c34b2672397450a91e480d35074a7a80f303d5000604186b7000218ec18782b3056218548158cc88003389435b800108f653d40798a8f0c2a2a82000c0691fd2507432a94f5010645d407986b72672397430a800106a203040d2926505e247dc21e8ccb2519000607980009fd31cac041835d20aa15da7c1c40d257501a604186b700d218ec18782b12d721854664d3cf04dd141608090ad210a3f448088243119508e6a0e94f52d6d01a6a7a808322ea03cc35b861500d207ae4bb8cb681071a6404185830d6a08e418885050c7609a4138937f00ee33241c792391e365494a788fe908f607ac87b8dd91f0543de1b0834d0016568a0f5c6b52a4a16bc0f590f71f0507ae6ea8dc91bc637146e68de900b205cc21d81eaa1ef1ad41a794d31fb2022c51d4fe9a75a06aca0790352c023b84aff8a3a99931ad4aa083a706ea48e43ec85ea8a0b08e40418505199203cc6fd94f5068937ee1d1838f0d6a160c34c8f1b2a4a53c4b0591e50b462cda664c3110d6a160c34c804b03564dc4a0782d506560b6c8df90f70dea5a5c97f96211bf514169ab808304721ad434c86b71fd233242828f48999308e434c80830d6a3fa435b915d29ea0c442c180f30a0a57446f691db02da0d846648af30b4e3dd28edc6b5266600ec04483a722ca0dd416b85ea9fd34574188804b0356503cab482d52ba2471c0b6803b22c908e60418583047218ec187826904e240ac7f4838f24724d5c35a8097011245242f54fe9aa82577a1a2d35b054e533211cd35701e6507411c94f522a108e604183450e5608e49ce8fe90dee476a7f4d41d0b0603cc34c85a3166e47949ad94f5196e4e0445e4345810653d434c8239283a0d1437a85a31fd144266658cb69fd3160c59b86f501e64e742d391e512c24d6c88443458b061a641c783a321ee0d141ac8fe8a1ef1cac34c87052d4253c4b054fe98e560dac37b9469011e027423f8576966f0b1c7f445a38d6a0a0c11b8323280602a49204239820255049ce82392d65020e35b8b3701060c442d1863b04d209c403b90f6a74b48e476b961f2c021daa87bc05f071e18ec18886152c3e4e94807872b0a05168e71280830d6e2cdc2d1847b01e611ae30a81ff071e140c1e590f708d616d22d1c3110e56012c9b8940f05aa0b7c16d91bf0c2a4e9437a86990746168cb4b40838d6e020c31d830f2d6a09a2041c08301e61adc30a8f4c8107020c712c72516630cb4a5940838d6e1854a7a80f3010611ec5478aa18a060b8e8d7846a81071adc30a8b3701e61a6432a80830e061bdc1ac85ad273a1a3c341940312c22cc4b53851f23ee3c7a041c0f30caa1ae442d883510aa1e9c42b94f501062a8459840838d6e18543958b37274a1bd4079869926b6125c28f838f0106168c1d18e251e360daca92822d05c6009c2a7823912c22c0a9d2c6990b5a1a243824b31a83a295491993a52c7a4e52550c655283a48cc5338aa12bd62cc2b5dd4f100152cde59b80f30d6e141430a8f74ad73185401d8584ad6f195494656b58c2a587caef56518c2a286c8085331835652849984b378d324574b288311009606aca07956905aa0b7cae891c7166e4592b28d5412ca218ec18795df04d1594607986b72a8208e49ce96510c2a258428088cb20215ace35b85011f4a232c74f4347868e0d7c17955c1a1fe5702174c2e92c2125e62788978a8d340bc258946881470fbc05156b18a5e4c52a89d5131b215abe5af852f166517d61d185f4ad5b3104abe9314ad57302cabe915f18314f561f683ef0ae14ea69fa825f27a9161e31d8587205a01dc8b7539381ee4ea49c986b8a74b4e9453056a981ee4c3a8a8d321196d3f1631d869922a100060008fc4ad4f287ca7956a595ae13645455669951a136455d4ca990ae215495b9117195213646a153e7aabe59a4411441f89e24f9a142c285083d2a3e0848a8f196d206640c882287fb0a4410383fcabbf45bcaef823aad4740d41f887d297472e8c62b56a18e562bcaa7bc4e504bd2fce26b94f694df29bc5f95395a72a2e02b4fc04312c6029c2068520ad3b458c28d876eaaeb55d45e05523aa462dbab4dc6e51815235602d940711a9575eaeb8b6c91ab3e9446a5697ad2e1a5273fc05f00b6023c04d8e7ead331acc19a881695bb03cc56e569783aa2722b4acf912cf30ccc8b44085814e1032041c08501060054b3c554389fe0fca79ad2bd169e135c5b04f139e26084479a5523aa46321a6bacd752a855a4e667863717515a2eb458b64ad231b9c0e88292ad1f0fec67c40e78d22039ab46c633199d122e24584891575239e0cc88e6ad1718cc59956898082) (q (ReplayFast.packedGroup 6 0xc5c17393bf18b2233a14fc2a7196e4e0414f8a552b76222a002c1ad00020adc235800512f637ea002c0f3035a11ac35b800105fe53d454c8d81196e0adc6fd94f100ba016c0478099013602749c0847f1c1a0cdc00282b511db244c476831d11dd2a660d6846b0d321ba49ad849722424792548c6e926b6125c8174a7da12a2ca2235c1ad08d6000441dc0f30d6e0bfc332c6071e9911ae00086b719360bfc2808f4887fb14cc2728586835b11ac1cb86650d6e00040d680f308d60ff417f8cea9033077c8384665835a440217cc38f07464d6c78d913b205a54920d6c46b072e1adc6b48001035a0be43738723061203cca7a94630cca0c5c0c893bf17be315c65b8533189d1c26391871723f215da332d5f728c6594c19991f885f30be41cb846a8b2749ac2ba446b80021adc079861524050be6ad981ad0cca0c4c00086b70b260e6c9b483fd1dae40b476b86830c761a6417f870905f24e943b5810f08d50ff61f782ff1e910be61fe82f88ccb00040798ba30caa007ca7a96ac8b27326c00080f30d6e0fe62808a9085972fec2948c24835b06b440c82cb072e549a165c81914fa164c0d680f32c06303c1cb83f92d4a48cc35182ca87f320ec35d86650d461a848d88ac1182a0fe46ae483b90ae32a495b9668903329f40d6800101e61adc54c88192b3a020a40cc819072e20ea54cca7d0b2603ccb019573221129f60d68a7d1b461a84a6f963d02092a4630a8a8f85fe435a41dc83b036611ec20b8c73196e544c7174819aabe1afc65b881910a9164e0d68397035a164c53e80f30caa2a3c54c86e124663c5426c8cde951f195435d885b106a215454886e1222e48cc54795b8952332fc98a8a910a6e13645614a7d872e29f4af04a9999ba136464a4a7d8c5e3f0426c8cba90771b848a84593835a0e5c53e8d0f14fa06b407986bf10aa20ec54c8dab1996342c6848593293d2a6653e8da31a1616043218fc1228a325a53ec0f30d7e215453e8daf222e2bc253ec655000203cc35f885510be1f3442d88350f661e9c53e8dab0a6e2a3e5758f15158a47345734a7d8c5e320c575924f187120669f38a9a8e130bfc1a345878b0e215435c86612a7d161e3f88818835b03cc35b85870e1229f49fa969b035929f63c294908e13161c07986b714fa1c2435b8a7d06a632dc9c986e50dc229ca53ed48f0f0b580c6914709899e1c240d686e50dc2305a384c4cf198e29f4b0187090f4a1ebc8bb885f0d761a848d88d5d1582334c66d47098e1218bcb238a988e13591c56145878b0e195407980010d76217c3e688550f661e9c69e8c57156a493c60545878b0e03cc26786550d7621543d38c192c8e2b122c3c5870002195407986bb10aa1fc43d98d3d18ae5aac55a8f2d2c1e05049e945878caa03cc00086bb10aa1fc42c3897722bd161e32a86bb10aa161c6b689770fe21ecc3c28709094e0484243851e8b0f31342c34a7d97de18bc60b4a6b89125992384c4a722be19ccb068708942f1234b32478584be457c9c98aba8e134e4c5354587a72629f2235d25304d10d4e3778a8e835b48cc35186a115825aa468c41a581524612067cf131df9000600081a5062206b42c1860707364fec35a83971dae033c8df8b3726d20e2434c8f1b291a39d2067c6f507120e5c35a858306221a649b4902f1e3655c4a46954f019e39d4b4f823984160bea0d6c001072e06940008239035a44040d2823908d60cb40008587035a0c441a9931701e61c220d6c63b0d3240d452786890359161e0d2823908d60ca418b863b06220004134821f05224f3c1f79035220203cc35f940710aa1ecc7328b1488d711ac39294b288d7069411c863b0b0e440411c81a50c76161c4e6941d01e61afc42a87f108d51c2635f88550fe22734a0e93a9196d161e1888699149e5a84b5d4505994e1f4a11cce25034a03cc35b85050d6e06ac6b4865506221ae442a87b3047215b4abe913b2ad2048400f8d371f522ea2282c139139a53d4700446b8caa4a349fa915f1f810d1e3478689263106960008397034a44049ab81a501e6161ca4894b527e9069600083972b6606920f5d2390476009ca9841a580020e5c0d241ad87de3b5a0d2c1a50c7600049fd80f3035a0cb4a0e83470d42368c0f5434792ee5074547928c835b0694187872b0c761a64b5094f100163da20d2d357000206b40d280f3068e181c35a83e12be62bfc9ed41ad834a45d400080f329ea582428286071cba4c343c28586834b000434c846b0e1218ec18782692d4253c40d2832907de4f3a0d2c30f0e560dac00581a5035a0472384c6b729ea1c24b018d2315b91c2600094f508d603cc35b83470b06181c1f095f3283a44d4b1181a5035a285c65b896d0e110d1e32a94f5068d11ae00080f30d3211aca0b87851542181c9ce83230a092a8619686b30e56205a235c72b08d60c3c6f68f688b0f50740f5446b800203cc080846b0c0e4e7485e908520223f4412388ca88d71954a7a80f3068f25dc0f58f951efd020e95d92df06ee53ca000c41f26ae000418880830d6e2a84664846b07460e3c1a3805b04a2161c01390ac8b0f161c0168ed7166e18521a3c63b056209bc1a38615279d11ae35b800119922a8404180f308f639747c1840f08d602f4999446ba5064ce423591a9004e005401490ad8a06403a235d3392c12) (ReplayFast.packedGroup 6 0x5a049e44f95abf6576c4434f839cda09c27bfd61f005a07bc7664ceb8c16505246cc30f11b20d948e9832919d53cb61d189c89e2b3ffc8684aa98dd2237a14bc2971551390e0c28ef299271acc37386990b3e324a717c6e3243d38a634b8e288f931f2434a4e298dce1c841e049ad8d5e1c9c36a437f935a0f2c1bf851c9c4b2b44b2947878d5e1e1a70dc20b21fd383624b86e90d360104a804e01832a2af26fdc3a31e35368eaff95689b0318e49264a7794ee37226bec20f2aaa25326b4c38d07423c6a649c3a309620e3c649492990fa1c4240dcd7d103624a26b0cd9316a314b469d4b3b975603dc53247878e4e1e1a59ccb391676149c5a84b398a4a2ce26a4c1e528b1346647f919117e533ae03a80aa83d71ca45fc830f0d2e01ec31e88df1fa622c492682b1242e07aa672c53f0d4e1b7ca32927b10d1334e63a852d18ad33360f381e51605332693a91b326520bd40528110998f1a4c16382c928ae12e4acb80fc997f18d45814ca98b8a599a2a6ce6b0a9a091c7fc4c958dbe5192642c7bd1381319e021916b0221316e1c18410989b0c441788a1106ca48e40a9826c982f1bec381836e982b35848c54c0f864e140c8794bff92c6147a5fcc3110656560a5f2cd930a5e34325d1c6af0d2e2d8e34786931e512d4e1c5839f201d2cae0f382c32b012bb636f96148cd34e8c334866b271a166a26fc46109bd2b2e6c9957b19812a6e5658a9a91d323a48404a9b95362a746724ae19f662d8a568d5510d665a52561c20b24e92ae6b00923905e52ace04e9148955b004c01283aa95530cdc4e34aa7ac5e58ec0554aa580be4f12551c7a70f6623ba4fec07b06264bec4fe8168952f511c8d44a89885e2a9a53bd2951ba928f605c8f4693fb035cae849a192f6427a127c24f125a4a4c3b7499b8d0249624c8c0d52ad125ee015926891df481caa9938691cf392cb0c48b5892e25ea034c0691fd246a244dc0790755209e7218d91216a34da3c2c1e514951d7e3af85250a562b7a3afcd730a622b4a39fc3fb16d9198e97c931d104d05de002817701e62b8c33186a30d7621543d3964f1861198e0bb80051aad15ce42a885f0f4e1ecc3e6924e882f1adc68b921282ef15cc0bb80f31db228f4331417782ee15cc552817703ea00146278417248e280c4738cde882f1bbc0bb841701e600149b392471336337c0cc86a31d061354956928110aa4dd49df85410a7a1dcc0f28319087a41dc09091bc8ae715cc20b817701e60014399875f0dce1acc5a986632c0a1cfc29587848ebf03cc5548bff058656f43af4573882e05dc07981f5000a1ccc98a922710be1f3442a87b30f4e1a7c3c2852b0ae6493c5fc89a117e11e169888aa28ae72f5c235c0ef27a5105e20b949101e6198c20b80f311dd105e35b841708d61e1455c446b882e05dc07986b708d62aa455196030dc218b454b446b88d63b6457080f7165511ae3168ccd22fe337220bc17701e6105c3778572882f489c42a87f10f4e4c543168ccd15460a0607b8e2882ef03cc0bb8281174614a439f8acb082e020c264846b0d7d1cfe079960323624c44568428182ee2e8c29b85290a665244b018aac82ef18cc07981f5113626445d18f23128214dc0ee89fd02ee521c988417781e62bb445a869f27ba0c743f68ac328be214439f81770a8a0a049f649fd94ee299c4d08a72932307d407989910a6e53044fe8a829323507431980f3262a319c919489b8c6603cc5448ed917463c8c29b853315662ae4534889b113e1a7c9ee831d0fda089ca2f88510e7e05dc4c84a898c66313498a8be51512316c6428a1d26f6591a5f7c0f31fbd2686b5389a096a71a6c5a94bdf8d36299c5378b53892e0cf45a94ba38c6603cc3314b378c66198a583c50722592bfe10f95d28cc73524331866120652b8698786610cda51ca56ec4b928ae2b824d7c0f5135d2a6e5658a9a9583162c59b4a9d8a4a2a721c2c45707092a8602e95588e830e5c3a04a9986264ad2401c52b1005060e14381828e9f386c3a74a919f7a55ba52aca1d2862369246dd33104c2293a467c16d01ae513a1a2c225265d07d69ab80f3068a07d44458ed916e1222e3198d0e868b07d40028da083eb00149138855105207d4399888b068a5ac446d488b8e663624b588d02868b30ac7ce8b5e83eb222c91388550f661e9c1a280050d6e233c3998a55186207d458a4a5583561cac187920701d258940b38121270e0c5ca0782611f1a1a2c30f8f6a919f489c42a88290dbe295454888cf11b52a465a08f9d03ca50dc6044a55800a1ccc68193150a6634c24bdd371140a59c2467c533119d23bea48863324ae2a949c98cce91b72ccc7ce81e5286e2fe2445c0050e66222c46d8ed91665236e76c93150a6e2932445cd0325ae222a467c6331045222e34f86df0e6648ca2b9ced921fa4c52235d5f110a90d16002834508d6236c0798f231db22c1a235c345000a52240798b931606489c42a81f5905207d21a2c0051b4200145e1800501e6489c42a87a716ca57ac61841ad85360daa002c001035a001473f86b708d60e8c1c78f1b0d6a160c17f8dd92b364792153c57305790a7e1899316800b11ac1cb841f035a11ac1cb800501e600042c186b705fe53d437382b70d320e8c1c78dfb1522017402d83450e463d2425884b725fe0a7c0b281910e9a))) (q (ReplayFast.packedGroup 6 0x594c060826c993f12c41d5454d8a9a3fc2624c01722ad2fa67788ee707aa3baa5e2c0f31e1113ee72684fb26810d2639583490aed2e56496857696cf069c0554b4b83e6213471d4a93807207c24c1c0fb13912136a6c884c91074a0c90c484d96ce077c5e245fd871a00120f5c3110d321b9c39287de803f1ab4a87400183d6330407981eb19822fa400081d723ea1ebc42f91e10d7500065f481eb003e330c0008c49066221345498cc1000a260c2fe8313073a2e8464f8caf214e220c35f80e92832217a4c1c005058647d498f87af10be0e7435d8625214d17f65a58b948003007c661833103d6330434c86e7109a2a4c18887250fbe00040eb8be923ea1ebc42f841f0d7d007e0f58cc10bfa07ac660922710aa1e9c00f81d723ea2fa200fc1eb19821a7c0028be9073a007c64f484d827e07ac660898302ee075c65580ef083e2132595c6f121f648ca4c1c1eb1982260c5954cab83d603cc6604983930643f2595c0f303d6330464f85351655073e0e792069657326c9c9498383d6163c1988cc1198a330a4a9c6ad1ff107ae5f48983195e07ac4a98c9e9653067491e4923a1ee4c32412c52d01ea138c9c193f283d707ac5ca82c3130632bc4128cc31652542c3d387c726ae57bc624482583d62e541618983195e1abc4128c4905fa4e642f68923196a3f8c65d4923994a14fc7938cb91652542c3d29107297a32ea0f5c983195e2cac0f58c97198632ac39489229957325c661863b195e0a7c655853b1f79325e37387212b4507ae59582c3130632bc1988cc303d6248e6248825833a131c65241eb8662330c65a83130d5e1ca417e9399232e32ec49185ed0992329467288250a5e075c0f58c969657260c6578a930a62065c0779641240e32ac3d687772822538a263c4c71cf9260e6528b2b193e28c44c14b2b81ea0b0c16787ad0fee1e9490a917f19861c9c34b84d126c21a9c9cb933d0a662a4c6558c970dd20f045ca918518920c4465d92c1165632d28c2c2c32ba6089465d517f86622ca4373872701ea481c3d687f7194a4e5c9ab94631526312418b830921ba2e524c1cc490d5e260c27a917f1eca330a8bfc2c316521abc3bd85ed194a1c9c18e90dd111a2e545498cbb22fe32ac14f9305196945fe353848d0a8620fc88e857f192e43f61ce8cb4998b2fa47ce8b288bfb0cc4661869f196a2fa42fe8b2897271fc43d382818a6a0a02331c6430c5a198a57ac1d703e923ee07781972c810a9e15182a691db075c9b948d581e62e4a3cad53700090a9e0ef824b0f2a57aa11ccfe918f9075615388ed0c1207540d98e0727721c9c27a905d06da3e441cf935d03122724104c6930d0a08e20eac8ed0c12235425881d515320ada0eac4b111da182446a82a709321a4c34288fb13920ea46628af5217a068c7b28f9108de08240ea4af58936125c82e812715e933160e293a103e52bd69db80de91f723544768609096201041cf8497153206442f6860911f6331463e8af518c6136c7814cc58bda52246628bc316ca3fa40ef8ef6998b33342ce883110561f341a18af7256e2e6c1518b3295ef2eec1518b5491f7522465a8af70b3a20c43e68c4921fa2ca2476c6850ef606cc25886d30dfa3b7a46ac2a709621264342868f072e1814a82849b0d261a2c34d86d30df625444e142a78d0a023c04c82a70c0a1dec0db42a7813a026c04c808f0026017c011868b0d0a1a6c46a88fb2b261c9c7d384f50ae21b5c1b682a7085e196c38294f905b606bc0fb831304fe23b474b48fb8132023c0db48d58132023c0db872118de0cc402f809b0026008cb3e84f5226607dca1f82db11aa017c26d827f11f5312e3289551257e02aa54acc4b195a331454a8beb02463e7a8bac1ef03da00b28b8c6af05fd42de75690b6a2d71a5489f80e30fc9454614c819f05ae176a2d0c5a10f0542ee35786d897132bf40ce865795ea195c0ef8b88a17351240cb95b118e92e963028ed6967b2cf45d25021808200ec58f4af783ca2bda7a2c05b00c210da6c5cf451e96143c7674d799af2362c6ad4fa1822e3bc243dc0f31f412006265853f0a5a12248eb880110ee21ec3f88821259e4d922ccc5992849407639592c09fcb079c161958c84d717241354f1382023f9277ed555227d35e66c58d789d6342ec756d0b9204212ec80e4eab9d623aac1088f13097e3ab2755cefd097e3aaa897c189287d3aa6093966d23f6197208cd60722a244bc08c8ea8a2a34f8c745507397520a8c62b4eb1a0e612fc7585145ab7e501a8a1c25d056d08b6116851ea26b16442bb5109969a4406ad78c62a1fb492c5ca41d58056162c0ea928b228543de0549298a1e70e0ca3b486d824e21b274bcf551d2e045475a4e4382da390c0b550d79de6029491f4f198c36435c78c81151d6208547564f199e32085479d50d79eea045476050d1802a4b9a863c383081517ee86385fb0bfe3662863c5fb16d542f60939350910f0a3444350739e2641ca444c9f51e3e186c444821502263ab2856c6af2cd5427e0248f42a12b3924863508588a64f22840c4530cb941de164917096c71a145b1485181e62142808c04704f93ffe30782731be93fe630286d49fd32d941518bc29fa3132481a81388e7307fc6fc427d838209f439c409f84de027c1384f8186263e027decdf11f193ece27b91969f53) (q (ReplayFast.packedGroup 6 0xd9e228922486c34d244d043558ec2047a1a0c43d02010bde06a891a854f141c20741eb83560e444fe41a7a35a48142504039aaae44340d381eb00720a9c669424b8c0a0bda0f5c9cd03d6092c0799357007208f41a0835515c23c8cae1948b16790d061a081eb86c2341c0f58039047a46b42c183930d323f6c37483a103e240bc0e184a922610d8668386e903d6160c1c986990d6a3f6c01c823d074235a41add1290b462b020f5d10d03d60d06125909d07b107aeaab90bf03d64b4c12580390682363c2fb922710aa1e9caf54341a17e07ac969966f049614b459683411a39092e1258d61217e341c374869906221ca43ef89cc84970f6485f8d0706221ba412591ff1ac1092e6b0803903ce555c16181a7044a092c18b8e608497092c14e82fd14210d56587852d1615092e161803903ce265c125424f84964de43cc41a79a6e14b46c8403990de00e44b2843b217e2734aba81a7123233da01cc43b26ae42fc21d89cd2aea01ec31e81a706223f6c01c867d0df219fc33b824f06aa4e847e991d31f0248e43c181a127690d5603d863d06220acc1ae94212c3204c428e840721bd093e03d863d06222fe4127963b204d093e8e9836680733f6c85f843b0dd22734aba807b0c7a069c1888af306c2093c34786910d0657b489f8ab9274259741ad851d026600e49809482849f42fc21d9575139a18f403d86e906222bcc1b08fdb049e069c43783550152029c2038cc109f60f1c35a95ac86ab42fc21d9575139a18f403d86e906222bcc1b08445123e0d521b0c35f06c23e021aacfdb0c7a0c441aa942111b204c481343558dd20d541ad8bff189a147a48fc63d06222bcc374807b0a3650840b5835506c249ac4e344459fb655d44e6843b217e14743428693093e247c7e98445204d247e4e69575217e1ba421d891f038a111481393a090df55d44e6843b1552341a21dc43b13991d460b5821f285110ee21d886f16a21d42437c86f2ae92466377891890df21bc3778ed922191d4621d8d930ea2334a48cced916711d46aba886f0dde1d4476c8b0e8ea310ecaba886f217e1d443778ed91232248e16186bf27124c7c647885e90df42fc14483d88ea303cc6b045b5a40e1e9490a82c3062622c47e9821f053a0c3494b8121032250822b7d0ff248a00b2241c0f328bd10eeaba90bf139a38a421d446fac3e182caa04445a17e01ec189813102d64e2cae841b7a25e06da21dd0bf0626334caab843b0a5a330c6ca443b8626330c69e43d99a6214b46c4424f871a0a3c127438d9fa63fcc9d042f78c721abc34b86e90726160c1d08d690d2a44a4976913085571ab4369428590de248c2a7425181de28fa0fdcb19276d0496144839d143618ec0198699229e18ec76b943505120e740808683024a1b4c2648ea3000207ec2fc8b41162a266452641fb9a6a30d44cc8ae6824b0a241ce810100661a6417f900919421f7c079812528d505f668f899918350496a5c8c3e80671a2414488f10dd200cc1c68ed7073a075c1c98125083210c46f48df500020f647098d25184a0bdc56941258dd21a2434086e71bea35341fa915b084a104c90d8de908ae0f542f085b51bf100ce2d4846f24720a2447892230dee1ba420a863b047a0e4c1c68b771b923734023812504e236d40fd8033084a4f446f88de91bf205f41424125a472373402386e9082a08f420c843104a2378c6f48dd5087602e41088277024a37e41558ddf1be20dc4222817d255504968a58b55024a2c52237c6f70dd218ec2d4826f0ea210640fd436382e63712144c699062601ec1b192fb2842035c14483c1053e3604a2780a714290a261b192fb0626508406b828911620e74118428986c64bec189942101ae0174237836325f60c4ca1080d7034e3f4c2b78fd305120c4c1b1942109061bcc0d386992d3a56a2241c6f306c64bec189942101ae017434c86850d060e842418ecd0d820e4c1c6902f0c2915be92891a889070d8c97d83132842035c02e846f871a45d21b1c38d06c601ec189863b0d32120c237856f242e57f2241c07b0c7610dc1b18f450906069c87b95e8890706a40d183130c760fa49c5917521bd0d8e0d3812709060e341b144838ede030c2414363877e0d8c0d381272716104a1b1c1a722ea567a0d3c1a70b520d8a5e2d3cd23550d8e03d8fd3073a27f4189863b0d320d6c5c595ff004e57440b541a786c601ec31d961f034e45ba1b1c061011e02749b88482834f0e341898f7f034e4bec06b9420834f1a6445f863b0342069c9d082b106b60d8c1ae9027049e1a043448df51bf2473c36a84550bc22f120d3c1a700f60e347bf94a103de587c31d93cf0152120cae0841289071dbc1c98482991f075c3e68c8e920335c407492070f4a1e9c90a87c7120239926b8c07b06264bec0b5819128791cc63c9938703ae1ecc13487c70e6133160c888ee99870c7403d8cc30f8e1e9c3d9920728264e1a661d5f92492064414e94211fa6048492f4cc188ea1dba168c2d1290a1eb42cd8cbb8fee35c2435c5390a4a21ac9c8880b032255e265ccc4729de131240dc4d7103532d62129125211211ec72383a513b24f0c97848e78f0600e44738da303ed1fd607a955d0fe9239e47381f2995f3aaca034cab89b6463a553c63d0e4619f438086770a3e4c0c38d818d05362a9c7c880751d0a) (ReplayFast.packedGroup 6 0x3d4177852716aa1ba455492c1160655b45b244c18946585c260893b149913064998b4d0a961304395831116da03cc9ab8b71262a0aec2938b3316aa1ba4960931116c90c8e1918a4c8a9b14cc177c2ef1629152eaeb854b10ce317a2a5cb6d18be00cc2004515a3060b0c58a44c18dbe4d5c5b84495949a065424a8b15001a59045b8802f16a912565af84430d5e2c545268195088600349038b710f4e124e39093f2888729345b780ef01e6110c5af84ef27122c52221cb6f0886215491386bb0c4a2dc2221c7a70877481c58a438d81de14c4a714341999a2d9219eca4d14622d04191cb150a6a0bbe9b08b4c845747d40eb8c4c8453048c11592d882eb0ee48bd4067998e1a52032c3fb0c5e048cb208915240e05d43d587a50f5a20e48bb92150eee443c28a9289029e19bc2498495044e08a403380650c4611348e8424baa722dc20fccf1f05ba3d620dcc56b2179060691791f482fb3cc43688f3e8253079415193df0f1902c66968039135d02b66d8831d190d00be37487231fb64d5c01786b1275e19449c2874d0ca6190426483170252092c1778781064602b434d849709e610f495d95252a36171c88a818d07ea1094215931b0af602acb2983150162064465181d702fa3a8c0798fa32d06188c979883c82fb05f40798a1282fb0c540be80ef28d505f69df93ea815b0bbc50d802f02524e1405681b90a3d02b605693570e4600bc079938509921afc42a87a70e9a0c5c1778fdb064638940c893bf2aa219449d786531cda312c058896d0f02092c37481210a3604d474292ff004e00540be826703ae0b4a0bed4eb03f215345298f11170902b619182ef049604a401793af0ca61c8c3a6865126ae3f6c374833d0a3e04840c680ab1f2202c4b2981911cda434c056822d062a46fc0138015258207e4577854d17064a9c5d540ad86460cf4391802f275e194c7ed874d0a3e06347c886512ca639b431e82ef0252434c05580b1015a1e041259385099216bc37491f71d0a2a9c13685c70ba6176ca35861b02fa0d045a8900d1faa3fec7fb843f03021e2a1a0d00b12aa3f5a19ec129005e4e140dcc33d0a020c8c24f802f1fb611cc1ca965324da06e219ec12911c50c8eb0182ef805e55dc177869309810bbe0178fdb2aee2b44177802f2aee092c9d786530e461d3432886b11fb61ba44b490f3031a1c043e242ef805e4e1495d81292aee4ebc3298fdb0e461d34290818d194e1402125c02f1412246c9c241b99c36193a094c6e9005e1ac49d786510d2e1f749c284f91fb6194caa880ab016204a473687df0f02580c12581b921f248ec5e341b9805e3f6c358865102521f7c39196032aa225b434b93570dd20c5498d4129805e4e1409493af0b961b44aa886e90d2e3f6c35886532ca63e4419e80430fba2e8c28e9477283e5842094c02f0e464ebc32995511fb6594c7c8833d270a13e434b874d0d621ba45ee82d505b644d42f340b181820314b29402f816200bcb2981b91f5102c60179653016204a47ed86e92aa21acca318e252cf20cf465385010d36125ca9282ef05aa58420dcc44f08a62372058c02f0252282448d402f9fb61c8c01780b102a2147c29086852cfe1f7a058c02f2aa2041c1a0402f805e1d6c2b595f70d663f6c60887df0352115c647852102aa054c49a851d0cfa1c8c57993570dd202c418492c10372425c17f8cc8837316ac00240b18a42147435994632cf257dc9ab86e901620c8c1c6843a8163127440c838d1166099a036cf2f095500be3ad86b32cf215acafb8191182219640d484570a4205540a989350dd2506cafb86b32cf2196422b851d090e1484090875b0e46304427c87dd0992518c9ab802f135a0b6c0588e29174246fc0f983310a9e17ec03680f51d4502c61d2862b062e0c248df85ab0a9e496c590806d266e2304584406d84fe2be2017c6e9283657dc35996790cb2115c28e86932aa21d6c608938b022210e427c96130bda1b4493a80b124724ca4133802f0b4e18fa017c51d0d2604fc27c87dd0d2e132438385510dd2141c20a8ba121f23d2c73d802f00da1d143e781b90a9606044d184432049334e0a9957e9993548c8004c8f88ae4aea626c39d00090aae30282aa97ff331c9804bd58d561e5c5ee911f05b650fa5e3c01719452dde011801326fe07c25b4c6850d26126c6644b519d42130c7434ae98a66502a12cc25900663da232fd3b9035e554432f41459cf63b3c0a28e9494e329c4ae18ae8967b0e741c886128b632e0c5ea831d171d111e2d88446967352b45b481df178d2cb61c594ec961f14d49c94b0b862e40f2570c0f30d7528fe1c9800494230e4c00049cd81e64c424d0c85f0f9a0cfc18b946688d3066423493be933300dc06b815701f9265e02083a909ee22ca3a8c31300f61d444584965acc63d3a30cc61910a30c74428491f81e647aa48cd2f910621ebc166866d1d4d240e1f191ae91b300ec70e481983e623645e182ff1031236648188d9199a246448f908f10a9247e35d86a31765246646c8f23120703cc46c4819856e08e440c8b6491b30adca9181f3109a0bfc838486faa1236423efd67919611f6638186fb23e6305a2fbc095051e397a209c507082513ee06e926c8943118400044458a0e449221dc7d3031a08dc3ec89031c660c4c00b802b1ed23ada1ecc4350749)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x467423988330e021fec1c886e718ce1c8c01786e7296610ec1968d7d2b5520ce391919d10661f9c31e8b31103120ce8ce82730c1e238c72b47fb8e4659ecb2947e1a8023cea086c7df2802045408647df9d1a3a4a2e4c5c927911f7614788868f9f153c0a547c597820a8c63a478f81ea4b923c6d1f518551e2e9c38141240d1e062698aec8eb74b2c6c6421d8546067410e878f249517ee2fd815327711d1635695908e871b4c8b891368e8354b420640678d361ad403340838722020a39fc2fd1bb11af60f282d3144e32ec3d646b9a2464ddc378829d03ae1eec85182688ca707940a5464f8c5a21ea312c6330a5e3ae2311c82903ca4232128c0f504a116de62c814a892700fc50f80fd299e167cae6444389ea4ae221dc3332965108627c956485df100c221414b880629341918b5f032e0bbc074843b05de03a41918b5f0f5a1fdc0a586231681052e17780e9080629341918b5f0a621eb43bb814b024210f45aa812316290d161a28403962a0c8c21096af05de03a437282c30806460a210cb1505de03a41918b5f240e1e94883842116de124c394872116422dc473e8b4c89270bbc0748b1506462d7c2498b410b6e2d32249c32309261b9c37489f11be1124e7c2839d0c4a2d92210cb1505de03a41918b5f01e64ac49c4409f8df6027c8364345868a2c82177c2ef06462d7c2498b330c9e2dbc35c8b5525be13dc000847b08c21084526819701de3fac0d982fd200910863278b6f05de1ae45aa92df09ee00045a686e90842124c5998b150dca0c8c5af8653164206744c984c72d165a1c64b8b708ca70c8cb578b5f26ae194c5b846b9969a12341918b5f0a72124c599911d16d919e60ce84c68ca71ca418882fd19ca18ac7c6968688431324329800109260bbc1cb968b16ca4b7c5aa83232d5e2ccc58a86e526ee213c66687e90cf229341898edf00c61cfc210467989260bbc1cb968b06465abc58a86e516be21948bb96771699194e1918b5f09a62d32327c493162a193c19196af01e61b9465b86bf2d162154476800489272c54177849316de03cc32786bf10aa1e9c3d991f503ae0e745b28ccd0ea2110a327c3232579124e1778b1505860c8c5af86af169a193c0eb82cd0f4a1e9c8838653164239f42498b708ca7194c939464f85de2c541618323073a2d9432794150bda194c5818fe316d9194e17e935711be2aa44f88e548c9f0bbc1ce8b6516421894ad08345868a2932312cb1516063f945b642ef864600e41778b408c4723fc5a645fb830a334a2edc6e91789174e1bc8c9e895b14cc25643478d060d1a2ddc02f26a915362c587fa82f3160c5d2406b82f201aa2a5c18d261114563f0803888ab0df422a929f10c5096633c88f10dea1bdc37995ff1526096c926818d0dd246240fb82591ac513a6381948c89cb5354577402180422a8226cc6e318a9130635a874089531b7c3a144958132251a1a3c67b068d100602084a886ff114c58c4323868229341918b21068b03bc24a4341962a0d043fc87af068a2d0407a920686830dfc5b78341068a2d048568b4d0912132407a84aa86ff0d145a080f501e613a45a6848928f50d16200800109822dbc1a28b7106462c8427892c510a6441c1bf8b55169a260458a437f868213045b780f308020004278837f09b2185c7a6437f969a00045b5861506fe432226cc4970dd203cc97f8c4d05824caa200c4c116de1a6c47084f308022d54374849707224b7c1cc83972d1603e45b2810b17fe2daa260c3410f0d10065a6834516e2150c1918b21068a2dc426e887316290d16391840109820d14b258b40868b0d04260834516de1894017922b16a913060178b55000213045b7862509b22d0429384e50d7a2154b2f8b4c89b30c8c2608b6f0c4a00040178b550e461b9c5a684d90d7a215442b87a70a2a18ac95b8b330c7a18e440c451596de3e3458a822b103113060178b55068259f42608b40880300bc5aa834111c2100400085152cfa21c45ee8b4d168213242b585ed091a149c9e493f70c822dac5b686a9077216042dd88330fe2532228ac00103221c8c1918b2116de189427889a10d7910060c8872306820c8c5908b4d068a2dbc4d09104868b13e4438434186462c841a08b4108022c0c07a851516e22db458a82c3240e0c741a287a48a2b00bc5aa84c18a4e0bba200c54b06260d045a0832316421c9c5b680f50802575c2608b331c522c546618b70898303d429992e488031b84144829f080215b428a43418982152c357854d05120d022a6c4c10a962db437086af0ef617b45b295d70afe153459985d3092e2d5429490328ba72db45b286af0ef617b47db80e9143a20c43d7843a8a9b2db45b2857f2bae1c9c1898595222620c47db8b150f5e50aa2a5c32305fd130619182ff09822d946668cbf0d5e1dec2f68e5916291306357839d06831dec3028b6b09ea182c0008b4d09b60ee41a0905d11c23d941b6845308a24a3c873434189ea0cf6393857486470cf42608b6f0a9613241918b41126603cc35c88550f662c549fe937501d2075c0fa839d0ea20d022a5c4c116de24cc5a6833d22e606ac2a5832316821a6c26e80f30d7221544148a8903ea37b40eb8a4f0b3a16ac5b244c1a32e13d41918b40867b0cf42214323969a0c8c2608b6f0a961cac18881ab0a9a2ccc6778001099a) (q (ReplayFast.packedGroup 6 0x3343958a2d232e13d4126830106221ed447980f50a5a23aa3dac05900ae1dd437492231ba2378c2edd4390bb51dd634b941b07821da44dc8533133d0c060668a2d06021fbc126919709921cac3ba830f11be1fa43da477580aa014c447877511f11fbe47892228fd31a5c299876915e6015402980f511ee2ba445487f90ef31de48e247b580aa014c44c898b0eeb46048e24301819a28b48cb84f5113e03bc2968924849b465c27a89b9232e13243ba823d00a6015c07a852d049a224418887b5060214cc3b4941a8f6b0c0449b83110e564b04490430180ae0c0491147758a6a0e343ba916d0fe603dc71e438d8a6a015402992b2819b28044c08a2d019a1ed4292876900b201541c68c4713664d5c4ee438d80aa201c40687ff0ef21eec1c6887f0fd228643f7892b091a14e4655891c8fdf465c27b89248fd31fa430494148fd3465c27e872911221cfc9ff47b5a32e132402a80590fdd033606689c48a5b1ed443f40cda32e14b44d584f712fa24bc43f87b70fd220e4066839d13ca4b744f140cd80b2014c4c78461019914b62969361125d2606516899300aa015c50088bb128628942988e270c6218bc4c0890893271ca434b831115e628044a187690a5e21fc4cf87b70c7220e47c5498d8b96576a4c0caa9133d25e60ce92e292db1adc40c496981e63c8a4aac01326d524d6194945492670dd4a67491fa8ba0002487d3ef1dd523fea04826891db49bc13848e9a04e305a471c2ed223258420dad52903692386016952901f923767ba8fa11d81227665b866d0599221e5ab8b43289a2c5a43dc6f123061ebc16182d3162e077c5c14875aa8a54ea439d25d06dd218e7078e110e090b8e000847b05c5213e17180008aaf155c474419795fa065c100483d89b63a7a419cded1b7e12fc6ef480589a2135c69647eb820208c4902878300660f023c4c09524e11d360ef81e517851c5627380008cbf07942f98edc85a314cc0f2863305a1020e0f280828c2727c480344ef899a000226ec7830461107e217847a881b103428e422d81ea3cba10ccebd1ee6130c7af41459ab6304c18e8c6082130e74308406f8dfa1c0c37b8f8d061e4ee40378109092e010411692bb004e546c0fb4109828a0c3c37e87030dee3e340d9841f09ea01bc279856b277208648a49279021216a40fdd6330001042618781b32772381c2b586fd1c5a07ec93c914903ae13743a686172c661ccc5458ca502122a5226ed1490c2658cc32c964908be58a210cc06f071e25ea0a2c30f0dfa1c0c37b8f8d0366107c03784f30ad613247168e0727721a6c0c88317031257241018715023a00bcb3a8641011e07ec1f484ef09ba287c1c7837506620dec16a8219191a05149df8a8114f22a0c44e8a7e89df126c1648d2113b113768ba9688883f01bc37e87030dee3e3434d841f09721a14349849b061e06cc37e86f70efe02640c3818912a20bea20fc06f0dfa1c0c37b8f8d061e06cc26e877f083e211c1ce8b96883f1bf438186f71f1a107a26ec6fd0dee1c0c7c6830f0ae206ca20fc397108d01e6a358a291b5a34346c18065187d01be37e87030dee3e341878e07277201bc21e80790dfa1c0c37b8f8d061e381c0d9841f0ad61dfc0c381890dfa1c0c37b8f8d061e137491c925104cd13768b182670476005c01380fd0f11119e8b8877a883f1bf438186f71f1a0c3c0d987d5061e1bf438186f71f1a01e49dc8e0700de06cc1f481fb02ee392410c846724f1086638186fd0dee3e3418781fb08ce51ac20f821888cf13d42b8441fa8ba13d425b814528d5086664c8beb043232b203cc6fd0e061bdc7c6830f1c0e4ee40d9869b00b602ec73689f30312107c93c90a507220e2c03c9149073a3f9c2b884b12aa2589c817845f167a197cb199628883f0c3c37e87030dee3e340d98fe720b901be059806f0182410a084c109123d020e0ef8bb080cf56cc3f5806709ba355a033c4dd010613c400095b30722019c0798b3719b9020e402862d0dc2019c07989332465019ead98467083e00bc26480f325be03a403380830fd613749e98c1281072e641cb95b880cf132420f92df01d21bbc079810b09ba43bc041841f092e4d6c37484c909e2357465294db00cd107e20f883d106614a4264846701061bbc26e898d19ba042c4e68cdb0d3e243c671441f883e13ba41ec4ef107a107e1c8841e907b20cc294897909de0e5c41985291a0520ce41984672362273426e8d42906713bc3f584dd1a811fae1cb841e89df56d42948527199e13bc35b8d1707263282277cd1b08ce03cc277852723624c42277cd1d0d462732041c4dd010613bc2958d4489df13bc84e8a4089df020c27785650fd62aec55f8529073a2b5a3f5c5650a6e14ac66a839d1a8115968098d1289df020c26784ef0a5634942958ccb073a35da277cab519960e745714083883e132404184ef12ee0e4c68b44ef8dde3b64b0b446780721324079846725be03a4a9390c3072e43bc86044678d6e0c9c01c84ef09ba34fc29483912ca910fe9038c2a884715940c8816d00c6108a21dc4972116148a14dc6b3072211cc1e884150e4600bc2a886e70ff610ec33f869100861c6c38b919d0aee152c88c82d5053609cc3079045216640a486a90d91afa02e4022843f1e1e119c13b88750fd50436086940702950436086814a8877) (ReplayFast.packedGroup 6 0xca49c38f910242343421e8d832c7210146d643ff8fa6102c3e9872b03560ffc06283410d36415424a847f0562113c45a800b11b5102e34d81ab15110e366b58d3b0a024d9423985331a190d06395964a86171cac4a39330860301ecb1242938be651f2124c0e90ea108a638184351d3605b406b891a840b022c91c823b23de009ca2782fa82570794177405180a204ac029414f83be0bba095c94310aa1ecc43f40cd82021a6c095405381e6019c35f4051819a25ac02980511211014e029805983be052a02bc7b12491014e02980558546052a029c30b00a6015c124879922da03bc1694051840a01641808051029e22a445788a500aa311a0a7c0cd12d6053c0288a2d140249fc0cc87770f961cd202ac80d0f7621fc44840518602081402a8051045222a4293889e845314ac29a89aa80a301445168443029d0156516814f0d56014402a84f51ec9015602a805904521dc48bb921505260c0443f892e8453081411488ba8527490c28b848d135108a61c689b8829f053c10288c3019a25d418089f700aa016402989dd091a10b20a7c40b14020a4c516830b00aa01640298057068214ac24e84bd12564b6411487b9090e1ddc0a780e91f6e26e225ec34100aa016402992430ef2203224ec05500b21234029842d832a200a205c30b019a0c0402a805900a6102c4fb89750332200c24689dc8817015402c829324fe1dc48bb89b3068327ac180c30114660d040178c2b145a1c84355830b0682033448b927f0ee64fca1a0c30b01de14b2185c20511750c06512830110fe250a180c05900ae1edc41c92dd0c5228644a18a0f145a015402b863b1386075c8ee4293819a25aa102c205145909362799596840b0334126820484af03d46964205840a015402b8257146625ac4a1830b0d4e275212bc205140228cc29f89d4840b095c3558721040a1c6402a80571d95081639086ab04ae1c641498301040a54b4390869700a6015ca1f818d1f560b747c38a9715e605640aa8e6b02263e6a102c29306021da401c952d0d561b9c34b805100a6015ca1f93c91ce206341028a9702663eac16a83830e820e7c9808658860354b439086e70d2e056c382842d11010a4e12b805900ae0a4ca1f830102b6055c0a9818d190a46fc80d8ffd02264142180c05900aa015c81f82570e421aac38c42938e421aac029805900ae1c647d8425780b2014c02b82570526102c7d88f93060250fc738893d289d0c0624e825708163e4c029805900ae3ec41808fc72bca1d72180c0590816014c12b83411f9e0a4c1808fcc8683095c029805908163e4c9de8fc7093a0a4c0458f891f9a0d0426184bd1f92411c7e5449d8526095c2058f9300b2014c02b8fb10152029c49e91a888170a4c20580a9014e54b422b83370a32146a205c29304ae1a5c0298057093a37f44f4851b08161aac714943f0a96431a205c9e90ab6014c02b93bd1f5a15749d092510815157602b805313d2022c7c38fb5225a3ebc2618340881746a401480d7247e4bec205455b814a2a5a28dc25713d2014c02b8dfd05261a5c9e4851b24aa152c9d086af18b5146e029825700ae3ee49e48fb505260c047d6449d85264f449e4849d258614662ed93c90526095c02a80531f2e3e641808f8e893b0a4c9e643018e160d04503853913ed0a4e12b831300a20a4c31e849d071610f41cf8133005a23b472180e90601127601c8293144a0a2402c80570c4d0a4e1898697052600e424e87210ed22bca237c31d18550d064ac89dd063a24aa149c257093a125c374869700a6015c35587212d2254743a0871b07060b547d5425786261a5c1a0849d0e42095c5798769087a00e212bc49d0e420d04911807b00aa016402b829308de3e3412b952f207d11be01c805500ae1464237898f295624ba237c05500b21b8c23792428a33015402b898729562492237c80d0f76202c43f94e512410a4e24e87210682488c03d805500b20a4c49b89fb13c6221443f87690f723e34405924313610a4e24e834100f6325c23787210d56015402c80572a5e0a4c81f434186821c8424eca0100aa015c4b58a3312864b6418e89d50f7624a21a0c15302ae01ec18986970a320c2438282570682422c23d805900ae414485487690aba28021a0c34109ee146a1a0c2570682127428dc0390ed1127696f94f08683016402b905121561da401c855b25be265429489de849b015402c8057049a0c4c28c941b093a095c3aa903f0682146418987270a351d5628c86970e4e0f04a7887270a320c4ca0d87b503461d5497887748f6b1c9c2ba857709f2109a24ec6970e4e14641e0805300ae12744f4951d28c23ebc7da89631f0e130c4ea451b89ea1dd224ec49d00b2014c740449d8a361a5c39385190782127482e87b4893b5584a3b849d0a3d1ed618987270f69146e34b87270a320f042ed851b0fd247a451585768fd31c9c28c83131f6e1dd22edd3cd287246a228cc05900a6015c37492230a3237f42ed8dfe8a33488caff86e900f647b428c96010476002c054840e8a33488c8dd80571c32272c72743418e4e054c2ba424d8fde1fa4126834100a2015402c88f911d621fc29687b901d2202c97884b911fa1a1428c8f6512210d064a1805500ae47740ef83408fdf13d412687e981ea0c062968942849b015402b88f3124a47740ef88d0819b))) (q (ReplayFast.packedGroup 6 0x2e043188c388577014c42a87a7057600140eb91f517f50aee02988550f4e00140eb91f503da0aec3f88c0b1832591400040d183da014c42a87a701a200140eb866681a307b415d8c9b01a100ce019886681a307b40688c0b03da014c42a87a7043f286c90340d18d76075c1d085fd03da014c42a87f101e62c3c12f835b0072087c06888ab005e2312068c05310aa1fc435d81d70bfa0e840798b0f06b6087c0f680390d7e097c068848b005e19445d09551257e312c18a8f9100ea4eda245cb0f15e10d6e2c18699094e457c243848b114e1ba4817421f81e62c3c45e80f303da1aec0eb8b0f00a621543f8825f0d7e087c068c5830d76075c1d082bb0d3207b43108d6900720344433835b0ac903462c186bb03ae35a40f6803905860e8415d869910ce0d6c52d8a8d01a2290a1adc6b506b5087e569858307421a646b4805310aa1e9c90386b501e644a4560821f27ba29ea35fc0f3161e29d235dc1ed00a621543d38667a3ea2aba0f6c5830d6a014c42a87a7189a075c35d81ed059a0b04a92839d00a621543d381d723ea03cc9ca86668d771aec0f6cc4d03da014c42a87a703ae47d4079894523ca16a46fa46bb873a019c02988550f4e31340eb91f50d6a4e5417c82cb2a790aee1cb82ba8ccf299c0c142bb8d7e1aec51f86070726014c42a87a703ae47d415d952b0ccd0aee8fa8b7517b22f5c5ed82cd0c6e19b415d466780a621543d381d701e6481416682310cce531c0eb82cd0cda47d45bc8c0117da18dc1698cb301de34b45348311035635d44b18f1e8d7f019c303839700ca03cc6fa86b705fe3dd443384fe8d770ce441d467180a621540798823262a30a2332d5e5142919860d58311149e059caff8a9283072cac330866d241903fe34c80fe80a301440c1462980a21d62313c05123a114b60289260855b014415644e980a21e8a070c051237101e6a368c2a80cb199400186070b061a6435a838907363c6c6ec92ff09d21534b118d2b041a03843e495cd00ca50545ee95c92c21019630384e90736153403281f100a20e5c1c4866500060e6c78d86b50d32160c30384e90a9a44a407980651bb213acb11820d25fe16ac69580e10f9257341c9890719a24f3c296871311c658441848f1521a601e2296c39709fe584443395c889d31ad40328dd907121994001839b1e364bfc2c1869907c2241c4a88f2880cb199400186070b061a6435a93fb07363b5c1c486f51e3640bc03283e1120e39d4105949b15810196028866500064fec37a83890d32160c1cd8f1b0c0e3b5c1cb852d01e60e4c35a854d1cea44a4ae684e919a2189c4868b9d179a299459d8bbd00ca2e0a313d0d31fea077c44345db81ea17a22dcc6b52c46579c2f0459b8d122854a4b800a8abb0e7c4e4455ba346083a2a9c1a5001512b672480a70221088e1118ee285a3079431982d10ce219cc2cd93d70959152e01996ba8a5b254c37d89c28a3718d475344cd831a50fa255d5a92aaa08ea210c92d279106067af86d11ec505d66c2939f066236145aa817518da06045dd82b715ee077c6a284db135e34942108d7309ea3cea210c7210d564fcc3d3821dabd630920c0c331030235dc6c2872102ea1b9c6a284db184a0b0c9b08d252b462b4c0ca80ef22fa0b3a0bac21d1a4a06046bb81751ae614bca8a41758662087469281811aee361439083d109ea0aac6a28d7b2c2605d210ec3311a8a4fe461284cd058603d416787ad0fee12aa0c0c3310302349427386530fe906066c2872106621b9c10e84c909ea35cc5aa85ff03ca1084612940d03022b4c9ab8f850a332bdc6364443a3ea3092210c5ff07a22ee41ee86230fad08768cb8c6d084235cc6c288d30bda0cc45aa81e5043a2eecab98c250c4a50346768e2915a510866c289ed25710cc66c283311b06000428c84211a4a27b422144218a3210846bb95931af62d540f280f50a360b4c37787ab105a0a4a28dc519084235dc5aa81e5135e351228cc7210d5635cc28c8d77072e34944128ceb18d91466390851b18de35ec28c8c248a3735fc31695731ae63a2469245198b1e2d54a4083911405145e6a38c2726c2349a198d357066110b685a8d2486631b9c1988c25000214648d88723085a145c00281d723ea1ebc42f8ae0885b46c46768a030c6e00145dd81d7072e0c24079842c8a3330946b98519140600140eb91f50f5e217c7418d448a3333b46b9852f26ee075c00285179aee3b641a2433194220cc46128c6d09860b0c07983911a4a145c56995b71245145e85a80f726bd130e0798bbb1e4635da25ec42d073a12f2216c6bb10aa1e9c8fa8a6d085a300a25ec0f30d7621543d391f514da308c88b8bf0893b025404b8f0c892b1d443d892a8885b03dc85a82d31442482a0bec17d1e75090e07a9382848341ac120824320e10f4e1e98000884f224c0a5440d9e3a3d8c2dc8f7c881750ec30743ffa35a10321c6c55305a50cae61f838d0fa606ac188832b01d205b40b380bf26ae06ac1a087d3085a0ffc2139621081510b63e981ab07fe0e341a08b96884f1f4cb1c8d831ad611741ff8d0d083a36b2205ca0508fd0ffe81a87d303560c4439584730a020ffc0b680e906550ffe213843325764ffcb1c8df0871b34ec07a8c3f0657481c3d687f70f4a48548bb90350fa60e341ff8d6b26ae1f4c51783170656) (q (ReplayFast.packedGroup 6 0x1a6c6ac8d051a6614cc9b08c328a2f0d4434b8dd705fe07d41e284ff8df21a5c34d84c9271e04e21e2c3ef1bd50d46380869b20d25862118c69b0202286c6db41eb83563f44464404f8db619dc33f8231014a029c928804f06ba0d4449382f4809f08c46f986210b02375c34c86970d3634ec13992510cfe0d2c1e28fd9009e04042df8dc30c8a36f434b80f50d3619f408b933d1bd613fc0f595f519a2145a027c6970d3634ec07a8e09009e380a1e2c6970d3634ec07a87010cfa062c08795690a3e30fc08085f7156e3814091851684631a5c3108699046221342c380ab057a16f49ab83c504e615921e2c6f90d2e1a6c1e294b108a62e54aa145bd8d2e19dc33f87010df21a6c37f835d06a234ec07a886324d60bd2118c6970c421a6438086f90d361bfc3848587057a08c41ae8e371a761e0c2de42318e12161c34b86f90d3608c426485750271161e34b828b05620bfc2c342318d2e188434c87010d3602ac38992350f0608c4b0c90d31b6d1c4e34c86f90d2e1a6c71d8e3904e613fc1e28b9529611c262c086218d2e1a640498097102a0acc31086db109a371a36dc0f31be51a862f382728c8b1a6434b8c3303ca2c5a2fbc69715dd160634c867b0cee1a5c9418e5d057216042fb82728c431a649a4902703e516fe34c8dbd1b86371c63c804e8b7b08c407a88628b0f19dc33f92768b031a6434b8b4a8acb1a5c0ff8f091ccd138634b8272892b36743218da088cf08c406f440b863a31aa078c0f11a310dce3028bd4863703a424a42cd858620fa149c6ef05260794a02428188ce1b6a12fc7ed03220c7447741e38e560a7c2a5830883b30c4c66141839d46575474c414f89fa465a076c05310aa1e9c3f8814f0502097c16680ed0072076437087850305076612f82cd01da163c029870910a9053e12f82cd01da163c029885500721c243709471030503b607984e1029e1c4c029885f0f9a097c9ab8c57029e34b40cc833f068609e442d883510aa1e9c42980f30b0e03b469b83451a6a26d42c082a90d42302c8fa81e3063659940ec82110b7a16fc32283730c4d053e1668ab504be0b3402988550f4e03cc2c38039081618840a7882288170b34029885310aa161c3d3871703ae102c2bd8a7515ce15945624717a3ea29d2389c067161d08ce1198283285d161e068858683071bac0c147098072208c31688268c4319b43709237059d138612f80f3059a13822c3c05310aa1e9c12f9357059a161c1a281e5284a4a942f4458781e6138646b8620899f30bc4114353abd6052a166c25f059a014c42a803906a6100e02988550fe203cc43a8cb70cd65324b4d4353807213849a38c04859b097c35b813904be4d5c01c835308061bac166440380a62dfc42a435384be014c42a87a701e600e4144800503ae0fe444e42cd80a6215407988230e6649f412189231815097e9ab86b30dce00bc39182cd04be0c4c1849369080603ccaa8806706a6133c24e8713062e0ccc05587170e12115c0c88cc10b0d1c4e39194b28b0f161c9df8c568b0f149c3998586899f5544391802f28b619447864353859a0d4c12f4403805e1c1c19882cd04be1b9c391830900a621546a28d771a4a1fc4201909d22c10d4e3738723061200bc18990d1074a574403d80de84bf014c079802f26ae097c1a98713099e31b2389c05301e6149c62b84cf8f22052a1a9cba90a4e2eea12fc02f04be0d4c61244179f22424c2bb8457264610da12fc05310aa1fc41a98c191816133c12f435386a600bcab9805310aa1e9c8fa81d7147e326c41188550fe21c4a1a9d35712d90b36391935706a61b9c1668417062a4b0220bc05310aa0d4c3aa86ef082e298c31a8b9317511d561a98053005e215456788230dc6130a166c02f0d6e348c1a982cd08e7215402942cd82ee075c3d382cd0bfa19b4411435380ce0d4a1fcd1f502090d4e9ab802f2ae6014c42b80f30d6e11cc068835307260fe23a8c501151d0d4e35b8d2306a62122239c02f2ae6014c42a86b708e61ccc691882288e71d4431e847307d20a6a3a8c6b70e461d0428085708e8318f45688473955a11cc7a243e98ca21c8ca2d863d2aa200bc625807507d25a12120c0b50c4d08fe8358241047e3eea39ad0f121ea143c824440b8d6e00142058ed689c321bc270953a8e27544412f953a8d7f48c402946bb90aa4dcc61546678622233c018463182ee075c3d391f5186118865718b0f1a6116ce4bd85b2851f114c1b641ad851e06b2197c2b3065d17f68fa9394829f053c539863114a1053e161814f2a1618c4525414f80ce053c52c8a572626297a206c0d10c290ffe24b920507fe578c21e43bd877a10321d0c3a1000115963548a6a86330c64156421b8c161e5a057c0af0435060e07981828a371b8c8a344a78d9a1b3c7ba448b83ce146a19ac335287d0e864878f1f17d20f5470b8e9885771b9ca8041eda6ea4e5465b414f94c22c3c5d340d180ce014c42a87a70d6e122c8fa814f01a20aec0f684a705120e842938ba88743034415d805310aa122c3d391f503ae07b4253803905861ecc31c858307420a2434c86b512162eec6b486e9005e44a45278bd315822bfc5c644a78576014c42a87a7091647d4068828903da1fc4253963f1751122e15d80d105122e0424584a78d6e053a245c1ed1816014c2ed885486b7) (ReplayFast.packedGroup 6 0x135c64a4175871e45d20a0c3c708a2547a05bc01d03561cac187863d06020f0403d944b007e57fc0fb8b1e811b1abc36a4069816e02340ba8729282a1cfc16780690b4e4ffa034c08d016e05d439f83110e520b3c96082fd17f201a40a08cec80d30c4439492c100964cc44f78068828335cc14380010282349426f8d44859f0b3c2d780b7050e05d43089414859f02dc0ba94150bda0b3c6bf8d77184a4c2c0a542cf816e18146bd4069817a01a2157cf5f12063dd2143c287016e13e48cb817582ea31b2143cd4502ea31b405b8fb3007234949b08c24848f0e3c6fd417582ea35cc0ce8247028109362768000848f35142638c2482eb091c0008175029617fc6bf930b1849091e0a08247063a3092123c175028202dc35787970bda564c6bf83231af60794331421da1ba052a0dfc31d0d7105d610e8bbb016e35dc0ba8727011a27bc34581bf09ea3edc1558593234e20cc6a241bf9aee023414481bf1b0a35141238c25051218ec18986df063a15b435c42478dde4fd49b0810482eb35dc6b980b702ea091c00083971a4a2ca46a24247811a08745dd828919da4f2c046821d016e2eec1448d7319da118429781750f02351210ec1bf1b0a08f419c85190296077c9f88c24837f1c1c0a0c175016f02dc6bb808d037e360c02988550f4e0a2400281d7088502de0a080b7043909161cc824c843b07941a241419b06014c42a87a7088502de05b8d77043a360c9ab8d8501e60504913421d9b060234144800503ae4d5c6c280f32b86309210cc31b0b69071630580ef8d5e1e5a046cad301de0714198808d18da06540068c24838b07146c184f115a603bc046805310ba1d8c122811e838b2b4c10e81c50e4e0f44046824704323edc157935d02320a1c0ea8fe70ae10a1e10c83d1048e071430893d8843305d410e81c50e4e091c2c982cf011a0a042f683d1050e0654157884705de33a478193b903ca392410c8d4085df0a1c0ca80ef001a2c32167c4db1a890abe0e28727011a0e7465e4287848e023414382af09b63172157c08d038a08741e8828116363d248b8801d1bda31240468493206e0e7478181e518d10a1e077821d011a20f462e4247820203bc10e8e9f09ce349210ec08d043a2b4c122c19518d9087600e808d038a13d40808a0b1d2a1b2436884c907a2047c3b087a7059e0b046dd8e8b27721d1c7058182838b02346b98c6d0ebe2b4c4f38c25033207146c190b51a4a08740eb8c4d098635dc11e81e500a6217442f85731a8a20843e6833109a64ab42b3918d0686150429e8465063108768fa87af10be014a0e2cc25011a31b4569819902ea131c6a2408d811a07140dfcd8300a6050642a87a717760874177408d828202340e28d8326ae36140798c2108d62b320a0c1c5016f360c9ab8d850d3e03cc9888d7e811b07146c1808d006605dc0eb93571b0a1a7c07984bc811b35cc0e28d8300a6214c88393571b0a154405b8247297a02346bd80d11aed02de2a8935713e207146c180f326ae36144a78483050e091411e855100a6217441088550f661a7c6128ad313ce35143af82c327a6570c19084d5103e12144b88141016e06fc18642478aa24d5c4f842458aa207146c1805310aa1e9c9ab8245048e05dc54d81d70bfa19c2122c1c51b064d5c6c28245176e2dec7ce8afa848b15440e28d8300a6217441088550f664d5c6c280f311aa34a46108acd1a8219c416193d32b8613548da8141048a0c32123c39d038a360c2168ad2845f090c40e41c5838a08bc08082fd273e282c309422f95a63ecc00081c51ae6503461241c5a32e13d417e810114163a52046c6df1afe1d7c327404f81ea34f200ec69705de0714123822f011a00740278de51b96373c13b80b90d3207cc11e85af102a0ce439e92090f420aba0e2c351038a01048fe4351845e1a5c177801d809e00746e342478d321a5c30782731be508c63a6814a845f08c434c86971be6185c11783ef1b8e37ac32980671b3d013e0278dd28463013c6e9814b042e371c117c0410ea502361a8851704620f7c2b283710d321c0434d808d1bc20ddc4508425078a5384123954d045e05b21b8c5ed0cf619dc14c85e109c102361b88517046216041ef846d000617b437c808d017e3f742408cb10ae902361b8823107be37741a88dc7009e374c1e885170d321a5c6d98247027e02343a487d109fe2832123cdc7009e374c6d982470dfe1c0413886990d3604f434b88ad02ee2cec6db437184620f7c6ee83710b0211b41a88dc7009e374c2b283d10a2e10542188db3183e1d243e8844b141a37dc2d782990cb108c611885168b03145c34c869707d609522b2c5170bda1a6433d86770d2e1a82236cddd1bd61a5c33e844f08da37846f7851d00ce12ec6b345178a2e1a6434b86171be5145e1f68df289c31a6427044ff8b5e09ca1e2c6990d360ddc21283ac86a3010402786990e021a6c37f81f312f647f41d6843111d9013e1a8804f0d321a5c12a8df286a3013c82942318d321a5c12a404f809e004c02f802300b6311499c41eba6ee30aa027c7010df21a6c37f804f03d60404118835d1436218a118c0c1234907ae02788150d2e1a6c1ae81ea809f08c41a88dc7009e08c428b83c509fe16042b243c5878a013a2c0c6990d2e2b5434d81e516862cd407a853327d22c5a2b2c6990d2e)))) (q (q (ReplayFast.packedGroup 6 0x8147708166835b1cac098829f05123f14433863b089206b49fd80052cc2152a0d6c131072e3f1443381ab0692096c0d6413185be04c4a0793710fa611e42388934835b012ca0781ab0e560c446e281731baa0a940d681f59c2a1f4a098c2df08920ac409886e70d021a247ff90350fa65a8c1f28e150bc104c681a82df056206ac188834504c205a409880690242097422480b7099213cc0fa8d3b1b5a54d46864131a6e204c428242df85be0d8417e831105be06ac39583ab10e63dac19186170f9d0eae16f82611ed6139a1b0c04b1bb209841a242df816e4dc4395894707561cac0d58311077652840b491ab2c4a4dc49a79621140a23a4813940f05be0ca41b08518875702dc1d2414da6ee075c10c40638dde018c0a6843a874f1a34a538e44870b15eca92405780ae583a1b9c8ed04e201043c195988663040450d8fee865b18f41a24251896a590a0e4c1e5034f00042ff8f06830700042ff81e50c66167441787db08ba0f742648831082a1ebc415858f074a0b4c07492df256e01a2045c5c50b9e0c02012c0111a1e14cc6b6936118810046355916906620b6c01286d1034e1a4427c93c903921c9c738808b000213d400886e713b60cb477a83a521a2110c0c185bb007615dc1c2843722661c0c2a7816b04a10cb601283310d5645a419682db0da200440d389db27921a4434786410dce4bfc142814a8663069c73893c9004a13d401786ab0dce2f74198859f034e1a4401284f509f2434468a41a7804a13e4355916927920cb473884f5002200bc37381a717ba100415b85b70663172c2c341a78da20b541808565034e4574a9b90d083931aac373826b2a062f7416a83308117009427a86ab0dce022c0e4829b870257420e4c02509f2022c27a941f2792114c01791392c861a4437392ff1f51022e0e480251ce21aac8b4856b074e0dcc3558025279207240089169053615ac017869502ca022cb0886d105b6222458143738d5600940e48e7122d215ac1b983a7874e016c56843a782ca257402e8f9086e71aac01293c908a607240089169053615ac27c802f0d2a11fc0b28a910b76481413f41c980221aac012916927920a6c27a81c917ba286c0a582db0c350a6e196913c83931aac01286d122d213d427c8011053610040e483a707562e8419683148393009436893c909f2005c0e4429ba79200ac5f381c989aa26342db41c78b3e0c02012c8d3004a1724481411d97864d0c5c04025a87e00448cb887105b60b7401286ab02960adc65789d71ec900964698e2300234f2408e801108a600943938e7125724d2415586588023009408e88d3232e1aac3738727008216a49a4897b03ee0c640e481c713a60a6c1e885b500220c8c0ea861085370474012804111a616a44bd8001053641741d6429b804a047446985a90535047608e93c908a610841b98fa8884313d408e84f90e820e921a4c3132c31047627c811d2c261944724411d804a1b9c01786ab09ea171c27c80010e4e0c8c1a483130202047419743498dce00943938323005e1aac27a85c709f23da4197c3a50082434431e9022823b16a42104025805e04740128097018a02f4197863d276e1142197c32f09f2009404b8e49065e13e4000811d004a13d406280c101261b9c39383a522ba246c18481110692108650d818286931b44284432f823a009406280c113a5009608e87dd004a465c15e4025823a00943558727013a029c38d8421095615dc1a483132771009627c84f50fba0cbc0098025074e137c15e432f8fba1aac055832f24a112ae9e486ab22d21b9c393830d09f212ac3a589b72ca512ae9e486ab22d21c9c05391191729047601786ab0dce2a9408e82671eca39c427a84aa823b19f455286ab0dce1c9c33f85850c7a01d456887fb023a15da2c2c67d09f213d401d83a52a8218ec0bc85851f2a1b442db469589f202fc842847e8cff13e427a86e70e4e0c2471483a48cfb2a9495c467b8636533a33bc95509263e442bc466180d21ba41e04249a3ea481c0eb82488c9f00bc034401d803a198215dc01d0575105e00e84168957007425545d9803a1762322c01d1ce5188600e95a68c2700743f545fd803a23fa22ac01d08a9124e00e84928bef00748b545df803a45422e6c01d11cd164600e85908b8f007477e45bf803a1f222dec01d16c516d600e923a8b47007483b4593803a25322c3c01d1af90d8600e83608b0300742d14573803a5a822b6c01d2d21159600e88a28a830074a694383803a0e0a29ec01d18c9146600e964c8a2f00742e644ff803a57b2278c01d260113b600e8930869f00741a744e7803a293a270c01d2805010e00e804289bf007445f44d5803a1d3a261c01d2b5112f600e8ed2890b00747054483803a2332240c01d0bbd11b600e893888d700744a84465803a171a230c01d205d114600e87e681970074065419f803a067a007c01d001d0f0600e83c0889700749914443803a43e2216c01d22f10f1600e9164877700749264381803a57321bdc01d2ad50dc600e9120823b007408e435f803a0eea1a8c01d06bd0d1600e93ac839b00740e641d1803a0742198c01d07010c8e00e8e4a863700741bd4319803a44fa186c01d0e090c0600e86948537564c14d42efa09a40c4287904a859f0b5c110428783e60adc0dd822316722bf45c491090a4a) (q (ReplayFast.packedGroup 6 0x489c42f87cd10aa1ecc3d3817502fe01d40d68104821701d407680f3244e217c3e688550f661e9c34f86df2466042c0ba853702fe2fec0d6c39d181505fe115924f18ad05d653a822b1569042e34f86df01e648cc91388550f661df45758a8514ea4f4cb07885127ba129430e830481db04fc076810b000201d400281d701e6570c91388550f4e1a7c36f83f917f60ff49198c0b01be0b2a085c075072e03b400281d701e6019cae181052afa36aa076c075072601d409f828901da01a41ce810b000203cc91388550fe21e9c0a595eb29ee2ea2085c35b02fe302a076c0ed072601d2076c07501be1adc20680750c721ba407986b700ce1d4480e84e70a9201d407986b701a21404b2840df80ea0e7403a839700ea001406f81d7005e03cc35b80d101da07fc30a8a711efa190c57540eda6b644ec0ba40df80ea001402081d701e6489c42a87a70d3e1b7c0178e0d235a07c40e180df0b520e5c2b486b50f1a07fc03381ed0a5e0ef408540df81da01d4002804103e2070c35b86e9029616ac2d484e7056e037a076c07507fe001206fc2ff112501d60d680df186201d406f80f3244e21543d3964f15c501d603a80ed035a03cc06f8c31244e21543d987a72b86092457a4075829606b4079922710aa1e9c06f80752bd62f0a0d6c02f01be3682076c6b7103200bc06f8da104d20c4c02988550f661e9c079825f00eb037c61840638c32574a017c0ed00ea07d403193570dce1adc40c82790626080c39192c7005e01a437387230782014c42b885301be06b495b8c4b17ea340466c8cff0381080e06f8d8880eb07d403180df1b1203b40fa86b726ae206413c805310aa1acc373814b0e4600bcaa8827d072218f48d0861700ea02a41bf82030e3501d6017807507d2554439180ab0e3a0a64320826315a24eda131c263050901d604b807508ee4eda13ec0df0e662a7c26741f581da09f40bb81d703ea0a94017829e854b03b413e817703ae018c35d8052853f01a437180ed00a621543d386b30dce0fe48fa8bdf104505de1ce817684fb018c0768c4d03ae03b402988550f4e1acc9ab86e70d6e1e3439180d106120bfc5b4825980820aea031c05310aa1e9c076806700c60e7400281d707f20964076805310ae1acc28d82f900d1096602988550f4e0fe42a880f326e629bc44e406384b24d5c06f8c7d00c609f4033805310aa03cc06f8c31099e248c399427d80a621543d987a701be14bc68182491861018e06f8ae301be03b4033805310be1f3442e882110aa1dcc35980f30a6209f4234963703321bf41a18d57053a1a8c29c84cf18624dd403481d70c620e4431e806304e109f69ab826981be31f212cd3570d6e206402988570d6603b40fa800529ea383413441f5873a03b206fc0df0c663b640a540df81e6037c02988551052287468541ad81261272085d1f517ed037e0298855105203cc50e829f01e61bbc4a0805310aa42743d987a704b209f4152805310aa1e9c61c825901e620a43d9829f0dde250413e80df0dd2214c883810b035a1acc35a8ae51b4a14c40fa8d8d065a31fa13ec24904f90a7e5f78d650616014c42a87f1053e00048b080df105203cc375941d2d361acc0d6430b80a6215418588230c5a30e2185c05310aa1e9c8fa81e50b1e575c9a340df81be014c42a87a70ca647d206fc30b03ca0964079805310aa037cab98329162618b435f432980d214ac51c430b81e6014c42a8829286e30e206fc63d062601ec19480df004e0c2c58f4329905203a42f48a1d04f90c2e0eb908e85bf18f444d8436854b2cfc5c98a4a853f09641c8829f00a621543d987a7049203cc152869f26220b7c2f480f518110b7e029885501e6096414f87b30f4e0924152869f262209f2152c05310aa1ecc3d38259053e09241c880ed01e6303407a93e1262230f214fc3911436014c42a86530bd109f60f28b1284f34d2473f42778e5a0f02134c51b00d109664b4805310aa1e9c66691f51701094e34585bc840b147403441f5ac1e466c090850b03c710f403441c18d46285a0d6d35b07160e7c78d83850b2905fe25180ed0a0e149c33841738312273c7c140e1848e1802069d05b21d901e68ec852c808f01e437a831101a609a491c827100ee3f4c379823d067237546ec8dcd008e09dc90e817306c60dac90782a50eae03820b9c6e906720d340bf800b1b82103c9088e5b08720382069c079062205cc46380d282e7231c6e2817323be46ec6dd81131b7d05ce37480690832384a069c6f5163e57fc0b440799bb20c4419c807901a6376c00581ad02e6422c0d6831100161ba437a88ed04da50e480a80de835b0c441ae825b04b205a20b9c3f524360124374823d1baa09e49088173081e10e442184e882e71ba41c8807b274250e423340d380f21ba4098823d069a199c1a582db05ba0d8c1298dd51b9a2c046e882a5241e37c40e080d30dd21b9c19c9291233210e42f680e104fa22e49858d7880f3075c373828900f205cc005834d06960b6c1b18dd5054a07fc303919882e71ba4a784079826211ec6f4807923ea1ebc42f82fd00a62b2a098c72b03564dc409888671f8a0a2414f81ad0616078c6e28173040a096c0258dd5054a0ca40fa42b1a32e1b446ec42058262219c31d8289035a1cac14f81e30622266c0d58dd906960b74134922d0652) (ReplayFast.packedGroup 6 0x3a437e86fb232e3f9c07e88470292035c138820506af118c0cbc19718e24eac63940098bda03141ed86ad0ef60d5c0f1841d001211fc21781b327360d648ff447f818611f40d8441d8292384a004c41d001217b406283db0d5a1dec85c40098012031220ec35703c6111423143578bda03141ed86ad0ef6526428e85ed018a0f6c356877b29322e4465a8204825717b406283db0d5a1dec1cc839f08f50316062839907460952062c12b073a0e5c1ed85ed2bba11fc06280bf06ae1302095c00504aa04ac1ed841d000a0fac1c383df0a6e4a6c1f484a5050a1b7cac44537800617b42a6900e883b148c12a845d053e0dfc20e85368a9315344e4441d87220d1429c841d061514de1c8852307d610e423b805f097214c607493e9043d14b614f8c4706fd14ae0f2800487b70f6c23883d107b60e5c1394523872e586a1edc5ed282a148c1ed83d102960e441f583970be6558c4698d571b1231f426b819d296e417a291c14b0bda0f6c6af852309ee141c23d839d1b31148ea0a88d31b52363c64084c7833a131c61a452180be12e21edc3db072e17b4077827287b717b41ed83f994620a021edc47107a3147c0a5425f87f2097c29c8262867314942948338860b0f44182400187b600021eec3dd00010ece1d98000876f0edc00043d587aa000228fc5f90001141e2ff800089b7136c00043b987720002269c4d30001104628384108a3b141c8e5451b8a0e46a2034c52100d1142e2918068880f101c0344409881201a224fc49f00d1142637480688a0b005c81045018322155a010c0610041133e340859a836f00440db44a38946133a02dc6e700b509461bc825089e71ba42a544e98dc621aa273c5251c5d13960c6888289ab0b242df44cf894a00e429383110ae601a2255c52f05f1129626784ab09aa12ac377821f094a052a26ac39d0009133e1a28537065112ae0798535065112961c880010bfe4d0a24ecb7d03be2c4224bc101036631c49d98fec8923291c5ad88fb162108b637192d118ae08b4aa342bb8006080c18582bb0009123e6158afd26ed118e7748ec50a1e3bba228c6e703d910f677a961083db0c64957417782ee08940f644238ba2316220cc63d08a10e160f3834c85774c2c15d4133826601a210cc39100020c2c10c826918560dac2698385103a21dc8eb84190d6a25e403486e9092e0e2c21e837109fe0e7c09987e50add0e161c880010c5a1b8441488230a4a01a43748497071610f41cf8f1b026613c450e85f108e10866161821903ae56321a4c7a70f660922190c57f0c5a1b841c2829906920d741b086a70a5e14fc25493e905864ddc43486490c8e03a401a911b03ba0c842118491091e118c3134005800a367a195c005065511e6002887a815b00140564477800a2f92239c0050b6111c60028da688d30014a6c4467800a434a224c005159510ee0028c3a8873001456a4421800a595a20cc005186d103e00294ca881b0014a914403800a1392200c0051cdd0ffe0028a1287fb0014784417b800a05ea1fcc00529ad0fa6002968287cb00144d243bb800a28ba1d5c00514510e16002896e86ff00146b5436b800a306a1b1c0051aa50d860028be286bb001463b435b800a321a1a6c00517390d2e0028ce0869300146284345800a343219cc00519f50ca60028aee861700146d64305800a180a17cc00516c10b2e0028b728577001447242a5800a2e3a14fc0051b250a660028c8a850b00146d8427d800a3442134c0051885098e0028d6e84bf00146cb422b800a2ff210fc005187d080e002894883eb001454341ed800a2c5a0e0c005166906b60028bb482ff00145a74177800a2c120bac005164503ce0028d3a81db0014b1a40df81ea4fa2068c00517a101d628f806880cf4e2c0344063892a366202fc49700d1014e681852f1b1100ce9b98c0a805f2f241518c80800b01d4068800500ea00bc079805f027e31340eb803301be019c32a9375188100ce0348075000a31340eb8033073a014c42a87a70f1a215c1fc851a80bf014c42a87a7000a00cc03a802f01e650741ce817700be019c32a81d70f1a4dd484d8a6f00c50016076805310aa0014085c7a7043e302a076c03300725512031d4df1045001603a802f006600e40338403283a014c42a87a700720a2400281d707f2208a02fc00503ae0fe202dc0970cc900ce03a80630726042c076803300ea00bc07986b701a218540bf817500be016c9ac937126962584489417f81da01d403186390d6e034430a806702160e7407992050f2a1a24273875082eb1adc079807501da034402980630c2a21543d3863900ce042c1ce8ecd03ae0b4c074801d0ea1042e0318075073a00bc01980ed2a32052c085805310aa1e9c411866d0dc2542c5e7410b88e61bb4a8c8af10efa34f2076c063006601d40178289073a019c69e893b15e1018e02988550f4e01d400281d7006600bc8fa8c40806700cc079922710aa1e9c0a5806305a6077c4ff4063821600cc076807514360e74031410b806601d4079931529ea0e7443a40638dde03cc36f8075000a25dc1ff810a806701d40318033000a075c31d830f0ae603b4079922710aa1e9c36f83f9021700140eb8ccb1655018e076810b0dde05d403192a122aa3062031c0f3244e21543d987a72c8e0b0c5758063150905d603a80ed01e6))) (q (ReplayFast.packedGroup 6 0x87c01c823f08d24dda02cc23f05d2087c05b80390512016205bc2e9016e05340798639043e128c1a040b785d20534079821f016e12941a0d36106fd02de002872b002a02dc18881ab01a211a410f830b044a093c43081ce85d303cc1a28533047e037c10f42e58de21ebc06895eb043d05360a6846701e6129411f92e4843b0c7436f86f108161ebc3dd8cc4829b08fc079835b043a0a1403882e5043e053410e828501e60b9411f8059a6ee0164068421d86b61c1c079823f043e02b410e83450a66037a10ec21f1202087406842e58072149c327423f86fe087c07986ef26c102160428074828703ac31341398aa20ce40a1407180e2154410f86e501da11dc42487f3047e03cc1bf813922bd08fe11f80710aa2087c23b80ed0dca017c432921503c608140908881270e115c18b871e847f01c42a8821f08ee03b4372886522ee0d1429683fb061501c61bf8345053e193c294821f0dca03b48a0807101a20d4c10f4071853e193c2468723043e0b0c1a286e50dce08fc184830b000a0fec2bf8071240e1eac3d288390e6e530c34e954880e30a7c391823f06161b9c18480050afe03b4327848d043e0b0c1dd86e501d201c4625847104e61aa480c423f853e193c1a28529043e03b41ff93e880e306a403842018242078a0d8c63b093e42bc96a41a180e616da014ca310c1200a415891971cee237ca4a87290da218140f981a106de0c441b29499096e12c465a843100e646fc8f38c59047e0fdc51b41a19cee33c421793fe8053080401491970da228c425881a1036245340c2841300e906868cb84b1096e0804304860505621b4418881a105ca05ac1748b870a2e0814071851a85d3465c30286d105621ca49ff862b0bda0ba446f81f31df2052c0ef811c85d3465c18884b70c12181451886d1040212c4172816b1c8e4abc7a389630c0a18247598f431df251fc83e84a119bd0b968458153026908068cb86d10e5212dc100831105c908068cb84b70052182430286d105d20c3c0de81f3087a258c1fb82011df10ba68cb84b1096e00a4304860505621b4439486ad06d247fc03987d919ce2764174927485cb0b940b64029a32e12dc01441359b160812039c2e7011500a630482b11462465c36886050962024c09a802913b21e0c03983410aa610f407192a3011616da1a0c097232e12c43688963011f01d436e8d8a80e7025c04a808f06220d040394135812e024c04a808f0222154c09a83410879154e0f180970827362c1bb841285630ac46ec86e70c12152c5c385531c91152e3688ded0d12181430486ad1bbe0f4c6f48cb500160b6c8a985ea89e7181435688df0a6e145c180808b0af64abc27986d10972035403782fb0a96155e8a2814a8a97182407486d106261bf430285ed0d5a494414691630cee152c3f185488a9715245138c708a9333a477583d31dcd14de1c5839f11be18f430286090d5a0c34a0d934d0d9a1b2c29b84b90a9200b406c87830a2e022c2db949d123d152601381d106320d7c45893c68a6f18f418686cd11be4d342ae849b0d261ab4561451d964e070ca3a44f38dfa1ab436b84b10c0a1bdc1b892af0dfa1ab436b8313061e13d40d9860509e63b943f1851383ca3be2279c1b318e23b9216fc3a5170e28d41ba82de89cb10c42b84221a206270c1d24141828211ea083c6910d0e178c22c8220810b035c09d8085020d133e7b3850f1edd12be7a183d31e8d0f963178c8282f705ec1f242038a2a4fa41014491836631c45cf8490893b08e432b8afd033a4a5c24e447f87160e445968f1b06be082cb058a7708aa133a231c64f07fe252a20cc1c1045614ac9bb43df882201d21acc0610a150d5e2e585b6868306845b3432d8e0e087c056890106b50cae9bb821e82cf1cac05f830f1ed23f1427983fd274d02fe0b3860f04e602fc187832d08320ff40ff8e68817f09cc2388005002a108405f4167800a10e40a58471002a197a05fc57d26fa0342040c01500970ca410f851306fd00762998715095d005600a804b14350056074872b2c4a06ac18893710262059c2bb80bf09ca0cac37a91f1238646ac005801501023e44146801d1d5d0cae074872b03560c44b12814905fa0caa172cdd902930dbc18680bd04c21f62025c14901d20d64b12804b137e04c48e0414986ae1cac2bb80e9146215d41a0935705ca12c451a80c51e3e185c30a83df073a1ad40a491d51c2a17ac16d82d700164bfa172c72b0aee0b644b182e503c610744b1872b0aee0d04518857503c612c4062844506020f7c229cf791d1e3b6a227ceeb1dce0f5477843df8b3e185a1acca3107fd0d061a08357946206ac1ff412b9bbe0f546f440099b1e2b9c47d8c34800717b41ed80c50d5a1dec29183db018a17b4a0a800902561ab43bd800306b20d5c51a854d005a403c0fb80f909ee56844ec435787b604ac1ab80030bda0314356877b06b2052478d94150012387c0f982b72c160c0482b94db12ce06e40b2896313ea08e4283814a86b30e1c1c5847a86af0f6c00185ed139228d42a64009825617b41ed800300120f7c2a4800907b6031409583eb07be17b43a286f3232e1ab43bd83911dfe3f9c001896701d2558c1ac8097089e114c10292f70bca0ed463c80d7057a14641ab435987b6031435680090bda1dec1c8812b07d61d144b393272bb2) (q (ReplayFast.packedGroup 6 0x3cc04283130439021602c800100be0e1c30f8049010903ae0a1837e8173087c05f80f30dbe21948838e7d06fd02de05f804901a209f418e822a816b18cc7f04035970e09ca000c0f30002087c05f831d009210e4002805906fe11a47cf83af024221e40a14001816e03cc10f8049068a012421c8059000a02fc189821d063a08f401a852906fe0eac35380eb016a1f1c43b80012bf21c3c0a180b90882064c13d8121055a14ac3c940b580b21ecc100960e80031a9c26d831d0f8e1f5c43b95f900021c3c8c580b50326141c13d854505590316131831d06d502b6068840f094a02b4194813304d2514c1b540ad81a2012c63181f5053213641b04049809603442018081043e01240ec80f2809303440258299065a01641c8800500960d8415281e70c6a05c201ac0d1000a012c02c8049016e020410f8035015a0e441a4881d10ee031409c8c6305320d7442283b7077214fc38891d70ac2158c18f83d50c523f7c326413981a202dc0408035015a0164189804b2a52086400240c581a202dc0408035015a0164189804b2a52001410c804b06ba14942848276815b00d410f8439015a14ac18340ad806a001406880b7015a012c040831306160c8421c821f059604e410e40ad800a0d2c319804b006a087c05b808106260344631826306960d8c297821c806b034414280c5043e02dc040831301a2012c0bb8035015a11c402c804b182a21dc43e87a715461f34903819101d257e430f83b918c500d605f817702ea087c05b808106260164002817f0a120dc421c821d02f6091401a837e82ff087c18e8175018a0b0c05b808106260344207800502fe1bd41858439037e15fc294834b0d4e123441f417f82ee05d410f80b701020c4c02c800506e210e410e817b0a52091401a834a82ef05d40628059090e017c17c834482eb087c05b8081009601641c881d918c60ee4238817502ed031602c80c5043e012c002837f06b600d618e8034818b0164062805f0a860dfa062c059043e001430f80e9240e1eac41680c5143a0c2a062c0590c3e0e1c1c883b10bda03143e14177816e020403d863d06262c7c02c839f03ed05d635a804b004e0b1c17f8ac282e3012c72c850702e9059e02c91f50f4a441c161831d1f3e23d4090817f02871a9c8c5854303c500d607586a700920edc1d9803523161c3c2a1854704f6078c0908f9f118224540ee81e9016a050a075cfbf00ae150c100403590ee21f43d387b30f9a47d49038e65270e57e40ee803501d609d40b8824082671bc43dd884922da1e2c63540f3850a034602c807107220344238823f01a2016403883910c1a117c04091af0dce03cc1e0872313a20c9c87240f3843e01c406880590722183422f91af017e03cc025840103664162079c463065103461bf86b1016e020418580710dce0f04391831300b20e44002862d01a20a7c26985250a6213a2068c0710dce016402f845109fd02fe025835a816f12941f4843b109245b410f83ff240d020640c804b80b2012c038839d017e012c358872500e2016426f871906160e440f9823104aa185c83781770616012c0388059000a0e4412a930b043d012e02c804b00be14240798015017e0c2c1b883bb23ca00140a581e52755012e079801506fe020409882850a86012a040c0d100b20204099830b016e0e7411840b781e606ac395801505a61e9490a821f058602dc127408186fe03cc1428543010104ce1a285290c6e1b8c079801508f103ce0a5813301e618e431d8477081e18ac17240f3826618ac0798477057504e625581c0826701640b38249087204cc1018139090e017c12f833905f2106215dc2bb0655080e284825f1ca904e60998249017e0dc409c825f255e0aec83d4139817e0dc40b38139089204cc02c820300c2078c5ac8963110210241cc84b7005a5844033914c840709cc02c41338272059c12484390266097c19c84190406121c17cd11d0615080e1248167087204cc19c841900b2097c22480bf07320e1c101837103ee0c2c20883fb20fe0aee295814a84070c2c20883fb1cc504ce02c824900be142405f8371255e0d441a781670892001420786b507320e1c1748691057601d4016896302660bec25292392b1e1d9c068413982ce092421c80bf00b204e4284805f05f21324193852128ae0e1c07482e90406415c04242f982ce092421c83410a5605fc0e082cb05f214bc57643418492059c21c821f060f11dc9bb41398872103c19c81390a560caa09cc17f05f23cd409c424982ce02fc02c8583072e11ec224838f074637a412482e980be118402e81e28493097c607416780b20e74079c0590722095430b8503064e3dd205fc059017e03cc0b3839708e218541e891af029a0922079c0bf00b20e5c079427380be0812079c0f308e218541e8827303fe0ff484391af08e20f4430a814b21d60ee40ef81ac84e711c41e88615235a0f2c11f8f62849311ec22490e1047f0ee41bf414d873a0162079c0bf00b20e7403840bf84e602fc03884df046211c4002857d00e2137c21080f2817f0a1436f80bf08e209cc307800500b20dfc14f814b0a7e18941a28391235e0ee487440f38b2e20c43d791f5043d021602f8084816f2c2c1834059843e03cc02c83290dca08fc9704059843e1b9405b803905d208fc37887af0f76092405b8059000a) (ReplayFast.packedGroup 6 0x1bec02f850903da06620eed61f0be9055e000805f062601c40ab86fb0d8207742fa85a903334cb40cc41dd80be0c4c28480fb03da06640e881ab9d9209ca0ccc26f133201d20abc00100be142407d807106120f040cc959700ea055c357801512c6017c0388509019607440e68267198e495417d4199a9a209ca0bdc0151b2a06746444167802a07cc59c824b056e38d2098c4db049a3552085c001002a315c0858d2d002204c2085c01518ae066408587c7103a0cfc18b8015000215440d9810118ae06643578d1d143600c44028bf31fda34f4367871a829f00346054149802a41ca098ca1b1a7a4b3460540cf87a6033a018c0151436059a014d3771815005600082fd000200548cb83ef282900560008029002a00049cf8030817b1a943538d5e806300a401881ab007206440a48c0b029e04c40008031032200a40d5803902921b7ca0a85ed02f6333c05e8d310c4a052a05ec00119d602f20bdc001282a17b43578029006206ac01c83110e52077469b8ba90916089469883a72581053e01881ab032200a401c81491a7904c601881ab032200040148d2d007204c20a4c0010263465c264817e817b000405e8029006206ac01c8191232e13247a3817f1a5a556c66740bd8002465c05e83f1282902f600080310356053a023c453008e0f540bd404783d23d82018c001006200a48cb8047026213f2023c0010e520c441b4836f03ea00c48e091971dc205b2018c001008e0804188872906d20dbc14682b9017a00c2023c00104020c443948047029200c20d6c1f31df206b47a5420180021ca4188836906de0a34090831719d6376410182b90432097413082008433510c000420380021ca4188836906de33ac0908317056602f40f9820182da03a448a80811df107d6000872906220da41b7919703ba07d40c68e5d232a08a48ff41f580020c44394836906de0a340ee916683d33d6c2878ed0802b04048cb84fd002a3a520f3c3b9200507760008729008e0f020edc03f2451072e74d843308f5071e0008f470da23dc20a7c14f0053000417e8001038e0c3c8cb8dd923fe00a427b8ebf282900a600080292735071e000941500521abc8cb84f71bb212c430881c70b3e0e3c1d185a906023c6c99c82b4838f000435786111216091c0e341c189422f020d6cb390a762bf2095c12b1be905ee2678ed4816302c46a8417783ca26ba0b3c1b321723c4a0a1c0010bda050c37d808c828700042f68bdd0286059c0bd814d0be605cc01c81c10d061b5437e8177035a225410b90171e6105de0ff803903ae05dc848834718c635b46b289c1033a190c19841c180022f742d681d7035b06b40bb8d1c835b138cab3417f81ea090c1aa417b800217b440781670072050c5ee84fd00ca05cc00085ed101e13245ee81e502ee559c68e417782ee315c9b08be082ef26bc69e81758cf2302a0b9cd311aae31f45948da082cf00040a185ed17ba059c0a6880f09ee141c3cf8d5718fa36840b8c6791861059e00085ed07a213dc85d414d80022f746d48c81098e357a0a1c14d028600e20a6c1391a5a050e00085ed0d5e023436c86f309ee141c1e88d890982363a09ccd5102674d84615412380021ab4302911e822705440d940f381a63652076d05920ca12ec83040eb8002465c8848001232e06cc0a590b90002465c3e280d389ae14e482f40d18772438a05fc6e32066491cb4581e5017d03161cb847a817f0bbc28080d32106143c81d40ad80021b4c356884e80ff0004025919703661a14345868f00be126c24c80ad07463cb48ba839d096a04644b18043012649440c7807f04ce50fca1180bf039603aa056c00100be1a3c34586850096465c0d980c501a2258c02180a50126029c928818f287e0944056902b0aba196c23640ad800250fca1180bf09b602b456f40eb89b602b4a038a4481a300048cb81b3096a0462062c0010d1e1a2c342804b232e06cc308884f0006526402188dc817f00048cb8c63017209340ed833b0a762b2205ccc2b157a4cec6aa40b7948a2b642cc8ada815b14e47b94085824625fc1eb408182960794618404b80021c9c27a804b00de15d202cd2eb0001012e00084f514621c9c025863b073a3da41c7899b0a1210443bd8005001616a470393b902e5012e00084f50e4e01243458fb715ba31242729015171501260008727146213d46738cbc800b0cf4000c081000a1c1c025800100920a24201404980960d6c0028059094a087c18e808106261c1c02580010c760124042812112c6426448a8731022650cc75a4059843e001407686df10ca4854411887700b20c74b07812101d502160f180588103012c20682b700960bfc798407180ba0d62024c07106fe0a141a2848d0a860be2002c28500e20534000c005009202fc0798001010202142948385069a059c115408581e60004042804b01020fa436f80d1000a514cac58472810b02041f48001009200141a581ad06d614a40f39376810302041f48001015a034404083e901e61b7c05f84a510ca45dc00080c5016e150c202830a81030c4c00080f300920014185857f010214a41a580b704561a9c2468543059902061f480bf01e6087410f4001809210e404080590002012404284a502f602e4099824508ed04ce02c805f0a120dc205cc471043e0014a40814a810b087c05c829f017e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a746f48327015a0854080821f1dc2394cab892c10c260a240b184e1038e0ad41e8827f1791087e7a38007015a0ab474e8215064e076ea0f8ee10c26076a103cbc30782340a056c0071d3a081c7a38de90159084e65780831e010846729859f053502b619380ad02de122c308803f1d7e167c1a4815f0199081e1f48327022f0aac729409b8b52032a01ec00702963d1c1958281007a213c7b885070f3e36241268f6c807b3d1c1408037993a3db2003c14b1d3a001c01b83e90722045c75d803d01363baa08bcde91e8e0b643de89630916029c76a81e3099e0e0cad2409b860e045c7b6403d9e2e37a401e8f47091611c479c82111e0212d40654037800e3a7478b8de9007a3d1c26e8101283e3c04109821106563ce411582b4800f3a7401e8f4718f23c0400380371e72085c7b88321056e3d1c16b82911e720c1c7b683911bd23a741708ebb043e026c04a80a9040e0dec7ae84bf007e13d4acb902b04cd087e7a38de91d3a12d40cf4037800e0c1c7b68f4705160b8475d8341022e3baa003c03d006e050c1ac828b18f23c04080821f06263d1c16b82b71bd2001a10fd51715fa087c1d5414385164f041074015802a050a0b9c01502e5053600a814c89e7005453d4197802a065a000c4f30001145e29b800084430884000450f8a920002158c2b10001127600a849c892f005424b4491802a1242116c01504590f9600a83e48a1b152c000405b802a016a008c011000107160e2800084f3005413c402f802a00ba012c0250001023604680008a0700545c4421b84360002143c015050d0fe61fc8000866b0cd400044a7894e0002266c4cd00011406674800082fb05f400044ff802a21b20c0c1810001069600a81a489f300549de44f7802a444227ac0152211139600a85d889bf0054b0e44d9802a2382269c0151c85131e2e48000836b00540da42ab85560002259c7450001051600a8144813f005404f41b9802a06e2125c015049512ae00a85fa894b265c000417982f20002251ccb500010756000801503a906de0008015036d122e00a91708473005411c4479802a428223bc0152ac511ce00a90bc88e3005486b4325802a0c92234c01521ed119e714800088c70054880445f802a3aa222bcfa90001112e8978000889300549284297802a0a5a220c7870001007e00f8000887b0054ad0443b802a527221cc9ad000110ce4a98000884300546424419802a3bca209c0152699103e00a95c4881b0054acf440b802a2702204c01518e1101600a93b8819300540644403802a5722200d3d900010ffe4f7800087fb005492943fb802a1dfa1fbd42d00010fc600a935c87d3417400043dd9f4e00021ebcfb700010eee00a8e06876f005428643b3802a38821d7c0150fc50eae00a8656874f44ac0004303802a0c0a1c4c01512e50e164e1800086ff1dec000436f802a17ba1b5c01513090da600a899c86cb21c400043638f2e00021b0c0152bc90d76ae5800086b733bc0004359ab2600021aad52d00010d4eab2800086a30054a94434faa1a00021a6c0152a410d2e9e480008693506c0004345a87e00021a0c015247d0cfe5ee8000867b234c0004127802a049a19dc0151c650ce66378000866f203c0004315802a0c52198c4f900010cb6369800086571b3400043298e420002193c72700010c863638000863f1b0c00043118d5e0002187c6ad00010c2e3558000860f13dc00042ff802a314a17ec01517ad0be600a8c5685df005462742e5802a2a12171c015066d0b3600a8c7c857b005415e41af802a06ba0d9c01503650b2e00a8c82857f005463d42bb802a320215cc60500010ade3048000856b005415b42b38c160002156c6d100010a9636c8000853f1b5c0004299802a2e32146c01518e90a1600a8c8885031b3c000421589ea000206dc01517c100de000803d1e8e31e47808de91e72085c7b886c70c120a0431080010c120a4413380372782507c2ad403d8002182c1cb8215050a070c6f48f711a56036c06c803d25fe4cd2142c01500023dc478082171e720a2c15b83252c3e05e49d842158002182c10a82131e01085600080150c160a1415b8214850b37a4000828d0c160a1410acf711e2e085479c428d872e0402142c01504b63d1c1899171050a55c40654285872e000400a91432836435cb0c4007800200541458325056e082c3578797007e55c418d88e125fe12043c187c3000e2c7a0e6cf8d291105be4e9800081ff07342ad403d8002070c63c816f0b4a0e2401e86ad01fe0e041898b771ce900f600081c3007a156c3578380850300540f2823884fb005485c416d86260f040b6830d00ee0afa077c0ef000109ee00082dd287d09de13a89f91ad909d62a185391b2909a600085ed0f2e141a132c10b1569098e0858aaa84c3042c558425f802a318a12ec7650acd044e00a811284273c5c1098f7084ab1c541ee424f80023d1c7b886d11ed90926a678520848b07940314241886a112a11fc91b1dea0004362859f070108c6856800084570f04a70422586120e9210fc19d1dd5086600a81431e99080e00a80010d5a09940f684b303aa05b2100c5071b41074e0e9826683eb324400041e9802a00041cb9171189212dc1ce849323ca0a0417141dd85ae0c6a0d5c001002a055c3a1805f00e2055c0ee831301f606ac00086af0333) (q (ReplayFast.packedGroup 6 0x146c836895b040902ae18884bc8127007c08483ef011a1bf46ec8307017a163c18880d9029a4da4055837701260e5409e4093811a376418883ad007641b42c98092829b04240a3c01f060e00c209ecf1b097902ae06c8133003e04241f7808d0dfa0d3405581272c2102ae00f8109060e0fbc04686fd26d21bec1f580bd0b1e02ac10293bb027a146a06cc01f0212376418883072ba2036425e41338212007c1f780a51bb20c442248593084d04268d78109017a163c30881fa8213007c27e80bd0b1e0c443df81b908f61e248408dd91dea10c425883db0c2210ec0f68593011a3a540a3879d088e41b452440bd803e053427e8109017a0e740b140bd817a04cc00f814d09fa04241ce80c51e8e1284177867928d9053609980bd0212007c18382b300720534a0e801f060e09b469e8daf294618bc592426d84da0be41658643100109b629f801f099219e40ce8563103a1fc452e8c0a826702f4084801f1b1e04cc27e83b903fe52a46c890cb170e433c1ce968f04e504ce00f8307007204cc69640bd9aa235b46af825f033a02f4118c6431ac902f605e825f058a3062084cd890212007c18381728213007c27e82311e9609b45a4851f021109b61dc827504e64bbc7a142319abe361c15f8d9b0cf230b20e8c16500ea422c6c541639b2a11ecae78f46828318cc0b94103862618f403d837281cb10f43b783772c85038e44b81f2802b00540a54083833a05fa026c611067d008e27e801f803e01340118f4902060acc1f381f30296020c3a69079097641ea017c02f02950136026801e8107008c0f982b5010613d4838404d86220a941f1802306220a9415985ed04620ad47a3804d028242c2026c02303e63d2415a855515fa41e40b190708047008c1b281a506220a7c011846901520a9400f82b30dfa1bcc37d804d10b2130c2fe4023803e0c4415283ed0046038c18882a5003e0acc072829f0dfa1bcc37d804d06ca390414a88590bf9038e01180e306220a9400f82b301ca0a7c37d86fd08261bcc13681d104de017c00f80e504623d2402683651e9e259416c426f809a007c072802301c608c41b2896513c23d2a0e8c3110b4617f40e88505005909b6136801e81c7007c072804d01c60f3a011c01f01ca38fc1b2801f01ca0e247a3804d0296259418882a5003e0acc0728d99053a007c0728311054a17b41188f490576363c311855e803f08c4011801e84db0134071c14b11263164159897a804711a421d8f4701c63924011404d809a09b42248469233d09b6026826d06220a7c37e86fb054a08c419b851c84db0c4415282310522499c15b801e809b0c44118829f054a3d2437d86fd082609b414882b70ba2007c2248469009a12ba136c41304de09b422484690516013499a876d1e8e0adc01143378566007a16ccd5f0eb6132c964426b9a16343c3218d08843f10b4a984141a1b20acc0f98239199a41ea072c2b7066d007e00f81411e8e039442741419e9211ec64e839d07b604263088f4c803f37647a4830f003e0cdc14f86fb0dfa052c1358f4708f60504084821e84d70c3c14f86fd066e007c6ec80230212108a10fc43104e23d0c7a58f3102c712ec27a410992f601041d481f30a2e2efa071c0e32129040e18882a481cb038c4818f4281c70f4c7a4409388060bc202dc0e501c60c02015c30f05724f6a013cf531eaa0f4c7a8402387a63d0a00bc16302060cf4427836100b6024c0138111002e106c1ed88dc802f00ac011801706223c6c19682fb0df64bb2081c10900b6024c01380170206044408c421384ae087a084c1630212005c01580231e360c440138e47205a084c28485410a41084e00b8023004e025c0158e47205a3c6c188805b0126146c1538e130a82084a11bc00508f5087e615944d1a59058e00b802b00463c6c0b182b9004e0ed4187805b01260ac4180825105620c3c109c043023106a6820848e832f17b42874163812e00ac08bd1490a99016e01580972292016a060d5cf1b29016e061805b109e153402dc0bb0182025402d81170072106c2d49541032206cc64e8289046e3e940bf8ba8822f024c19381a907f5016e06183e90186016c06782770a4247a40f140cf9ede02267b083d31ee5016e05d805b067a022415c841b06e202b612881d481130cf41b280c30182025c01583c90c2216a41a282db0037052c00d80cf280d00f616d8344800f3d1c74e8163091602b401e832d022e065c10f84b51bd2119416a8345000e0b641c1809b01120ecc2ab40079e8e001c24581171d3a37a4056803d043e058c01f832d032e170406684b508ca0b64135838301360aac26f815d2266146410941979e8e3a740038de9043e045c24580ad007a058c19684b507060dc401f82ab05820e2c1bd81972cb20d640d9438385ae022a1bdc5c31c920274a744197822e058c7a38e9d000e37a4245821f015a00f415582c1071612d41b8803f065a3bacb2c869106b203f4000819686b303e482b84d90e063d12160c67b12661a4416b9658853708ac3e74117800e02b427e811684570b5c24041179d3a001c10f80ad007a045a10fce9d1e8e001c24580ad007a058c1968de90422379c0e386108427084c0a541c7865a55c401f85a70b3e0e741c7830d0602033418982c11e3614549a2918282c702b474e8007250902b67a380070916) (ReplayFast.packedGroup 6 0x1ae007801108e20172020c00f055a052c00c80410689013600881b302020132032c27b001d013650d804d1d150186189834c80bb00f42a7402b801e00640a582ad00220ca437384b1096e00c40154041801e004419486e705b600ae2a782b508e205b402e4019801e1b9c1888019096207b4300802185aa0d1200cc00f00c20104156801106521b9c27e83eb07c200841c9863d03ee153419180188043003c00884fd07c200ac03082ad06f2129401081b1042600e40eb8329062208b49fa8fc10f820412015c00f00820ca43738311063200c40fb802b0b4a0c0416a881680c3075c00886e7062209640f9920526b21a4c258957108d60cd41a284fd02220c5c1c9800f055a0ad40a5861b002200e419483111112095c0c880f505f25a4c968866d0f51017613e8812809b004413e4031801e1b9c16d85df0e3d005e02a803117a600445e0832906160b0c4128ba9002e0c1c19c839707220cf401782390e9a52242f682931231005e0078055121600445e0819d06520c2c4128ba908c6135c00b82ad00ba0e7423d804d173501760f982390e9a069a026c3290616128412793f3042e509a00bc0111dda06cc23981b71eda005c0e08b53173500c6231800f091601540268bc10062086c193890505420aa426d8051175208541fc82ab0bda00bc1dc82ae80a31a9c18e888d05864d8407a89570a4e003448a876110ee064c08d870f231601ac2268078809b19e4231403180aa08e4a1287a5220e00c45e08e7d08c500c6007823905860c743a687a9032207cc1888269000a0ab47834023802236849668c30802b040411e8a1b002a0ad402a8e92803f0e3412f40158296286c0ef82d30f5a1fdc17c825f272e0b92007c00f067e00541f7801e803310dc1aa8456802b007c007833f003200546498022802b007c00780150047004427e4015801e1b9c188801f096201341b88023099a258c00a805b0a3600c413994dd110100c6007832906220d549a94023801e1b9c00f84b1009a0c44228833f004611a40d083448047007c258802306ee04d2011c01f0962023a00cc01f00ba004c03080190ba604d200cc019001e00441df4019813a003c194812d0866115a00ac00f067e32a41a3400f802a052c0078441064e376400c802300623be450d83c10e9900c6220801f06620e92011c01f066211045df4019801e0c9c2198015088207fc7a780f52591005600f800f002a3a541988ef4802b00540078441064e376418481011d2900560a5800f0872007c1988327004600542198dd9047e0062011c58f03e6144a00cc2b50872007c1989001120600bc0f384f4802b10e400f8331056a08e4728823f2001003e00f800f060e008a007c0191bb2024c1888015001e1a3c02180a72932022a00ac253001f005400781b31bb20c440a58ee5081207940f68ef8802b024c15c85830032376400a80aa8047003c0184019801e024c01182b9056e0062011c00f012601440118065003306cc00f80192c2101963cf8f4c80a3003c0a34015814e526472481fa801f01cc6ec8093001e005402881072932019405585c5011a1bf421041078622041c053810f01161dac25685ea8117007c27e8dd906220bac24281fb0962022a083cdd900ca02ac2e285d703f502ae188804280cb0c4408340518126007c00a8073001e02ac0dc847105e216bc03285d1213e3cc47a08a3d1e9e01447a540ab86220bd4164801f12365842032c21902950056007807301260c4400f82b7002a258c17a83e103f9005604982b7011a1bf400f830700e602ac00a81870841005600f8073060e024c15b808d015611c40c8800f06221bf418186fb00ca00e426482f1138e0bd403a81fd0dc60f0c78d839523c61ccc28e848f002a4e4485990db218a1c2c12540ab8dfa0c44ab480ab05920bd2007c01f001e0fac5a2400f8126003c37e8313011a10cc15a81f306ad003e039831102120bcc163835d10b21dac178800f06a23d1c6ec8093003e49b40218449025e13f409181ed2a9a3164016838b14f904be00f8307056e02ac0464109801e024c6ec80730622007c2e5820b0bba17540fd84d5060e5534ab4926d1d8e271c09a400f812601cc00f800f030a062c09782f10b9617740fd83072ba25842007c0931bb201cc188800f0b82172c10f400f80e6376404981090416003a084c31105e2041e3b58042801f02340498dd900e60c4400f820d0bba17540fd84d500ca0c1c08895d10a36271c0078ec70409003e03989c71bb20c44020803b013e134c007827f1df23d045638b39063a0eaa039c09300e60adc04686fd020e108404682e306760834a4994a4820f024c03982b7011a1bf400f830700ca0c440528189031a4804ab4816927820b243c18067064a2ae4a3a81ac80e703646ec8093003e01cc04681fb0dfa0424099813d294a041c823413d831e1082099c2e70901042603981fb1bb20c4434981a5090901ce084847900e6094c176961080e7024c0848dd900e6069423c82b9003e411c0e8896309f2599cb2c410981260ae477a801e81b31e24a4c82e2817b097c1b48e0081571bf44c88fc28127042400f830707de023437e809305ee102c0184093803e04241f7808d0dfa0c1c0499571138e00c490082968127042400f8dd907de023418381330126137c05582c70592246c01886fd2ad2))) (q (ReplayFast.packedGroup 6 0xa0400a8073056a068c0ed812b059e16d403d84430076004c13f808d02960c3c1fc8363074a153c106841700d2048407a805785f201e4018805716f10236007830f06c6013401b83f902560b3c2da844300760a041d2801500e60ad413f94eb002613242f2820d1962116c20394fd17510056007830f06c600dc1fc828103b6013409582cf0b6a01ec221803b0a9a0eec00a88cb29ce0d04133407b9d3a3a8c1ea8e9880e7106c1d283c100f60cbc5c540698e060f640b5406587aa3dba026c03700320134093858300b7411c2dc4055801e472450a404d809a00dc0c8856b001e0a0418783f906c6016c00884c9029601a4a0e82b5099201c4a9d80551baa53ec2c080651e423cccabe407181ea047c3b087630f4e1f2c92589fe80d30be412f80f5023e1d843d387f1240e1e6c29385330a120bf4032c30f0c723d146b4838500e2447a02dc3090c760a240958375044101362c1830f0366101400883631c9216e201bc037061e0cb419386fd0df611c420981b309be0134032805b081a0a2403d95e909ba05ac0c2847480b70194187832d064e06cc02680370dfa064423b83f30786016c94388b329c201dc04f405b801e0c3c196832707e60f0c09f86fd0df6104c37985af0b1e587c1c2858303de39d423080c700b613b424f838100c205ac583920124c60cf41098e9700e61cd4795830506de20dc885881a80cb003c026830f065a0c9c09381b308e200dc37986fb08e657a4032838503de392416783c480cb0134187832d064e11cc01b8471036657a41d2404d861e0cb41938127036611c401b804d08e657a4187832d0dfa1bec20994db0de60cf40348065097101a61878693090a16e2026c037061e0cb437e86fb08260c9c0d994db024e137c379833d198e0c041cc89c90cb6024201bc30f065a0c9c37e86f300d206d40d994db006e0e44663804d2ae20c02045c5210226078a03ec5250a5233f203cc2f900ab01545d44071a40a11aa034c069006d01ae17c8ba900aa0d0a034c30f065a0c9c09384df00721bec0c880710a9a0fcc035845d08ee030c21280b300d206a4a7584e70f1e3472038c30f065a0c9c0d986fd0de601c41b893c10122102c1048189067501ce40284e31a3901c6007830f065a0ad437986fb00d607cc14d83c30296003cab8830f065a1bf4193840b056a3c6416d8e970df601ac0f9830300720cf43a68071072a00eca44823303520dbc13f817309ae19a45d44071861e0cb419380390dfa0cf401681a906de127ca7584d709d101ae1cd81f1070900de188832d064e049c239806b193a00dc7ba83d51c923d7a035c311065a0c9c0d98303024e01ac5a9838b022d01ae188832d064e049c0d9830329b61bf4379804d00cb003c18885411c920b3a026c4b92a9e054c0ea40339d3e3a4c38a8148805300cc02682b9005207cc15a85ed0032019474b8209046609fc1db94eb023901960078029057207cc15a82db021900ce007803300520ae40f982b507060432026c00f00660cac014804d017609040de405d89720e7c0ea824100f9013615b82b9004212e424c83a9009300ec0ea404183aa0f5a014c00f056e0cac0198041005206cc026806f0091013600782b706560ae41d28041806600641e0863d03660eec1a4840300de3a5c01e8e9f00324dbc952831d09e500f638a84db04c500ce6f692211b7d00a6014802b004100c600c8d3c80570c4c15b82b907ae1264158851728a20752014c2b705720064093847108e6040c01085211c9209dc0674021856e0ae41d240198652004400c833d004200a415c84b30056019408c81b31532119c1d2402b856a0064194802909660cf415c81f3005600c401e81b70186006a018c0190052131c19e4029806200840158019067a004401e84df024e11c42258e6d005212e424d8edf02220c4c711810c8053052c018803d002211c40208467005600641948311009a095c07a82f90052501c9f981d7006500a607a8011007209341a98d3103ca5a34014404d806200f400884710082119c01c80210056006419e85ed0fbe075c02683531d3e0174698968d123234d202ec01109c630ac9239376809b327474f4041804200ac00c833d008203d40a58e230fbd010600780210032052c13d81490fc100f6010801900ca0462018c00f068a0b7400c801103660464010c021003200c41a9832909661b9c18886212ba100c60108019067a1b9c1888210804355c40078041003200ac19e801106521b9c188809b00ca00841868f8d1df600c2010c03d06220064194802109660d14199804101f25a6428d833d00ca01341c886e7013615b431f806b00ba052a035c01108e20c9474d405d8056006413380a1228900860268019067a1b9c02080f901f60044308802106e20e2c5a994bf09b1008600786e70622008433d404d807a1b8c00c80e900220ca43738311038d00f61a2800f003200f419e83110dce026c074831705ba01d409091e9037624540404041943e312400881b30056006419e83290dce0c440a58db90592126c1c080d50b42167c2c68339228a124c00082b4807b006419e805f06221b9c0388397073a167c123854080630ad42ab402b807a003a00cc00f055a052c00c802b00ba0ad4234817908ad00ae00782ad02960064035802b009a0104a0f957129c200c44fe82b50a9d) (q (ReplayFast.packedGroup 6 0x2cc7298ea28167052c0748a1b074a10f43a68f06816302ac01f806f177d02ae0a5803f0a3e01bc32186411a6e03d438a80ab03ae0b4c0498ea30f5a184c3fb801d1a1502ae0a58d3701ea147c2d780b3015602c478340b39a6e052c07a851f0b5e3c1c1de80b19d46077c0a18101219a2f2a055c54f08d20f3201fc0b101560714037803f1a5a05d468e40b18156071401f806f007216bc38380b1295102ae055806f007e34c4188836300723624058c19d09c602b4121870b260d02ae077814b00de02ac0f280b08157052c01f806f007207940ce962d0156302c056c19d09c608bc4af40ab8e1614fc8c98d1d0bb61f1a047c1711b1101be1fc803f0c8616bc3838d65295219e461c403f82960c44055806f0a3e16bc6fa8f790e163d6401f853c80df02b417c80ab0a3e1c54037808e815b02ac28f825f07f20a3429f8f7881570c441b1828d015a02ac1cb825f059a14fc26b85f321e902ae1888363015502b618380ab84be0be401c936101b501be1dc825e80c313445d9401b80360e641c38397002602ac05980610032117a030c5210366103c80784b90d0a1a4c009834b00c206240c382fb038609dc1a58f7b251e09147824061897214841a5839108ee126c009811107e617b4056827700c20d2c1354061883212e4290834b0366004c0378f3d0a52121c125806300c218cc4de8a5480df137c0938e6d083212e424d8111069606cc00980bb1d62018c05a802f00de3b7a05ac5210a521b8c05a40bb8462357a059c01b09721a1419393d506c502b67528ec3022a3dda055c38700260f3c1f18401024d006e1c3801300360f3c89383e9024d003e160800e814308ac007409f83d2003a049c4a7001d023e0c0800e811b07e40074087833e003a03dc2e1001d01de16b800e80d30cac007405d8642003a02dc31f001d0126156800e80830b74007403f85aa003a014c281001d006e007801507220e1c1cb801b00520cac1f687d508e100a601487c2803700541c88387072e006c3e1839100530c441b184768037003c1c883871a5e006c1cb84b5007e49ac00983210656188407f80290c8a057c17d830d101209e431f4029801e032c69780130c8a057c16a830d060218fc0e9858c80371424208800b239e021a00ac015073a0e3c697801b0a1210446a6401b807e006c00a839d0052057c25a801300ea00ac4278445005b000c229402b801e0cac2d3830c805310141b6804c80370544a2040158026006c00a402187d209d4067401b803612d400980c3084a000c06480210a15006e25a801329a22b740a8850b0036000c010c61108a5006e00980158c22213a009c00f061e004c15682b9056e00540148021056204b42d9802b092619ec499905705ae59644c4801a8057003c00982b7057200a4723812d055a008425c804927c900860148021002500a600982b7057200ac014868b0d1a00b422a88d91a9900a6007802b00260adc15c90d1055a0c3c108926d005100ae007801500260cac15682b100560174020805b01f203ec15882b907160adc128837107d2136202dc015009b0fa40d94041801e004c15682b1065600ac02e82b7002a0ae48db81f3056a1c0c1e382510706006a015c00f00260ac4195806f19cd00560078013056e11cc01580150562030c15c832b061e10c4217839f008202b4186926b0706057c27b965b019900ae0078013056e005415882ad01860cac1b3847b06da0a3c5cb809d07f611b4a6d96590706260c0ea802b2665005651a8014806f42dc7588ead134d005600982b7005a0c3c108800f00260adc239801503460ae415690d1022200a2016c50d001d00560078013056e11cc19582ad07e204040144013806e004c1f581b8802700dc0098015024e06cc0268191005a1c0c0aa816100b601dc49f868f0b1201a439783df008e01d2034d4eb00aa1324183803900d252ec03a40778026137c00c81270cb5016e0098037024e411a016c00f003200dc00984df024e0a04016830d0d124724a3795fd06fa16e2016c00f061e1bd401681dd0b1200dc0098127061e411c2f3402d805a003c00a804d03e6004c26f93250f9d00b6007820b0c5600dc00981b306a2137c00a9325009a13240c8805b005a01dc01c81f3003201540d4939100ce14ec1258b391ded01de007820b006e004c0d9835100b600b400a82830c5601340f984df264a0c1c4ec843504fe052c5e185070239016e00a804d00b60e7c31f405b802a00dc009804d00b613f2039c2f900f253ea02ac01900a9016e1ca863e80ab1b7c0b34015801e00dc00981b30626049c26f804d050200540da8055061a0064238865b0406024411d826702ba12ac03b840b01ce016a00ac00f006e004c09381b30502006423c801500e328541e04015802601340c8801500d3006401882f91a5a052c0b9805798160794b164015806e004c02684c90072005402b86df00d230ac92380de80d300640a58173028253140f2866f1c55015e00c814b01ea0b446d040158032005467e808305fd005639986df29fd004e026830f07f20d8c00982df001e00dc187836300262e1c1fc804d050213240c881f303b6106c82383751c3a0ad405484051e1600ec11a8069024209fc1fc8057053201c40a54013801e00dc140804d061e0d8c1fc801500e604ac2c0800f061e00dc1fc8363009a) (ReplayFast.packedGroup 6 0x860108027005600d40078311065a12dc04781e280570084014c05f0092515c2908509001e078c139944102b20ddc015830d08520922013c021004e012400a8520804f1424188800f06fe0cb423c806e80430c440138013005200841bf8127079a011a010c04d004e004c02491af00410136013804d001e019410a857080cb001c615803b1b2900a6013804d000e0fa46158d9504ea00ea013c0070052009c03282750172097a032c029004e09f477740278052001c6158d95007609d41888027009200846f891af0b8639241ba85d1013a029c0d28077008650bcb1884608077097c5a3831d21ba2ebc480831319ae353c294862f0439009e00380291b2a30ac188800f065a0d3c25b802704ea097c5a3831d011a141c01d879f1a95009e61582c31b2a37c40239047004e069412f831d1ead011e7bc80651ec100ee28f8d8e804f132424686a70dc60c441d89047235e028426284590bc6212c3fe4007804e001c044803b0aa2012426480470006140405e85391ef1011e00384b1096e009c044803b0116012402391af1c9202740d284590016024405091e5255e024a023c08f008d022e2a8804909920fd45c38445089e02f41b58539091a32e42888065163900ee044803b088a00ec00385510112012401380a912c6022c0018f1e811703e404540a9801e1544013803b0112384c04b83130152387c0b240a9896e001a04bc1cb0619022ea4c851a8077001c25b803b0116001c0448049004e0dd41e591492a06024405381a5001601dc51d963103e212c405080939022052a03bc9630a36120c1648fd88077022c00380890092009c2a88311025612dc258840f0076091c1d18301205a011c06e83a08077001c02484b1096e04ac013808b01120c4400781ed008e052c40880770636024c01d815b075208a41864093811e0592045c0070092009c5c384b70116023e4b183a081170ddc25884b702ca10ac1ef4089800e0124013808903c609cc4b18b87096e0e82044c551010f4ba41394007804e15440078007049a37b4043805f0a42515c20f81e3061a0564a2040878aa23bb47b9819d04ea097a003c24d001e0c4419680271bda02240548097014e06940a58007010e0aac04582bd0ba2170ca038043285e07b2003c027000d02260478007801e0c44196852101d200d400381970ab20222047ce4901170084ac2825e810f46bc010825f033a07d2013c5510026049c23c83cd010e022c0478027019e008429d89e1183a052c0988599028a3db41ce80c0811f154423940878aa2052c23980490366004c09383cd09be0c4409584b70962103c04384710a9e03840f6406f809206cc00984df0622017c0f18273010e13ec0a8815502a60bec26986910bee1f3a02dc0d702b204ea029c215002a3a5a020c1852c4100b613a8f568053003c10a8578801f01a41938029001e0e44016801308e6213a016c00f07220e740168053029601042838d568083097c0348327005223740498041049a11bc7ac405384be01a41948327005204c46ca814b0402552a016c06f064e003c37d8391267e0e2c1ce86f300b60e7c1288f1b03da023c27880d70156003c1c8839d04a200b402940ab8de601a4724848108d21f3a016c00f072201a4014839d06520084251802c811f016c0348029001e0e74379839100de09440f686fb0dfa0c9c8d7884f08760f6c2188f0701da09c4281406f864e003c37d8391267e00a41c58069073a148425c855d0d1e126c037884f29320f6c25184311cf204dc229406f80d2016ca834053864e003c37d8391267e00a41c594571e3601a41ce86f300b6078c13980d709460d7c427400f8de60c9c02d802900a6052c055806f011e0a7415a80af0162150c00782cd051a079426b80d3210609f40f6825b2ae241b2058c08f056a014c37e805b0052017c29081e304e606645ac40af86520c9c0148d0f1b423654142888b0a5e067426b8e3129f5023e055806f011d02ae194825f001e35b2047c08f06520c9c01480ab02f603ca055c08f064e00a42a1800f051a135c7b9408f8296014c379806900b600a402f852103c609cc0f6945701ae0ddc5ac854f01fe162c174406f86520c9c09380aa80a71bcc034832700520e5c1c780c500de540c427854d074e4792007c3270e0e003c04780af0d4e02c4a5b80531b121c340ce84d725e902c63798069064e00a41cb80c509b6213c2608f74815f0c9c0148d511aae337c1cb80c5049a12847b6408f801e19040378d57064e023a037c6f300d20c9c0148397071e0314427809109d62acc8f2400f82961b7c0f280af001e1b7c0a581e500de02be1938cdf288a18ccac4406f8296079403740ab80d20c9c01480132bb238fc04583f30041003e36f8641007e02ac319800e81570c9c67c867917f5003e2c786f300d20c9c02d80292b124c8428a852f0a52363c02f85210122515cacb800e80df1a9c8c38bfb0c660c9c2548c2a807f00fc2f686430c9616bc38380ab0566052c165806303ca04a40378c38815702ac01f80490c8226ec32184db1ac902ae94e8643007e052c020831700d201242d7870705860b2c47a888d17962bac4808d0b0156125415980b11a6e14cc05740b1a35e568c4198d64815f1c54a5740ab8c665202037d3f12b8e58b405782a90326404201fc0ab007e01bc058814b0a3e)))) (q (q (ReplayFast.packedGroup 6 0x7948c385f300161b7c75c80012af9002e0a580270002009417c8011007e1a942f981e5230e00ac00183c11812198c81c831707ea002a015c001004a0be4008803f0d4a07948c380010be60be40948b7880230094001814b002200ac00c8001175a07846064011804a052c0008d3d000207942f9801100725a3448c402b8002119c0a58c0d0be64c2c69c402581ea0092013c069001100960a585f3203d00860008d311b4200444128d88803f05f41c48f76803b1844004401b856e002200bc2b300130004188801b064e0cb41b18017001203d40748a1b003a0c4c010801f27ea000417c821d18150086000828925f610f42b580e2803f00041b18327199e14a42848224803b00040a58009002e03d401282f88037000400b86df001203d417c803904ae067400d953b00e5006e0008009143603d417c8257033a00e400b86df0626006c698863b0512302c9fa81be803700040a5805705f1005e000800901ea00c2004c001002e0be412f848909a2052c004801b05310026000814b002e002418882f904be13442448327003a0b3406d83f726c2142429a83ff05c9007600082f903ca01b2004c001002e0be400e814b00120b340f2801e8013000400b82f9003a138c01c8007004200241f282ef05120b94078825e8043000400b82f9003a138c01c82990296077c79b401d851a005e00080170072009c0108138802f052c013800906220d8c38a801d002e2e0460c81df091201b200bd207002e4bf200ec31106c60c9c00e40298a6a06540bf401d804e1c54004801d0052003418e92cd1202066c0e788b7158a2bac11380508053009c38a80090dbe306461c80290dde18b44d78c3103ae0492014c0071446149c3308a74803b000438a801d020a55f4003401d8e2a0034903819b0f5a1e9c3b187f70f8e046c00e9249008a337c1508050804f00040048265004e0c4c605800d063a481c480819122da333c9fa8915256e04840339568804f00040a5802580f22ea40ef93f11815008600480210002154401c80090032138c1218b290f8e0dbc8c94021800206740a740158002327401c817f023e097413287610ec61174aad87a70f9601ac66782d30512075c072400f8a0e1af2004c001003234f40048019001e0c9c00a848909a200940108c41267a4d84284853507822bc2010c14b17a6006e0ef806c802b00646b6400f9ada000401c84d101063652004c0190509001e9b6866b0cda4d8a001c2650003006400083070036000c007831100020c1c051832c80070004183801b001e00041cb8391060e000c3998015070e001c0748311067200840138525001201f4615848d0075009e07d80f9001e0cb4284815700ea026c07f82b512c6155a010c00f00020e5c1c8830700061ccc003802101d20c4419685ed06722124a3c802725b6055c24e4027a30619cc00440218dc606ac02a40158006001c07480010722003c19c8397090e1a2c02f8015001300840048c2a804314949f486e3010251e200ac00f0c560732004d20722da0b0c3719247256e2cbc66b8cf50cea33ca003c001060e0e4425c801b0732126c08c8963022228ecb1540038002003c1888307065a17b41c88339072e06cc00180070a4212e43718a9d0936046403d8111014a029c224865d002a00243998fe0802b2a740d9840909223bac0eb873300c607ac831855520cd001e00181b30002003c1888307065a17b41c8839712aa211c66384b5073251048ac800705f60d840d2807520562a7415380151a9a112418084910af602fa00ac1b307fa155a003c00107324564a20800f060e0e5c4238c4903660e4419c820f05220254145902b04ce078c07582228007003c1888001060e0fb41964001862200041bf80070366000a003c0070042000400a8311004e0dfc03282750a4607cc57e8f048007001c0108001002a0c441bf852306220dfc0f98afd000600d48274015804e0c44000837f000e00840078029002a00ac016839d000637d41a781ed006a413c832827520f900d620481c9075d00b6010831100020dfc23d402ba5f628ec062847d13b2146a00ac31100020dfc010800f002900a61888001001e12dc1964015824e06cc23c807109fd00060138021000e0c440248029005612e4a2b80e9002a00b401a8a1f12aa31248ac80fd1e36012c20e8c2b087e027c24987ad00021ddc04280b6806b003c1898575083a025a016c0490056008425c8015004e1114014800f056a387c711960b005a03e474d82b5009212e400a82370092388ca2b8311001e0e7402c847f0aea4cfa016c311005a124a015c0210d1600ac00980c3006a00dc0d7809900960c5475f84e4806f1a2c015803500260124007803707fe016201bc68b062200843498591005600d40d183dd004e004c02482b5008200dc125802f0a86136c0684041809200ac009800f00b200d41ce8f25034a0dbc029403588e60082016c315085e0c32015c02b0622008434586930b220124007857508f600b431e933f00fd00b60108049001e15d4a4c868f0d160c44021847b0056009c18a830d2a6618ac143402b804201240138007001e15d46158d9500ca0364016831d051900a602480270042003c01480412c4215d4a4c40298092003c25c9457088a47a402d899901ae510439d851b061a10bc5cb402780520084188837f010d) (q (ReplayFast.packedGroup 4 0x7e00080390296000413280011436003a005c2cd029600242f680db26160b2a001c00b00060b34000800305f2005c004805d009203d438a8e9f1bda0842001c0030622008c00f800b15c6009c00c85af062607fc031802d00520082016c0271bf20f02014c733005259cc015c0011a6100a610e8c3080070004001801f002e00642d78715193a00a41ff92c90e7100a600080170079000e00080090092007c0148ded07fe040474f80f5000500a600c85af005200fc004804903fe3dda014c001007236540ce817f1a79008e000813f00120124085800b0052008c6c484e3092d008e000800b027e00a408580f7004500a6000813f0216005c012c7150051007e00c801f17a6007c0a580190496077c00080090bda013c91782d2803f052c012803f0e0e16bc015802d0012005c2f6804900621c5400f40318002002402e8049056a005c15180f500c237b41088032805b002c11c82b503e61d3477b402b8056009401f80f50002002402482b5002e16bc01681d70e2a00cc7bb94072782576a016c0010012012415a80170e2a00cc78193c1108100ae00582cc804b052c01280011d21009600082f9007e1a948c38c0a80230004667400b8002009417c8011007e1a940a581e5230e002c015863317d900ae000802505f2004401f86a50296) (ReplayFast.packedGroup 3 0x7620a873325c9004e004814b009200443a681f3056a1c5483a400f8012052c0248011003e002c29385330a12340c0138d5700660a8c27782b51e75001600e80090092004c0078005006d003e008814b01ea003a008c02b029600b400e80130012012400f816f029607942f6800b0252008c1898035030637240198010805b00242f680371a9200b2013c027040d00060008d2c806f000401c4035804e00042e64033804e0f02018c00105f100b60008d368053000469a402380022ea2010c001180d007e000801f04c2002c0128ae2803f00740138001003e00240248013029615e422e8265001217b431187d704a9))) (q (ReplayFast.packedGroup 2 0x601880010cf20082007c003003236a2004c017000b003c0028009057201242f68003057600a438a802515ce37b41ff802f056a05f2007c00500120ae40018d8f000a002415c8003057600a407a819d0029001600880f5000a003c00c8011003e002c6d0801d1fd2004a00ec023003a340a011c1d91861) (q (ReplayFast.packedGroup 1 0x2c1ad8733000e14cc684400b8012002c0078191001a000c61a40018006003c01b8d5f000200440048d87000200dc0bb8b5c8023002429f80ad0015) (ReplayFast.packedGroup 0 0x1400d80030052000c6af80050012000400184d101ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38620 : (runProg 6 (evenMask 217) (s38620,get4 s38620 0) p38620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h56 h64 h68 h76 h84 h90 h91 h93 h98 h107 h110 h111 h117 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s38620 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,(R Z7118 u28 28),(R u1 Z5 1)⟩,⟨Z940,(R (R Z4663 u56 56) u120 120),Z940,Z940⟩,⟨Z1894,(R (R Z5542 u93 93) u107 107),Z1894,Z1894⟩,⟨Z2686,Z6095,Z2686,Z2686⟩⟩,⟨⟨Z296,Z3907,(R Z7558 u111 111),Z296⟩,⟨(R u7 Z1145 7),Z4985,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),(R (R Z5644 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2954 121),(R (R Z6725 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4230,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1458,(R (R Z5069 u84 84) u117 117),Z1458,Z1458⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5739 u117 117),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨(R u126 Z3206 126),(R (R Z6801 u4 4) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4502 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z5834 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3488,(R Z6891 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7245 u111 111),(R u65 Z28 65)⟩,⟨Z1024,Z4708,Z1024,Z1024⟩,⟨(R Z1949 u34 34),(R Z5560 u93 93),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2738,Z6248,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z328 71),Z4084,(R Z7633 u28 28),(R u71 Z328 71)⟩,⟨Z1187,Z5007,Z1187,Z1187⟩,⟨(R Z2131 u107 107),Z5670,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3020 57),(R (R (R Z6745 u4 4) u68 68) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z599,(R Z4379 u93 93),Z599,Z599⟩,⟨Z1569,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1569,Z1569⟩,⟨(R (R Z2345 u110 110) u111 111),Z5761,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u126 Z3291 126),(R (R Z6818 u4 4) u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z787,(R (R Z4544 u56 56) u120 120),Z787,Z787⟩,⟨(R u98 Z1757 98),(R Z5268 u107 107),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2590,(R (R Z5861 u56 56) u120 120),Z2590,Z2590⟩,⟨Z3547,Z6942,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3823,(R Z7353 u28 28),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1079,(R (R Z4912 u84 84) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,Z6416,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),Z4118,(R Z7736 u28 28),(R u71 Z368 71)⟩,⟨Z1235,(R Z5024 u107 107),Z1235,Z1235⟩,⟨Z2204,(R (R Z5705 u56 56) u120 120),Z2204,Z2204⟩,⟨Z3102,(R (R Z6762 u4 4) u68 68),Z3102,Z3102⟩⟩,⟨⟨Z653,(R (R (R Z4410 u56 56) u93 93) u120 120),Z653,Z653⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5154 u56 56) u84 84) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2408,(R Z5790 u107 107),Z2408,Z2408⟩,⟨Z3337,(R (R (R Z6839 u4 4) u28 28) u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z823 1),Z4586,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R Z5295 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2640,(R (R Z5968 u4 4) u68 68),Z2640,Z2640⟩,⟨Z3611,(R Z6992 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,Z7484,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1118,(R Z4933 u117 117),Z1118,Z1118⟩,⟨Z2041,(R Z5619 u107 107),Z2041,Z2041⟩,⟨(R u57 Z2938 57),Z6656,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4180 u56 56) u84 84) u120 120),Z7825,(R u65 Z428 65)⟩,⟨(R u91 Z1375 91),Z5041,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2254,(R Z5723 u107 107),Z2254,Z2254⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6780 u4 4) u68 68),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z692,Z4448,Z692,Z692⟩,⟨Z1651,(R Z5176 u84 84),Z1651,Z1651⟩,⟨(R Z2475 u64 64),(R Z5809 u107 107),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3433,(R (R (R Z6866 u4 4) u68 68) u111 111),Z3433,Z3433⟩⟩,⟨⟨Z877,Z4624,Z877,Z877⟩,⟨(R u98 Z1846 98),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2660,(R (R Z6006 u4 4) u68 68),Z2660,Z2660⟩,⟨Z3665,Z7064,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3738,(R Z7135 u28 28),(R u1 Z15 1)⟩,⟨Z956,Z4674,Z956,Z956⟩,⟨Z1908,(R (R Z5547 u93 93) u117 117),Z1908,Z1908⟩,⟨Z2700,Z6110,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z3962 u56 56) u120 120),Z7571,(R u7 Z311 7)⟩,⟨(R u71 Z1158 71),Z4990,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R (R Z5651 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2958 121),(R (R Z6732 u4 4) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4243 u56 56) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R Z1470 u30 30),(R (R Z5104 u84 84) u93 93),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2297,(R (R Z5744 u56 56) u120 120),Z2297,Z2297⟩,⟨Z3230,(R (R Z6805 u4 4) u68 68),Z3230,Z3230⟩⟩,⟨⟨(R u71 Z739 71),(R Z4518 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1741 98),Z5241,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R u121 Z2547 121),(R (R Z5840 u56 56) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3501,Z6911,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3776,(R Z7255 u28 28),(R u65 Z32 65)⟩,⟨Z1041,(R (R Z4721 u56 56) u120 120),Z1041,Z1041⟩,⟨(R u98 Z1956 98),(R Z5565 u93 93),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨Z2745,Z6304,Z2745,Z2745⟩⟩,⟨⟨(R u71 Z332 71),Z4091,Z7673,(R u71 Z332 71)⟩,⟨Z1199,Z5011,Z1199,Z1199⟩,⟨(R Z2159 u58 58),(R Z5683 u117 117),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u57 Z3032 57),(R (R Z6749 u4 4) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z621,(R (R Z4386 u93 93) u107 107),Z621,Z621⟩,⟨(R u91 Z1584 91),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u62 Z2356 62),Z5768,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3303 126),(R (R Z6823 u4 4) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z799,(R Z4555 u107 107),Z799,Z799⟩,⟨(R u98 Z1761 98),(R (R Z5274 u56 56) u120 120),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u98 Z2602 98),(R (R Z5867 u56 56) u120 120),(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3566,Z6964,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3833,Z7393,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1097 u30 30),(R Z4916 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1995 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2840,Z6468,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z389 1),(R Z4124 u84 84),(R Z7752 u28 28),(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5028 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2242,Z5710,Z2242,Z2242⟩,⟨Z3107,(R (R Z6766 u4 4) u68 68),Z3107,Z3107⟩⟩,⟨⟨Z667,(R Z4416 u93 93),Z667,Z667⟩,⟨Z1635,(R (R Z5159 u84 84) u107 107),Z1635,Z1635⟩,⟨Z2423,(R Z5795 u107 107),Z2423,Z2423⟩,⟨Z3375,(R (R (R Z6844 u4 4) u28 28) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z847 65),(R Z4594 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R (R Z5304 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2645,(R (R Z5976 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3616,Z7016,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z267,Z3875,(R Z7491 u28 28),Z267⟩,⟨Z1124,(R Z4969 u93 93),Z1124,Z1124⟩,⟨(R Z2053 u56 56),Z5626,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2942 57),Z6712,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z440,(R Z4188 u84 84),(R Z7830 u111 111),Z440⟩,⟨(R u91 Z1379 91),Z5050,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u12 Z2258 12),Z5727,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6787 u4 4) u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4458 u56 56) u120 120),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1655,(R Z5182 u84 84),Z1655,Z1655⟩,⟨Z2497,(R (R Z5813 u107 107) u117 117),Z2497,Z2497⟩,⟨Z3443,(R (R (R Z6871 u4 4) u68 68) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u26 Z884 26),(R (R Z4638 u56 56) u120 120),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1852,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1852,Z1852⟩,⟨Z2664,(R (R Z6012 u4 4) u68 68),Z2664,Z2664⟩,⟨Z3675,Z7076,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3752,Z7168,(R u65 Z19 65)⟩,⟨Z971,(R (R Z4684 u56 56) u120 120),Z971,Z971⟩,⟨(R Z1922 u117 117),(R (R Z5552 u93 93) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6132 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4067 u93 93),(R Z7590 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1167 71),(R Z4998 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z5655,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),(R (R Z6736 u4 4) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4251,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1542 126),(R (R Z5109 u84 84) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2316,Z5752,Z2316,Z2316⟩,⟨(R Z3234 u64 64),(R (R Z6809 u4 4) u68 68),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨(R u98 Z1749 98),Z5246,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2564,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2564,Z2564⟩,⟨Z3512,Z6925,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3783,Z7293,(R u1 Z40 1)⟩,⟨Z1049,(R (R Z4726 u56 56) u120 120),Z1049,Z1049⟩,⟨(R u98 Z1963 98),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 Z2781 62),Z6335,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4098,(R (R Z7694 u28 28) u111 111),(R u7 Z337 7)⟩,⟨Z1210,Z5015,Z1210,Z1210⟩,⟨(R u98 Z2164 98),Z5691,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u121 Z3055 121),(R (R Z6753 u4 4) u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z629,(R Z4392 u93 93),Z629,Z629⟩,⟨Z1589,(R (R Z5144 u84 84) u117 117),Z1589,Z1589⟩,⟨(R u62 Z2364 62),(R (R Z5776 u56 56) u120 120),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3318,(R (R (R Z6829 u4 4) u28 28) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z806 u76 76),Z4567,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1765,(R Z5279 u107 107),Z1765,Z1765⟩,⟨Z2619,(R (R Z5872 u56 56) u120 120),Z2619,Z2619⟩,⟨Z3589,Z6976,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z194,Z3854,Z7428,Z194⟩,⟨Z1105,(R Z4923 u93 93),Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z5606,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,(R Z6496 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u1 Z404 1),(R Z4151 u84 84),(R Z7759 u28 28),(R u1 Z404 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5032 u117 117),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u12 Z2246 12),Z5715,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3117,(R (R Z6772 u4 4) u68 68),Z3117,Z3117⟩⟩,⟨⟨Z679,Z4428,Z679,Z679⟩,⟨Z1640,(R Z5165 u84 84),Z1640,Z1640⟩,⟨Z2454,(R (R (R Z5799 u56 56) u107 107) u120 120),Z2454,Z2454⟩,⟨Z3384,(R (R Z6849 u4 4) u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),(R Z4602 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z5310 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2649,(R (R Z5984 u4 4) u68 68),Z2649,Z2649⟩,⟨Z3645,Z7032,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z287,Z3879,(R Z7512 u28 28),Z287⟩,⟨Z1128,(R Z4974 u93 93),Z1128,Z1128⟩,⟨Z2061,Z5632,Z2061,Z2061⟩,⟨(R u57 Z2946 57),(R (R Z6716 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4210,Z7838,(R u12 Z453 12)⟩,⟨(R u91 Z1388 91),(R (R Z5055 u56 56) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u12 Z2262 12),Z5731,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R Z6791 u4 4) u68 68),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R (R (R Z5191 u56 56) u84 84) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2501 u110 110) u111 111),Z5817,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3451,(R (R Z6876 u4 4) u68 68),Z3451,Z3451⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4644,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1861,(R Z5534 u93 93),Z1861,Z1861⟩,⟨Z2669,(R (R (R Z6020 u4 4) u68 68) u111 111),Z2669,Z2669⟩,⟨Z3708,Z7083,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R Z7224 u111 111),(R u65 Z23 65)⟩,⟨(R (R Z991 u4 4) u28 28),(R (R Z4699 u56 56) u120 120),(R (R Z991 u4 4) u28 28),(R (R Z991 u4 4) u28 28)⟩,⟨Z1928,(R (R (R (R Z5556 u56 56) u93 93) u107 107) u120 120),Z1928,Z1928⟩,⟨Z2723,Z6188,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z324 71),Z4079,Z7613,(R u71 Z324 71)⟩,⟨(R u71 Z1174 71),(R Z5003 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z5661,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6741 u4 4) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4372 u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1555,(R (R Z5114 u84 84) u93 93),Z1555,Z1555⟩,⟨Z2321,(R Z5756 u107 107),Z2321,Z2321⟩,⟨Z3259,(R (R Z6814 u4 4) u68 68),Z3259,Z3259⟩⟩,⟨⟨Z774,(R Z4540 u117 117),Z774,Z774⟩,⟨(R u98 Z1753 98),Z5260,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2584 u34 34) u58 58),(R (R Z5854 u56 56) u120 120),(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,⟨Z3530,Z6931,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3801,Z7303,(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4907 u84 84) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1977,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1977,Z1977⟩,⟨(R u126 Z2815 126),Z6386,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4110 u56 56) u120 120),(R Z7715 u111 111),(R u7 Z344 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5020,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2185 u110 110),(R (R Z5699 u56 56) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z6758 u4 4) u68 68),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4400 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1606,(R Z5149 u84 84),Z1606,Z1606⟩,⟨Z2402,(R Z5785 u117 117),Z2402,Z2402⟩,⟨Z3322,(R (R Z6834 u4 4) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4579 u56 56) u120 120),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1773,(R Z5288 u117 117),Z1773,Z1773⟩,⟨Z2632,(R (R Z5959 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3595,Z6981,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,Z7472,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1113,(R Z4928 u107 107),Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z5615,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6584,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4170 u84 84),(R (R Z7766 u28 28) u111 111),(R u65 Z421 65)⟩,⟨(R u91 Z1370 91),Z5036,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2250,(R Z5719 u107 107),Z2250,Z2250⟩,⟨Z3121,(R (R (R Z6776 u4 4) u68 68) u111 111),Z3121,Z3121⟩⟩,⟨⟨Z684,(R Z4435 u107 107),Z684,Z684⟩,⟨Z1644,(R Z5171 u84 84),Z1644,Z1644⟩,⟨Z2463,(R Z5805 u107 107),Z2463,Z2463⟩,⟨Z3390,(R (R Z6854 u4 4) u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u26 Z866 26),(R Z4614 u107 107),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1835,(R Z5511 u93 93),Z1835,Z1835⟩,⟨Z2656,(R (R (R Z5992 u4 4) u28 28) u68 68),Z2656,Z2656⟩,⟨Z3656,(R Z7050 u111 111),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z292,Z3883,(R Z7524 u28 28),Z292⟩,⟨(R u7 Z1137 7),Z4980,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,Z5637,Z2074,Z2074⟩,⟨(R u121 Z2950 121),(R (R Z6720 u4 4) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z473,(R Z4219 u107 107),Z473,Z473⟩,⟨(R u91 Z1392 91),(R Z5063 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2285,(R (R Z5735 u56 56) u120 120),Z2285,Z2285⟩,⟨(R u126 Z3200 126),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4478 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5225 u93 93),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2506 u110 110),Z5827,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3458,(R (R (R Z6881 u4 4) u68 68) u111 111),Z3458,Z3458⟩⟩,⟨⟨(R Z915 u90 90),Z4650,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1876,(R (R Z5538 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2676,(R (R Z6028 u4 4) u68 68),Z2676,Z2676⟩,⟨Z3715,Z7107,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R Z7130 u28 28),(R u1 Z6 1)⟩,⟨(R Z942 u27 27),(R (R Z4664 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1895,(R Z5543 u93 93),Z1895,Z1895⟩,⟨(R Z2687 u56 56),Z6102,(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨Z297,(R Z3919 u93 93),(R Z7561 u111 111),Z297⟩,⟨(R u7 Z1146 7),(R Z4987 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2955 121),(R (R Z6726 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4240 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1461,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1461,Z1461⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5740 u56 56) u120 120),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3208 126),(R (R Z6802 u4 4) u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4504 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R Z5233 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R (R Z5835 u56 56) u120 120),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3495,Z6894,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R Z7248 u28 28),(R u65 Z29 65)⟩,⟨Z1025,(R (R (R Z4710 u56 56) u117 117) u120 120),Z1025,Z1025⟩,⟨(R Z1950 u34 34),(R (R Z5562 u93 93) u117 117),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2740,Z6260,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z329 71),(R Z4086 u107 107),Z7639,(R u71 Z329 71)⟩,⟨Z1193,(R Z5008 u117 117),Z1193,Z1193⟩,⟨Z2136,(R Z5673 u107 107),Z2136,Z2136⟩,⟨(R u57 Z3021 57),(R (R Z6746 u4 4) u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z609,(R Z4382 u93 93),Z609,Z609⟩,⟨(R Z1574 u27 27),(R Z5125 u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2347 u111 111),Z5762,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u126 Z3293 126),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z788,Z4546,Z788,Z788⟩,⟨(R u98 Z1758 98),Z5269,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u98 Z2592 98),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u98 Z2592 98),(R u98 Z2592 98)⟩,⟨Z3550,(R Z6949 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z88,Z3824,(R Z7356 u28 28),Z88⟩,⟨Z1082,(R Z4913 u84 84),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z5586 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2836,Z6424,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z369 71),Z4119,(R (R Z7738 u28 28) u111 111),(R u71 Z369 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5025 u107 107) u117 117),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2207,(R (R Z5706 u56 56) u120 120),Z2207,Z2207⟩,⟨Z3104,(R (R Z6763 u4 4) u68 68),Z3104,Z3104⟩⟩,⟨⟨Z654,(R (R (R Z4411 u56 56) u93 93) u120 120),Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5155 u84 84),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2413,(R (R Z5792 u107 107) u117 117),Z2413,Z2413⟩,⟨Z3341,(R (R (R Z6841 u4 4) u28 28) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z840 65),(R Z4590 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,(R (R Z5300 u56 56) u120 120),Z1794,Z1794⟩,⟨Z2642,(R (R Z5970 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3613,(R Z6996 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z247,Z3868,Z7485,Z247⟩,⟨Z1119,(R (R Z4934 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2045,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2045,Z2045⟩,⟨(R u57 Z2939 57),(R Z6664 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4182 u84 84),(R Z7827 u111 111),(R u65 Z430 65)⟩,⟨(R u91 Z1376 91),(R (R Z5044 u56 56) u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u12 Z2255 12),(R Z5724 u107 107),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6782 u4 4) u68 68),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z695,Z4450,Z695,Z695⟩,⟨Z1652,(R Z5177 u84 84),Z1652,Z1652⟩,⟨(R Z2477 u64 64),(R Z5810 u107 107),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3437,(R (R Z6867 u4 4) u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u26 Z878 26),Z4627,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u98 Z1847 98),(R Z5519 u93 93),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2661,(R (R Z6008 u4 4) u68 68),Z2661,Z2661⟩,⟨Z3666,Z7070,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3739,Z7153,(R u1 Z16 1)⟩,⟨(R u91 Z958 91),Z4676,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1919,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1919,Z1919⟩,⟨Z2706,Z6111,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z314 7),(R Z4052 u84 84),Z7577,(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z4991,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5652,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2959 121),(R (R Z6733 u4 4) u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z500 12),(R (R Z4244 u56 56) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1471 u30 30),(R (R Z5105 u84 84) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2299,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2299,Z2299⟩,⟨Z3231,(R (R Z6806 u4 4) u68 68),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z742 71),(R Z4519 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1743 98),(R Z5243 u117 117),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R u121 Z2548 121),Z5842,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,Z6920,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3778,(R Z7262 u111 111),(R u65 Z33 65)⟩,⟨Z1044,(R (R Z4722 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u98 Z1957 98),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2772,Z6316,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z333 71),Z4092,Z7674,(R u71 Z333 71)⟩,⟨Z1203,(R Z5012 u107 107),Z1203,Z1203⟩,⟨(R (R Z2160 u34 34) u58 58),(R (R Z5684 u56 56) u120 120),(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,⟨(R u121 Z3045 121),(R (R Z6750 u4 4) u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z623,(R (R Z4387 u93 93) u107 107),Z623,Z623⟩,⟨(R u91 Z1585 91),(R Z5138 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u62 Z2358 62),Z5769,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3306 126),(R (R Z6825 u4 4) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z800,Z4559,Z800,Z800⟩,⟨(R u98 Z1762 98),Z5275,(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u98 Z2605 98),Z5868,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3568,(R Z6972 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z7405,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R (R Z4917 u84 84) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z5596,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2842,Z6472,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4136 u84 84) u93 93),(R Z7753 u28 28),(R u1 Z392 1)⟩,⟨(R u26 Z1296 26),Z5029,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2243,Z5712,Z2243,Z2243⟩,⟨Z3114,(R (R Z6767 u4 4) u68 68),Z3114,Z3114⟩⟩,⟨⟨(R Z675 u30 30),(R Z4418 u93 93),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1637,(R (R Z5160 u84 84) u107 107),Z1637,Z1637⟩,⟨Z2425,(R Z5796 u107 107),Z2425,Z2425⟩,⟨Z3376,(R (R (R (R Z6845 u4 4) u28 28) u68 68) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z849 65),(R Z4595 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1815 u107 107),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2646,(R (R Z5978 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3618,Z7023,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z268,Z3876,(R Z7502 u28 28),Z268⟩,⟨Z1125,(R (R Z4970 u93 93) u107 107),Z1125,Z1125⟩,⟨(R Z2054 u56 56),(R Z5628 u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2943 57),(R (R Z6713 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4199 u93 93),Z7832,(R u26 (R u12 Z443 12) 26)⟩,⟨(R u91 Z1381 91),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2259,(R Z5728 u117 117),Z2259,Z2259⟩,⟨(R u62 Z3181 62),(R (R Z6788 u4 4) u68 68),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z4459 u56 56) u120 120),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1656,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1656,Z1656⟩,⟨Z2498,(R (R (R Z5814 u56 56) u107 107) u120 120),Z2498,Z2498⟩,⟨Z3446,(R (R Z6872 u4 4) u68 68),Z3446,Z3446⟩⟩,⟨⟨Z887,(R (R Z4639 u56 56) u120 120),Z887,Z887⟩,⟨(R u98 Z1855 98),(R Z5530 u93 93),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2665,(R (R Z6014 u4 4) u68 68),Z2665,Z2665⟩,⟨Z3689,Z7077,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3753,Z7179,(R u65 Z20 65)⟩,⟨Z974,Z4688,Z974,Z974⟩,⟨(R Z1923 u117 117),(R (R Z5553 u93 93) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2716 u84 84),Z6172,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4068 u93 93),(R Z7595 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1169 71),(R (R Z4999 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z5656,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2963 121),(R (R Z6737 u4 4) u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z547 12),Z4252,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1546 126),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2318,(R Z5753 u107 107),Z2318,Z2318⟩,⟨Z3246,(R (R Z6811 u4 4) u68 68),Z3246,Z3246⟩⟩,⟨⟨(R u12 Z764 12),Z4526,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u98 Z1750 98),(R Z5249 u107 107),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2573,(R (R Z5850 u56 56) u120 120),Z2573,Z2573⟩,⟨Z3517,Z6926,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3786,Z7295,(R u1 Z41 1)⟩,⟨(R Z1070 u93 93),(R (R Z4727 u56 56) u120 120),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1966,(R Z5575 u93 93),Z1966,Z1966⟩,⟨(R u62 Z2789 62),(R Z6340 u111 111),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4104,(R Z7695 u28 28),(R u7 Z338 7)⟩,⟨Z1222,(R Z5017 u117 117),Z1222,Z1222⟩,⟨Z2166,Z5693,Z2166,Z2166⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z632,(R Z4394 u93 93),Z632,Z632⟩,⟨(R u91 Z1597 91),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u62 Z2365 62),Z5777,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3319,(R (R Z6830 u4 4) u68 68),Z3319,Z3319⟩⟩,⟨⟨(R Z807 u76 76),Z4570,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1767,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1767,Z1767⟩,⟨Z2620,(R (R Z5954 u4 4) u68 68),Z2620,Z2620⟩,⟨Z3591,Z6978,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R (R Z7450 u28 28) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z4924,Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z5607,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2869,(R Z6554 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4154 u84 84) u107 107),(R (R Z7760 u28 28) u111 111),(R u1 Z405 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5033 u56 56) u120 120),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2247,Z5716,Z2247,Z2247⟩,⟨Z3118,(R (R Z6773 u4 4) u68 68),Z3118,Z3118⟩⟩,⟨⟨Z680,Z4430,Z680,Z680⟩,⟨Z1641,(R (R Z5168 u84 84) u117 117),Z1641,Z1641⟩,⟨Z2458,(R Z5800 u107 107),Z2458,Z2458⟩,⟨Z3385,(R (R Z6851 u4 4) u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4610 u56 56) u107 107) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R (R Z5311 u56 56) u120 120),Z1823,Z1823⟩,⟨Z2651,(R (R Z5986 u4 4) u68 68),Z2651,Z2651⟩,⟨Z3647,(R Z7043 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z288,Z3880,Z7515,Z288⟩,⟨Z1129,(R (R Z4975 u93 93) u117 117),Z1129,Z1129⟩,⟨Z2067,(R Z5634 u117 117),Z2067,Z2067⟩,⟨(R u57 Z2947 57),(R (R Z6717 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4215,(R Z7843 u111 111),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u91 Z1389 91),(R (R Z5059 u84 84) u93 93),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2279,Z5732,Z2279,Z2279⟩,⟨(R u126 Z3195 126),(R (R Z6793 u4 4) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4466,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),(R Z5192 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R Z5820 u56 56) u120 120),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3452,(R (R (R Z6878 u4 4) u68 68) u111 111),Z3452,Z3452⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4645,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1869 u68 68),(R Z5535 u93 93),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2670,(R (R Z6022 u4 4) u68 68),Z2670,Z2670⟩,⟨Z3710,Z7084,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,Z7232,(R u65 Z25 65)⟩,⟨(R (R Z994 u4 4) u28 28),(R (R Z4700 u56 56) u120 120),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1933,(R (R Z5557 u93 93) u107 107),Z1933,Z1933⟩,⟨Z2729,(R Z6224 u111 111),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z325 71),Z4081,(R Z7615 u111 111),(R u71 Z325 71)⟩,⟨(R u71 Z1175 71),Z5004,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5663 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6742 u4 4) u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R Z4374 u93 93),(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,⟨Z1556,(R Z5119 u84 84),Z1556,Z1556⟩,⟨Z2339,(R (R Z5757 u107 107) u117 117),Z2339,Z2339⟩,⟨(R Z3260 u111 111),(R (R (R Z6815 u4 4) u68 68) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u12 Z775 12),(R (R Z4541 u56 56) u120 120),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u98 Z1754 98),(R (R Z5265 u56 56) u120 120),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2585 u34 34) u58 58),Z5856,(R (R Z2585 u34 34) u58 58),(R (R Z2585 u34 34) u58 58)⟩,⟨Z3531,Z6934,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3803,Z7316,(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4908 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2816 126),Z6394,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4111 u56 56) u120 120),(R Z7727 u111 111),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),(R Z5021 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2194,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2194,Z2194⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z6759 u4 4) u68 68),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),(R Z4402 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1614,(R Z5150 u84 84),Z1614,Z1614⟩,⟨Z2404,(R (R Z5786 u56 56) u120 120),Z2404,Z2404⟩,⟨Z3326,(R (R Z6835 u4 4) u68 68),Z3326,Z3326⟩⟩,⟨⟨Z811,(R (R Z4580 u56 56) u120 120),Z811,Z811⟩,⟨Z1779,(R (R Z5289 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2634,(R (R Z5960 u4 4) u68 68),Z2634,Z2634⟩,⟨Z3596,(R Z6982 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,Z7475,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z4929,Z1114,Z1114⟩,⟨(R Z2024 u111 111),Z5616,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R Z2875 u117 117) u120 120),(R Z6592 u111 111),(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4172 u84 84),(R Z7768 u28 28),(R u65 Z422 65)⟩,⟨(R u91 Z1372 91),Z5037,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u12 Z2251 12),(R Z5720 u107 107),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3123,(R (R Z6777 u4 4) u68 68),Z3123,Z3123⟩⟩,⟨⟨Z686,(R Z4436 u107 107),Z686,Z686⟩,⟨Z1646,(R Z5172 u84 84),Z1646,Z1646⟩,⟨Z2467,(R Z5806 u107 107),Z2467,Z2467⟩,⟨Z3424,(R (R Z6863 u4 4) u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u26 Z869 26),(R Z4618 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1839 u34 34),(R (R Z5512 u93 93) u107 107),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2657,(R (R Z5996 u4 4) u68 68),Z2657,Z2657⟩,⟨Z3658,Z7056,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z293,Z3885,(R (R Z7528 u28 28) u111 111),Z293⟩,⟨(R u7 Z1139 7),Z4981,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),Z5638,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2951 121),(R (R (R Z6721 u4 4) u28 28) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z484,(R Z4220 u107 107),Z484,Z484⟩,⟨(R u91 Z1393 91),(R Z5065 u84 84),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2289 u107 107),Z5736,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u126 Z3201 126),(R (R Z6797 u4 4) u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4480 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5227 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2507,(R (R Z5829 u56 56) u120 120),Z2507,Z2507⟩,⟨Z3469,(R (R (R Z6882 u4 4) u68 68) u111 111),Z3469,Z3469⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4651,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1879,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1879,Z1879⟩,⟨Z2680,Z6031,Z2680,Z2680⟩,⟨Z3716,Z7111,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,(R Z7132 u28 28),(R u1 Z7 1)⟩,⟨(R Z943 u27 27),Z4670,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1897,(R Z5544 u93 93),Z1897,Z1897⟩,⟨Z2694,Z6106,Z2694,Z2694⟩⟩,⟨⟨Z298,Z3931,Z7562,Z298⟩,⟨(R u7 Z1148 7),(R (R Z4988 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),(R Z5649 u117 117),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2956 121),(R (R Z6729 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4241 u56 56) u120 120),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1464,(R Z5071 u84 84),Z1464,Z1464⟩,⟨(R Z2294 u76 76),Z5741,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R (R Z6803 u4 4) u68 68) u111 111),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4510,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),Z5237,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),(R (R Z5836 u56 56) u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3498,Z6897,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R Z7250 u28 28),(R u65 Z30 65)⟩,⟨Z1032,(R (R (R Z4711 u56 56) u117 117) u120 120),Z1032,Z1032⟩,⟨(R u98 Z1951 98),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z2741,Z6276,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z330 71),(R Z4087 u107 107),Z7641,(R u71 Z330 71)⟩,⟨Z1194,(R (R Z5009 u56 56) u120 120),Z1194,Z1194⟩,⟨Z2143,(R (R (R Z5677 u56 56) u107 107) u120 120),Z2143,Z2143⟩,⟨(R u57 Z3029 57),(R (R Z6747 u4 4) u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z615,(R Z4383 u93 93),Z615,Z615⟩,⟨(R Z1578 u27 27),(R Z5128 u84 84),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u62 Z2351 62),(R (R Z5765 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3294 126),(R (R Z6820 u4 4) u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z794,Z4548,Z794,Z794⟩,⟨(R u98 Z1759 98),Z5271,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u98 Z2596 98),(R Z5865 u117 117),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3563,Z6955,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R Z7360 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1083,(R Z4914 u84 84),Z1083,Z1083⟩,⟨(R u7 Z1992 7),(R Z5589 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,(R Z6456 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z370 71),Z4120,(R Z7739 u28 28),(R u71 Z370 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2210,Z5707,Z2210,Z2210⟩,⟨Z3105,(R (R Z6764 u4 4) u68 68),Z3105,Z3105⟩⟩,⟨⟨Z657,(R (R (R Z4412 u56 56) u93 93) u120 120),Z657,Z657⟩,⟨Z1633,(R Z5156 u84 84),Z1633,Z1633⟩,⟨Z2418,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2418,Z2418⟩,⟨Z3372,(R (R (R Z6842 u4 4) u28 28) u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z843 65),(R Z4591 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1797,Z5301,Z1797,Z1797⟩,⟨Z2643,(R (R Z5972 u4 4) u68 68),Z2643,Z2643⟩,⟨Z3614,(R Z6999 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z262,Z3873,(R Z7486 u111 111),Z262⟩,⟨Z1121,Z4935,Z1121,Z1121⟩,⟨Z2048,(R Z5623 u107 107),Z2048,Z2048⟩,⟨(R u57 Z2940 57),(R Z6680 u111 111),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4184 u84 84),Z7828,(R u65 Z431 65)⟩,⟨(R u91 Z1377 91),(R Z5047 u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2256,Z5725,Z2256,Z2256⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z700 u110 110),Z4452,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1653,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1653,Z1653⟩,⟨(R Z2478 u64 64),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3439,(R (R Z6868 u4 4) u68 68),Z3439,Z3439⟩⟩,⟨⟨(R u26 Z879 26),(R Z4635 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1849,(R Z5520 u93 93),Z1849,Z1849⟩,⟨Z2662,(R (R Z6010 u4 4) u68 68),Z2662,Z2662⟩,⟨Z3668,(R Z7072 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3741,(R Z7155 u111 111),(R u1 Z17 1)⟩,⟨(R u91 Z961 91),(R (R Z4682 u56 56) u120 120),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1920 u117 117),(R Z5550 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2713 u120 120),Z6124,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4054,(R Z7578 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1163 71),Z4994,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z5653,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2960 121),(R (R Z6734 u4 4) u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4245,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1472 u30 30),(R (R Z5107 u84 84) u93 93),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2306,(R (R Z5750 u56 56) u120 120),Z2306,Z2306⟩,⟨(R Z3232 u64 64),(R (R Z6807 u4 4) u68 68),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4520 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1744 98),(R (R Z5244 u56 56) u120 120),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R Z2556 u117 117),(R Z5843 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3509,(R Z6922 u28 28),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3780,Z7279,(R u65 Z34 65)⟩,⟨Z1046,(R (R Z4723 u56 56) u120 120),Z1046,Z1046⟩,⟨Z1960,(R Z5572 u93 93),Z1960,Z1960⟩,⟨(R u62 Z2777 62),Z6328,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z334,Z4094,Z7683,Z334⟩,⟨(R Z1205 u56 56),Z5013,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2161 u34 34) u58 58),Z5685,(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨(R u121 Z3046 121),(R (R Z6751 u4 4) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,(R (R Z4388 u93 93) u107 107),Z625,Z625⟩,⟨(R u91 Z1586 91),(R Z5140 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u62 Z2360 62),(R (R Z5771 u56 56) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R Z3315 u120 120),(R (R (R Z6826 u4 4) u68 68) u111 111),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z804,Z4562,Z804,Z804⟩,⟨(R u98 Z1763 98),Z5276,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2608,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2608,Z2608⟩,⟨Z3569,Z6973,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R Z7408 u111 111),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z4918 u56 56) u84 84) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z5598,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u56 56),Z6476,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4138 u84 84),(R Z7755 u28 28),(R u1 Z396 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5030,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2244,(R Z5713 u117 117),Z2244,Z2244⟩,⟨Z3115,(R (R Z6768 u4 4) u68 68),Z3115,Z3115⟩⟩,⟨⟨(R Z676 u30 30),(R Z4420 u93 93),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1638,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1638,Z1638⟩,⟨Z2426,(R Z5797 u107 107),Z2426,Z2426⟩,⟨Z3378,(R (R (R Z6846 u4 4) u28 28) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z851 65),(R Z4596 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1816 u107 107),(R Z5308 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2647,(R (R Z5980 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3619,(R Z7024 u111 111),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z269,Z3877,Z7508,Z269⟩,⟨Z1126,(R Z4971 u93 93),Z1126,Z1126⟩,⟨Z2057,(R (R Z5629 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u57 Z2944 57),(R (R Z6714 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4200 u93 93),Z7833,(R u26 Z446 26)⟩,⟨(R u91 Z1384 91),(R Z5053 u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u12 Z2260 12),(R (R Z5729 u56 56) u120 120),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u62 Z3182 62),(R (R Z6789 u4 4) u68 68),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4460 u56 56) u120 120),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1657,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1657,Z1657⟩,⟨Z2499,(R (R (R Z5815 u56 56) u107 107) u120 120),Z2499,Z2499⟩,⟨Z3447,(R (R Z6874 u4 4) u68 68),Z3447,Z3447⟩⟩,⟨⟨Z897,(R (R Z4640 u56 56) u120 120),Z897,Z897⟩,⟨(R u98 Z1856 98),(R Z5532 u93 93),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2666,(R (R Z6016 u4 4) u68 68),Z2666,Z2666⟩,⟨Z3696,Z7078,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R Z7185 u111 111),(R u65 Z21 65)⟩,⟨Z977,Z4690,Z977,Z977⟩,⟨Z1924,(R (R Z5554 u93 93) u107 107),Z1924,Z1924⟩,⟨(R (R Z2717 u84 84) u120 120),Z6176,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4072,(R Z7596 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5000,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2102 57),(R Z5659 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2964 121),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4370 u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2319,(R Z5754 u107 107),Z2319,Z2319⟩,⟨Z3255,(R (R Z6812 u4 4) u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u12 Z770 12),Z4527,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u98 Z1751 98),(R (R Z5255 u56 56) u120 120),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R (R Z2581 u34 34) u58 58),(R (R Z5851 u56 56) u120 120),(R (R Z2581 u34 34) u58 58),(R (R Z2581 u34 34) u58 58)⟩,⟨Z3519,Z6928,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3789,(R Z7297 u28 28),(R u1 Z43 1)⟩,⟨(R Z1072 u117 117),Z4730,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u98 Z1969 98),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u62 Z2790 62),Z6359,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4105 u117 117),Z7698,(R u7 Z342 7)⟩,⟨(R Z1229 u84 84),(R (R Z5018 u56 56) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u98 Z2171 98),(R (R Z5695 u56 56) u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6755 u4 4) u68 68),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4396 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u91 Z1598 91),(R Z5146 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u62 Z2367 62),(R (R Z5780 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3320,(R (R Z6832 u4 4) u68 68),Z3320,Z3320⟩⟩,⟨⟨Z808,(R (R Z4577 u56 56) u120 120),Z808,Z808⟩,⟨Z1768,(R Z5283 u107 107),Z1768,Z1768⟩,⟨Z2623,(R (R Z5956 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3593,(R Z6979 u111 111),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R Z7451 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,Z4926,Z1110,Z1110⟩,⟨(R u71 Z2016 71),(R Z5608 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2872 u117 117) u120 120),(R (R Z6560 u28 28) u111 111),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4162 u84 84),(R Z7761 u28 28),(R u65 Z415 65)⟩,⟨(R u91 Z1368 91),Z5034,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2248,(R Z5717 u107 107),Z2248,Z2248⟩,⟨Z3119,(R (R Z6774 u4 4) u68 68),Z3119,Z3119⟩⟩,⟨⟨Z681,Z4432,Z681,Z681⟩,⟨Z1642,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1642,Z1642⟩,⟨Z2459,(R Z5801 u107 107),Z2459,Z2459⟩,⟨Z3386,(R (R Z6852 u4 4) u68 68),Z3386,Z3386⟩⟩,⟨⟨Z859,(R (R (R Z4611 u56 56) u107 107) u120 120),Z859,Z859⟩,⟨Z1824,Z5312,Z1824,Z1824⟩,⟨Z2652,(R (R Z5988 u4 4) u68 68),Z2652,Z2652⟩,⟨Z3651,Z7046,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z289,Z3881,Z7518,Z289⟩,⟨(R u7 Z1132 7),(R (R (R Z4976 u56 56) u93 93) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,(R (R Z5635 u56 56) u120 120),Z2069,Z2069⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z6718 u4 4) u68 68),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4216,(R Z7849 u111 111),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u91 Z1390 91),(R Z5060 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2280,Z5733,Z2280,Z2280⟩,⟨(R u126 Z3197 126),(R (R Z6794 u4 4) u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4467,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5222 u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2503 u110 110) u111 111),Z5821,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3454,(R (R Z6879 u4 4) u68 68),Z3454,Z3454⟩⟩,⟨⟨(R Z913 u84 84),Z4646,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,(R Z5536 u93 93),Z1871,Z1871⟩,⟨Z2674,(R (R Z6024 u4 4) u68 68),Z2674,Z2674⟩,⟨Z3712,(R Z7085 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,Z7241,(R u65 Z26 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4702,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨(R Z1945 u34 34),(R (R Z5558 u93 93) u107 107),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2732,Z6236,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z326 71),Z4082,Z7617,(R u71 Z326 71)⟩,⟨Z1182,Z5005,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5665,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,(R (R Z6743 u4 4) u68 68),Z3018,Z3018⟩⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R Z4375 u93 93),(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,⟨Z1557,(R Z5120 u84 84),Z1557,Z1557⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R Z3261 u111 111),(R (R Z6816 u4 4) u68 68),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u12 Z777 12),(R (R Z4542 u56 56) u120 120),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u98 Z1755 98),Z5266,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2586 u34 34) u58 58),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z2586 u34 34) u58 58),(R (R Z2586 u34 34) u58 58)⟩,⟨Z3545,(R Z6936 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,Z7325,(R u65 Z69 65)⟩,⟨Z1076,(R Z4910 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R (R Z5583 u93 93) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2818 126),Z6404,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4112 u56 56) u120 120),Z7728,(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5022 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,(R Z5703 u117 117),Z2196,Z2196⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6760 u4 4) u68 68),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4404 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5151 u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2406,(R (R Z5787 u56 56) u120 120),Z2406,Z2406⟩,⟨Z3328,(R (R (R Z6836 u4 4) u68 68) u111 111),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z814 1),Z4582,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,Z5290,Z1787,Z1787⟩,⟨Z2635,(R (R Z5962 u4 4) u68 68),Z2635,Z2635⟩,⟨Z3608,Z6988,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R Z7476 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1115,Z4931,Z1115,Z1115⟩,⟨Z2030,(R Z5617 u107 107),Z2030,Z2030⟩,⟨(R Z2876 u120 120),Z6632,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7791 u111 111),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),(R Z5038 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u12 Z2252 12),(R (R Z5721 u107 107) u117 117),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3124,(R (R Z6778 u4 4) u68 68),Z3124,Z3124⟩⟩,⟨⟨Z689,Z4440,Z689,Z689⟩,⟨Z1649,(R Z5173 u84 84),Z1649,Z1649⟩,⟨Z2469,(R (R Z5807 u107 107) u117 117),Z2469,Z2469⟩,⟨Z3425,(R (R Z6864 u4 4) u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u26 Z873 26),(R Z4619 u107 107),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R (R Z1844 u4 4) u34 34),(R Z5513 u93 93),(R (R Z1844 u4 4) u34 34),(R (R Z1844 u4 4) u34 34)⟩,⟨Z2658,(R (R Z6002 u4 4) u68 68),Z2658,Z2658⟩,⟨Z3661,(R Z7058 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z294,Z3886,(R Z7529 u28 28),Z294⟩,⟨(R u7 Z1141 7),(R Z4982 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,(R (R Z5640 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u121 Z2952 121),(R (R Z6722 u4 4) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4223,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1427 91),(R Z5066 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z5737,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨(R u126 Z3203 126),(R (R Z6799 u4 4) u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4483,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R Z5229 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z5831,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,(R (R Z6883 u4 4) u68 68),Z3470,Z3470⟩⟩,⟨⟨Z917,Z4654,Z917,Z917⟩,⟨Z1888,(R Z5540 u93 93),Z1888,Z1888⟩,⟨Z2681,Z6056,Z2681,Z2681⟩,⟨Z3718,Z7112,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3737,(R (R Z7134 u28 28) u111 111),(R u1 Z11 1)⟩,⟨(R u91 Z954 91),Z4671,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1899,(R Z5546 u93 93),Z1899,Z1899⟩,⟨Z2695,Z6107,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z304 7),(R Z3939 u107 107),Z7566,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z4989,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R (R Z5650 u56 56) u120 120),Z2083,Z2083⟩,⟨(R u121 Z2957 121),(R (R Z6731 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4242 u56 56) u120 120),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1469 u30 30),(R Z5072 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2295,Z5742,Z2295,Z2295⟩,⟨Z3211,(R (R Z6804 u4 4) u68 68),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z736 71),Z4515,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1740 98),Z5239,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u121 Z2542 121),Z5838,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3775,(R Z7251 u28 28),(R u65 Z31 65)⟩,⟨Z1038,(R (R (R Z4712 u56 56) u117 117) u120 120),Z1038,Z1038⟩,⟨Z1954,(R Z5564 u93 93),Z1954,Z1954⟩,⟨Z2744,(R Z6284 u111 111),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z331 71),(R Z4088 u107 107),Z7672,(R u71 Z331 71)⟩,⟨Z1196,Z5010,Z1196,Z1196⟩,⟨(R (R Z2157 u34 34) u58 58),(R Z5678 u107 107),(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨(R u57 Z3030 57),(R (R Z6748 u4 4) u68 68),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z620,(R Z4384 u93 93),Z620,Z620⟩,⟨(R Z1579 u27 27),(R (R Z5129 u84 84) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u62 Z2354 62),Z5766,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3302 126),(R (R Z6822 u4 4) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z798,(R Z4554 u107 107),Z798,Z798⟩,⟨(R u98 Z1760 98),(R Z5273 u117 117),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u98 Z2598 98),(R (R Z5866 u56 56) u120 120),(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3564,Z6957,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3830,(R Z7367 u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,(R Z4915 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z5591,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6460,Z2839,Z2839⟩⟩,⟨⟨Z387,(R Z4123 u84 84),(R Z7750 u28 28),Z387⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5027 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2212,Z5709,Z2212,Z2212⟩,⟨Z3106,(R (R Z6765 u4 4) u68 68),Z3106,Z3106⟩⟩,⟨⟨Z663,(R Z4414 u93 93),Z663,Z663⟩,⟨Z1634,(R (R Z5158 u84 84) u107 107),Z1634,Z1634⟩,⟨Z2420,(R Z5794 u107 107),Z2420,Z2420⟩,⟨Z3373,(R (R (R Z6843 u4 4) u28 28) u68 68),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),(R Z4592 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1813 u107 107),Z5302,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2644,(R (R Z5974 u4 4) u68 68),Z2644,Z2644⟩,⟨Z3615,Z7003,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z265,Z3874,(R Z7487 u111 111),Z265⟩,⟨Z1123,(R Z4968 u93 93),Z1123,Z1123⟩,⟨Z2052,(R Z5624 u107 107),Z2052,Z2052⟩,⟨(R u57 Z2941 57),Z6710,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4186 u84 84),Z7829,Z436⟩,⟨(R u91 Z1378 91),(R (R Z5048 u56 56) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u12 Z2257 12),Z5726,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6786 u4 4) u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4456 u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1654,(R Z5181 u84 84),Z1654,Z1654⟩,⟨(R Z2480 u64 64),(R (R Z5812 u107 107) u117 117),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3441,(R (R Z6869 u4 4) u68 68),Z3441,Z3441⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z4637 u56 56) u120 120),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1850,(R Z5521 u93 93),Z1850,Z1850⟩,⟨Z2663,(R (R Z6011 u4 4) u68 68),Z2663,Z2663⟩,⟨Z3670,Z7075,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R Z7164 u111 111),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R (R Z4683 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1921 u117 117),(R (R Z5551 u93 93) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6130 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4055,Z7581,(R u71 Z318 71)⟩,⟨(R u71 Z1165 71),Z4995,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z5654 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2961 121),(R (R Z6735 u4 4) u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u91 Z531 91),Z4250,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u126 Z1541 126),(R (R Z5108 u84 84) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,(R (R Z5751 u56 56) u120 120),Z2310,Z2310⟩,⟨(R Z3233 u64 64),(R (R (R Z6808 u4 4) u28 28) u68 68),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4523,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1746 98),Z5245,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2560,(R (R Z5844 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3510,Z6923,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3782,Z7281,Z35⟩,⟨Z1047,(R (R Z4724 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u98 Z1962 98),(R (R Z5573 u93 93) u117 117),(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u62 Z2780 62),Z6331,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4095,(R Z7692 u28 28),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),Z5014,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R Z5690 u56 56) u120 120),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z6752 u4 4) u68 68),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z626,(R Z4391 u93 93),Z626,Z626⟩,⟨Z1588,(R Z5141 u84 84),Z1588,Z1588⟩,⟨(R u62 Z2362 62),Z5772,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,(R (R Z6827 u4 4) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R Z805 u76 76),Z4564,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u98 Z1764 98),(R Z5278 u107 107),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2613,(R (R (R Z5870 u56 56) u117 117) u120 120),Z2613,Z2613⟩,⟨Z3570,Z6975,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3841,Z7409,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R Z4920 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2007 71),(R (R Z5605 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2850 u56 56),(R Z6484 u111 111),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4140 u84 84),(R Z7758 u28 28),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5031,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2245,(R (R Z5714 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3116,(R (R (R Z6769 u4 4) u28 28) u68 68),Z3116,Z3116⟩⟩,⟨⟨(R Z677 u30 30),Z4422,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1639,(R (R Z5163 u84 84) u107 107),Z1639,Z1639⟩,⟨Z2427,(R (R Z5798 u107 107) u117 117),Z2427,Z2427⟩,⟨Z3382,(R (R (R Z6847 u4 4) u28 28) u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),(R Z4598 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u107 107),(R Z5309 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2648,(R (R Z5982 u4 4) u68 68),Z2648,Z2648⟩,⟨Z3620,Z7026,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z270,Z3878,Z7510,Z270⟩,⟨Z1127,(R Z4972 u93 93),Z1127,Z1127⟩,⟨Z2058,Z5631,Z2058,Z2058⟩,⟨(R u57 Z2945 57),(R (R Z6715 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4204,(R Z7837 u111 111),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u91 Z1386 91),(R (R Z5054 u56 56) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u12 Z2261 12),Z5730,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u62 Z3191 62),(R (R (R Z6790 u4 4) u68 68) u111 111),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z705,Z4461,Z705,Z705⟩,⟨Z1658,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1658,Z1658⟩,⟨Z2500,(R Z5816 u107 107),Z2500,Z2500⟩,⟨Z3449,(R (R (R Z6875 u4 4) u68 68) u111 111),Z3449,Z3449⟩⟩,⟨⟨Z909,Z4642,Z909,Z909⟩,⟨(R u98 Z1858 98),(R (R Z5533 u93 93) u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨Z2668,(R (R (R Z6018 u4 4) u68 68) u111 111),Z2668,Z2668⟩,⟨Z3707,Z7081,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,Z7198,(R u65 Z22 65)⟩,⟨Z983,Z4692,Z983,Z983⟩,⟨Z1927,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1927,Z1927⟩,⟨(R (R Z2718 u84 84) u120 120),Z6184,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4076,Z7612,(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5002,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R (R Z5660 u56 56) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6739 u4 4) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4371 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1553,(R (R Z5113 u84 84) u93 93),Z1553,Z1553⟩,⟨Z2320,(R Z5755 u107 107),Z2320,Z2320⟩,⟨(R Z3258 u111 111),(R (R Z6813 u4 4) u68 68),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u12 Z771 12),Z4528,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u98 Z1752 98),Z5256,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2582 u58 58),Z5852,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3524,(R Z6929 u111 111),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,Z7300,(R u65 Z66 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4904 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1974 u110 110),(R Z5579 u93 93),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 Z2792 62),(R Z6362 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4109 u56 56) u120 120),Z7714,(R u7 Z343 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5019,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u98 Z2177 98),Z5696,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3071,(R (R Z6757 u4 4) u68 68),Z3071,Z3071⟩⟩,⟨⟨Z647,(R Z4399 u93 93),Z647,Z647⟩,⟨(R Z1603 u93 93),(R (R Z5148 u84 84) u107 107),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u62 Z2368 62),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3321,(R (R Z6833 u4 4) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4578 u56 56) u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1770,Z5286,Z1770,Z1770⟩,⟨Z2625,(R (R Z5958 u4 4) u68 68),Z2625,Z2625⟩,⟨Z3594,Z6980,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,Z7470,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,Z4927,Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R (R Z5614 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6562 u28 28),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4168 u84 84),(R Z7764 u28 28),(R u65 Z418 65)⟩,⟨(R u91 Z1369 91),Z5035,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u12 Z2249 12),(R Z5718 u107 107),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3120,(R (R Z6775 u4 4) u68 68),Z3120,Z3120⟩⟩,⟨⟨Z683,(R Z4434 u107 107),Z683,Z683⟩,⟨Z1643,(R Z5170 u84 84),Z1643,Z1643⟩,⟨Z2461,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2461,Z2461⟩,⟨Z3388,(R (R (R Z6853 u4 4) u68 68) u111 111),Z3388,Z3388⟩⟩,⟨⟨Z864,(R (R (R Z4612 u56 56) u107 107) u120 120),Z864,Z864⟩,⟨Z1826,(R Z5510 u93 93),Z1826,Z1826⟩,⟨Z2655,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2655,Z2655⟩,⟨Z3653,Z7048,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z290,Z3882,Z7520,Z290⟩,⟨(R u7 Z1135 7),(R Z4978 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z5636,Z2071,Z2071⟩,⟨(R u121 Z2949 121),(R (R Z6719 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4218 u107 107),Z7851,(R u26 Z459 26)⟩,⟨(R u91 Z1391 91),(R Z5061 u84 84),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2282,(R Z5734 u117 117),Z2282,Z2282⟩,⟨(R u126 Z3199 126),(R (R Z6795 u4 4) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4474,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5223 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R Z5825 u56 56) u120 120),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3456,(R (R Z6880 u4 4) u68 68),Z3456,Z3456⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4647,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1873,(R Z5537 u93 93),Z1873,Z1873⟩,⟨Z2675,(R (R Z6026 u4 4) u68 68),Z2675,Z2675⟩,⟨Z3713,Z7100,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,Z7244,(R u65 Z27 65)⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R Z1946 u34 34),(R Z5559 u93 93),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2735,Z6244,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z327 71),Z4083,Z7622,(R u71 Z327 71)⟩,⟨Z1184,Z5006,Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R (R Z5669 u56 56) u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),(R (R Z6744 u4 4) u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z4376 u93 93),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,⟨Z1568,(R Z5121 u84 84),Z1568,Z1568⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5759 u107 107),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3263 u111 111),(R (R Z6817 u4 4) u68 68),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z782,(R (R Z4543 u56 56) u120 120),Z782,Z782⟩,⟨(R u98 Z1756 98),Z5267,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u98 Z2589 98),(R (R Z5860 u56 56) u120 120),(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3546,Z6939,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3806,Z7337,(R u98 (R u65 Z70 65) 98)⟩,⟨Z1077,(R Z4911 u84 84),Z1077,Z1077⟩,⟨(R u7 Z1986 7),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2821 u117 117) u120 120),Z6408,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4114,(R Z7735 u28 28),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5023 u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,(R Z5704 u117 117),Z2198,Z2198⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z6761 u4 4) u68 68) u111 111),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4408 u93 93) u117 117),Z652,Z652⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5153 u84 84) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2407,(R Z5789 u107 107),Z2407,Z2407⟩,⟨Z3333,(R (R Z6837 u4 4) u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z817 1),Z4584,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5292,Z1788,Z1788⟩,⟨Z2637,(R (R Z5964 u4 4) u68 68),Z2637,Z2637⟩,⟨Z3610,Z6990,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R Z7483 u111 111),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z4932,Z1116,Z1116⟩,⟨Z2035,(R Z5618 u107 107),Z2035,Z2035⟩,⟨(R Z2877 u117 117),Z6636,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4179 u56 56) u84 84) u120 120),Z7822,(R u65 Z427 65)⟩,⟨(R u91 Z1374 91),(R (R Z5039 u56 56) u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2253,(R (R (R Z5722 u56 56) u107 107) u120 120),Z2253,Z2253⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z6779 u4 4) u68 68),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z690,Z4446,Z690,Z690⟩,⟨Z1650,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1650,Z1650⟩,⟨Z2472,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2472,Z2472⟩,⟨Z3427,(R (R Z6865 u4 4) u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u26 Z875 26),Z4623,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u98 Z1845 98),(R (R Z5517 u93 93) u117 117),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2659,(R (R Z6004 u4 4) u68 68),Z2659,Z2659⟩,⟨Z3663,Z7061,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z295,(R Z3903 u84 84),(R Z7554 u111 111),Z295⟩,⟨(R u7 Z1143 7),Z4983,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),(R Z5643 u117 117),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2953 121),(R (R Z6724 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z488 u76 76),Z4226,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5068 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5738,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u126 Z3204 126),(R (R Z6800 u4 4) u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z722 7),Z4486,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5231 u93 93) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,Z6889,Z3471,Z3471⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4662 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,(R Z5541 u93 93),Z1893,Z1893⟩,⟨Z2682,Z6080,Z2682,Z2682⟩,⟨Z3719,Z7114,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38620 ok38620)
