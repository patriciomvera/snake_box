import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s20669 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117004865827602456) (lf 155653) (lf 155653)) (node (lf 94569476931722) (lf 1116994970223018042) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526426882133) (lf 7010393326728413020168) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 127556637229126) (lf 3195163) (lf 3195163))) (node (node (lf 614411) (lf 11543150636) (lf 614411) (lf 614411)) (node (lf 135802505339063) (lf 1026943867054456916) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789603) (lf 8560081958509419560968) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 29139004465171) (lf 15033172052) (lf 29139004465171) (lf 29139004465171)) (node (lf 35738356162593) (lf 1130525561656688652) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906480301) (lf 7305604288900155785236) (lf 15906480301) (lf 15906480301)) (lf 1035913685531148316)) (node (node (lf 2214846487) (lf 105559156588596) (lf 2214846487) (lf 2214846487)) (node (lf 110514274869385) (lf 1103478676869480486) (lf 110514274869385) (lf 110514274869385)) (node (lf 9187586568371679461560) (lf 8560262110191096102934) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 136348770959450))) (node (node (node (lf 1597575) (lf 136347495645208) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 1008911876090413120) (lf 97318390243469) (lf 97318390243469)) (node (lf 136904298930377) (lf 7969660047360073564168) (lf 136904298930377) (lf 136904298930377)) (lf 3391789)) (node (node (lf 112710479093893) (lf 12482723892) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886417590) (lf 1144040757645852758) (lf 12886417590) (lf 12886417590)) (node (lf 9003056068993060733092) (lf 1071965572092706824) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3441009)) (node (node (lf 84023517546404981246148614) (lf 139653010145376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 13624713411) (lf 1103509461987557396) (lf 13624713411) (lf 13624713411)) (node (lf 679987) (lf 8560027921910960783380) (lf 679987) (lf 679987)) (lf 1138774)) (node (node (lf 53330676293661) (lf 123151745466420) (lf 53330676293661) (lf 53330676293661)) (node (lf 113813212455107) (lf 1130525563669954602) (lf 113813212455107) (lf 113813212455107)) (node (lf 1720444884563509310) (lf 14496235552) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 11543085080))) (node (node (node (lf 9463472261) (lf 139648446742556) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 1117002666804412488) (lf 1450033) (lf 1450033)) (node (lf 794701) (lf 1071941382836535304) (lf 794701) (lf 794701)) (lf 3391803)) (node (node (lf 1302663) (lf 126456051843126) (lf 1302663) (lf 1302663)) (node (lf 9224218816401005428890) (lf 1103463281693196296) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 127008828350631) (lf 1071938084570038284) (lf 127008828350631) (lf 127008828350631)) (lf 3416479)) (node (node (lf 10330573015638421454868) (lf 7084387488397454164012) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 125907571876035) (lf 1130494776270176282) (lf 125907571876035) (lf 125907571876035)) (node (lf 2040053) (lf 127553281785876) (lf 2040053) (lf 2040053)) (lf 1116987274916986924)) (node (node (lf 12013887651) (lf 918834385582129206) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1130514569895690302) (lf 1695823) (lf 1695823)) (node (lf 17248821441) (lf 118758665027626) (lf 17248821441) (lf 17248821441)) (lf 94563771711512))) (node (node (node (lf 1237127) (lf 918820091528314908) (lf 1237127) (lf 1237127)) (node (lf 12282388627) (lf 112156226535500) (lf 12282388627) (lf 12282388627)) (node (lf 123160269275294) (lf 7010510420318724866056) (lf 123160269275294) (lf 123160269275294)) (lf 3260743)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (node (lf 96114251522628260181950494) (lf 16442785800) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7047258185) (lf 882806691430170636) (lf 7047258185) (lf 7047258185)) (lf 9328820248)) (node (node (lf 1286173) (lf 1008900880974135340) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 138001460477984) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114783927) (lf 7969732112650693017622) (lf 17114783927) (lf 17114783927)) (lf 109960223162440)) (node (node (lf 10846928735012479320070) (lf 1035927976699183158) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933972369429) (lf 16846143582) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 999903583229689918) (lf 3244301) (lf 3244301)) (lf 102260219002904)))) (node (node (node (node (lf 286739) (lf 125351037141016) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 1026922976333479994) (lf 1417261) (lf 1417261)) (node (lf 66526426882121) (lf 1071933686255026184) (lf 66526426882121) (lf 66526426882121)) (lf 3211553)) (node (node (lf 1663115) (lf 109962706092076) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 136347495776340) (lf 105015642841255) (lf 105015642841255)) (node (lf 1876069) (lf 12349145096) (lf 1876069) (lf 1876069)) (lf 3457381)) (node (node (lf 46732801187861) (lf 16643981396) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691421881) (lf 137998641659924) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040902862) (lf 765693303332274196) (lf 16040902862) (lf 16040902862)) (lf 11543863340)) (node (node (lf 4228112411) (lf 109957203165236) (lf 4228112411) (lf 4228112411)) (node (lf 128106595131529) (lf 1130514568285077542) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056429) (lf 882790193923620890) (lf 2056429) (lf 2056429)) (lf 136348770959466))) (node (node (node (lf 1335443) (lf 1144039658134208536) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 105560230543424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16644776136) (lf 828744803935240200) (lf 16644776136) (lf 16644776136)) (lf 3211569)) (node (node (lf 7527046280383705464964) (lf 704564) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16644571321) (lf 1117015860944044122) (lf 16644571321) (lf 16644571321)) (node (lf 57731273252903) (lf 8191327221019652587528) (lf 57731273252903) (lf 57731273252903)) (lf 3391859)) (node (node (lf 819742003734659206) (lf 136354877866086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 1103472078725873686) (lf 14161600707) (lf 14161600707)) (node (lf 2007219) (lf 7969786154746709934100) (lf 2007219) (lf 2007219)) (lf 15301959780)) (node (node (lf 1335331) (lf 136347495645236) (lf 1335331) (lf 1335331)) (node (lf 113263322349706) (lf 1130507971886301232) (lf 113263322349706) (lf 113263322349706)) (node (lf 141304358953151) (lf 7969786163542802956324) (lf 141304358953151) (lf 141304358953151)) (lf 13690830872))) (node (node (node (lf 10000375941) (lf 774704903854850076) (lf 10000375941) (lf 10000375941)) (node (lf 105564995944592) (lf 109958277021768) (lf 105564995944592) (lf 105564995944592)) (node (lf 630813) (lf 882780298318970888) (lf 630813) (lf 630813)) (lf 3277119)) (node (node (lf 1187857) (lf 109963645616186) (lf 1187857) (lf 1187857)) (node (lf 12685107357) (lf 137997836353544) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266394310) (lf 7231817308207136849932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441023)) (node (node (lf 50031738724379) (lf 864785692495446060) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907571875973) (lf 1130507970409906202) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121147495) (lf 8560289130689348747284) (lf 8121147495) (lf 8121147495)) (lf 9060401204)) (node (node (lf 55528894341157) (lf 1026920777310175286) (lf 55528894341157) (lf 55528894341157)) (node (lf 13893198023) (lf 16443277380) (lf 13893198023) (lf 13893198023)) (node (lf 3252619) (lf 972878686393663536) (lf 3252619) (lf 3252619)) (lf 5637570584))) (node (node (node (lf 40133852209157) (lf 85767679016988) (lf 40133852209157) (lf 40133852209157)) (node (lf 169328347856932) (lf 1144026463994593356) (lf 169328347856932) (lf 169328347856932)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297)) (lf 3342667)) (node (node (lf 3422740499) (lf 13422510152) (lf 3422740499) (lf 3422740499)) (node (lf 140200686117047) (lf 1130525561388253192) (lf 140200686117047) (lf 140200686117047)) (node (lf 136904835915977) (lf 108861046964236) (lf 136904835915977) (lf 136904835915977)) (lf 136348502523928)) (node (node (lf 15944730714125) (lf 1035922479141044268) (lf 15944730714125) (lf 15944730714125)) (node (lf 927851487757353094) (lf 138003608223776) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1693419988264484952) (lf 96767089967126) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1008916276754251848)) (node (node (lf 127005875298467) (lf 9371954895824997842998) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973385237) (lf 2056430) (lf 5973385237) (lf 5973385237)) (node (lf 3162383) (lf 13557497930) (lf 3162383) (lf 3162383)) (lf 105558888153112)))) (node (node (node (node (lf 1106053) (lf 6040502296) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 918839882737614912) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769429) (lf 6124985639985762959368) (lf 66526963769429) (lf 66526963769429)) (lf 3162407)) (node (node (lf 42334217805837) (lf 11543461932) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802505322647) (lf 125351037190230) (lf 135802505322647) (lf 135802505322647)) (node (lf 1603338648727093284) (lf 7305766411889671651336) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3359083)) (node (node (lf 10000416900) (lf 868438) (lf 10000416900) (lf 10000416900)) (node (lf 141300197695665) (lf 1103478675661520916) (lf 141300197695665) (lf 141300197695665)) (node (lf 3014760) (lf 882786895388737556) (lf 3014760) (lf 3014760)) (lf 12214951990)) (node (node (lf 6375858207) (lf 5772050484) (lf 6375858207) (lf 6375858207)) (node (lf 1044945627757707400) (lf 1103509463195516966) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2105533) (lf 1044925280483049504) (lf 2105533) (lf 2105533)) (lf 900805692213133336))) (node (node (node (lf 1089541) (lf 102265050841116) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 1116998268758081600) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107586635) (lf 8559964864919107715080) (lf 6107586635) (lf 6107586635)) (lf 3424565)) (node (node (lf 385055) (lf 868404) (lf 385055) (lf 385055)) (node (lf 1414164371814629418) (lf 136347495776346) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400238713586335782) (lf 666609712812425228) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375481)) (node (node (lf 819742003734659206) (lf 94564040212524) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (node (lf 2023603) (lf 12349243412) (lf 2023603) (lf 2023603)) (lf 1138794)) (node (node (lf 3422904355) (lf 837769591886659638) (lf 3422904355) (lf 3422904355)) (node (lf 5167947789) (lf 1130525564072607792) (lf 5167947789) (lf 5167947789)) (node (lf 9445881521099734106334) (lf 108862657576996) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 15301640216))) (node (node (node (lf 13221666949) (lf 1116978477548339228) (lf 13221666949) (lf 13221666949)) (node (lf 12886352016) (lf 1144024264971337800) (lf 12886352016) (lf 12886352016)) (node (lf 69825498701915) (lf 1044909887320227848) (lf 69825498701915) (lf 69825498701915)) (lf 3440961)) (node (node (lf 2214731785) (lf 12483117114) (lf 2214731785) (lf 2214731785)) (node (lf 864795044787617948) (lf 1103478674856214536) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9076870068535266164902) (lf 101164465258508) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 85770966892568)) (node (node (lf 85232590957989897410068490) (lf 94563772039212) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8412634141899923931268) (lf 1130525562596212762) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523800663) (lf 101165136347158) (lf 8523800663) (lf 8523800663)) (lf 1035927979182309430)) (node (node (lf 94569074278532) (lf 1144014369366638646) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 16845946950) (lf 16040714439) (lf 16040714439)) (node (lf 3449251) (lf 108863462883376) (lf 3449251) (lf 3449251)) (lf 136347495333912))) (node (node (node (lf 900799099506311300) (lf 85769021194268) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1499191) (lf 136347495612500) (lf 1499191) (lf 1499191)) (node (lf 17181712606) (lf 7010528434717234380808) (lf 17181712606) (lf 17181712606)) (lf 3539285)) (node (node (lf 12013707411) (lf 136352864600136) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866527) (lf 1130484879725854732) (lf 140200551866527) (lf 140200551866527)) (node (lf 136355080093896) (lf 828744804740546580) (lf 136355080093896) (lf 136355080093896)) (lf 85770967089180)) (node (node (lf 86322065875085) (lf 9371954890327439704108) (lf 86322065875085) (lf 86322065875085)) (node (lf 1646665) (lf 134702523777060) (lf 1646665) (lf 1646665)) (node (lf 136905775325369) (lf 130854232965142) (lf 136905775325369) (lf 136905775325369)) (lf 126452897726548)) (node (node (lf 126456052375686) (lf 7527136375461634375738) (lf 126456052375686) (lf 126456052375686)) (node (lf 48934106488855) (lf 5460866824533992112136) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293455) (lf 999917876880851032) (lf 3293455) (lf 3293455)) (lf 109956800512024)))) (node (node (node (node (lf 1597573) (lf 139646433148952) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 105560230494272) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865689) (lf 7010429355525432049672) (lf 66526426865689) (lf 66526426865689)) (lf 3195179)) (node (node (lf 81000834017453136398098442) (lf 11543593004) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 9076626847213796245654) (lf 1026943867054456918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 130307766132933) (lf 8560172030501967134728) (lf 130307766132933) (lf 130307766132933)) (lf 3539307)) (node (node (lf 30238650343447) (lf 868442) (lf 30238650343447) (lf 30238650343447)) (node (lf 4765294659) (lf 1103489670777962516) (lf 4765294659) (lf 4765294659)) (node (lf 974947) (lf 972858889278324756) (lf 974947) (lf 974947)) (lf 13691314252)) (node (node (lf 12819095703) (lf 7114227764) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1130507971483648042) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153058959936815292) (lf 13153894432) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 1026906483658555416))) (node (node (node (lf 1409392645) (lf 10469720092) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 109956934828104) (lf 4228259887) (lf 4228259887)) (node (lf 745557) (lf 828747002958528520) (lf 745557) (lf 745557)) (lf 3359031)) (node (node (lf 1302673) (lf 12214501430) (lf 1302673) (lf 1302673)) (node (lf 105015911276699) (lf 9372063005305799114848) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288199) (lf 828743704692031500) (lf 135805324288199) (lf 135805324288199)) (lf 3473785)) (node (node (lf 18143619768329) (lf 819749695819005996) (lf 18143619768329) (lf 18143619768329)) (node (lf 55531042054213) (lf 1130525562327777302) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859795) (lf 8560181044298291658772) (lf 1859795) (lf 1859795)) (lf 17046790270)) (node (node (lf 15235063971) (lf 8265006136212335362102) (lf 15235063971) (lf 15235063971)) (node (lf 112713499443340) (lf 134705074077790) (lf 112713499443340) (lf 112713499443340)) (node (lf 17249067233) (lf 108862791794726) (lf 17249067233) (lf 17249067233)) (lf 94561490010136))) (node (node (node (lf 188423) (lf 7527109337371195686940) (lf 188423) (lf 188423)) (node (lf 3557187603) (lf 1026932871938080844) (lf 3557187603) (lf 3557187603)) (node (lf 105785658223678075989245982) (lf 7010501413119470108680) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342661)) (node (node (lf 11879456909) (lf 12885639232) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956087) (lf 1130507969201946632) (lf 69823350956087) (lf 69823350956087)) (node (lf 66527500755045) (lf 9395503116) (lf 66527500755045) (lf 66527500755045)) (lf 9060122648)) (node (node (lf 711654513434574986) (lf 94565114216492) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1630279) (lf 138000118136864) (lf 1630279) (lf 1630279)) (node (lf 17114800375) (lf 10066591766) (lf 17114800375) (lf 17114800375)) (lf 102263910252602)) (node (node (lf 1026915284114751620) (lf 1116992771199778870) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 16443326538) (lf 6107603027) (lf 6107603027)) (node (lf 3227913) (lf 127555160834096) (lf 3227913) (lf 3227913)) (lf 100061598367768))) (node (node (node (lf 1138699) (lf 1008892084881113116) (lf 1138699) (lf 1138699)) (node (lf 105015777091763) (lf 126450683035732) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 8560054936911655288840) (lf 7181475939) (lf 7181475939)) (lf 3178845)) (node (node (lf 14161207443) (lf 125358016593996) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287689374) (lf 1130496974353940492) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 199018785882154) (lf 693635708623208468) (lf 199018785882154) (lf 199018785882154)) (lf 918820095219302428)) (node (node (lf 846763051944411276) (lf 1008906378532012084) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 57729259986953) (lf 16845668388) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835801273) (lf 108861718052886) (lf 136904835801273) (lf 136904835801273)) (lf 139647037456470)) (node (node (lf 58827831894059) (lf 9371810782835944980538) (lf 58827831894059) (lf 58827831894059)) (node (lf 103367511405016791359471638) (lf 6124949611188743929864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227927) (lf 111063425695806) (lf 3227927) (lf 3227927)) (lf 109958276907032))))) (node (node (node (node (node (lf 286725) (lf 5772050456) (lf 286725) (lf 286725)) (node (lf 102266125508746) (lf 1144016568389894202) (lf 102266125508746) (lf 102266125508746)) (node (lf 48934106603545) (lf 7305541231908302716936) (lf 48934106603545) (lf 48934106603545)) (node (lf 3277083) (lf 127556905664586) (lf 3277083) (lf 3277083))) (node (node (lf 1155211) (lf 100067101294636) (lf 1155211) (lf 1155211)) (node (lf 101717107859607) (lf 123152416637012) (lf 101717107859607) (lf 101717107859607)) (node (lf 15504007363) (lf 882806691161735176) (lf 15504007363) (lf 15504007363)) (lf 3375461)) (node (node (lf 29139004497941) (lf 15301640276) (lf 29139004497941) (lf 29139004497941)) (node (lf 175926223028272) (lf 1103464382010146836) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307430383788) (lf 84672327663636) (lf 130307430383788) (lf 130307430383788)) (lf 1116978478823964700)) (node (node (lf 4228128799) (lf 1008911876090232884) (lf 4228128799) (lf 4228128799)) (node (lf 128106595147913) (lf 1130500274633703462) (lf 128106595147913) (lf 128106595147913)) (node (lf 2089211) (lf 765696601867157530) (lf 2089211) (lf 2089211)) (lf 123154631311456))) (node (node (node (lf 1204363) (lf 139646433181720) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 1116998268757917760) (lf 130304007577741) (lf 130304007577741)) (node (lf 136354476007624) (lf 8559955857719852957704) (lf 136354476007624) (lf 136354476007624)) (lf 3440941)) (node (node (lf 112711552835717) (lf 12885426228) (lf 112711552835717) (lf 112711552835717)) (node (lf 136352328261814) (lf 1144050653250650198) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003074083391570215076) (lf 8191264170624869285896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457393)) (node (node (lf 84023517546408279848181766) (lf 126459138850916) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 14161584323) (lf 1130531059751780372) (lf 14161584323) (lf 14161584323)) (node (lf 1666396739890462770) (lf 91269397528596) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1138778)) (node (node (lf 87045020344130017658339344) (lf 123151745499188) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927853687049044106) (lf 1103509463463952426) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 210015244501054) (lf 999917870841004064) (lf 210015244501054) (lf 210015244501054)) (lf 426008))) (node (node (node (lf 10000343173) (lf 774704901304713244) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 1144024264971288648) (lf 4362477613) (lf 4362477613)) (node (lf 794653) (lf 747672307484590088) (lf 794653) (lf 794653)) (lf 3473723)) (node (node (lf 1695879) (lf 12214681654) (lf 1695879) (lf 1695879)) (node (lf 9224227823600260169882) (lf 1130484879457419272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135805726941383) (lf 82472767504396) (lf 135805726941383) (lf 135805726941383)) (lf 3359103)) (node (node (lf 10330573011789929414664) (lf 837764094328520748) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 125907840311491) (lf 1130496975293464602) (lf 125907840311491) (lf 125907840311491)) (node (lf 2007269) (lf 15973122068) (lf 2007269) (lf 2007269)) (lf 109960223064116)) (node (node (lf 15235113123) (lf 100061330178102) (lf 15235113123) (lf 15235113123)) (node (lf 5302214727) (lf 16845881406) (lf 5302214727) (lf 5302214727)) (node (lf 1157564758855778496) (lf 882806693846089776) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 1116987273641295896))) (node (node (node (lf 1368199) (lf 918820091930968092) (lf 1368199) (lf 1368199)) (node (lf 12550824099) (lf 1008918473160212556) (lf 12550824099) (lf 12550824099)) (node (lf 139653010940062) (lf 7231871349203642138632) (lf 139653010940062) (lf 139653010940062)) (lf 3342663)) (node (node (lf 1812111379) (lf 139650862661696) (lf 1812111379) (lf 1812111379)) (node (lf 106115691405495) (lf 16845438984) (lf 106115691405495) (lf 106115691405495)) (node (lf 8121032777) (lf 891813890684928012) (lf 8121032777) (lf 8121032777)) (lf 9060401176)) (node (node (lf 18143888236565) (lf 1116987273641639980) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 138002265882656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781943) (lf 8560027923010472411158) (lf 16577781943) (lf 16577781943)) (lf 109960491597896)) (node (node (lf 10847144907794593103878) (lf 100062672404534) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5704933445) (lf 16443572328) (lf 5704933445) (lf 5704933445)) (node (lf 3260685) (lf 13154844740) (lf 3260685) (lf 3260685)) (lf 102260353220632)))) (node (node (node (node (lf 548883) (lf 7114227736) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 1144016568389943354) (lf 26941055131685) (lf 26941055131685)) (node (lf 48934106505241) (lf 5534689829625983565832) (lf 48934106505241) (lf 48934106505241)) (lf 3244321)) (node (node (lf 1155085) (lf 112161729380396) (lf 1155085) (lf 1155085)) (node (lf 105015642841239) (lf 139646433312852) (lf 105015642841239) (lf 105015642841239)) (node (lf 1603338648727339076) (lf 972878683709308936) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3506533)) (node (node (lf 83418980732527781374738436) (lf 17046683732) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106115691389105) (lf 1103472078591655956) (lf 106115691389105) (lf 106115691389105)) (node (lf 17047609550) (lf 792714901499150356) (lf 17047609550) (lf 17047609550)) (lf 1105972)) (node (node (lf 6375596059) (lf 112155823800372) (lf 6375596059) (lf 6375596059)) (node (lf 128107668906121) (lf 16443031590) (lf 128107668906121) (lf 128107668906121)) (node (lf 2056381) (lf 891797393312579610) (lf 2056381) (lf 2056381)) (lf 10469212184))) (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 1116998268757950528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 136354476007624) (lf 7010438362724686807048) (lf 136354476007624) (lf 136354476007624)) (lf 3244337)) (node (node (lf 7527046286980775231620) (lf 737332) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1531963) (lf 1144037459110920282) (lf 1531963) (lf 1531963)) (node (lf 56631493189671) (lf 8560262102494514708488) (lf 56631493189671) (lf 56631493189671)) (lf 3424627)) (node (node (lf 86871553228934) (lf 16643981418) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 1130496975025029142) (lf 15235342531) (lf 15235342531)) (node (lf 2056439) (lf 8560081965106489327636) (lf 2056439) (lf 2056439)) (lf 15436144742)) (node (node (lf 2617548835) (lf 139646433181748) (lf 2617548835) (lf 2617548835)) (node (lf 1679437) (lf 1130514568956166192) (lf 1679437) (lf 1679437)) (node (lf 141304358887647) (lf 8560081973902582349860) (lf 141304358887647) (lf 141304358887647)) (lf 688152))) (node (node (node (lf 11074117765) (lf 837755296490618908) (lf 11074117765) (lf 11074117765)) (node (lf 12886352044) (lf 1117002666804428872) (lf 12886352044) (lf 12886352044)) (node (lf 12839366270349736509468) (lf 909801896485847048) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3350935)) (node (node (lf 1140957193) (lf 112162668904506) (lf 1140957193) (lf 1140957193)) (node (lf 12953559213) (lf 1103472077786349576) (lf 12953559213) (lf 12953559213)) (node (lf 9076870068535266394278) (lf 7305604284502109274124) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3506559)) (node (node (lf 85231410240267290920763402) (lf 900814489111822380) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311429) (lf 1130512368456482842) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121147479) (lf 693636808134836246) (lf 8121147479) (lf 8121147479)) (lf 126452897726516)) (node (node (lf 10773348923200854310916) (lf 1035927976699134006) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14966972619) (lf 1103500669115629636) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 130854233178160) (lf 3260675) (lf 3260675)) (lf 5771788312))) (node (node (node (lf 9739988966106397196292) (lf 85767947452444) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 169328347856916) (lf 6040502356) (lf 169328347856916) (lf 169328347856916)) (node (lf 141302345490649) (lf 8191102041038283653128) (lf 141302345490649) (lf 141302345490649)) (lf 3277139)) (node (node (lf 5570224147) (lf 125357748158536) (lf 5570224147) (lf 5570224147)) (node (lf 140200686117023) (lf 1103509461182251016) (lf 140200686117023) (lf 140200686117023)) (node (lf 136904835899593) (lf 127552744914956) (lf 136904835899593) (lf 136904835899593)) (lf 139647037456408)) (node (node (lf 1946378253) (lf 94565114265644) (lf 1946378253) (lf 1946378253)) (node (lf 1035937878814244998) (lf 134705744511008) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 206716307161192) (lf 882806692101259286) (lf 206716307161192) (lf 206716307161192)) (lf 1117002667811340360)) (node (node (lf 100066766635142) (lf 9371972910223507357750) (lf 100066766635142) (lf 100066766635142)) (node (lf 48933972254741) (lf 1103509466550960216) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211535) (lf 14497022040) (lf 3211535) (lf 3211535)) (lf 1026926274868150296)))) (node (node (node (node (lf 1138821) (lf 123151745466392) (lf 1138821) (lf 1138821)) (node (lf 1351106279510458404) (lf 918839883140268096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 53332287332377) (lf 6272559592575707807752) (lf 53332287332377) (lf 53332287332377)) (lf 3211559)) (node (node (lf 80999653353768227677749252) (lf 123156845821996) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7010591510958326464662) (lf 7114276950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128108474425541) (lf 7453340364479616499720) (lf 128108474425541) (lf 128108474425541)) (lf 3391851)) (node (node (lf 85771907383428) (lf 15033172058) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620231151800) (lf 134702523645972) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 24696913968) (lf 891794094777696276) (lf 24696913968) (lf 24696913968)) (lf 12483354682)) (node (node (lf 10671579287) (lf 6040485940) (lf 10671579287) (lf 10671579287)) (node (lf 1044953874296258696) (lf 1103478677137915946) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2007277) (lf 107764488110112) (lf 2007277) (lf 2007277)) (lf 918820090991050776))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 918844280784126024) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232909905995) (lf 693629111553441800) (lf 52232909905995) (lf 52232909905995)) (lf 3473717)) (node (node (lf 81605370723245044590002182) (lf 16643981364) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1414164371814629402) (lf 139646433312858) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 128108608643239) (lf 6124985642184786214924) (lf 128108608643239) (lf 128108608643239)) (lf 3408249)) (node (node (lf 18143619768341) (lf 1008900880973856812) (lf 18143619768341) (lf 18143619768341)) (node (lf 55530236715075) (lf 1130514567211335702) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056419) (lf 130854232948756) (lf 2056419) (lf 2056419)) (lf 16644104312)) (node (node (lf 11208532131) (lf 837769592289312822) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 1103509463866605616) (lf 112713566560397) (lf 112713566560397)) (node (lf 9445881521099734106302) (lf 127554355527716) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 15435874328))) (node (node (node (lf 13221798021) (lf 1144000075715215388) (lf 13221798021) (lf 13221798021)) (node (lf 1466419) (lf 9150593976835685220424) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 6125057697579801018376) (lf 69825498701911) (lf 69825498701911)) (lf 3473729)) (node (node (lf 3288473609) (lf 139650460008506) (lf 3288473609) (lf 3288473609)) (node (lf 1564735) (lf 1130500272620437512) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 882782497342226444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 85771235328024)) (node (node (lf 87421711769747) (lf 94564040474668) (lf 87421711769747) (lf 87421711769747)) (node (lf 1026930679425286276) (lf 134701180551200) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523800631) (lf 855766396733489174) (lf 8523800631) (lf 8523800631)) (lf 1116992772475125814)) (node (node (lf 125355869642914) (lf 100061598629942) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040845519) (lf 1103500669249847366) (lf 16040845519) (lf 16040845519)) (node (lf 3482023) (lf 7969885249331675054128) (lf 3482023) (lf 3482023)) (lf 139646432870424))) (node (node (node (lf 109960357789828) (lf 1116978477548601372) (lf 109960357789828) (lf 109960357789828)) (node (lf 34638307581975) (lf 139646433149012) (lf 34638307581975) (lf 34638307581975)) (node (lf 17181712600) (lf 7305676339897124077576) (lf 17181712600) (lf 17181712600)) (lf 3359063)) (node (node (lf 14161191059) (lf 13690896460) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833759) (lf 1130488178260787212) (lf 140200551833759) (lf 140200551833759)) (node (lf 136355080077512) (lf 82473304375316) (lf 136355080077512) (lf 136355080077512)) (lf 85771235524636)) (node (node (lf 86321998758028) (lf 1116987273641803820) (lf 86321998758028) (lf 86321998758028)) (node (lf 57729259987013) (lf 1130511269615927332) (lf 57729259987013) (lf 57729259987013)) (node (lf 141303956185305) (lf 104463671476246) (lf 141303956185305) (lf 141303956185305)) (lf 9060434006)) (node (node (lf 1400875) (lf 864793388674187322) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 5682227753418909384712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326223) (lf 1044953873154637912) (lf 3326223) (lf 3326223)) (lf 109956934729752)))) (node (node (node (node (lf 1138823) (lf 123151745499160) (lf 1138823) (lf 1138823)) (node (lf 130304007577771) (lf 1116998268757901376) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526963769417) (lf 7231790284410349322248) (lf 66526963769417) (lf 66526963769417)) (lf 3260715)) (node (node (lf 95118293082253) (lf 136350985551916) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651826838) (lf 1117015860944044118) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108474179749) (lf 7453376393276635529224) (lf 128108474179749) (lf 128108474179749)) (lf 3285391)) (node (node (lf 47832447000599) (lf 16643981402) (lf 47832447000599) (lf 47832447000599)) (node (lf 5570601027) (lf 1130512368053829652) (lf 5570601027) (lf 5570601027)) (node (lf 974899) (lf 1044916484389994516) (lf 974899) (lf 974899)) (lf 1106004)) (node (node (lf 14966579351) (lf 136347495596084) (lf 14966579351) (lf 14966579351)) (node (lf 58829979607107) (lf 1130512369530224682) (lf 58829979607107) (lf 58829979607107)) (node (lf 2089087) (lf 1044942872669356064) (lf 2089087) (lf 2089087)) (lf 1035913683047514136))) (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (node (lf 3154468903) (lf 109957203263560) (lf 3154468903) (lf 3154468903)) (node (lf 745549) (lf 7010456377123196321800) (lf 745549) (lf 745549)) (lf 3408183)) (node (node (lf 1695889) (lf 12214550582) (lf 1695889) (lf 1695889)) (node (lf 9224227824150620029098) (lf 9372063008604333998182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108608413863) (lf 7305577262904345001996) (lf 128108608413863) (lf 128108608413863)) (lf 3539321)) (node (node (lf 48930482233367) (lf 819749696221659180) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042086981) (lf 1103509462121775126) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859763) (lf 111060607123476) (lf 1859763) (lf 1859763)) (lf 94567328809004)) (node (node (lf 11476983971) (lf 900819986669961270) (lf 11476983971) (lf 11476983971)) (node (lf 129756131049612) (lf 138003608961118) (lf 129756131049612) (lf 129756131049612)) (node (lf 17249067201) (lf 828759099868315690) (lf 17249067201) (lf 17249067201)) (lf 837764092583575576))) (node (node (node (lf 319495) (lf 837755298235498524) (lf 319495) (lf 319495)) (node (lf 3959873587) (lf 112157300260940) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862863) (lf 7305649318299359805448) (lf 140202833862863) (lf 140202833862863)) (lf 3162439)) (node (node (lf 11879456905) (lf 123158187999296) (lf 11879456905) (lf 11879456905)) (node (lf 69823216705591) (lf 1103490769484300296) (lf 69823216705591) (lf 69823216705591)) (node (lf 8121032807) (lf 828752500785184780) (lf 8121032807) (lf 8121032807)) (lf 9328558104)) (node (node (lf 837756402579759242) (lf 1116987273641623596) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 47834058006599) (lf 138000520839200) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712130791) (lf 972859988789952534) (lf 16712130791) (lf 16712130791)) (lf 1116994971498381370)) (node (node (lf 125355869642884) (lf 1144014369366655030) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107619411) (lf 16845979722) (lf 6107619411) (lf 6107619411)) (node (lf 3260681) (lf 1071975470381858864) (lf 3260681) (lf 3260681)) (lf 1026920777309929496))) (node (node (node (lf 106507) (lf 1008892084881145884) (lf 106507) (lf 106507)) (node (lf 101717107957927) (lf 7114276948) (lf 101717107957927) (lf 101717107957927)) (node (lf 7181492323) (lf 828759097586614280) (lf 7181492323) (lf 7181492323)) (lf 3211615)) (node (node (lf 14161240211) (lf 126457528238156) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656606) (lf 1130500272888872972) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1630361895557480490) (lf 6272586620770541846548) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 85770967351324)) (node (node (lf 103364630315148) (lf 1144014369366392884) (lf 103364630315148) (lf 103364630315148)) (node (lf 57729259970569) (lf 1103500666968145956) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445854497302812360920) (lf 118757322850326) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 123154362794074)) (node (node (lf 58827831861283) (lf 918836584202731578) (lf 58827831861283) (lf 58827831861283)) (node (lf 1777753) (lf 6272523563778688778248) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 118760007204926) (lf 3277079) (lf 3277079)) (lf 1117002666804314136))))) (node (node (node (node (node (lf 548869) (lf 6040485912) (lf 548869) (lf 548869)) (node (lf 837764100167843978) (lf 102260621885498) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 66526963769431) (lf 7453115184498247565320) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 127557845188696) (lf 3293467) (lf 3293467))) (node (node (lf 1269899) (lf 102266124582956) (lf 1269899) (lf 1269899)) (node (lf 135802102669479) (lf 1117015860944044116) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007331) (lf 891813890416492552) (lf 15504007331) (lf 15504007331)) (lf 3391845)) (node (node (lf 46731190542357) (lf 15435874388) (lf 46731190542357) (lf 46731190542357)) (node (lf 175926223028256) (lf 1130485979774369812) (lf 175926223028256) (lf 175926223028256)) (node (lf 140203773452495) (lf 1071941383641841684) (lf 140203773452495) (lf 140203773452495)) (lf 11543830572)) (node (node (lf 6375612447) (lf 109956800512052) (lf 6375612447) (lf 6375612447)) (node (lf 128107668906181) (lf 1130507971215212582) (lf 128107668906181) (lf 128107668906181)) (node (lf 2056379) (lf 101165404782618) (lf 2056379) (lf 2056379)) (lf 1117019160754192486))) (node (node (node (lf 1335435) (lf 1117015860944044056) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 1008911876090445888) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034163400) (lf 6124994647185017716744) (lf 15034163400) (lf 15034163400)) (lf 3522861)) (node (node (lf 112711552966797) (lf 13690830900) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 1026943867054456922) (lf 136352328261814) (lf 136352328261814)) (node (lf 9003074085041038983332) (lf 118756383326216) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3482023)) (node (node (lf 84023517546408279781031942) (lf 136354743648356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15235326147) (lf 1130488178931875862) (lf 15235326147) (lf 15235326147)) (node (lf 2023669) (lf 93468420816916) (lf 2023669) (lf 2023669)) (lf 15033491552)) (node (node (lf 87046200935750735069642768) (lf 125351037190196) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113263389532298) (lf 134702523875376) (lf 113263389532298) (lf 113263389532298)) (node (lf 141304358953199) (lf 828755800930730020) (lf 141304358953199) (lf 141304358953199)) (lf 12885426200))) (node (node (node (lf 11074084997) (lf 7527046286976412385308) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 109957203279944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 696397) (lf 792708304429383688) (lf 696397) (lf 696397)) (lf 3522875)) (node (node (lf 1695903) (lf 139650191573046) (lf 1695903) (lf 1695903)) (node (lf 12953559227) (lf 1130485978969063432) (lf 12953559227) (lf 12953559227)) (node (lf 135805726941351) (lf 6272586616372495335436) (lf 135805726941351) (lf 135805726941351)) (lf 3383707)) (node (node (lf 1269787) (lf 837764094731173932) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 1130500273828397082) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023543) (lf 8191327227616722354196) (lf 2023543) (lf 2023543)) (lf 9060384820)) (node (node (lf 1351717) (lf 100061598613558) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 1130525565012131902) (lf 6375989323) (lf 6375989323)) (node (lf 3187075) (lf 891813893100847152) (lf 3187075) (lf 3187075)) (lf 102258474123288))) (node (node (node (lf 1630343) (lf 8412634117704157593628) (lf 1630343) (lf 1630343)) (node (lf 12550824083) (lf 1026932871938129996) (lf 12550824083) (lf 12550824083)) (node (lf 1144037465621381278) (lf 7305658325498614562824) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3162443)) (node (node (lf 5570207763) (lf 112163608428616) (lf 5570207763) (lf 5570207763)) (node (lf 140200686117051) (lf 1103500665089097736) (lf 140200686117051) (lf 140200686117051)) (node (lf 136904835916005) (lf 12349177868) (lf 136904835916005) (lf 136904835916005)) (lf 9060433944)) (node (node (lf 18143888236557) (lf 1008900880974168108) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821735768159698950) (lf 2056224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1144050661371723958) (lf 91269531746326) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 109960223178824)) (node (node (lf 10847144912193109417990) (lf 1116992771199811638) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5704933397) (lf 16846225512) (lf 5704933397) (lf 5704933397)) (node (lf 3293453) (lf 13289062470) (lf 3293453) (lf 3293453)) (lf 102260621656088)))) (node (node (node (node (lf 548899) (lf 136347495596056) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 900825484228100160) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526426882073) (lf 5682263782215928414216) (lf 66526426882073) (lf 66526426882073)) (lf 3277089)) (node (node (lf 42333143965709) (lf 11543412780) (lf 42333143965709) (lf 42333143965709)) (node (lf 100617327796375) (lf 1144050653250650196) (lf 100617327796375) (lf 100617327796375)) (node (lf 1603338648727339044) (lf 999900281473581064) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3359079)) (node (node (lf 85771907383428) (lf 737366) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197744825) (lf 1130493676355878932) (lf 141300197744825) (lf 141300197744825)) (node (lf 139654017630414) (lf 101165002129428) (lf 139654017630414) (lf 139654017630414)) (lf 1138740)) (node (node (lf 4228112407) (lf 112156226453556) (lf 4228112407) (lf 4228112407)) (node (lf 1044953874296258756) (lf 16845684774) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2105589) (lf 10335027226) (lf 2105589) (lf 2105589)) (lf 774704900767711256))) (node (node (node (lf 1597603) (lf 10469408796) (lf 1597603) (lf 1597603)) (node (lf 8707655931444491223180) (lf 1144019866924826688) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376087627) (lf 82472499068936) (lf 6376087627) (lf 6376087627)) (lf 3375413)) (node (node (lf 253969) (lf 15301640244) (lf 253969) (lf 253969)) (node (lf 34638576115755) (lf 125351439925338) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427854647335) (lf 1071978766232436744) (lf 65427854647335) (lf 65427854647335)) (lf 3473779)) (node (node (lf 100065692762246) (lf 17046683754) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161633475) (lf 134702523662358) (lf 14161633475) (lf 14161633475)) (node (lf 2023651) (lf 882806691967041556) (lf 2023651) (lf 2023651)) (lf 15436177510)) (node (node (lf 2885984291) (lf 1144037459110920244) (lf 2885984291) (lf 2885984291)) (node (lf 5167996997) (lf 16443113520) (lf 5167996997) (lf 5167996997)) (node (lf 141304358887615) (lf 12349374500) (lf 141304358887615) (lf 141304358887615)) (lf 704536))) (node (node (node (lf 13221601413) (lf 918820090991247388) (lf 13221601413) (lf 13221601413)) (node (lf 11879678096) (lf 1008916274136957000) (lf 11879678096) (lf 11879678096)) (node (lf 1826911) (lf 9127067656) (lf 1826911) (lf 1826911)) (lf 3375425)) (node (node (lf 2214731789) (lf 12482936890) (lf 2214731789) (lf 2214731789)) (node (lf 12953559197) (lf 1130494775062216712) (lf 12953559197) (lf 12953559197)) (node (lf 8781695141208057757862) (lf 84671790792716) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3539327)) (node (node (lf 85232590831888008332066826) (lf 900814489246040108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1026932878649893058) (lf 1130514567479771162) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121147447) (lf 7010456384819777716246) (lf 8121147447) (lf 8121147447)) (lf 900819990092513334)) (node (node (lf 125905692565667) (lf 100062672355382) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040714443) (lf 1130514570432561222) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 8191210149419573297200) (lf 3318163) (lf 3318163)) (lf 123151745187864))) (node (node (node (lf 9740205138888510980100) (lf 1008892084881096732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1387137825643986964) (lf 123151745466452) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140752589668568) (lf 1071947979906400264) (lf 140752589668568) (lf 140752589668568)) (lf 3473749)) (node (node (lf 10134659219) (lf 126457259802696) (lf 10134659219) (lf 10134659219)) (node (lf 105015911309471) (lf 1130531058946473992) (lf 105015911309471) (lf 105015911309471)) (node (lf 136355080093924) (lf 5682272796012252938260) (lf 136355080093924) (lf 136355080093924)) (lf 10470088732)) (node (node (lf 18143888187405) (lf 1116987273641672748) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035941177416278150) (lf 1130496975964553252) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 206716307161176) (lf 909828289865531414) (lf 206716307161176) (lf 206716307161176)) (lf 112159514853452)) (node (node (lf 126455045701766) (lf 9371981917422762115126) (lf 126455045701766) (lf 126455045701766)) (node (lf 5704818709) (lf 138004683014238) (lf 5704818709) (lf 5704818709)) (node (lf 3244303) (lf 15570763880) (lf 3244303) (lf 3244303)) (lf 1116998268757737496)))) (node (node (node (node (lf 1204357) (lf 7114244120) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458380) (lf 105558888316992) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 66526426865737) (lf 6493920521460625080328) (lf 66526426865737) (lf 66526426865737)) (lf 3227943)) (node (node (lf 81000833945388945089052676) (lf 125355869110316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653869361651925158) (lf 136347495645270) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 128108474425509) (lf 1071961174046130184) (lf 128108474425509) (lf 128108474425509)) (lf 3441003)) (node (node (lf 10470203524) (lf 15301640282) (lf 10470203524) (lf 10470203524)) (node (lf 1153027620231151792) (lf 138001058529300) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 3014704) (lf 909808493555613716) (lf 3014704) (lf 3014704)) (lf 12483387450)) (node (node (lf 12819095707) (lf 123151745450036) (lf 12819095707) (lf 12819095707)) (node (lf 1044953874296242312) (lf 1130500274902138922) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 2007229) (lf 108863999754272) (lf 2007229) (lf 2007229)) (lf 85767544340504))) (node (node (node (lf 1409359877) (lf 10469670940) (lf 1409359877) (lf 1409359877)) (node (lf 3288719403) (lf 918844281186779208) (lf 3288719403) (lf 3288719403)) (node (lf 52232909840411) (lf 6125012661583527231496) (lf 52232909840411) (lf 52232909840411)) (lf 3506485)) (node (node (lf 1187979) (lf 17046683700) (lf 1187979) (lf 1187979)) (node (lf 1414162721943142426) (lf 1144050653250650202) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135805726957799) (lf 6272559594774731063308) (lf 135805726957799) (lf 135805726957799)) (lf 3424633)) (node (node (lf 13745439023113) (lf 1116987273641361452) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 16845553686) (lf 46734412161093) (lf 46734412161093)) (node (lf 2056403) (lf 107762072190996) (lf 2056403) (lf 2056403)) (lf 16644137080)) (node (node (lf 11476967587) (lf 864791189650931766) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 2007224) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445881521099733975230) (lf 1071950180942954534) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 868376))) (node (node (node (lf 1105927) (lf 819740899725983772) (lf 1105927) (lf 1105927)) (node (lf 3691421747) (lf 112156226519116) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451415) (lf 6272631650169745866760) (lf 69825364451415) (lf 69825364451415)) (lf 3522881)) (node (node (lf 3288604689) (lf 12885590080) (lf 3288604689) (lf 3288604689)) (node (lf 35738356244535) (lf 134702523547656) (lf 35738356244535) (lf 35738356244535)) (node (lf 1908841) (lf 891789696731185164) (lf 1908841) (lf 1908841)) (lf 1105944)) (node (node (lf 102815008792731) (lf 1008900880974118956) (lf 102815008792731) (lf 102815008792731)) (node (lf 1026932878448541828) (lf 137999715434528) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798679) (lf 882787994900365334) (lf 7986798679) (lf 7986798679)) (lf 918836587893719098)) (node (node (lf 1026915284114751620) (lf 1008906378532274230) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1071978770998051014) (lf 1103509465343000646) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3178761) (lf 8560181059691454447664) (lf 3178761) (lf 3178761)) (lf 100061195714584))) (node (node (node (lf 109960827576454) (lf 1144000075715477532) (lf 109960827576454) (lf 109960827576454)) (node (lf 11437512784544503578646) (lf 123151745499220) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859683) (lf 7453250292487068925960) (lf 1859683) (lf 1859683)) (lf 3408215)) (node (node (lf 10403111059) (lf 13690945612) (lf 10403111059) (lf 10403111059)) (node (lf 864796144299327646) (lf 137998104789004) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 199018786078794) (lf 7969669061156398088212) (lf 199018786078794) (lf 199018786078794)) (lf 819740903416971292)) (node (node (lf 103364630364308) (lf 100061195714612) (lf 103364630364308) (lf 103364630364308)) (node (lf 40136939708425) (lf 1130514568150859812) (lf 40136939708425) (lf 40136939708425)) (node (lf 141303956185273) (lf 107762206408726) (lf 141303956185273) (lf 141303956185273)) (lf 125353386082390)) (node (node (lf 58827026571307) (lf 864793388808405050) (lf 58827026571307) (lf 58827026571307)) (node (lf 103367511432038939215151174) (lf 630578716770140168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277077) (lf 130856783380574) (lf 3277077) (lf 3277077)) (lf 1008916274136809496)))) (node (node (node (node (lf 1204359) (lf 125351037190168) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1144019866924777536) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769369) (lf 7305577260705321746440) (lf 66526963769369) (lf 66526963769369)) (lf 3309867)) (node (node (lf 112710479126669) (lf 139649520484396) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653868811560468630) (lf 1144037459110920278) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003074085041039229124) (lf 108860778528776) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375473)) (node (node (lf 84022336846697872777953286) (lf 17046683738) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5033746499) (lf 16442884116) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 130851816079380) (lf 811091) (lf 811091)) (lf 1138772)) (node (node (lf 14966841503) (lf 139646433132596) (lf 14966841503) (lf 14966841503)) (node (lf 99739700883462732043010058) (lf 1130514568553513002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 210015244697694) (lf 13288128544) (lf 210015244697694) (lf 210015244697694)) (lf 1116978477548142616))) (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 1008916274136907848) (lf 4228243499) (lf 4228243499)) (node (lf 745501) (lf 7305604282303086018568) (lf 745501) (lf 745501)) (lf 3424567)) (node (node (lf 1302667) (lf 123157516910646) (lf 1302667) (lf 1302667)) (node (lf 9224227824150620029082) (lf 1144050653250650218) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 131407143526599) (lf 7453151215494289850380) (lf 131407143526599) (lf 131407143526599)) (lf 3187075)) (node (node (lf 18143619751945) (lf 8264961094718503436332) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926090784102505085681668) (lf 137999044313114) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1728691) (lf 118757188632596) (lf 1728691) (lf 1728691)) (lf 94567060389932)) (node (node (lf 12013854883) (lf 900819987072614454) (lf 12013854883) (lf 12013854883)) (node (lf 1062962225558880396) (lf 134705745166440) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17249018081) (lf 1071961176327831594) (lf 17249018081) (lf 17249018081)) (lf 900814488306286616))) (node (node (node (lf 581639) (lf 837755298638151708) (lf 581639) (lf 581639)) (node (lf 12550856883) (lf 1117004865827668044) (lf 12550856883) (lf 12550856883)) (node (lf 140202833862815) (lf 8560027915313891016712) (lf 140202833862815) (lf 140202833862815)) (lf 3211591)) (node (node (lf 96766755176584) (lf 125357211287616) (lf 96766755176584) (lf 96766755176584)) (node (lf 69823216705583) (lf 1130512367248523272) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047274569) (lf 828755799320117260) (lf 7047274569) (lf 7047274569)) (lf 109960223064088)) (node (node (lf 837755303000948874) (lf 1144008871808499756) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 56630151028807) (lf 16443179040) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712130743) (lf 1044917583901622294) (lf 16712130743) (lf 16712130743)) (lf 1035933476740448320)) (node (node (lf 1368103) (lf 1008906378532306998) (lf 1368103) (lf 1368103)) (node (lf 102157552558725185994768402) (lf 1130525565817438282) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3178765) (lf 1071984266475012144) (lf 3178765) (lf 3178765)) (lf 1116992771199516696))) (node (node (node (lf 221195) (lf 1026906483659063324) (lf 221195) (lf 221195)) (node (lf 105015777091751) (lf 136347495645268) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 7010555456314998652936) (lf 15504023779) (lf 15504023779)) (lf 3244383)) (node (node (lf 7748434236364146507923) (lf 704596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1144019321196298398) (lf 16442818572) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15906676941) (lf 828747003763834900) (lf 15906676941) (lf 15906676941)) (lf 85771235786780)) (node (node (lf 1302559) (lf 102260219002932) (lf 1302559) (lf 1302559)) (node (lf 57730333745161) (lf 1103509463061299236) (lf 57730333745161) (lf 57730333745161)) (node (lf 9445854497302812360888) (lf 127553416003606) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 123154631229530)) (node (node (lf 90067113590792198824411146) (lf 918836584605384762) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332287348821) (lf 6493884492663606050824) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 108864805060676) (lf 3326231) (lf 3326231)) (lf 112155823800344))))) (node (node (node (node (node (lf 286731) (lf 123151745450008) (lf 286731) (lf 286731)) (node (lf 102266058326154) (lf 1008908577555562554) (lf 102266058326154) (lf 102266058326154)) (node (lf 53332287348761) (lf 8559919828922833928200) (lf 53332287348761) (lf 53332287348761)) (lf 3178785)) (node (node (lf 1400971) (lf 105564659515436) (lf 1400971) (lf 1400971)) (node (lf 135802102669463) (lf 1144039658134208596) (lf 135802102669463) (lf 135802102669463)) (node (lf 1035953273856082082) (lf 909828288926007304) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424613)) (node (node (lf 46732801155093) (lf 868436) (lf 46732801155093) (lf 46732801155093)) (node (lf 175926222913568) (lf 1130488178797658132) (lf 175926222913568) (lf 175926222913568)) (node (lf 17047609574) (lf 747678904554356756) (lf 17047609574) (lf 17047609574)) (lf 11543085067)) (node (node (lf 2080595991) (lf 109956934729780) (lf 2080595991) (lf 2080595991)) (node (lf 119310502109321) (lf 1130512369261789222) (lf 119310502109321) (lf 119310502109321)) (node (lf 2105595) (lf 855768595756744730) (lf 2105595) (lf 2105595)) (lf 1144040758518464614))) (node (node (node (lf 1597579) (lf 1144037459110920216) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 1026926274868363328) (lf 130303739076749) (lf 130303739076749)) (node (lf 16644833497) (lf 6272568599774962565128) (lf 16644833497) (lf 16644833497)) (lf 3178801)) (node (node (lf 6346382602072256233604) (lf 688180) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16644513974) (lf 123152416637018) (lf 16644513974) (lf 16644513974)) (node (lf 1892455) (lf 127552476479496) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 100615985488019) (lf 139653278580836) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624729795) (lf 137998775877654) (lf 13624729795) (lf 13624729795)) (node (lf 2007267) (lf 96766955749396) (lf 2007267) (lf 2007267)) (lf 15301927012)) (node (node (lf 87046201075363972919787536) (lf 7114276916) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112163810721930) (lf 138001058758704) (lf 112163810721930) (lf 112163810721930)) (node (lf 141304358953183) (lf 828759099465662500) (lf 141304358953183) (lf 141304358953183)) (lf 13422362648))) (node (node (node (lf 13221568645) (lf 774704903452196892) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766673) (lf 1008916274136924232) (lf 106114751766673) (lf 106114751766673)) (node (lf 696349) (lf 101164196823048) (lf 696349) (lf 696349)) (lf 3211583)) (node (node (lf 927828394321723526) (lf 105565599039546) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12685107373) (lf 1130488177992351752) (lf 12685107373) (lf 12685107373)) (node (lf 131407143297191) (lf 828747003226963980) (lf 131407143297191) (lf 131407143297191)) (lf 3408255)) (node (node (lf 32437673631771) (lf 864785692092792876) (lf 32437673631771) (lf 32437673631771)) (node (lf 112713432342661) (lf 138001058578458) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523817079) (lf 8560262109091584475156) (lf 8523817079) (lf 8523817079)) (lf 9328820276)) (node (node (lf 55528894275619) (lf 1008906378532257846) (lf 55528894275619) (lf 55528894275619)) (node (lf 6375989319) (lf 1103509464806129726) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 12349472816) (lf 3195139) (lf 3195139)) (lf 112155286732824))) (node (node (node (lf 1122313) (lf 918820093004709916) (lf 1122313) (lf 1122313)) (node (lf 837769598262853778) (lf 1117004865827717196) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139652943691934) (lf 7453232278088559411208) (lf 139652943691934) (lf 139652943691934)) (lf 3195211)) (node (node (lf 1812127763) (lf 13422461000) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 1130522262853320712) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108608659657) (lf 107761535320076) (lf 128108608659657) (lf 128108608659657)) (lf 126452897726488)) (node (node (lf 2214830107) (lf 1026915279752085548) (lf 2214830107) (lf 2214830107)) (node (lf 127007486189767) (lf 134704670638112) (lf 127007486189767) (lf 127007486189767)) (node (lf 2039929) (lf 93468555034646) (lf 2039929) (lf 2039929)) (lf 109960223211592)) (node (node (lf 88859811120685952352403462) (lf 1144014369366687798) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973385285) (lf 2007278) (lf 5973385285) (lf 5973385285)) (node (lf 3326221) (lf 130855172767814) (lf 3326221) (lf 3326221)) (lf 105558753935384)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646433132568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 900825484630753344) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287332425) (lf 666607513789169672) (lf 53332287332425) (lf 53332287332425)) (lf 3195173)) (node (node (lf 42333143932933) (lf 11543429164) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015642742935) (lf 123151745499222) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603336999258325028) (lf 130854232850440) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457383)) (node (node (lf 10470203538) (lf 15033172054) (lf 10470203538) (lf 10470203538)) (node (lf 106115557171377) (lf 1130496974890811412) (lf 106115557171377) (lf 106115557171377)) (node (lf 139654017630414) (lf 855765297221861396) (lf 139654017630414) (lf 139654017630414)) (lf 12214919222)) (node (node (lf 6375596055) (lf 1144026463994478644) (lf 6375596055) (lf 6375596055)) (node (lf 972888033719779464) (lf 1130525563401519142) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2105581) (lf 8191327230915257237530) (lf 2105581) (lf 2105581)) (lf 837755296490422296))) (node (node (node (lf 7158066364012550996100) (lf 100066027552796) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 9371954901322555981888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376087579) (lf 7969669054559328321544) (lf 6376087579) (lf 6376087579)) (lf 3391797)) (node (node (lf 253959) (lf 15435874356) (lf 253959) (lf 253959)) (node (lf 34638576050203) (lf 1144039658134208602) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400238713586335814) (lf 5682263784414951669772) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3252619)) (node (node (lf 100066162565254) (lf 94563637559340) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235375299) (lf 1130507970141470742) (lf 15235375299) (lf 15235375299)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635)) (lf 1106026)) (node (node (lf 2886000675) (lf 136347495776308) (lf 2886000675) (lf 2886000675)) (node (lf 42336231399437) (lf 16845766704) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773386943) (lf 107763145932836) (lf 140203773386943) (lf 140203773386943)) (lf 737304))) (node (node (node (lf 11074183301) (lf 1026906483658752028) (lf 11074183301) (lf 11074183301)) (node (lf 105564995944592) (lf 109958277054536) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690034775) (lf 972852292208558088) (lf 53332690034775) (lf 53332690034775)) (lf 3408193)) (node (node (lf 3288473613) (lf 12482986042) (lf 3288473613) (lf 3288473613)) (node (lf 12684992669) (lf 1130496974085505032) (lf 12684992669) (lf 12684992669)) (node (lf 9076843046387410583718) (lf 765688905285763084) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 136348770959367)) (node (node (lf 85232590957989897477251082) (lf 900814489514475564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 918844288368394372) (lf 16845586458) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8523800679) (lf 84672461881366) (lf 8523800679) (lf 8523800679)) (lf 100064886947894)) (node (node (lf 125905692565637) (lf 1116992771199762486) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972615) (lf 16443293766) (lf 14966972615) (lf 14966972615)) (node (lf 3326211) (lf 107763951239216) (lf 3326211) (lf 3326211)) (lf 125351036878872))) (node (node (node (lf 79174032212100) (lf 1026906483659014172) (lf 79174032212100) (lf 79174032212100)) (node (lf 169328347742228) (lf 7114244180) (lf 169328347742228) (lf 169328347742228)) (node (lf 140752589668568) (lf 6494019600652427411464) (lf 140752589668568) (lf 140752589668568)) (lf 3490133)) (node (node (lf 10403094675) (lf 13422641224) (lf 10403094675) (lf 10403094675)) (node (lf 140200551866551) (lf 138004682309640) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108541542600) (lf 6272568606372032331796) (lf 128108541542600) (lf 128108541542600)) (lf 10470121500)) (node (node (lf 1946329101) (lf 1144008871808548908) (lf 1946329101) (lf 1946329101)) (node (lf 1035941177349128326) (lf 1103478676735262756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 206716307046488) (lf 12349259798) (lf 206716307046488) (lf 206716307046488)) (lf 9328836692)) (node (node (lf 1035927981061849222) (lf 1116992771199942710) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544182333624451366932) (lf 134706148212840) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3260687) (lf 1949880) (lf 3260687) (lf 3260687)) (lf 918844280247222296)))) (node (node (node (node (lf 1335429) (lf 136347495612440) (lf 1335429) (lf 1335429)) (node (lf 1351106279510409228) (lf 105559156752448) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48933972287513) (lf 828743704423596040) (lf 48933972287513) (lf 48933972287513)) (lf 3309863)) (node (node (lf 81000834017446539126980612) (lf 126455380754476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651925142) (lf 139646433181782) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 125909316706469) (lf 107761266884616) (lf 125909316706469) (lf 125909316706469)) (lf 3457387)) (node (node (lf 30238247673875) (lf 15435874394) (lf 30238247673875) (lf 30238247673875)) (node (lf 1153027620096901296) (lf 1130507970007253012) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 24696913968) (lf 9932374036) (lf 24696913968) (lf 24696913968)) (lf 12886040640)) (node (node (lf 14966579355) (lf 125351037141044) (lf 14966579355) (lf 14966579355)) (node (lf 1663051) (lf 138001058709546) (lf 1663051) (lf 1663051)) (node (lf 1941693) (lf 1507360) (lf 1941693) (lf 1941693)) (lf 85767678558232))) (node (node (node (lf 2483101701) (lf 10469687324) (lf 2483101701) (lf 2483101701)) (node (lf 3288719399) (lf 8265060189303468556360) (lf 3288719399) (lf 3288719399)) (node (lf 794715) (lf 6272586614173472079880) (lf 794715) (lf 794715)) (lf 3522869)) (node (node (lf 1187975) (lf 102266795671606) (lf 1187975) (lf 1187975)) (node (lf 103916399583387) (lf 9371972933313251541088) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407277777063) (lf 6493920523659648335884) (lf 131407277777063) (lf 131407277777063)) (lf 3449251)) (node (node (lf 48929945346069) (lf 1144008871808237612) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530505183301) (lf 1103500666028621846) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056371) (lf 108861583835156) (lf 2056371) (lf 2056371)) (lf 17046757502)) (node (node (lf 12013838499) (lf 864791190053584950) (lf 12013838499) (lf 12013838499)) (node (lf 129756131049668) (lf 2056376) (lf 129756131049668) (lf 129756131049668)) (node (lf 17249067257) (lf 107763280150566) (lf 17249067257) (lf 17249067257)) (lf 16643981336))) (node (node (node (lf 73735) (lf 8412535038512355262492) (lf 73735) (lf 73735)) (node (lf 3959857203) (lf 1008918473160163404) (lf 3959857203) (lf 3959857203)) (node (lf 69825364418639) (lf 6493992579054663139336) (lf 69825364418639) (lf 69825364418639)) (lf 3547567)) (node (node (lf 9731940489) (lf 12885606464) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956091) (lf 138001058430984) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047274597) (lf 909804095509102604) (lf 7047274597) (lf 7047274597)) (lf 1138712)) (node (node (lf 102814874558611) (lf 1035922479140995116) (lf 102814874558611) (lf 102814874558611)) (node (lf 1026932878649892996) (lf 137999849668640) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986667575) (lf 891795194289324054) (lf 7986667575) (lf 7986667575)) (lf 102263910203450)) (node (node (lf 125355399856260) (lf 1026920777310191670) (lf 125355399856260) (lf 125355399856260)) (node (lf 5839167571) (lf 138004682817606) (lf 5839167571) (lf 5839167571)) (node (lf 3211529) (lf 118759067680816) (lf 3211529) (lf 3211529)) (lf 100061329932312))) (node (node (node (lf 109960827576452) (lf 85767947468828) (lf 109960827576452) (lf 109960827576452)) (node (lf 11437512780695877238806) (lf 125351037190228) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 8191120055436793167880) (lf 6913040483) (lf 6913040483)) (lf 3490135)) (node (node (lf 12013723795) (lf 123158993305676) (lf 12013723795) (lf 12013723795)) (node (lf 1144019871287689398) (lf 1130493675819008012) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 199018786078762) (lf 8559964871516177481748) (lf 199018786078762) (lf 199018786078762)) (lf 900805696709787676)) (node (node (lf 103364630364300) (lf 100061598367796) (lf 103364630364300) (lf 103364630364300)) (node (lf 48933166964745) (lf 16443015204) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303956054201) (lf 8560172038198548529174) (lf 141303956054201) (lf 141303956054201)) (lf 136348502523990)) (node (node (lf 58827831877675) (lf 864793389076840506) (lf 58827831877675) (lf 58827831877675)) (node (lf 103367511432038939215151126) (lf 6051162634893771505672) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162391) (lf 108864402407486) (lf 3162391) (lf 3162391)) (lf 1026930672914726936)))) (node (node (node (node (lf 1335431) (lf 7114276888) (lf 1335431) (lf 1335431)) (node (lf 103915728511141) (lf 105559156768832) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426767385) (lf 81372987424776) (lf 66526426767385) (lf 66526426767385)) (lf 3375405)) (node (node (lf 112711552868493) (lf 12214255668) (lf 112711552868493) (lf 112711552868493)) (node (lf 136902151184567) (lf 1144039658134208598) (lf 136902151184567) (lf 136902151184567)) (node (lf 9003074085041039229092) (lf 8191246156226359771144) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3408241)) (node (node (lf 84023517438318590189256710) (lf 126458870415456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 16845537300) (lf 13356277955) (lf 13356277955)) (node (lf 811059) (lf 90169885884436) (lf 811059) (lf 811059)) (lf 1106006)) (node (node (lf 35736342732825) (lf 6040502324) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291233317385788735498) (lf 16845717546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 210015244697662) (lf 13556596768) (lf 210015244697662) (lf 210015244697662)) (lf 1144000075715018776))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (node (lf 4228243495) (lf 109958277005384) (lf 4228243495) (lf 4228243495)) (node (lf 794709) (lf 7453178234893030866952) (lf 794709) (lf 794709)) (lf 3359035)) (node (node (lf 1695883) (lf 125356540198966) (lf 1695883) (lf 1695883)) (node (lf 9224227824150619963546) (lf 1130480481410842632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 131407143526567) (lf 81373255860236) (lf 131407143526567) (lf 131407143526567)) (lf 3219847)) (node (node (lf 48930482233365) (lf 9371765739143089799212) (lf 48930482233365) (lf 48930482233365)) (node (lf 97926681115943859833552900) (lf 1130493676758532122) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224480056518695862450) (lf 122055723565076) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1026915282369413164)) (node (node (lf 15235080355) (lf 918834385179476022) (lf 15235080355) (lf 15235080355)) (node (lf 129756131000460) (lf 1130512370872401982) (lf 129756131000460) (lf 129756131000460)) (node (lf 17249018049) (lf 1071965574374408234) (lf 17249018049) (lf 17249018049)) (lf 94563637493784))) (node (node (node (lf 1122439) (lf 864776896402423836) (lf 1122439) (lf 1122439)) (node (lf 12282388643) (lf 1144026463994544204) (lf 12282388643) (lf 12282388643)) (node (lf 139653010940110) (lf 6272640657369000624136) (lf 139653010940110) (lf 139653010940110)) (lf 3227975)) (node (node (lf 1204243) (lf 12885770304) (lf 1204243) (lf 1204243)) (node (lf 96111964126363120197550110) (lf 1130514566271811592) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032805) (lf 828759097855049740) (lf 8121032805) (lf 8121032805)) (lf 9060384792)) (node (node (lf 837756402512576650) (lf 94564040491052) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 56630687899719) (lf 16845832224) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114783975) (lf 90170020102166) (lf 17114783975) (lf 17114783975)) (lf 1116998270033264704)) (node (node (lf 56628540137507) (lf 1026920777310224438) (lf 56628540137507) (lf 56628540137507)) (node (lf 14161559698) (lf 138004682850378) (lf 14161559698) (lf 14161559698)) (node (lf 3195149) (lf 12752191550) (lf 3195149) (lf 3195149)) (lf 918836583665713176))) (node (node (node (lf 352267) (lf 85769021243420) (lf 352267) (lf 352267)) (node (lf 105015777091735) (lf 139646433181780) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789635) (lf 7305703361494888349704) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 1220629) (lf 737364) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 16845471756) (lf 1581121) (lf 1581121)) (node (lf 15906676909) (lf 7231817312605183361044) (lf 15906676909) (lf 15906676909)) (lf 85771235835932)) (node (node (lf 2214846491) (lf 105558753935412) (lf 2214846491) (lf 2214846491)) (node (lf 119310502125765) (lf 1130496976098770982) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445854497302812229816) (lf 8191327228716233981974) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9329000538)) (node (node (lf 90068884532267569981440010) (lf 102260353433658) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106603593) (lf 828739306377019400) (lf 48934106603593) (lf 48934106603593)) (node (lf 3408153) (lf 127556503011396) (lf 3408153) (lf 3408153)) (lf 1008918473160097816))))))
set_option maxRecDepth 524288 in
private def p20669 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c3e030819b025525f6082810312f9198e32586629e1b0a7415342198106161410c82029e1703b40884f099cae3b622eec5dd01650876025821d1e0f06d40e84f058bd602ca781c0871d213c060d98e929dff013c0be4efd8bb2178277dc2af03f93be62278ab69def160c2c2819505f13bd603f81fc8c5f1b043174ef39cba3bc6077817a9ddf0b5c1814eed956610e45454eeb8d8e190636086409613015c06881810346047474d860a960b397407781db16122c1409e8b269dd302e41284ee791be095c72c4e3780be010c71b4edf81b23b7a772c04f0221179630e867f0bc93b8e35a86509d6f0b5c75b4ee18d76237a76fc22104993b4e00a804102f60572597c0b901823a72496c06101da04b2488c5830b0a0c2c17b48df8a8e15aa35ac6b70d691ed676987b491a317c405948c39692076c59745a18b0a23442c1892d0b16161c2d082d305ae0b6c46f88c306260a7c49588b10f6a151c12b891104d618dc32b86bb0ada3b4e20c890692231ed408389068d97076c5a346778cee1a0436545a18b0a234448c8583125a24442a884550b421b1c36086411da53b7612b826a9db70c2c5a34ed984ae09a276bc19505f9076e0c981da82e302142c280ef02e2057276ac25b05b60aca584c139026a2c22769c2b304ae22c2056c0ad17d1399605c8e6488c7118c5634ecd87322f6a056c0ad1d9a3b462c18ecf87a6142a766c8910b062274447845517753b2e11a823716fd3afe38382fc96ab035c2e440ad815a2fa458388910b0622742c38585018a0f4c17e847104fa224c2288b8e960f2fa4579c5830a152bc60778e7c82fb06cc0e840af815e05f4578816315e505f60b68165160d02be5848b3d02d22bd2056c17d015a2fa473a82410b1639e400a804100862d5473e817701aa1e8474a8e75015e20ac4468105161d39e602f858300de39ce05d850a9c6701840cc8e72815f160c0d780af1cf105f65f4858302fa1c1e062850a82fb2fa475d80ad046e016c2c1858505f20bfc3838627015f0f0428540ad846e39d42c1858502fa02b476582fd05f209c417f8e33015d3ade12b8ebe964b3adc592817f164d3b2e0be8b5902fe06045a181db16550e2e022838a9d9306742334ec7810e16141018207041206a473c4ec58d5e1852761cb2b161e2b3c09a811c96ab162c00a8041008a010c73e8e8915ea05dc5aa8b09167a05a4108882a8bb31abc2ec412f80c204ba75ac05b1d693b0602c80b31d32049275fc269037e0aca31fc6c50c7d3af606282fc9d7703540698ac89d73395c2b54eb78302061c59e4eb5806a01aa317c62f04d1177e35f85de9d6709c47374eb18d861a0a73bc5231cee1a0a309c6131d5f1afc30c4e979d2e1852753c05b1d4d3a8e1e78ea29d5b05fc0b280b3012a17762f486bd0bb917260418041014d17162f680b2800b02cc2f485ed0b8a17242ea865f000a01b2755c6af0cbd3aa602d805d170d3a9e0d781e29d4b0c741f983649d47160c2334ea18052081a0edc08503b53a7e2fc811c8c53024c12285df0d7e18a274ec04300dd3a6e35785f89d3317e474bc6af0bd9001600283629d2b01f403f8b428bef1af42fb4e9380c609f40f546038d36180a748c5850376081a719ce33048939e611b805b0b0a160c05986270bda0bfc2e482f70c2a09c40f046119cf21842747c2451c660782746c6bd0c213a2e35f86009d13162c2c48e878b0a08bc1198087036a081a742c3cb08cd196e35e865a9d071afc2f54e658b16161c2c285831cc938d62c2858305f2031c17f83c1034602cc71a86069d0316140adc08502b539ae29b852b00c2018c14c8e6a9cff035c0374e7d832a397273dc0ed025139e635e85d49cef1b143534e758b0a021c1014e25811238922e6c5cd0c2d1a4e36086929ce709fc0944e7181b20932736c617016617342f841db8b0a39b20e9c1d3002e076a058c38700e502be05880af1cdf06bc0f04e6d81ea057a313c2450166189c71ac6bd0bd12f5e1e383c517ae38d45ef4e6b8b0a160c06082fc9cd316142c18e6781720bf2351c063036607aa039c05f00e5174e2e986a29ccb036c18b82f89cc7151c2cf8e0d9c1a15a2730c019005a074272fc0db049939762c28e53810a057a707c5471c1d06fe729863e837b06f40df853e9c8b0b347224e5b8a8e168272cc26b1caf1acc72ac6c10c5d18e62a985a08c631b1431c45d18c620c142e886509ca71b143164e51823609d2355c6ab0a45393e2c185590b6519ce36286729c9b161415e82bf04c60802725c6b70c613926014802b090d391e0e182009c8b02740bb4e438b6e15f2720c01500560d3a71fc1b7036a38c271ece311c77021c0da82009c73017c71bc0db00dd0e2e02f838b00e538d604483c9064e0ea2719c6110d7a189a160c585058e0b02718c585058138be2c185bb1c5b0b2c2cc436980ca0da2715c6610bf71a6c2fd4e29817e030c01741b9836e06e429f4e2780ca0f241b44e2587960ea2215c5790855388e1e980c69c4303cc1ef45818ab6160270fc05f00dd387602f838900e1118e56f843515d1117e23180c508bd386e16785989c330b342cc4e178ad6123470ac6b30d0b1b043424e138a7a14bc0c98195052d384607980fb02e9383e2b5859f1c1b1ac4361c6c50d85382e07d81589c1315342b645178486145a703c2430425) (ReplayFast.packedGroup 6 0x26dc0c78ed1178926de02b81ff0165185e1e083c3001a2efa217c0e3000a230c217818116c110be10c80051752038c4618b490b0a021478f815f01de2c5c09a80671d6a175435e85e9046e020402b858301660f041e28616800b001416ecf2b17d107fe02b82dc800b2fa40028af280cf03440698b5a800b08640718f1f00ae161405f80c307820f4c1e88f15085e1d640ed815f0052037c0778207136600145e68b311636020409a80b30bd217b435e86af0baa17e475a811d03fe2e1a002c2190b0a02fc78f875902be00a410389b301c60f4c21780c300ce07b425384b7000926ce78b8b99172900165f28b9f17b62ebc03f800480cf161405f8f1f04321d640af8029040e03bc06f81db01c60f4c2178f150782015c79b806700fe02cc2f486bd0baa3c545c68b35163e04d475a475981c62d3a1cdc58b0b0a0e6a33fcb2b16122d6210cc21917d10b760f585ed04e23a7a033c3c1017e015c033875916fe2cac040827301663a6476142199786160c28582191e2a038c78f85830b0a02fc1e083cd07a610bc33f8b4f1ea22f6c0ed815f01022cd406f83f3152e281416e89b28cff038c1e9842f07a20f0406180bf1e2a3c7c02b85850cfe2d2c03f823d03b6057c0598b3101be03bc2f68b1b0d5e04d42fc811d136e09cc5c349b385b63b0210cc21917850e6e0428e8102be007407789b3018d08662c18f150a16038c1e9842f07a20f0406180bf043208f403f8f1f00ae161405985ed0d5e17e41cd89b7169e3d440ed815f166a037c07783f31e4e2c7a4dbc0e31e3e015c2c28b4b03b6057c598802901be03bc58d813503fe04721cdc21900fe08f407183d3085e0f0402b80b30bd61afc2e383d1079a02fc1cd89b717b50e6e03f80e30b423c7c02b858516962e1c5e6815f035e0e6c06f80ef001e00d458d42199e9608624d9c0d902f5196e32d85d484332bcc10c80e3017e0f341e983d1136619fc3ac842f047e26de04083c101c6015c05985ed0d5e197c5a78f511e92076c7528b348cff038c78f8585169619fc5cd49b381c63c7c2c28b410cfe2dfa3acc0e31e3e16145a68b9d0cff3a840af442f831a064459c81db16a1038e07180d101a62d6c21780e301a22d7a10cc0cb01a20862217c0e30196034c2178585175e2f0c5838f3c8ccf0c044fb461788ce2f122f8c9b3136d038e5f48f4d17d2160c0718f1f0b0a0bf45eb8667046a17c4138807d171a0a3c5798b3515263d4407381871e4517c65eb8667046a3c7c2c180e30b0a0bf4138807d00ae39bc30b867f0be202cc0c58f510a15199e5eb80e31e3e160c2c282fd04e20be417f8057173e021c7488e75040e2e3410481a9046e3a3a071cbe917da01f402b8bd70cce2c947818b99016617ac35f86190c023d2c5e1842f00fa1614157875902a2053c00480e302c207f4104820d04162c7c57f8b7915e6013c05d80a697db06240bf8b60964b2c942178585160e2f0a592cbd70b0a2e345cf8bc3047e021c1038203031206a41048b2497af199c5d74b2580fa015c05985ed0d5e1854217862703c209c44d94b0f9d9608ec5c14b07855e233a333cf1f0cce0f045838af317ae3c7c5f68ea317a12c1e1e083c31e6a2f6a333cb0f1e3e2c943338b0717d22a4e1e88bd08ccf2c1c3338b0f1e3e160c2c282fd051e09c4781842f17d201f42c383d31ea211c45cf8b351416039c1f98a9303f23b02333c667160d3d461e98be08ccf2c3c781842f00ae199c5f44f4b9e062e7a333c07d079a2f6c5e18b9f063a08f415780b30bd61afc30086671e952c960c48b249417160c2c28a0b140e114c5024bb787822c1a5afcf1f0b06161417c830b16bd2c3e78f8583161e161417c830b176d07960f280b29e9f08ec7374b0f97863c7c2c18b0f0782119c7a68bd717d93d361e08af2961f3ce45838b0f17d13d2e0a7844907392c3e0c4842f00fa3c7c02b83cd07a22f6c5f08b8d17a208fc05985eb0bda1afc35786010cbe3d247528b0f16693d262c18f329e8f19747a2c6bf0ccd3d0e04380c6874b02241d24b0f818604ac0c480bf00fa161401480df01da081c0a8814d055e2c3a7a0c0b31d32047a592c1450b0616140bf8b2516c20a3c17e4f3f81120ea210ccb5904322bd279ecaff04322e7a79ac08907520c8401083a50b123cd40634f3b81760932217c42f1e733b445f44f37847208fc5c14f2f87a6119a217cf2f085e2fb279ac0d9077d3cc679883a8800b034c1e180049e5f3cbc5f04f33894e141a4a0c20d12813cbe2c18f2f086a2f6a798c021018d3cbe1e6850a9e5b0a3c2674f2b879a2bca794c3b3072117ce2f980b296672ce421a8b32961f2d640b18b0e9e4f04d408f4f2580ae04e408f4e97817209320ffc27103d500362c18e96801708f4157800b001a05441cd81fe800b0de402b80049e470fcc7604e9f8d5e3a7a584c13916113c862f480b292830c04157894097333c5c11c8b989cdb39b40f146a98d821aa429149b38b0616144d982d505b2282a4dbc5830b0a26dc51682db13ed27d622a89f49e3f03145834f1d863e0d3a78dc04f02193c6602b803700d53c5e11e823517513c560688b649e27160c2858bec9d2f131c28741e59d2e07924d9c5830b0a279c16b89b28c931a6c3244f11878a02ca76bc5830b0a3b5a741c00f01663a0c2e3461d8cfe1872096c0610259)) (q (ReplayFast.packedGroup 6 0x1456945f9800a2b3a2f7c005159117b60028ac48bd3001456145a1800a2afa217c005158d0f060028ad887530014576439b8b7216621b7c4fd0b3107d610481d083b7018473d415f81a63ad2094c5010455047628083b681c701941b7406f801614dc295806f03b610ba037c06f0016160c2c280b385fa03142858be880df002c0598e6b023a036c0378087073617aa037c11d001602cc094806f1e7216842c5817701b639ac74e80af01c621fa094c00b1cd6057a037cf39169e002c08e80b31cd601bc2c5817701b607d421a81290dfd07d605f8f1280df01bc5b241718c9619a2037c00b023a14ac29b80b305320664735806f001602cc735811d01b6162c0bb85890b0a2e5c74e80af10ba07dc4248203046101be06d80c70782020421a8399171e2e84580805b04760334756803100dd04762ee80b3801616142c1830b1dd20be2005c00b016607d42ee40b38016001430b800b000a18541d486011e0626cc2c3858b062a002c0fa808103b600145698ebb158a2b2402c818d060205c456180e1026617bc0cb8ae9078a02cc2f485ed0d7a1abc30385f9034e047408f8271089e17c22f7c00503b62b1402c80810b063a040b081a30c1a1a6c2f780b307820f142338ae882e300145678ad30b1616240b880ef157e08bc72e820d1292065c2168ae88c2f07d456c461583ea2b7a300c00b03b614dc295829d0b0e162c1d48315054107d6300821900be162c0378e7f017207d2300c0ef165e39722fac0e1026604722f5c585040d17760028ad68753002c0c28e390433010c042858b0b0a3b4a0fac17b1d01002e0058b4e8123160c25b850680172f0c2c3858b03ea0c540488f0300162eac5b18b9d06020abc2ee8ed117bd07f60d981d6834306cc0ea400b80162fa2006c0b90176119a005c091001a07d42c3858b062a06840c48f0313663a542c18af301760f4c0fe8b9f043201041d485eb0bda1afc35786010c32197c0058507001a086403184a70bea0dc403845f58bea0d8c5e841a19e06068476881fe8beb0f0c5e8421980ba2f42006c3d10019080e0228e3881232d3c0488bc283cf278426b89de82533a74057409197d202442c28087040608240fa8f37031201f40948b8917562d8c02d830101aa3d34313412983ea02442c187070b12162c04385850406081c0da8233035200a400f82091e6e062403e80051e9a04a41e980c701ae17d456941299e6e062403e8baf0bea035c06383d11d522e3403e81891e6e0ea42f686af0c2a161c2c583150a6e14ac094829d0be208640f0412980fa062479b83a90bda1abc30a85831e66079c13881288beb00145668ac91d76016c18086268123160c38381f501222e741578bab0b16160c2c3831516c60c0479785dd8b0a27dc2c189f913ea2f722e4c5ef016507f62c585890b0a08bc0bb81fd055e17242ee843516d2250458045dd8b0a27dc4a28301041a2bd22e4c58516b62bec5d88165086a21720fecb9515f22d645d08165060210d442f41a1800a16145678ad31592118c1578666812302445bf82af03ea2e0c2c585830b0e161418a8b57060227dc21a8f2f171d053e020805f1cfd02460fa81851e6e160c0488f2f01ae016c0c4807d173e0abc0d783a90bd61afc300861903fa08242e481a102c2053c0a580e716650ea65d78b6517c2035478841a181ae017c2c585c902ea03b409540918b0e162c0fa83150b0616241dd81771e5e162c2c4822f0b0e16142388b9f055e2f8421a885d13fa281c4fb89450122068457a41f58bba07fc0fa80870b0a081c06d83a88bbb07d40c28af30176161404382070753007c1cdc01700dd0b762ee8096843310d45998273171d07d60fa8be883ff001457741f5969e2bcc5cf83d317862f6c7a882af0b0e11c421a8a0a830b00145714077808e01da0afc0411cfd038e21a8bba800b1d640028be880cf1a6c2fa4005800a3c7c2c1858505f20bf417f82711e5e16140428f1f02be037c740816103b6019c0718b09031e2da2071cb27030a2ce2033c2dd1e2a00140338f1f0b06161417e828f1e0607fc2c28759010a3c7c0af80df1d0205840028af10b060bf413882f905fe038c2d0858b160a19fc0bd81f903ea1f943dd80a51d9a1f7a0ffc00500ce3c7c2c1858505fa09f417c858b0b0e086418b8585010a3c7c0af80df00523a040b080050b060bf4147827105f20bfc781806300ae0e6c582867f01760f0403f8e35016607fc5934219800a019c78f85830b0a0bf413e80e3168d019e00285370a5608641d481db00ce10be77b8ed706160a621d4c0d101c62cf210cc0051e3e14dc29585830b0a086417c82fd05fe09c41d4808503b63a040af829902c200a406f830b040e2c3c33f43a98b0a001478f858305f2038c5a082371db62d1210ccbe91e9a08642c280851e3e057c06f80291d0205840ed800500ae160c17c82fd040e0bfc1388b050cfe01fc05985e90bda1af435786070bf2068c08e8b26843308640718b4516822edc0718b4d0102001478f80570b0616140598ec70bda2d0c35786151d660bf210cc00501c63c7c29b852b0b06161417c82fd06161b2c14c400581c63c7c2c28005169202140af802b04322f041d483cd17d10866071800511862d242c280851e3e057c0778b17026a037c00e80290432019c040842f170a3c0c4d98be90c2e) (q (ReplayFast.packedGroup 6 0x1b643788799020e21ba378c1030212202236cc7cf109e04144cb46d18da21b7c08486d88ce319c437881070df519c608281030e8919b62c282c50b3114862a485688a3b1704716448f808601ca1abc33906ae0fbc28e8521091e2cbc13543578cda19c433c863706ad2e1619c8b8388f2122a59ac56105d22cd25bfc4df16fe19e424685190a3e15ac72b826c96ff18cc35c826d0a3615aa5bcc5470ad12d6623e8b588d3311e434c84f496d311ec27a4b63859e1404052822e96c30d041a4802e8d431a043504b5f8ab62d6e2df857c8d4f0224041802700261a9c1dc4b5989ce127230fc21119b9084e30f821296af00940f54b518d86167a5a7cd0d19fa059465c4b4d84d618dc35d856c9697150c27f85989693137c2a68e16968f1234597c6790c651dbe12a826a8e9f020c04281788e8f137c39446ff8e1a072439446f588f21232379c087165e1bcc0b281691a111bce5978083010e32d40b18cce84eb09d4370c2cd0db7020c0118013010a04440bc42758da609d437a84470e9d1b4e36986f30db6042437046f3820a040c3a346d38da61bcc08386fc84eb09d422384390dfd09d60118013021a2ce404380850dc21d5c3a3825b04d618b4318876f0aae046c13a8cef055e33b25a2c5571ca12d0e31b86709683020c0118013010a04440b94b3d802600940e84b39817a008c0984b358b7616d2599c2cb0106004c04380251c5e2cc63ef82308c871a343214b2f8106021c0428cc51b0605b467d4b2b816a09421b1c3c306c52c9e009802503ad2c960b6816319992c7e34386c8963702d41264b17837607b2587c90311e60cdc47343f58a3214741fa41c18382070c29f407f80fe08d44684b07836607b21cfc3c3063a0d947a3839e960b033c06a8bf496030f441b64aff89be124457dce150ad52be623c848e95eb144c579c5d30d712bbe150857e8bcb083404985e51de9042e77e8092807f00fc0854aed80b23d02574c053005d2b9e0d6820f1de92b8e2b1853e8157128c27e84ff01552b7e05d81ed002e01c256ec19301ea04c256cc4f715af0b4c0f982ba95a7088c567c0d901512b367258650959307dc6de4ac785c6097415d4ac5814a05ea561c8b309be22b255fc477091904562df8598821f045400a810e8d33122c340869486af09b428f848e869b0d3400c83568c4b1a643128e06952701341d98321069d282e12a82d904e90c8e29c849f093a014c191834e8c3f19ac30f4a07813e0eea502c481005d27e62a3856c93eb1acc2b649e18a860dba4dbc48108fe00ba4d9c2c70b3125067718304856b095c15a44fb810201fc27d48c38d6a1a5227dc47909f5001e2e2800703c521fe00a81d090bf391416680c7010605da424c31f06fe0da2291c6890a450a460d1829101250b8615782e08cb70e9479f8321077d0d8e18e837906c6196c02b47e580b20fcc1e28e2b02491f7e2a181d68f771eec62580cb19ad1eee06880cd18091d6606d80471c39130e0248110897b00dc02b432b897a130c29f432986560ca429f46cb864a0d3a308c1ab1e3218440f046c5861e1662360c2f905f60b2412e8e308c1304ac01583688523177c304428b85220a2c29f46bf879e038a35ec3cf06d91ade0cc861a8d5f0f3c1b446ad80520442355c25705611a9e1a984fd07751a961eb86488d3709a472a864f0605089e11382250b311a5e186859887d70c7c1b4410b87d6042a033c0670b9519262e7862c845b011470f4229845a165c114464789360d4a314c199025d16b618f8352864b0c94191853e80f716b417d403b819e00ec108807a8c3703b4095429b9d5e191a149c2930a620a6a16fc61b0c920b7a03dc07b0c510b7603d82dc8d23016c73641e580b60792347c07f1df50f161e28ea48beb06042fa446383023c920a5c00508c501b602781d080af015c036406b80ae01aa03ec07d0295078602d81e0812f01ec04b414d80fa05320a8c07d02a10d8e02e8362812701ec049436180ba0d821b2c05d06c9078e02d81e2824b0164092411f80b2047a090c0590241048e02c8122873b02041ce409580f6025204cc07b01310e7e040839e8d0f1adc355463d8d6e18f2340c6b70d0d188636086208ccb1af479046578d7a199232ac6570ca9191632b86448c6f195c31b46258cae1892337c6810cdd1a3635286968d131a9434746798d4a1a222e7c6c50b9d19ae36286908cb31b14346464b8c9619621eec69b07b9183634d860c8b8f1afc2e3460f8d7e183a291c6ad0a45173e3538522889719e422543dd8cd60f72007c5cf001d172e2e5800e8b8f171c007467f80b63d3a334c0871c8d199e2a08e428b0315042c040ab810602aa054c0830151127e2a1849e83d7018c0f543a381120e8a1d3c089074d07be03181ee83db018c0f641f180c607c2103c087040d08060438200840b021c10245b38b0616ca15ec585057916c62c185b08b6b160c2da457b8a8215ea098c061026101d602f8074814f020c053412b80c204aa24ec543093912962a184a48943150c25044a38a86128a038c05f00e115f62a0857c8aff15042bf42c38b0a0b0a15fc585057d0aee2c282ba8cbf02147054159810a05620aec08502b90dae032836a86db01941b6406f872e01ba2f5c0870bd5189e1938e268c3300145744617800a2b9a30ac00515bd181e0028adc8c03) (ReplayFast.packedGroup 6 0xbec0ddc2c51c61044e0dd820081d720ac41e81c91059029e02680a680ab100c203840d1509002603a8073017600641b440078dc615aa000c06100aa001c004800103be0ddc6ad813d0da9015600381df06e2002400380550c2a018402f85ed060e000407f80630042004400f803506f235f46b285791ab22e8406883530c8e12246af81ab1e32175c30781cb041203ac6b4820b0402359a02ac06103be0dd46ba400780120d6c08983751b320c44183800902260dd41bc835b1bfe15e41b8836500c636dc0008135000a015400380eb1b9d044e1ad831100020c1c0048113026630cc02f857908c60dcc624411386b60c44183800900be10ac3748579022510ae18883710ace10a21adc311060e312c1b88311060e0024000842b06b604d4010801106a615dc5ca8571085115de031805f08c615dc2548c428aef1dc4083874a88c7017c628442b800204cc1adc311060e00241b8802100220d6c2b88b9f0dcd0d6e1b8842906210a460e884a282bf0334148400783020344070815f046e17542ec85f71d1a118c1af835b000d0d9630a8bc886bb0f7c29f43118622000409a86d4862300041888009026e171a188c05f19490c1e00080ff04e7046436a41a784860c1a036cdfd06f63802004c001001201b407f8bf30da901b603682730012000409e806500c601846dc8d791ba2069c0af427380da0024000806500c601846f28db91af203845cd82ff061609cc58441a7830204f406885db0c1a2e340d2406d80020584338400980be019464e40018012017c6448001001201b4032805f193a044e2568ca680db2e5c0368371085501b6004805f19120024032805f00da2eec60e406d834e113408981a70012077c1f9806c83bf018402f8c2c80db00040048b9703be069c16e806d0b3216e42bb83fb0ef21ddc2a3856d0d72174c271851085bb113406180c100c2017c010801d0bda3cfc72e83f302961dca0efc05f003a00440888ac08227163c23840e995e61442036c06100be03a40368c0b18622c642bc8c1081d3017c1b98bbb183501b61f9805f003e03a40ef82dd1846301c58c806d02260b24640820506b90b762ca858b0b2e004400f857903a2147415441df8022007c11281d081d30fcc2cb837101d2165c02f8c2318ba1294089873d0e9207243ba4009801231e2074c57903c1025e23e849c80d31ae42b7400980020dd40308d7515ce069a000c371004200441a7801d0022044463c81a700c200041f98cf28003017c2f481a718f20f1c33283710c2a2e5c1fd806300c223441bc8d410af233cc691818f012e32fc1d983b51a760c7416e8d27010208dc069837900aa00042e280691d5603a41b2800903be3b0204bc05f0bd20dc430a85790756025c69380eb81d60b765cd81d586221b1204bc0cb0066018c69180550022007c11b809705ba347c104849b03a931e60328bbb1a6d312e2bc8c3386e210a2576c2c902b119965dd8d3080d739642b5400181a608dc3328aed0baa00040354b97977601944688d3706ee34f2573c3f30e3d044e00e80110225178611d8ae6843f08ec753406d843e01b21aecc79041a1cf204bc2370356084416e809706ba178476281e2970f0bd46484b19803a00440864113859e044a392c5590af5185601080110a860d4a037c06f0c2912662b08b9687eb0fd425741a79776069a15bc6b31caa1dba139c2731bed069e0d380651a6d069e46883791a822e34392837111a20dd458c837700be17a45c680b700c6018401080111a7e33cc6918d351a7a11ac68b80d103022e84323849906a6347c2cc8489006e06ac78c85d70bb6183c30681cb034a069c104816105fe029c1688cbf02ca083c68182b71a49234602f8c1e8dc7173c35845c787e21b8a256c373192d12ae23e849e83c313cc278847d094503ae05b84f309fe0932074c23700aa3c144688b870b8e173425684ab01d203ac0f085cf022e1ac42b486e898230b3415444d19caa09ba266c4d10a5a133258cc0210022150c1a98b18980b0dd46f14647804200443234bf597ea362c0b48cd497eb05b40b18cca97e701940308d57026a344a5f6c5470b392f8628080a5077d2f7e16b8e5a97bb18bc3594bdb97b62fd40b48c3297b705b40b18bf29787072424845d18ba23b72333c5590ccd0466030805f1785045e08c81171d051266010801109320d4a5ebc55d053e2d6a5e8c4e907251a6e12a869a979b2cbc1344bc397822f0c60b806100be2f160998c28978701845e0805f188d2f065e08139027a33c25e0cd0d026a35425dfcc2d0266307a5ddc01d002204425dbc50b09a126ce2c289b297630b6431c8baf860619543664bab859e2b125d4ce5504d52e8609c813d19e52e7e5ca8352973b12a46084b9b816e09425ccc2e50da30b1418a46718ce21b425cbc06300c20bbc12e829c8dcf1b9c36e835f0dc52e56032806317112e3e3928b8d887e1c6a5c4c47d099d2cc62ca8b30970f08dc3484ac7840e08043e7c25d0c3b0b1c15e4605832604aa2f1c0410f9d02c602380b0846b0c841d140938ac216ca03ec1bd03d5000e157820d000601f400080090469000e30286030c3a178c347800301251796164859882a310d40a84235846a1792427c32f0a7d1f3e06b80708f330b3c0bb874582f603bc729466b8cd618b237dc12b05391bc61628ac68db3)))) (q (q (ReplayFast.packedGroup 6 0x1fd429885a90fca0aea061c5e509fa030c57985c305220efc05087e50de215943fa801d02220a9c13947f589fa0efc71e80830142393c72d40c3818613f4148473d8a8e15342a489ec81871fd42f285c309fa0b241df80830142178c3f280c30de2396c72c802905760444096830d1cf6103c39e4e7b89fa0efc04180a10186396c3f282c91cb217942e182bb061a1bc4014812d0222178c3fa84230b8a10fc21b88048feb13f414885e50b86108c27e82c9077e020c05085e30fca1bc40618e5b1cb200a473d82bb025a04443fa830d08c62092061c0c3076d39ee2e186f10052098c240812d02220aec24e82d3061a13542e289211cc6209271ec2c90a7214f41ef84a302ae38f2148c02d003211fc1484e119c220f7a665c55905ca394433883d308c202f46654e6f87960f3463c4e6d88f613da735ce710629397615e82bf010e396220dc41d080a106c3f94e5b859239640178d6782ae3592523c2c91c3a055c6b347f58fea103420f8a468feb1fd420488129acf0b2470e8d6702aa04aa72cc26304ca00ba6b6c3991ad9332e0cb8cca9caf16dc5774d6784ba0bbc2b08d67053919a615d86690a7d39462dd82e50b69393e2a1858504c6120429f4a1f8486287a726c65105a6392e5d7859e8df70b8c12e86fa8c1f11543074cc5893a33142524e478d661ac434986c309f210b45f648df95ea237a721c4cf09960f441b44ccb833a3932608c9c5048630446654af389fa2bca71ac4e31c1917962a184fd0bc938b65a182d9175d295e53a843b14ad383607488de8ca3157412e82c91c19188e2a8859e842b0b24311865106060b4c15d817b03e6022c10a4e2789ea14642cf4e1d84ba0bbc15e4b7f84ba0bbc15d4aff83922bfc1f68b7e9c1b0af415d815502ae044c37d4e0b887e10dc53d4e07954e2a0a183c55f060d37f62c2802f04c60c1a645c6f105c6322a6dbc5471b6d378619083a698f316dc63c4aad945225ac55689e31b7b090c6dcc1c90d3536de46f862f9c2e1acc28f862e95ff072426f8aff1786366628d8bcc980f11446034d8b8392224a6c1c96d189627926bcc1c9113535d622a84511535359e08982ba9acb08047184d5f839222426abcccd15f12d1e5a3826e9aa329fc21d8a5e9a7f15042c2825d0aba14fa3f2c7e50401349e29884ce9a4b254c21b89549a470f6c4a8486d8392240a435c86b086e10f4436486b94ea110c4354d1f84ba0b0a68ec1c905b21a6a57dcafb170534361ed8a709a0b0f5c54a4cfd8392221a43dc44710f5299621c844514c9263621c8445131933ee08384d08fcb12043f24aa7887210fc553487b887210fc43d4cf183d6133a2f2c5850bc929a621c844514d133be12a89f58d5227d254cc455153133b621c843f1345298e21c8445087e298a3e9c1050fa533762928527099119ae335826899af07cc3784cd584ba1bc4171855d053e044c14a46a584aa1a92502c4a5093e0d2c5024ccf98862732666cb2f04dd332e5d78b42998b14ec71e4cc1884a15ea65cc401082a291a65ac47904aa154c62186330c5a19e42e783e315f132960e48bdd97ba382264bc56d0d661a1472a8af907da09ba645c1130c29320656b859e98f315642d844d98a921362625c1c918870954134484f865a213a619c2c504ba0b8c15e4c29965e09b260ecd051a3a059466044d989b215aa60dc2ef0ac216d21c6c38d008e0e4a608c9c505b229fa605c3d907ae2a423b4c0010ed12f7612a8bdc89a313442b64c0788a62a4208ac2cb02292fce34a868117052e7e2db87488ed700043b5477985b21de25cdc029040d0ad60a282b4972f00ac00c8110971b041c13540c38042030a5c2c5410b7a16625a1c55316630b642cf4b1981fe05140bc40c381863cfa582c32f1e7d001e23d8549000d06fe0df86aa8387070c0da849e8eeb1dd4364452189b61482579c34516b12b9e0c980f502b12b065ee856e957f137c289497b89ca11f44bd409789ca025a55dc6930d3e14424bdc55b09911e7e08481070f3d134626886b2928311545d848e588aa3782468c01903ad218e29285989057137c70b41158a8204520efc4df03bd1f960da84a28f230d142514347868e0efa15bc2b71c111de64a08e088eef0d2c0e784a28eeb1ad446f477386960efa3a1c0010e851dc65a1826e8ec300043b0474b89c22e123a4c5590b69103e207841107fa292a39ec463101a1c9620288028dd30b6c76a8eeb0b3d1b9e5bc8e0912f5000e11c80028d1f164c598418f831e1f92170c23d05c117de29d85f6895b0de425641518316054231cc23d0d1d0f1602e83c48c0b03d4302460781a62c122fac4d7157d0b7616c863882bb01642fa415b8b0a0574015815b018a3cfc0ca800a8183030402f80650c0e030c2c182dd08ce1862049c5bb01251b162db87248cbf065c32f46718b6e393a1e7c3cf1091199612083148c8f13942be857b0996132413e83cf10921a8c250461584ba0a52307c5510b39024e17480928c1b00a400a81d68bef0af416182c70cd1176e29d84ce8bb316e42da45d78872111c22288628b8f1e543c884150f3917165e08c8a8aef15542a585511575118e5e08c29178204ec623435b89c20d6a215c56308fa1322203c4db11d90d96475835b89c62492188c33b06722392183c53f064a121401741df8a8e38342ce41cb85fa) (ReplayFast.packedGroup 6 0x144a061cb1f121e2c7c3078cd5059211e466586210c4615441ed84550186167436486871179188e4d18965151e27740e4855104aa29d4136c47907ae173c341862d15f20fb41364621955627a44b8460f8b522c7c352860f0ca20b4c46d86211242188c44981c90486085c2d1859f085a146c3358e268c4724cc3118243175d24f616480291acd188e4d68623134118864d18965198a072412182168c1f11e44c1860f126625c44b28961127a0f6c5a186870d91183e12189b9144225040e482171686183c4ea421788f21b1c34286210d262be410b8acd09e925064bc89411341288623c89e993d22a7460889ac9373268c4ee8cc11b71260e5178a251442260c4dc8ad98aa20f6c22a8ad8998b2a3c3118aaa9983277416c8aaa9823072412a83db0c93155c3248c42938f173c34186f48d4b2c7c23c869b138e1a9421c89648d4b2c7c23c869b138e33b421c81c9151e277462185570d49271e53a899514da271c60883db1973155c12a86489823255462589c6979b02247984b958542199a5c6c25517192cbe0e4889c963f10dc21f88fe8d0f09542ab868695c705140ba4ad984aa2c7c3444acd81160cc41cb83b893af15442a989d695271144229881094c711e427b4a57887e10dc53b4a559886294e59786f4949b095451ec1c9179a1bd22b9c2430a2e15cc18149ed89c2239a47bcacd04d51fd672a85fe8e9316dc33883d30e911f961e6884f1e7d1ede4ac87a78392333a3beca4f103e25ac3bdc10703920d5a3b9c5591cad1dae2c28d651c6200a401683df03811da60ba84c302ed19a624e805303a1194e2c286688c8f13ac36245738ba6194a2b2c47d0c8d134e12188d48973090c46c441b872e0cc41db407b80f6030e06181c3887e10dc4c940c3932a10e44d1407b818615cc0e180c300f616dc2f28441087e23ca151c24312a501ee25c82a3083601ec2d4436b92a6304450b42a3854616a2183cb6109390a8e18684fd0972070c151834506d50a8e2838437087e349451d8a79142e1374121824b1bb901ee061855b172a11f416484fd0bca0c34151849f093a0f540aa83431cb60c1c0d9807b0995106e061855b08fa0b242a1858504ba34fc269841b02ae1da42b2858f0afa19441ef827d0652133a3b4c47d1a7e156c191858f19811d9e089874f84fa0aea269c2c904ba09cc23e84fd061a12741a184d2897316a406185e50aea13940e18507087e092c21b8d250972285a37dc029005a0f7a25cc2431b950d261a484a08387070c06185b709711a6e17786508387030c0e185bf09731794480844511ed070e0e185a8883709742ae8d65005a106a0e1c0c309721a6c0e142a389fa0b24662834b07aa0a8a34dc4390bca1df4186877b0df60a8a25cc0c3097215ce2df85e50b5112e625c85a88acb025c1a083de8973030c16484fd061a17940428901087225943bd8a250486159437d849d093e0d0c0e284b90ae6396415d89dd05a61a6a2b9c085061a1dec2b284fd0bca1bec24e8345149a15cc20b881a8df72594512824309ca15d412585071b9515ce042830d0ef615944b28a25048617942b984fd02ae34fc24e834307bd15ce27285730496141c6ed46eb8d3e1a7434986c30b3a168c28c8ad889f31a7c34e86930d8613e456b8e268d13154c2ce40c3818616a2258c6b90d1212c2371c47d09411ab616486ac8b53298c2d446ad9c3a05540ab86ac8dbb005c016834e8d5b1bc408985610df516a652b8441086e29522d3c54308fa2b8a2d2ca33088228f22b2c48108fe396a151c2c9054613f424e849f068638fc72d44b580021d9a207c54908f61b8c290436b893a129424081d0861b13f40508772860f3c1c0e8826305750a8e29d84811ac90a4621f840e838723fc21b89008187179427e85430b0a030c1a1834506960a441518e2107aa0c3472c8e5b06d600a40e1830709e10f56041808907750a8e061834505460c363b0843f0ed10a8e18682c90e9e179414885bb01860d2c1a18e5b08361584151436b8592396472d82bb0b52106a186c29101860d14186811900021b72186c2c906860d2c3a785e5068a396c20d855f0b4e16a42d2836b1cba05540bd809d15260f54063429181860c341484499810a006c72e440f88722aa2186c34b05920c342078d6502ae0442207c26502210c361a586ac852313f4061834b0592103c25c84990522179425a830d057614ec13181d1093d12d6164817515ba0d1421182a5096912e60e18200896b0b241a2817b0bc6171470287b709c61e9a207c2c90e9e1264148845f01860d2c1a283430bca103c186817502f6055404e8a930ed614c42b284b509720aec1ea86eb04011dae24984d309e1103e0618499081d134e20d8e5b003a0f7c269441b80520f7c727440f868a0a9424982c90e9e117c211834b068605d4708817b02aa055c56e809d1526178c2e2841b09a612d425c83d5081e1bae00f80c689a7150c7278dfd1c52018c032850b09a5106e2b28e4f081f396c3b586dd1c6a1baa152c2a5081e106c406805514e10a961528cb90fe9170e21b8a7c893313f414880c3068a30cc378815502ae044c37d8563040213c40e142a594da2a142048a3c8523170c2f24273810a00946b240c38bca13f406185bb05220efc3f280a1003a126408882a504e51fd652983ff15351f962f284fd0592)) (q (ReplayFast.packedGroup 6 0x26aa0efc4df03be26644ac8a8b039236da0efc48703be2572243c47909be077c343899c85231a0421c8a19090e251a034c213052201a42b486838872269c57f896a8ad3137c23c84390ad224c42b786b30d0a2e0c1f181c3148e24ea2b4c47909be090c343843909be15a44cf406989be1a0c4cc895903922b0428f80688d0711e43418953125e268c0e18a4712711a0e23c84df04861a0c343c1c900d11a0e4c885698a962bd42b442918426137c3418439130228a414889488d07137c4bf8a19128e0a460e48290885b158c26541df89be2de435c85d30d661a4c23c81df0a2613d421682a28d0328b451484df1cc62de416986b311260aea27ccaf516f1121e50b8a1d08ae137c2a38b79117a144c199c20b1c8d098e26f856e8427084c131825d06660bc427c848586660bc423c8439152a0f5c24242f194e2256c54489cf14fa0f6c1784333935210e44cd426384c6288215cc1c9111909964bf8975133a0ccc497426380f616f4164825d04ca121c1318933145e0ae456e831303a61a0c34084390ef91a0e53789591332273440589ed0392046c6b085791ac5098e243826304ba194432bc681087228a455989e305b22ab2328ca19151625644cc89cd04863472131c07b0b7a0b2412e826504c614ec298865105ca0c4c18a81eb0cad194632886770d0210e4514896b149e0724121833909c2183c24846818872269a33bca19147e25644cc824309c21e9c31985d30a25121e03d825d04a628bc24386768b8710e42e14677914e22340e4826913da294a32bca2f0b7a19c43a48509049a02740bd8473022215e400c8e428ca316f42108aee8c4b07245288cb51379121e21c84790c4a257c49d8487129d18962e181c90c4a26f43ec8339020e260a312c65114aa138452245c388f2267c4bb8989090f0f5c2ab8e770e9511b64c8897f12ea090c1ed85570b9e1a74289444b88f228e460889ba86d7138412184570a250cce1218bb104db1134236421586d629fa109c9dd090e08542d1844b0666084c4f4826d087229c2136c4550872154423c899b0b3a1b1c36486930d0e298c66b89ce842701ec2e082c914fa25b454a855113520724136825513ca1bc417181f3062a298c12082128897112c2d1ca8909f310e4558444b8666242421c8217859228ac4b68a95048615444d481c9042e167c16982bb03e618945314333951a10e455a421580f6085466a8a2f06663bb4225843914de2734405855108aa0f6c08d83f70cea39543db89988897293c40f896b14f61dec4d34333945e0ccc22584390592115c27c84e10a2113e64dd8a390fe2154c22a83db023619dc344444b945e112c51785bd059213e419c874b09c2170c34181f30d860aec16985a3089a11c227cc9bd148a253c2a9898903922552225c953138a28ec2708a4d13250cce225843912ba29cc4e88a4307b60cca225c9e714a22a5c4b78a7f0aae13841eb89c71355085610a8439120e10e403d890b0592112c270851108af1bac21684f8889710e41648a2f141a28e44a5845504861bac4f68512866713842ab89c71339085648c821500f60ccc03d82c9145e112c19c874b09c2170c341868503e61b0c34f82bb0a260b4c2cf8551143e257a225ca0f148a253c2a882431c5a39344de433385920eac2348161089629ac50b8657054628bc51d84e10a261a7c37584f90d0a115c5c183330739085603d8a97156625bc53f8a2d07ae090c5178a5106721d2c34586810cde0fbc07f821489d3156c27449c788f2072412a89c689d316f421084e90af528be2de842108e5121e24389dd9442194e329843908762972329ca7d088a299a243c4870ca51a6e088817a8ca7194c21c89e90d36266a329ca7d152a0f5c5588479148e12144d4448780f624f416482730b0a15042ac876b137214fc197801f0042017c032848713ba12d625a84390ec10cbe16485410ab2194c1728585065e14fa178c4790c91055616482f102aa0af24eacd6b0af235da34dca7112b62a2452384790c92273a242c9e51972360a197c1550a821a6c164827300f616141978485144a121c00b835313a92896210877294430b2403d85850a062e124d1c3d91a45121603d81550592121472d80a113ea116c582817b00a2268a4fac5b908e127a61ec8d0c865f0c9419789a293bb10845e849d5934639bc79f49b982aa161429783df00420c9419689a38b720ee404e847108b6031a4d0c4df1c19236e2a388da932b278c652896a930707246148af88187030c4ae497987b227d24b2cd990919258612182170b3924fe4808439122519de33b83f6926f137c3bac77517d9224e0f9869314c501a6034848c8c93072412a86488c47152c2a689d2818725bc1ec8937038624fa03dc0c300f6224c3118a809127030c03d8a5680d319e403445c397e6298a148c8930add070e2a68cee8187070c06185c3052225846c58aa7087225942a58a8e92cb325c1f383e91aad25860e180c319da170a148c0c30521255612a826c8b872a0c5428955132a258453641c3887e030c2e184370386382c6928a6b12c3072423c84df1283152c70b493385921da246dc4df117b15a4449ce150de91a9620c8401102519ae0e4865184aa11e41eb86488187030c58f807b1502030c58f807b0c4710e4552462196a21a72061cb1f0186381a307c6850d3e) (q (ReplayFast.packedGroup 6 0x16402d82768bbf041c5d445238a4614644b245238c5e15aa257c1e903a10b7e19b85110d42122a156c523095d06c615681b105be3bd227ac5f9062a090446f4171957613d204cc0530d5902062de84210af5017618e83c300ba02040c385f31e0a05c475785df073a3bd40a48098902b021c04182290e1120461e1831d06c1202e17482a69007034c02b47fb82121dba159c25705651fe6111824c8fdb0dd46ff47e9826a04cc62847e784ae173a3ecc4c703d90b860c482e08f97170423847c190f621aa3bbc5010eed1d3627f874c8d37161434d411780b2045a2b2c55b0ac91ef612380c68f6f39042e147a788ba11c23ccc2eb018d0c1647b83048efb011c03946c185ae392a24cc2c9010a021c05e86c10931035e06b80a88c0318045098445142d1dee252849f08fe0d3a3b5c4c50a7d1d96166817a8b4b169421f8445146d1d862b184ce8e9b12040e6849e8e9705ec0bb80ef1dc91d261308e528aef00bc0ab8e5c88af15dc22b4287850e14fa300c439087628422d0cbc1188e2f1460b40ad8c0202b42d04743810a021c718461f9b76187c6d246ad81121ab2375c8cb088a2332334c5991de605da2fcc2d31c1d02b673a80ad041a17e20dbc53b036e19a2373c1951ca51b1e014887e8d8b03040bb817b010a1a6c0778af100a2002c356c321005d1a7634e8d19184204e467a469d8d3a30bc09e8d5a8d3b04cc09a8c4e8d3700b40148e531cfa0314345cf3f0015114e6ba8a9508a62aa2344c15302e91a1e2a98a0a860b0b5c182468193d2341453e46778ac60bc429f466b8532196e07c853e8caf242c21c891c85e3097c130802e85470a8c1784651814a0eea324ca9310361154409463d9046189622788188b87014408845a3914e1004454459d93e60b6c4da45698c7a1b22078c0f101e614fa27cc2a10af91216130829488db031c04d879888af1524550444b914a111445343ff8ad222e21d0ca691aa10bc61788a1a8547112c200844b08321fa2000c069000201ec139c3fb04cb17042394253849a0c52061c1c9168d0006034800107421ed42d1400180d200041fd827304ba030c12982a3087210041328a9685470b2415183ff08f2137c22b899d14e607244a043ff88f225fc50e8a150392151c26f8455091a3ac42ce42a3942e29fc15184df11bd030e034800107f609cc12e83ff08da030c21c895a88db01ec4468a2f0d390ffe000806907420fec139825d07fe10e406144578486115c55f444b942a10343f343ff81862a344cd8a1b14e207242a8845512c10e86034807b0b7a0fec239436b88722362197c6890d0e105c2018a4a85e3288c20187ec84e7085c03d42158776196c1d08e248003000410a806884cb151c26f83e715f5098e20a841f1005085610a825384a6100420c87c084a7254420687be842b094c10a847914de10344054215842a26444e181c91691094e2008419102a1f2c3eb84df149908562a5840d0f9207244154001800208542428262842b0854034800104a6195c4ac425388f209cc34e892f12ba254449c8ad912a508560008069042a195c10a827304a610e431283ff082e2042129c43913120ffc4cf421580f616f41fd8651042a094c298857b09aa28f4132421584e61944164821505e226744c2836b12fd0bc623c844b0d160f6c20586490fa909ce517807a800301a40008681000201ec0348a250d3a2232000c069000209cc21c84f884e70bc44cd400180f601a451280010cee1a6c40a83ff0ff1000603483fb00f61b1426a8a25065e00041398253147a170a000c74300021d343358764865f11e403483fb00f61b1426a8a250ec209cc1298a3d08da264a139c5590a820b24139832f0ed51a7634e87c107fe1ef234ec4170806253234dc41708062922345ca1506d629ca344ca71101a102c52046878ff60ffc40b468192b6258c20187c284e724f4164827300f614bc4dc876a89f329f454a840310410e361c9838d1c3d0cce1ba81428523263c21d89aa84c727bc5188abd05b225cc4d789ef1b7a28c210bc5b908e5084e23c84f483bf0f345e640c3842e2ad2034c0690386030c0ef82128387097434340c380f601a42e082c90666097412984790426098c0e18291018613e42a3897884c7170417283150482098c35c85d3157d0cce034807b0b82084c16486810d0e070c199843909f10cce34381c300f60a462e082c908720ccc65282911355070e23c81c31342030a0e1c1c30d111a1e49e807b0b820b2437882e3040239ac00b869a8387070c4ba868713a1070e2a68ca5133a137c0e186e68d13264c53f86878392236a340c07b00d21704109856705920b943568665854e0c4a27cc29112dd0cce4f3829189be398c27c82d30cc9070e27c8333117901a6109806904ba070c0efc2910d0210e40ef4681887226622b4c439088a27020e1c56900d209741298213038610e434041c38d0e10e423c893b09be15340e183e315f51a1e26f8a3c8d0311e44bb84df0a9a382457d86b307c61aa22b4c21300d209742b484790d02254c49789391346070a340c68103921a0e5ee88b88d0325d426f824315ea38222b4c97f128e32944da4291932a269a0efc959194a2732034c06904260b2414881df0d06137c16485690ade10e4359896f0d26398c56b8a628ad311e426f868709be090c27c84878872) (ReplayFast.packedGroup 6 0x181c17282c1061604c42988b5b0f09039e595805d822e017203fcbf500fd0176046805d0316053407382e5023d0536041808709fe063a08fc013004a13540e8808f172a1d02073c0e702621cb2073c05d011a009426a81eb017a021c0428b8902a2157c0e5408f8106021c127808f17ee082c5fe408f841a083c62b405d811a02240418079010e021426a81bb022e0a6c36787530f121d7c0f7811f16721d6c14782d5187631c46008c9318fa30ac0fc81f703f6033c1e1831d030e039c02e85c91d060e64301808f0299047e0438085057e047c2cb827e83df1d7c3a98087004a02143c281ef05c21d6c15f82c90e0610f43c042e1851e0b542548c608537023408b81bb017e135414d82e10eba04c4284867085c3009423e855b19e10a6e046802509aa0a6c2ac82e108fa33c2170c671017e142214dc08d022e0a6c1708131817e143c0988ca085c302fc28787870ea20b6464a429b817e142c4bd428f810e0214639882b187904c6254813084ff1a8c25541d985ae021c1218ac91b9a1e0c228877e837706bc13a41ad816a006c05e80bf03e211f426684cf0abe142a0c7c2c7045d062e05e827505e9054629885da823f021c04282c30bee349a046c08d022f02d40098e1e811b054408f808d03761cb439a84a90b3609c40418013010e009404284d50cce07b40eb8c5318be30d45fc8c6d035a083c08b8c6105c20a6c31c41178b3609fc2d78c25022e31aa0a8c08d0e5a054408f808d037613542548735017a00945eb82f903da1ce438a861318c1054608f808d0376004c0438025010a097416081d90e5a12a40a8873f0dfe07b46294151837612a4009802503b2023401281ed0e1a1c240e48c52823f023408f81ba826302fc286802503de31b208fc11f09521cb208fc02503de31a208bc085186a061c0448c67063a0f0c013801307e610d422c867d0cf63aac7a28361073a0dc41b983ab06a2318a046c0bd010e02140c58117011a14c42b181ca811b04c408f81170316129c0dd80bd0112021c04284d502a2132429d81cb04e2023465183f30e4102360418079010a063c6048cad011a31020c7c087010a16ac61b4151831602fc2854131831624f208fcc2d022e062c05f80bd004613540988563051e2eda08bc18b0e6a13542f0855b017e2d5c5db408d830e039c18e83c307e610d40c783c5073e19743308e8b1e8a17ec0a8814d073a047c0fc81fb011a023c08b45e1810a021c68f84d517ae178439c87150c270b5c38b45e1802600940eb8087010630046388c59041e02d41288814835f021c04285e08317062c0d787348c0f021c04282c7057d06be043808509aa199c0d7829f04ea178616282be835f13540d78666800706240b28002835f02d40418013010e009404281d704a208a41508d1f078e315437f87088317062c647818b0112321c0428c3909aa199c2d7886b0f01062e0dd873503160a7c1728274819b020c066860717f9033606780cd1889062e26a8087031606bc0428c370542129c138827d04fe133461385af0b57039c0c78c76835f13542db80b5002600940d784cd0b5e09441508c1b03ae0f1e398881503ee1c520d7c0251d25062e01285ab1d26021c0448c75010a30fc253807909aa319c266823b035e16bc651818b078e1a422d5c08901061eea127cbfb18aa084463741bb8e5206ec0428c3d010e31cc56d80b50c26253465085ab0b5e32442f082af0b2e1d6c33689b30ebe093c3a0824318fd2536309893d817e02f4233482b855e3242309c085187a022441545e1810a30f40438c730036009c0098c911cba0abc3ad41bb810602d40098087004a13540dd8bd703ae316c2f08251045117860418c03010e31cc10787088377156c2538087004a021426a81eb099e14ec2f081bb04e9178601281eb18ca004c49e808718e61784309821e8bc3021c63981af010a30f40418c03017a083c2f0863905562e1a394c72d09ae1ca2415c82b0f0124f60eb8c5a8d3313f45024267805a00ac133439b89fa12721cbc2cf12790cc62c1839a85bf0efc1dd8331072e1a6212cc4e105bd040612c810104d525262a1894881a7034c5d6412181c204824a5c54d1d72310a4a4c22103a5251e28f826890db22342a1886c9283150c2a084f2927b1ef418a448b9cee122a0d5c1ab03c708dc0f1487387660d522d6c5430b592146439810710a11926084883a8c7b192431e88269277158c14e432d865a3cfa335c29505320664335812a92730724291456589fe127a11cc5b70ce2159463c403b860208e401d48bd8b2e05da06bc04101ad224e3458321001505b60b68893117924ce27e84a482db05b445e48f783660a3c0f548cb8196015a33fc5070a120f4c2da45cd8b761e642da40d581aa05a40b18cd281ab33240b68d8880ff232c65d405b996e32cc6578cb1197632f402d867f02fe03541e185cd00fd236e67f81651a21232e68981651a0122f66688163198d224e0b48d84850b0a1449284d7125121fe4928d7911650a1626f84db124507c65ab80c6837b07c40f68285037921ee166817690d710d4646482b993e10d464d4823827620861f88796903f35241f98d388307060c6a6442f82b610ba40dc19b025d179e32585e68d4301140eb81d109fe1272317c5bd08e517ce23e84e5093d0c9e021811084ef0f2419380e280b3))))) (q (q (q (ReplayFast.packedGroup 6 0x196e0228e1f008a06cc02f80b50ca119662d381d68ca32d840eb46438c8607f2092c3f1024907f602281fc8c8710ac1c08b58831b0a0c35141898096075a0c1c183030e06040c68d868307060c0bf81891aa5060e0c18d4a8067015c0198035197d0cb619682c28c7f139c2154639810e388a310ca99156d148629088c31cd9184e787829c8c072cbc45a45fb8bf6180c3ee84010fad180e201841913b117ee3ea89c3081a273a265c5310a76132a053c3bb014e0eda2fbc501077d17d62fa80c6846b0f3411a45f5813e0d462cb83508bcf139c255418f810608a2073c0e7031e21d4081899c860f1d3418345af92fa16bc3e2410982122144082810313350426406879d02121f422f0c4df0a45176e68d87e91ab91726223883e8037067c00d45c58a76098418345af8b5e216c083878e8b5f042408187e08b5b071475b45ab8a7614c426582890b6515f62a6854713b510762298ab485c3107417041238276048a285c5850af90006244800080d3122403440ad9d1202b2019c03311951266013849888af159c22b44138b72104a1e8c5830a5614cc28384cf07a2142a2bbc2c90aed15f62c586c48933004c24c44578a8e115a197c263065d155631383ba8a5f13f41a283b684ff156c13f8b888a1f11f476784c884b7096c5a2450d95ea15aa282c0ff15c5133628089b2895313945eb448d94e6106440c44658c421442131c4650812098a232c465081a106451c44658fe210043f944638a8216fc3364459999a17d204ac5e70129110e0e486851caa251c24644359e1227e2209c55f08b614142d843f5868a24ca1e5c5550ce619641fa43118b760c4a106c311079623e2045c08b041a187a194c32906d10ff6014802d0dba1a641a943cb961e0c4419a88ea86230c4458743c78b8219b21e2c55f0b6901260bb804902e90f0e027804b02f10eae27b86430561050608181410fea1dba1cfc45315710e761ce84d709ba23aa1cec8ed09c2248a1ccc04500e50e0e48c847912290d2623e84e706910d86167817486a30efc1dd83211e7d0cb657682ba863b152c486405580aa0c7420c841d14d90c7602a8a9b00aa104c53842f585ea209440683fd102d0c160cb8e5285f709743a442f988c6171217ac2e10d4a201a170c4110e490b563fe87ff08222002168c52f0a7a0a5a160c5c1059a0c4a157c55d0557181414b429b80c6093a147c5010ca10a1e08785a084f30ecc6f04275859a0c52127c1b303c909261c184bb15be0db2092c1251c56204211dc4bf0ed507ee30e8113058507e613080f9050d07060e0820683e303dc32d41ef80be036c06341e5864a2ba20ecc3cb0659072e164817a83770b3c04d817a82db05b45a741af92160b5c46641ad9c1227aa0c7c0e7101d05ae0b5818f108e041c421418f82060414497416b8f7e1e3408487b882a334ec1d78cbe81c70f44071414d8a8607f2071c7d9098e00b4071412383020fc40914147809a150c1908872826315041548b12823f1e8c3d581090f15045e2a082a915a9043602685ac81cf1e7c3e98852819b10fc2218834817f274450182d5143902f64518cfd11b9023e166810e80ef036c03b408981b601d203fc0511e1501b63ab84450ea9000e00184e309b601fc5a08089088e11243b6806d0ec5022637b870115e61be422286fc80ff1d1c001407985520a5a036c08901060d141dc402386f634d2001c0030106008c0098085022205cc3e04003800602fc013873506d213a4071405b8a02386a00dc2570609001626a837900d9000e00187350036157413880e70a82001405a80890106008c009808509aa1c5c08b80cd04fa09e438686d7017a023c03c871505920234377810d0492067c08186f300b605ac67c4079800a1504073801b0aba045c26a80cd04fa09e405e808f0dae1c3438b82710112020c03c802300260214155811f059e1bbc086819f020601fc3798cf91962345468383c3028e032c254823b03c9047e5a082d0811f0b4c05f80b50026021c01284d50e861664128811f0e1207440988b89078e1cb4284808e82631c3438a82570dfe09a4316863f078e1aaa08fc0830026021c01284ff03ae08a205ec0bd0b2216dc3a182f8819b157405e86670afa0be42c880cc822f039c00d8085010e347c38a802300261c3408886d70e2e020c042811702e61bba08bc087010a067c0818cf91a120abc687401b8036039c150401b817a039c043808509aa199c17d801b0afa14c416180bd017e119c17d87170e221ce438a87230e420b54472401b89aa199c05f80bd003602d404180270026021c042858f0b2216f42858e5d08ca094411780b504a21c5c39c871503b21c22073c4d517ae09d400d80bd017e02d426a8bd703e2020c0118013010e02140d782e5039605442878b41021a1c3436b86ef0206307202ec54309fe1472001c003004a07b404180230026021408b81110e5a05cc02e86ee819b09743a1408f9b7e12a46da408d810e021412e82c080bb020c0428bdb173a01fa001c05d011a02d426a847d08561d84001825117ae1cd2001c117017e135428580030026009426a81d10956023c27e873b088a222a001c0830046021c04284ff045208bc16787350cce09f478d80cd0da6306460a8bf11826303c0018c0c80bb023426a81ad00ba2c6c02e8117010e021426a80e704ea) (ReplayFast.packedGroup 6 0x12ac23e849d00a6158c0e88e610c7d190e4858447108118fe0ae8e428c7b0de460f46398006135411a83650939188622f82f90c7a37c21c0c38100722e22252c3990efa129230ac56116fe044c14e460b8ac20bcc22e85b4886f10dc21f8a788bfb112452c45f5802a02a22e8c6211549012602480a910f5173632489008b8b10e422288f48b03357c45540ad80de02b2202c8fd080a24022bece210d3a18f2155c25d055515de6b78139191114e612e861505570aac0fd418984560624117452188ce11c2246c48d0802103440744cf89be13120ccc1990039132659a83d301250ff61fe8330853b16e412e82ef18360a7422e860502560b0c0148ac6898b240c21c89148983181414e439387a60e4a25fc903088e20f225ac2cf034912c62e08274833709740cd819703f60a7224bcae70539120e33f85b2861f33946f483af1bc5062e174818b061d11b63738e5308ba1762216c27510160c5a215ce5310f5100e3b780ff175501e612e82ef1c3a181403c40f7859e03da008c0110c710ff600885f4860f004418343f1802217121cbc01107f9079600881e48133004404c439380220e5a1c7c0110ced0d9600889b686ab00442e6433b80221ef2187c0110f310c06008857685eb004435642f180220bc2124c01108d908d60088b60843700447a141f18022217a063c011018d00be008802e83ab0cec3f741a5814a05da0d1c4cd000106860cf81030ba1063640f8cf6830f140471741158a02045208cc8e7087223a207bc501014a08c2060c0f71c6502de277866680cb019451a84391465019621d84451475018e34f851680c313c424f405f930e10044c2402189fa0efa00fc1e9085900760f8812a80231b5438d871f003e018402f801d0022100c088869c803f007c0c384b4803f2eec36a8119003e06340318061061601940d080210a523c32032c0b7003e09345c785250a8a14c40c6830f0616170439980c103aa2d2c10d872705761cbc38582350e2500860c680c1016e1d943fc81d4803f1c2c39984b500ca017c0108011003e0c040d282f507221c6c12481d706aa07f40d142f5860212d439981a5031a030417a854309fe14745c742f5860212d4399870f034a1c9c26a818d059613b417a8e0d0e6e16ec18a42f58ac60bd4389818d05d21cdc2a382350e5d0696008801f0e1e074438281a507f61c6c222871906ca1c9c26f893886cb13f41a28af309461cac296872f05ea14840fb8712834b019402f838f0726135449c8727068a069438d430184e2018402f801d00221b5408882a70b410bee2e082cd062d0bd60c6806300c20974171829c85c3040c035424f89b6093a146c685170506360c68733096a28bc5c7418d831a09862b382a8849f15242864249868a069211ac25709be01ac57d83ed0e3507f616780a50a0208ca0fac2cf09fe2e120d2c4450e31068e22386ec831b063436f818d08721b920d0c6ed088e1c6a0c6cbbb0231061e2108b8e830711dc2584181994e1fb4700414988aa11440a4887882ff14ec29885370a7a01f42674165903618a45cf415d890206cc24f413782f6165c1df4125824a05a40b28d16824b32fc0b18cd8823b04745aa41238246137c1b2412386b623c2090c20b19b503f61a9834f09fa12aa01cc039073103d617d832d1ca503ce16382ba81c3152c2be40c980aa0bd201ccb07007206cc06484b7097e1a82064c0e104920322070c6a3008a2c1c0d9863f03ad0326583803903661304350403987120114583838101e6017c0d980030d4603242b180f501c200e207ac5331cf21322070c6a3008a2c1c2b18003029a06cc02f824f01e211f40eb40c984c21942042c4010822243a01cc08501e6000c1c38381008a080c3518e1f029e09c4064817301ea048c01c80e1030603f40ae8133164a3a6c30581a30f2e04846fd83011bad04860d083f10602374207ecd8d1b42367466c8169026e2082070c37107020e1c079808501ea0114101814f0006048c01c80e102e6387c06486a30ac609c40a6805f1e020a247328581049e03f429c84c9024205fc6c68da11b3a367c0c3812482ff06040ae81331d36182c5928deb0f3a0b840d240398366353c6bd8d69198635640bf813f00720c046b98f011add048e0228e1f01761a8c2b1814d0366017c47b828d1126093c07c865881eb053c0b98d031a2e32fc0b280f519e6063469840f59a6e208c69e4085870e0e041b880f5010a33cc69e8d3707e21a8c68b8271024617f433188111a7604846a1408581e6000c022814d0366017c04281d7092e0d045b080fb0d462d9433b8b06834335cc1f88df682bf226c12188e0810b0e04022814d0366017c351815f05a6387c05d8b071126068425f808503ad068621581fc82bf1a8c13880f501e6000c1c3838106e20684090815f1ae637dc6fd8df901c20604092415f836607b425f84c5008a053402f82891cf214fc07d824e81eb03cc00181b3008a017c07a40f381e6057c6be40f581ea19420afc18d1bd900e60b1803903ea057a0d0c1b3034207b2090c235068a07f2079c6a301e60e1c1c08371008a06cc1388d411c0a380409b83f10242075c2fe83450cc620447018235085607b2042c341010a2d8407d86768343158c1c080450856190c26481a10a02120c1aa40f38d46196c5f280f304c206cc0228659160d)) (q (ReplayFast.packedGroup 6 0xfc6103823087c7178c247817a81d3058c07443d18ff61eaa199c7c9088a1f1a097c12f07f103a60748e08825f0ccc1f7412d825a1a24097419b85da066a0c5c2e5031508f6012823c878716e4305401f88fe007a1d0c58b0b1217ac11840418b160104021817a855f0a7c15743978b7a13e213fc4e504fd022e120808a847b005c1cb41b1847a06c2151c4fd093d028e051840108321f8a051c7e1081a27fa028c0a300a20efa070c0e10ace12342fd8b3105450e5619c83370ff90dfe23c8afb07c6173a1b0c1351b010d264e2843d10a90bc635c85d30a2d03261fd847301910b461218eee856f0b5c731425b888e215a110c2db04b507963b280ef10f5058e00184db02c6230400181630bae133c57983fe82c7058c26f856712062b0c0e787b082c7175c0f28163080a07962eb834915e611f4168854d000613542b382a701be08842b686bb0caa07940e286e30aca092c1b088a7111a134c3d582f1056e372409e838718f50d8622287a9039e22920f2cbdd131a07921a4c407086e073c211432b833a0bf2110caf3059a0bec11084ab06922b4c0bd887b01de0442110c74b06560884567431f89a62232168c2d1080e136c2e442d18bae0b4457984a485e322340d388d485a3137c25f407d8a7a14c403e84ca8583301c2e842ab82ae00ba0bfc52902fd0a965328a59087629da07ac0f513910a5614a85fd10dd0a56223844510c90a2615382c0800b00142568c9c844b271421d89be83cb1a0c45341cf8a9a09540838419169906de3b7868702661de20aec41f082a202207ac43913bd03c671285b081c70b3c5a5406588b6031a00fc3430735000e267801f00ca03c400182a50a86160c2b080e301ea02142dc8b4b059e1292042c4ff0a860d1419882250bed000e07880e3003e021417782f305d201942b08583099e150c2b3800308fa104c0ae81cf15e606da0e7c4d508fa13fc24e8003018e150c17c8289064a1b2c79f8a0682bb15842c180031cc2074417881b3055219aa078c405099e058c26784d502ba13fc23e849d01c6007c04280650ac2160c2a180030b4a0be41a1828905360e3c07880fb06c21f020aec40500ca038c0e881b30006133c36383651cc2007c2b084d502c6390a071c01f00ca135400c8053008a038c15284050b720e4435f847081c7007c04282f30006019417484cf039e1354029847d073616a420980c70496011402580dc810b019400f85610b06133c2a185670006135404282a501c603d427f874d07e207b414a8e2f055103d63638e6103a20f7c0dc40e3854a007c2b084d50032014c02284050bb21afc1c8408580ca007c2b08583099e150c2b3800308fa02142dc84130c160074071839501ea05740cc82a905260aac0dbc2490949066619d82cb062903d63638e6107be0e3a071c01f010a16e430584cf08fa019426a8017002a073c0298201093a0e6c07a859707861292042c4cf08fa019400f85610b06150c2b3800309aa0214213819905a20e5424e80e3055206dc3a6831f0b4e079407cc0f9052d0c7e267800309aa0fc42d241b783a206dc0f4829481c7135423e8003072a12742b085830a86132459a809306fe1d341658311074218e41f881f91276038c18f43a18a861b2c13d82f886ff1b1c0e881b706fd0e562b0858f09fe16d43638e6103a20bc41bfc1e90c250b4623e85610b06150c00184d515e60e6c17c834303d20e3c0e8802f01f20b440c382a88333133c23e801f09aa073c0298045093a165c71d8b7f072a06646e0432b8096013c0bd415d88260ff2032c065099e0a9426a815c80cb133c2a1847d000601941a4801f0b0613543718341071e12ac27e859707be388407d817509490c7e213846101720e3217cc47d17120c7c72142358b8238620ccc4e3111223bc0fb88c8803f133c26a801f054a10dc20384230832041c22b84d1038a05761fa84db120a111447d401f81be133c2be801f09fe1b1c730858902ba0f7c2d3415d899e09742be85d715e6071422586eb086a0e8200fc01f01bf037c47e840d0f55037e20084190f59007e2b1857d099e175c5ac80530a86000c1a082f109aa037c2b381990552007c1c08af30a3a185c1d3837f001609f45c4401f96b20d04029847d0ac6150c36381d102ba007c5c483d107be0caa0ccc0030bae133c5ac83410afa014c26a8563070211f42a18199046a143c1fd85dd071e03c407c82f90f5610043d6450f8ac615f426785d716b2014c0018199046a13541c084cf16b2133c1a0856301be135431f85870a1e185a31fc003099e11f42b18543071e03c407c86218b420a663d584390f5d06660018b590682014c178847d0ac6150c26a815d003e0a5414c83d10331175e27181188afb133c2b180df09aa12ac2c786e308e6143e2878470894b175c47984491069019626784d5095613f4271806481bf037c202430789fe0c1a21bc4db115d108e26d87b2880f136c482440589b610dc48f42a589c6101a042c0850809037e26780df02c72bcc2d440df899e135423e863f09fe127406f83430b49037e2b38423054a1354267863f09fe129430b847d0aca073c3a685630a8609c4001802f071e037c07880f901f6188415482ff08be15f46d18d8f1a8a35fc65481631611143e1e7850e86130c2434b463f8c7e133c27e85a589c6169231fc4cf09aa) (q (ReplayFast.packedGroup 6 0x14dc299852b0a6a13fc260834500b20612037c5330eee162c07784ff034a08c4055812904f21d64037809117d1069627f849b077e14cc3bb809f1c3e0612077cbab059e069407780a509fe0e120a2c2d7014a05143278e550c823b7458c82b2828b3bbc12081a503fa05142d642d59bea0b546b844c18a86128c2c4853e86af041c1ab41838a92060c26c436586ca0e6a0efc3d308e105ee5cb817a830303ec42783de80e3006403885830b0a07fc75f87071ce6077c00540718b0616142f180710176399c0c043438ace0d0c204436f859a150c2c185bb06dd06fe0df8edc897f11f4272855b0d46390a257c5431365103612e840d0845018e2218062890713fc2a18e2e81fb158c23e801f07360d2c72184af01f90a8e151840887e7058c46f43dd89062372193c4130786031a11dc01307e506f6150855d055105fe0de823b096e09ec0bf417782f605dc077832687030e045ac439f89ca1592160c39f00020f741608a9e895b13f43c844ab8b8227820dcc6fb03710f7616083dc893f223c12188d6867b005419e44979a2e313409a8d5887d315741f4437599c62ffc1ba8ce0891b34bc60b83751a59121e35e8b010b6112160018e0e8907090c44a447b8f42090c3d2445785a6002a092c1251b1a04945928d02814f150405340f981f214fa0aac15517c1029e2c185b700b5003600680a6855b11ec1564347963e24fa188c47904b10a5e165831084bf0d1c3d040298052097c14b4435803a392409542af84ba0b8c1578c328837163c2cb831685cf0b34173831287270bbc241434783921e8a0eac56105de14e2053ce85014d063e043818e831700040074155814a0b3c5d5843502ed028605083468003137c07284090002106c2808b33059a16ec0c581870a5205540528bab10f603bc37381d482ab16ec17281551ca20e4c2d9441b81ca000420d845688a705ec21ac0ef0b85106e20d800105ca0bac0728409059a093404e87451c89106e07282cd0ace114c00041d583160c142da400181ca10240ea8000870b170c1df4273870a2f820eacbab014a21ec07785c317c100060008e0d03aa10fc21a895c831714ac431406981da1da2000c0e5081201a413980e50ace00043e5845b08ba079404e818b051101a6072840900d209ce0528501042a1f2a034c27301ca1704166856700d20ebe15381008743121c4ce4395805a23421c4cedd0a0a0aca0eac1d513590126024841b1ca508661788966840b0bc449841d5927225c20ccc39503a905a62dc87a6808f387c020814f008a005c1d08043008e2c340b58585040a2db45b980190b120efc1d38b7515ee0ebc10c8b3f02d2219c0fb8858816b02d40cc438187120e0218dc58f063511860b085ae88af159c16685bb08ad088e0f282230469115e153831688a716ec332444f84aa095c45b4403888a100a220ce67062910de26f8894886b24e44ce426784ce213a215c2c916fd108e12e84c10579107e1548df2883b398c45a441b8bea0792024c2cd00910a4e2428f0f052507960f2842a883339042e1817a86230ba418842d19146220445082d11169104624b861c881b2c5c3a743fd835e2352179c4fd07f908be17980c68407053c101822e871b109c1c644098b8a10121a1c3430079101e4668439119d10164798403887623fa1ecc3d907ae21da200cd911ac604e462e40e581ca10f422388fe87ff090c44243fd864a128a1f9c0b500e10a5e2b082971e1e16d206ac0d511b632fa1aecba1177d0d4e40d85b4864b0c941ae430186a60c0461141d58fe207543fb42f585ea0eea1f0cc4707c2364a05fc0bf0b3a0b5c16c89b087d316f42bf43e186ea36521eecef9155d0f462a78464873f114c1cf841d089e2a8a1d2c1c1045106062c4800b11260602059c5830b0a02cc25843619a8e0d8465543538bb604f409c8cf682a3054469a433d80560d4a190cd9b193204e46bb431b833a11c2180c7e918610bf66e28dc306ea31ea0c0c3bf07490016002818085c337946028c8885ab0fcc6f3428f8d7a2c0463c41e18c52206c2ec41c79172046c47e41a789ca2d7a080c31706263a5c17e40e9928a10e44a140e5907210e441a40e18d0a1a4c5c1841b042502660fe8b6317c20a3c0da808700a60c8404c83011735017e02f841508122642033c2f1125d01662f18759046500fe0cb8e84807b13f40f08932801f003c3da80e8801f03a42b385fb0a9a058c2b586b31caa03a400783e90ede168a007c7ab001e03a40b1803f083210344a8854d0ad61aec32a86b31caa00f42d1403f81d2106446a403d8ede04fc0d3400f80ce03a40b180e10b4615342b586b31caa09544a5876f038a003c36c84ff07a2159c2e387950bce0f84003879a801f15342b586b31caa1dbc4a5803d0d6218c412a80590d2611e427d8afb038e00fc22386a90202112421e831b0b96003c1ee864b08120cf2070c06701d2058c20684190a9a2644434825505c1019e07485a302c603a41fe854d0ad61acc72a876f02c2095462186b10c62016401f80670a860b5416784ff01c1019e1f48808807f00f42b586b30d2611e427d8afb038e1aa4072831b00ce00fa16ac2d50f9210443e642d58a9a15ac3598e550ace1dbc20182d507d2110440340e186621b0c07043fd81d2106420688fc81d303a445c843911750fd64168447114d) (ReplayFast.packedGroup 6 0x10241a584fd022607a412e82ab1aca16441a3800d08e100e624484bb03d225042b18c8b04ba16143638b3d1dfe00e414d81d1091a00c40258375012a070423d4095819e320c642831907da0ec40b78095067d070609e83e082bf2cf40e041138b0a09742d382ef03c1032e2b18c8b02be092c44d811305a6158c64584d50195044e2798ba704ba169c2b18ba508fa03e412e811303f6384c19641e182260b0a0e0cba70d8e00e414d82fc8343116c10d41158b3604520cac195032e2e7a0cdc57905c105fe0e086fb040d02b608a891503b224740f0817f0f5e245c0cd808506e2247414781d903c2137446c890d08160d7c0d0824b083602b20d0c8ab0b6e160c07183931072233c08181a11dba0b4c3168b9f089a0f2a056c0ad1ba9066e48e81d903c200a416982ef0f5e22ac48e88d911fe233c12b85df0336193c20d830283c324742ac8773072e13943d7890d010a0fec45581e11175076645587af03b2045448a41d9923a108c042837103d608c40ec88ba846302141fd890d03c309542ab811b11fe0f5c2ef867507f20d7c48b41d9853e0ba40144115822a23fa0cdc5c5014e039208ac115033608c448e419b810a13840cd82ff0836021419c84e10c1e1604248419b9326018c4a94115822a236447f82991156108c1fd80850b020d5a08ac8d911fe247414b82991176021421f833909c21224489891d0846156404283710b06078408a834d13aa046c48640f7882e0d5a078c41307860762042c91d06de114c07b83471156160c2dc819b0232038c0788085038a0c740b1856b0d66395476c885d089227f2078c5b90a86160c05a84090a7614b423f852f0fca03c20cdc5b909fe12ba07bc91d05260dbc229819b11560d1c07b8079001d03de18e824f09be15ac35986411caa17840e2837f119e3b7407f80f701c90dfe48e85b9001e09fc48e84a5059e1b6c1e18248849f0a9453b844702aa21f20cdc19b1156246424188cf063a095c0b189150ad61ac41bf88fe8337066c11c855f0482093a0cdc23905ca181c2dd8e510b660f4c0b182410676066c311850c88a72474149891a86df2474149836f12351046579865286df24741b78293023202f420d840915e6093e127891686df24744558293123a1044072836f0811104648d89150b021782149c8ab02320a6447f8107087e244c2748411122e245422c85810463111422388f5014e20e20f6c231084500a62db85590b6a00a40f68292883712e4448426781020d1a116c2c91709083e13383a2825f177c31a85ff0cea19bc097408b8c3e022c1078da681431da408740438086053c16580890732106c1194043845a091c70f80431a620a64204850101420a72116c2cb062e106c11685bb1ce637ba05ac4ad0811024e2a986e880230f0c04982e9166a132416286f1002202d430a442b814a1d921e2c0ff01ed0ed62cb83b508a622f2161c25d16fe10ac16185910cbe0f1215ec00301be15ba0c0c5850a7e060415e440d8aba1032269c4ff012d13462de8470899f109421144cb891212fe2b380bc81832b74060449786ba125a254c29d04bd12865898b150b31121651784fd02150afe0878177829e05da060c2c51c62030415f422d829e08b4119446b8c1a3b92211c265068d0f362b085d880e301c4345427f88b611c211ec301053104d66aa8c49026a344200fc01f072907ae23e84e5095209fc25083cd047a07aa19bc29f0bb90a7603b8105020e20b20ccc6d906e20cdc19c819910c2040c4c541d98492076425b829c8823108432343818702179a1cec371073902d62e080b4873f11f41cf42f38a860bca14ec561053902d605c80b487df1394371417f89ca05fa13fc4e5097e007c13f8e6085570b243a182ab1ac90a5e14f8296872716dc2ac8392879b156c27282f909410d061a08b5883ef072423c81f71db218cc34684f687771d9c211432584821b42085c5e30efa0efa065c57311c100ce065810b00650c8e3e18935020e256a13dc77107dd01e62b082c700f108e62dd8b98846310841a341d9878631e4338845b05de09220bfc4130ab2020433385410b0611f411c81d901fa05fc37182f91c8209ec192417f8d8e39841ef836902fe390a0ecc23908fa104c2ac80810cce16e42bd85410b060e7c27f809710920be413e817f173e0c8c0ec823107750eae12e841086a711fc25142df913e220c0e488be8567180c493425f84be1ec20fec50103f904b63148352825324b409640d781ae05da07bc2cf014a04a407b427f89fe025c2f9827f00a63c72158c2d7090902f612581d305660b7c1d580bd079a24e4158824311450f3605e83ab05be0acc2918880817b0eac2c080bd079a090c1eec43911190f361e683ab05660b7c4548939111d0f3615982df0a9614321d5c3dd04960aa46e342df85662b0c00184df056b22fc3d881cf12050ace0af81d310fe092c158c2a91b4d08c62358226823b04741dc41ff96462c842cc41fd814a0b7a0e6c4d700c5069673086c707bd05e60fb82b10756191428c86cd0b3d04a60bc81f3056902b62bc8dd2815704f4308409183a6092c6d54077906a229c08187aa80df03bc07240598a6613fc02c801f0aca12741a2806f0bc60612037c58b00de01dc743406f80de3cfc1e681fe80df002c0568f010bb901662c2806f00b2073410340598b16)))) (q (q (ReplayFast.packedGroup 6 0x9c42a185950b1a164c141812b0c362e4400a860d03fe08fc71c8b7d15d6034405540c98086150412085430b2a16342c98ee901920a9c00182bd0d72174c078810f03fe2afc36c40f18a820a9c0018b6b0b2a03c43b4819301e72cec07c829881e31504153800316d6150c204860d02a6049c25a8b7d167603e412f40c9800e16542c68bbd0626000c0ce8471020901fe5a98541054e165409e80fb1616064c09380a08087010c064807f049a03c4087854102aa194a078c5430a82242414c8ac3020e2c72064c541053216542c6859316d62ef407c82a71676064c0938769021e04240ff40438a820a6403f8543019221fc063825100860a9c26480f3050a03c2079c07f0b1a15041b38cdd03be0e32021c5410a86149c29285950b1a2ef40218b5d06260a1456a80e906ce3cb407940c98a820a642c680c900ab0fec2398054819301fc2ca80c701923b7c3a580e48193150c2c6854116fa2dec142842706ce077c66e407f8a82150c2c680b90176036c06c80c90226091c07e807f053221fc5a98acb022f03ec09e861b161501fe2a085430b26001c20483bf022e0acc12f89f90d66395403f8ac3000621b4083876f05bd01fe2ca858d0b262bac5b5813d027207fc03f8b3a822f15045be8b71022b000c153411381b602e414c854105522d7408b813d01d2186c09841058b2a1634189819d1772150c2a082c081fb150c593833b03a503ee2a1813d02722c0c2358b2881d303a459640f98b2a16342c9813902662bac71b81fe81e716542c68593027a04e425081db165903c62838bee81d32b5409c8b5c81bf21fc58540d78b0a08b2067c2430d8102de08d8b430ad21a1a04ac2d70711021634a86c91902298a03ccd410c7a34da02ec8a700f2199c26a8421120604542a085b90532021447e83db00ba241c0ea8479117209542ab848b099a083202ec6670e3a104c2a085b9012a160c072805b01e223cc02e890702ca071c6b64085884202da03cc90305fe229c44681d30496090c0e48da6800f0d1c003845b13e9001e00380e5059e1b6c04683c3049200442b3807880cf0b3c19e834d0b862b12003c08d057a1ae42e980030022144c00383dd0835001e03380e5000e0b2415e80030b7200442c1893905e22354300843913c2035a003c0cf00ce0af43598e55000600442cd80df1dba095c0748007010a25ac4a9841507ca103c0068968800f004400182bd019e019c06f80e904ae10e44ac8007001a255a003c2bd0d661a4c001800708622da2074c2f106d6235206fc0e905e2235421c89f681af0af400180110432289a033c2bd000600440338439040a2602033c06711a9033e00884be819705b418782870f25028e214841e812b15840468559012a028c21c89a88147156404a8561014610e44f240a38ab2025405184391529028e12a85590abe24a434080950a8a166c21c8085156213741af82ac812b15644848561011b0044007408b83360012036c2e10231019630f808b0242337a02fc10f05320a74699405d8b06083a008c347002203942b386e100ba017c3e5845b067608e4124405f85d60a2202ec0e50dc2102402e805f05ca07943e5809d00c9017e2b380e500220a2202ec5bb05d63a5c13a401181ca13241748b35068e1b84258801107860cec20482cd1d2e09340f8809d1de20c12025c33b048e11741aa4039859a16ec216402f86662134082898a803f125c14c400d8096102401c80fd0ac6007c02e85670552159c006802e80bb01b4645404b8ac611f400f8543058e13fc001840901de0d1c198804b0c8617e404682c70b0a097429f81810c3a03cc1d580fb043a0a6c1de404b81de09742c285430a7e000c17980fb0f9e0b4c7078642803f012c00f847d057a1ae42e986b31caa000c20484fd080e3b640e284a3068e017c02e80950a2e236204ac43905e2235202ec04b081203bc1ee805c80bf395476e80ff0c820b3425587650766115c1c4405d8096102407788908097007c025805e80b3016402e405f919a20d421e82bd0d66395476e81031009012e2238439107100e601c805f08fa02d42738af3003e012c2c2825d034a169a036c25d05c60b141dd404b857a1acc72a81c51db201b4051804a80db3b644f9844513e1012e15e86b31caa071400186c704d23b9414c851b19f6071476c829904de118442d82cd01ae05d430283008073007c15e86b31caa11f405a81c51db22bcc01c808d00d900e606f84e70006158c27f8381075211f41a0804b0072150c1c783071c4207e400183a90ace0aa414c836100ba109a02fc03905fe098201ec3990efa128a00fc347012a00f400f84e700be0b4c001841c803f025423e85630006159c15180cb00be033c00f8e4304fa10a46f940cf807a0254065805f05a6000c7318290819700f404a82d300062bcc7078290812b112c01e82bd0d621b0c00183f501de0e8446f8bed048212c420d8455093d00f601e83cd089613f41ea8215064e02741fa403d85d216e42c1803d07ea038c440404b8eee102201ec0030b4615bc178897f0872260201cc4e70ac6099c01c8003082100e62738dec805f158c23e825d0b0a150c335400d8ac6322c12e8941097613cc1258119001a00e40af400d89e6102427e83d509e6032c204803d069612cc1a1858504ba158c4a0853f03d200bc07d80f905da) (q (ReplayFast.packedGroup 6 0xe7c1068299053a0d74688409b8842178c2c185bd01c6026c053834d084215642de816901be104c06340df823213bc243800481a73b6476e81c507890096012817e81a300940dc40cf804a10d205bc025074901f6012807c8167009411a401d804a0072056c025034502ae0128186814300941454099804a0ca2046c0250661021e012866880ff00944d94071804a1472033c025044d0156230885b020e212a024c04901ca0d1c012800f011a102427e83c7046a14d429585330a6e130428582790f960cac00540498316012408c815d00aa010421c899680ab001c03386b10c621acc72a805500fe01c44e481b711a901fe03386b10d861f6c5a187ea80e3001c03386b31caa2e3407a4055800e01c2024c11900aa0004008804900e327ac41481cf150d0126000815d0022019c3598e5500920d1c16685c102c613d2024c6d900921dbc12d406793f206b202dc025076a08d202bc4390081014620480250b820b2c28080370856016c05284b500a21a6c0eb83f080ab00044564049932e1dbc4e4404180aa236447f8445068e23d40128057084603941fd80870b7e010408c81d90b3601240d185e5134a277c53b8a91103a275c12a8c0b020e046c097876e8093012416685bf00ce040403f807080cf14040528067077d01fe012830b1d7a02cc184831b0a4101c62588e971e76119c3e54049859a16fc4f080ef016604041858f3b00e101060728057010e01fc02085bf01320abc14f82e7068e0b342df89e105f607940fa80488133245401280e500ae021c03f8041053e16fc17382af059a026418b8223068d010619b804100e502660e985810131012606c80488133015c03f829f1b59021e02b80ab068d01fe46c805580aa22aa031c4dd0231015603f80990412021c14c82ff00ae12240e483470b7a0284056810701ee09bc08c8633084219e402a80630aba02040e9841b049613546d483e7178502b604c81cd14f1028602b809903920a64274811901ee23fa02ac0551895018e244809903ce018a04cc34711220264050811900fe039448c838309c207f412c88f48143015c04c80a108420fa427480e5059e021c05682d305ae103446740ad8132028402b855d01021354274808707a2245a050c0a100ae02ae210862f00ad028601280570b7a039416780870b360bfc05080ab00b6068c2f882f707c60f02055c0a10232021c05582d913820c444f140ab8232021c05589d309c2154423240ab810e0a6405b8a6b088a2982050c0870532277c05b8a908133122403f40878132247203fc0a11122039404380ef00fd021e1a380a112ce021c15280e5059e015c2de8145006e2822050c3470132247448a80570b7a039448688ff0aa217142f280cf119d02661a3859b010f02b402bc91b00ae003c15e86b90ba6058c288408381de102203fc8f5088a23fa03dc001000607f420440579236004448e816301ca0b3402b834680d30904169809880b30b340b1807b00af170427a40558c5a1b0c13682dc809f0ce408c404589d615740404037804a133201ac059094900ce00c8e3880632d4431640258062150c2ca8593004a01140e987df036a080a012c02501fe00cc5da8541021200c42a0814f0eca0aa2012c0310b2a0afc2c980250b2a00d411980330a86150406f4035829e00c2019c0070066113401b804f0eea00d4073404f976a150408a4037963a043c01ac0310b2a05da019c3470b1a11c2018c055004a150c2a08069094e00cc01b8ad117262e04069821f1d1a1754018837106b613cc5d94031804a150c25e805716de00c401a860d02222c4201bc541006601a42538055004a150c2ca8593006e074c30682090312005c0d48ae101a62e2c11b81e31d8a3a3431585d5048a0bfc03f8057006a04440984033810608740da87df00a6013c018854303a608245708593077e150c57e8bc9163a08341b8816f0065020e0128bad006f2b8402a8b8b00d215045bb8037094e150c0d58e8d0baa200c03fc35b00fd01a62a1854109da0a145f14055804a150c2ca85410b26077403484ed050a2c5c041805516fa08ac43f88970306225202ac0250a8616542c981b300a9020e2a1820903a600945d98b7d04162e8a03fc5430a820dc4041406980d22f9c25b8be280d300945d684d5094e2b845f384c7179e0de408c839100d2014c0a64069804a034c2a185950a82164c5bb803706c62f640a38afd0466084421b887e80ab06240e94043872a0da2012c04300aa00942a185410112048c5754055804a01fc313859300d201542aa4069808600942a1834d00d1020e2798be280ff00944a080250232150403f8bd506ee10a45f5407f804a04642a0837d06f210a45e94069804a04642a0832f08522f2c1bd8bea80ab04341db4043928200960218013010e0094041868f1635010e2ca80e502ee039405580a100862b2c14c8b5300fe045a021c04301ca0a64204805500d2034407440558b1a150402a40e98a861312068c0c910da10e46af40c9914e10e4455406984e62eac5b38ae500d204e459b40a181420a62055c59512921d2a050c0a1015501a62ca860500d1028656a8b5d0b2a16342c980e9027a064c25080ed014102ae5ae85950b1a164c56a80e9027a186c2504043808602ac0b18bbc815703240218541054e000c5b580f30a820aa41858bc7054e) (ReplayFast.packedGroup 6 0x10a4302814f05321684405803f003a065c15381c3001e394c00a80a90a5e0044001800703ee041c006401f802e0b341f181750c0a007a01ac01d0b820b34129402f9ade04cc6cb402d86f20462015c417023100a637880c0804f320427b401989c20462000c001003100460008924801f0004191400d80022802003c0011165000e4958001963e039400780010ace0d1c0038003017a0a9416782bd0d621b0c0008501011a249c2a3859f00d20fca001c001000e0d1c007800300220b342e084f5124d001e1a3800f000e01042e082cd0022000c21c84f51215001e0418409001e001c0138499059209740068af3068a14bc186802b0d8e00a41b2402b89fa128c1a98481055500a613b804104ba161473081a503a23c1c24a8e4f057610e428382810142389416a88fc801b003c006856709e2003c00182630145009e00782bd0d761954168800f057a1acc72a8027038a3b6446388d307fe0fca013c00f068e0af401386b90ba6000c014851711c500a627e800f057a1ac400185670a8e00a44638ee711aa0f943f38475001a02d4030402984860fca013c2bd0d621b0c35986411caa000c443889d004e2212007c00f005200ac0168347059a00442b385c1075d00b6007802907ea00b4008844f006a00bc25240358232012427181c504d2252c31b8ee1118900be0088af30e7a058c012806a805b0004017402b801e159c0158347006a00b4009810f054e009458a402b8042003a014c02b007a0584014403d8056003c1a3858500261292016c001052900ae007800100560d1c016802f856a22b2016c2c50b0a12ac252402b801e0d1c000802b056a17042f284088057004402c88b48053003c008802b003a00a4490402b801e0044420802982c63832000c18b00ae001c01480010806297c01589fb14b60ac4252807b11a900ae0038a5f0a8e0af435a8001058e09740428a5a80530004280802b014a00a45d584b502ae0e12014c18b057a1acc000802b0052190472a80d3080d00ae000850103160af43598003008210f421c80e110e100a60c58003057a1acc45880010a020382000c4cb00020af435886c30d661a4c342800304e2004417f8029005611e437a86030a8e24dc531859f042606440d885cf08660102015c899005300a42658001057a000c3598443002222d2014c4cb00020af435886c317da113426587cb068d009e04a8bdf0b22113423783fb056d001621181190b2e162402d83e30009008e19a811880430d1c00ec08300a1006621c8908802f108421140138a0201c2002c5bd08e20dc400b8013000a1abc5cb801e802f0dc4787802b0099004e2bc837101161abc5cb8620801318bc21081190042002404580090042007431784d108b6117421080130d7a1abc304802d00322e5c0e883ef053208341ae81348013134422d845d0c5e108411d81ef0c5e10842f18013001215e41c5802300e6019400b8200804718bc00485790c5e10842f1801300e6123c6988015004605aa004c62f0842178c010801d09a2116c08c8013073200240138073091e005400c8029074605cc092816b02a22112004c62f08420022013c027005e0dcc6e78daf0422339a017cdd91b660844675402799d237441088db0804700a40b940218c5e1344210801d1c823c3c3db80b1003d007631784210d4e134422d845d018e007404e8021076a0852010c09d077204dc5cb8e24803b0074010862f0af2004c0e9810f1b5a12a469840218c5e043c268845b084204640108023079e009a011c10f004a008a010c0b100e6047400c8f3e803b13f4010801d0c5e13441e7810f084204642428027804a01e200ec62f021e1084249801d007a009a010c4fd0c5e134421081190026008404b8b550d7a022a014c559032a11b40e58158804b0a7408f40138c5e004c210839908420094147841307d6134c0098421004a0a3c2098042804b004c2c1855901a2108408c80410b7a019c01482cf021e022c012849b00f210e403b40298b06004c2de80670ab2034421081191696022c012c34d00a60cf428082f4803b15642c1816507860072009c025002602ec06c80290a020d4404640298c5e1084012801301b2036c05d80b900520a3c1f5862706d218241cf802b172e06ec210811902b200bc2bc80ca805f010401186d90332138419080d500bd00a631784210232009400980db0172022c72085c30256007a013c5791a620a1c08f4013804a004c21182508027009400985bd04fd004e21081190052004c013823b06d200bc1a7808a805f02ac12840298ab2031c0258ee8804b16f40148229004a11c422e81a0804b085c012802901b9009601482290ab2160c2de802f00fe0092017c42100e6006405d802900de0e8c247877d017206ec00a8159024a0f7c02085590b06165c27f80b700be08e470e82a11a6201741878107005d01be280810a80bb017446a405f88761e4a011cd410046307a026c6af011500a631784210232178c0c785590b0616f404d810f009a027c055816908e2116c014806f072e0c9c1ce80cf047900a62de857900be0c9c117802880bf1564096807c809b063c317809b0842178c2de816908e2116c02f804d069a390427f877b025615e403ec2870531017e08c808b0c120464045828f0b06156404c80a700be16ac03e405f8af2017a053c10f0a12))) (q (ReplayFast.packedGroup 5 0x4e2bc80008023000400884d501020062008c0090a221a7c221888d120e07f400f88f28017000400c84d70015003e00182a0801713a44e54009800a20d2003c2990006001c6448d97027a15dc69880ed0d6e3b9426180090c36377c6d68ce502c23ba401d8dc68013001c644810f1b2e04f46984007868e00040038421091e01cc03a8d31002a02e4095802e800f00046f583e9000e34c4496800f1add001e09f8d96800b229c0878299068e12940018001020623540cf80090b7a242c00d88cd006e092c18f8d0a80070d1c14c8001000e015c001800500120a7c01185bf121622e447e85530ede18cc31685d30d8618c411080110dd5001e0008003084600142bc800908d2015c003829f00460fec2df801313c213f4162800b0532071c48588b9119a05040b380928027000421180050af2001c009800103a6005c001805700460a644468903039200640008017084600142bc829f1a4224b424784008017000421180050af2001c5c284630166023c14c8001000a0a7c0118831105e210400582db0039001600280cd000a00840878d308043000c00285cd0045001601080010b7e0b3418b8e5f000200cc0028029069a0b342df83171e7639c4036817b06d100a600085bf059a0c5c00280331ce2106400081a700020b342df83171e7600cc01e4005800207b400284ce8047112c00084230b7e0fd416680330f4610941f180050af20a7c003812913c2016c01480230641001600082cd007200145c2403383da0002016c00100120d1a011c001114e0b342df804f004622b44f088a480530064456400b8002108c2bc857107f60a7c41a882f107620b412a80090102210441b855302360f5c2ef85ff0c7619d40a1822107f20fdc4188359005a1134014818c800f000421185850b06010401f842108be00d4087800b0c3210bc2f480070292039a005c001006a056c2958b5b0b12043c211803f0a662f5c1c3814f093a0efc057800b122239a474480eb008d002e000858b0b7e002c18a8033074d00d62c5817700022f5c01f858b025201042c184230842117c2df86190bda00d42f781330bd22e5c021800b15e2052a021c58b0b123cfc1d380c507923ca4043403f8002162c2c1858517ae061400085bf0112110403a403d86da01b201cc3e30bb900d601a8625104d00d622a84511025007e23c851102e21a7c1d6828c803b07cc0df40118b3e14541698324801f04ec6cb400180020102006c4770185001e02a8298800700942e0847101fe1d942e080030176036413a800700123b22003c0ff059a05d43b2800301b200e405d819708cd000e07f82cd02ea09943b28035003e) (q (ReplayFast.packedGroup 4 0x1c00080190042223400485e50809002600d88cd035e095c0bc8906800f000c0648107080a000c064810701fe2eac004400580060324083800e800300040b540038192000c02b801a8007015c0018023005a23f4466803b0aa20092001c347002e008c005801d000600140208008800b13fc00889028007097400e8003000a0b2400382d30606193c3268e550d261b0c135851f0a36009c48340058002001200cc00312060ae400c803c801700b44e185510052002c1a480410042007c27e8224803f0d244e480ad0a05002e1a48585004200dc01c89bf13922734005801e805300d44d8802580623b72011c02d0cad005e138800c800f0eec00340158046001a009c013000d00160028846801f00b4485400d801e001a000c007021e00fc0078025002e0a641a38009088e20b400a802f0052000426a883f001a20f200ac007041200541218009088e00ac69480131a56018c021883f08fa12941cd84fd05f20d2c0be8032808700ac1048447107a20b4075804f07b209ea00bc01b088e005a000c0450001010606b80008007000c18f403f800606f201ec003012100ee00183fc807307d40004035800602fa019c5f3000100be0408000805313a400040238aea0002010c5bd000100762ae80008037000c46a4017800620ca00ac0030495) (ReplayFast.packedGroup 0 0xd1c0008015002611ca000c299000600b40648107001a00740028347005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20669 : (runProg 6 (evenMask 217) (s20669,get4 s20669 0) p20669).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h55 h56 h64 h76 h80 h84 h87 h90 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s20669 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4857 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5549 u106 106),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z2245,Z6722,Z2245,Z2245⟩,⟨Z3443,(R (R Z7825 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1374,(R Z5768 u106 106),Z1374,Z1374⟩,⟨(R u121 Z2542 121),Z6837,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨Z446,(R (R (R Z5150 u20 20) u84 84) u106 106),Z446,Z446⟩,⟨Z1614,Z6092,Z1614,Z1614⟩,⟨(R u126 Z2818 126),Z7061,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4104⟩,⟨⟨(R u7 Z710 7),(R (R Z5344 u90 90) u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1848,Z6406,Z1848,Z1848⟩,⟨Z3121,Z7288,Z3121,Z3121⟩,(R Z4644 u109 109)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4881 u76 76) u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,(R Z5618 u107 107),Z1114,Z1114⟩,⟨Z2285,Z6744,Z2285,Z2285⟩,Z3528⟩,⟨⟨Z291,(R (R (R Z5074 u20 20) u84 84) u90 90),Z291,Z291⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5810 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2610,(R Z6868 u55 55),Z2610,Z2610⟩,Z3828⟩,⟨⟨Z517,(R (R Z5177 u20 20) u84 84),Z517,Z517⟩,⟨(R u65 Z1692 65),Z6162,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2947 57),Z7093,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4156 u20 20) u84 84) u107 107)⟩,⟨⟨Z774,(R (R Z5383 u90 90) u107 107),Z774,Z774⟩,⟨Z1898,Z6484,Z1898,Z1898⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7479 u40 40) u80 80) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4920 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R Z5670 u106 106),Z1182,Z1182⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6778 u55 55),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3591⟩,⟨⟨(R u71 Z327 71),(R (R Z5097 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1498,Z5958,Z1498,Z1498⟩,⟨Z2655,(R Z6900 u55 55),Z2655,Z2655⟩,Z3875⟩,⟨⟨(R Z569 u28 28),Z5222,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1741,Z6244,Z1741,Z1741⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7165 u40 40) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4248⟩,⟨⟨(R u65 Z854 65),(R Z5456 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,Z6580,Z1977,Z1977⟩,⟨(R u126 Z3306 126),(R (R Z7678 u40 40) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5002 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5717 u107 107) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6809,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3647⟩,⟨⟨(R u1 Z389 1),(R (R Z5125 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1579,(R (R Z6010 u40 40) u104 104),Z1579,Z1579⟩,⟨(R u56 Z2678 56),(R Z6993 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z652,(R Z5278 u107 107),Z652,Z652⟩,⟨Z1787,(R Z6316 u80 80),Z1787,Z1787⟩,⟨(R u121 Z3057 121),Z7211,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4474 u106 106)⟩,⟨⟨(R Z938 u20 20),(R Z5483 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2140,(R (R Z6680 u40 40) u104 104),Z2140,Z2140⟩,⟨Z3375,(R Z7738 u28 28),Z3375,Z3375⟩,(R (R Z4816 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4862 u76 76) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R Z5560 u109 109),Z1076,Z1076⟩,⟨Z2250,(R Z6730 u55 55),Z2250,Z2250⟩,Z3470⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5061 u20 20) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,(R (R Z5784 u106 106) u117 117),Z1378,Z1378⟩,⟨Z2560,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2560,Z2560⟩,Z3780⟩,⟨⟨Z459,(R (R (R Z5155 u20 20) u84 84) u106 106),Z459,Z459⟩,⟨Z1633,(R Z6112 u80 80),Z1633,Z1633⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7070 u80 80),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),(R (R Z5355 u90 90) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1860,Z6428,Z1860,Z1860⟩,⟨(R u126 Z3197 126),(R Z7299 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4893 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1123,(R (R Z5628 u109 109) u117 117),Z1123,Z1123⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z6754 u28 28),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,Z3546⟩,⟨⟨Z296,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z296,Z296⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5821 u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2623,Z6878,Z2623,Z2623⟩,Z3835⟩,⟨⟨(R Z540 u76 76),(R (R Z5185 u20 20) u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),Z6178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2953 121),Z7124,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4168 u20 20) u84 84)⟩,⟨⟨Z811,(R (R Z5395 u90 90) u109 109),Z811,Z811⟩,⟨(R (R Z1923 u109 109) u117 117),Z6500,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z3244,Z7518,Z3244,Z3244⟩,(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4929 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5676 u107 107) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6785 u80 80),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3610⟩,⟨⟨Z334,(R (R Z5103 u20 20) u84 84),Z334,Z334⟩,⟨(R u126 Z1536 126),(R Z5972 u80 80),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2660,Z6924,Z2660,Z2660⟩,Z3883⟩,⟨⟨Z609,(R Z5239 u109 109),Z609,Z609⟩,⟨Z1754,Z6260,Z1754,Z1754⟩,⟨(R u57 Z3020 57),Z7170,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨Z882,(R Z5467 u106 106),Z882,Z882⟩,⟨(R u71 Z2016 71),(R (R Z6610 u40 40) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3322,(R Z7693 u28 28),Z3322,Z3322⟩,(R (R (R Z4789 u76 76) u90 90) u106 106)⟩⟩,⟨⟨⟨Z156,(R (R Z5012 u106 106) u107 107),Z156,Z156⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5731 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2454,(R (R Z6813 u40 40) u104 104),Z2454,Z2454⟩,Z3670⟩,⟨⟨(R u1 Z401 1),(R (R (R Z5130 u20 20) u84 84) u109 109),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1586,Z6020,Z1586,Z1586⟩,⟨Z2700,(R (R Z7017 u40 40) u104 104),Z2700,Z2700⟩,(R Z4042 u76 76)⟩,⟨⟨Z657,(R Z5287 u109 109),Z657,Z657⟩,⟨(R Z1813 u107 107),(R Z6340 u80 80),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7243 u40 40) u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4486⟩,⟨⟨Z958,Z5493,Z958,Z958⟩,⟨(R u46 Z2149 46),(R (R (R Z6688 u40 40) u55 55) u104 104),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3382,(R (R (R Z7754 u28 28) u40 40) u104 104),Z3382,Z3382⟩,(R (R Z4829 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4868 u76 76) u107 107) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,(R Z5598 u106 106),Z1088,Z1088⟩,⟨Z2254,Z6735,Z2254,Z2254⟩,Z3498⟩,⟨⟨Z267,(R (R (R Z5065 u20 20) u84 84) u109 109),Z267,Z267⟩,⟨Z1386,(R (R Z5790 u107 107) u109 109),Z1386,Z1386⟩,⟨(R (R Z2586 u54 54) u58 58),Z6849,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1650,Z6126,Z1650,Z1650⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u54 54) u55 55) 56) u64 64),(R Z7074 u80 80),(R (R u56 (R (R (R Z2899 u40 40) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u54 54) u55 55) 56) u64 64)⟩,(R (R Z4132 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1867 u104 104),Z6442,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u126 Z3203 126),(R Z7409 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4907 u20 20) u84 84),Z35,Z35⟩,⟨Z1127,(R Z5648 u117 117),Z1127,Z1127⟩,⟨(R u46 Z2300 46),Z6762,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3566⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5833 u109 109) u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2635 u55 55),(R Z6886 u80 80),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3858⟩,⟨⟨(R Z545 u107 107),(R (R Z5200 u90 90) u109 109),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨(R u121 Z2957 121),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4176 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z828 1),(R Z5421 u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u46 Z1942 46),Z6524,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z3258,(R (R Z7547 u40 40) u104 104),Z3258,Z3258⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4950 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5686 u109 109),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2404,(R Z6791 u80 80),Z2404,Z2404⟩,Z3616⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1547 u90 90),Z5986,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2664,(R (R Z6936 u28 28) u80 80),Z2664,Z2664⟩,(R Z3974 u76 76)⟩,⟨⟨Z625,(R (R Z5268 u106 106) u107 107),Z625,Z625⟩,⟨Z1761,Z6284,Z1761,Z1761⟩,⟨(R u57 Z3030 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4352⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5472 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R (R Z6636 u40 40) u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3333,(R (R Z7713 u40 40) u104 104),Z3333,Z3333⟩,(R (R Z4797 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5017 u106 106) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1341,(R (R Z5759 u106 106) u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6820,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3715⟩,⟨⟨(R u65 Z421 65),(R (R Z5136 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1595,Z6032,Z1595,Z1595⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7043 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4058 u90 90)⟩,⟨⟨Z683,Z5297,Z683,Z683⟩,⟨Z1818,(R Z6362 u28 28),Z1818,Z1818⟩,⟨Z3107,(R (R Z7256 u28 28) u55 55),Z3107,Z3107⟩,(R Z4570 u106 106)⟩,⟨⟨(R (R Z968 u84 84) u87 87),Z5510,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2198,Z6713,Z2198,Z2198⟩,⟨Z3388,(R Z7763 u28 28),Z3388,Z3388⟩,(R (R Z4839 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4875 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5613 u106 106) u117 117),Z1105,Z1105⟩,⟨Z2258,Z6739,Z2258,Z2258⟩,Z3519⟩,⟨⟨Z271,(R (R (R Z5069 u20 20) u84 84) u117 117),Z271,Z271⟩,⟨Z1391,(R Z5796 u107 107),Z1391,Z1391⟩,⟨Z2598,Z6861,Z2598,Z2598⟩,Z3809⟩,⟨⟨Z499,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z499,Z499⟩,⟨(R u1 Z1663 1),Z6138,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2939 57),(R Z7078 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4146 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5378 u90 90) u106 106) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6460,Z1879,Z1879⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),(R (R Z5663 u106 106) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z6769 u28 28),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3572⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5092 u20 20) u84 84) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1485,Z5852,Z1485,Z1485⟩,⟨Z2647,(R Z6891 u28 28),Z2647,Z2647⟩,Z3862⟩,⟨⟨Z551,(R Z5212 u106 106),Z551,Z551⟩,⟨Z1726,Z6224,Z1726,Z1726⟩,⟨(R u121 Z2961 121),Z7156,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4188 u20 20) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5436,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6558 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3293 126),(R (R Z7613 u40 40) u104 104),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R (R Z4768 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4968,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5711 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2427,Z6797,Z2427,Z2427⟩,Z3641⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1560,Z5996,Z1560,Z1560⟩,⟨Z2668,(R (R (R Z6941 u40 40) u80 80) u104 104),Z2668,Z2668⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R Z647 u109 109),(R (R Z5273 u106 106) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1765,(R Z6304 u80 80),Z1765,Z1765⟩,⟨(R u121 Z3045 121),(R (R (R Z7197 u40 40) u80 80) u104 104),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4392 u109 109)⟩,⟨⟨(R Z915 u90 90),(R Z5479 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2089 57),(R (R Z6654 u40 40) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3353,(R (R Z7725 u40 40) u104 104),Z3353,Z3353⟩,(R (R Z4805 u76 76) u109 109)⟩⟩,⟨⟨⟨Z194,(R Z5022 u107 107),Z194,Z194⟩,⟨Z1368,(R (R Z5763 u106 106) u109 109),Z1368,Z1368⟩,⟨(R u57 Z2512 57),Z6827,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3742⟩,⟨⟨(R u65 Z428 65),(R (R Z5142 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1603 u87 87),Z6056,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z7053 u80 80),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,Z4080⟩,⟨⟨(R Z703 u110 110),(R Z5320 u90 90),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1828,(R (R Z6384 u40 40) u104 104),Z1828,Z1828⟩,⟨Z3117,(R (R Z7273 u40 40) u104 104),Z3117,Z3117⟩,(R Z4618 u107 107)⟩,⟨⟨Z1038,Z5520,Z1038,Z1038⟩,⟨Z2213,Z6718,Z2213,Z2213⟩,⟨Z3425,(R (R Z7782 u40 40) u104 104),Z3425,Z3425⟩,(R (R Z4845 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5550 u106 106),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨Z2246,Z6724,Z2246,Z2246⟩,⟨Z3446,(R (R Z7835 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5058 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1375,(R (R Z5770 u106 106) u117 117),Z1375,Z1375⟩,⟨(R u121 Z2547 121),(R Z6840 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3775⟩,⟨⟨Z452,(R (R (R Z5151 u20 20) u84 84) u106 106),Z452,Z452⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6102,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7063 u40 40) u104 104),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z4116⟩,⟨⟨(R u7 Z713 7),(R Z5345 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1854,Z6408,Z1854,Z1854⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7295 u80 80),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4660 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4882 u76 76) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,(R Z5623 u107 107),Z1118,Z1118⟩,⟨(R (R Z2289 u106 106) u107 107),Z6746,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3530⟩,⟨⟨Z292,(R (R (R Z5075 u20 20) u84 84) u90 90),Z292,Z292⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5816 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2611,Z6871,Z2611,Z2611⟩,Z3829⟩,⟨⟨Z518,(R (R Z5178 u20 20) u84 84),Z518,Z518⟩,⟨(R u65 Z1694 65),Z6164,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7102 u40 40) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4160 u20 20) u84 84) u109 109)⟩,⟨⟨Z779,(R (R Z5390 u90 90) u109 109),Z779,Z779⟩,⟨(R Z1920 u117 117),Z6486,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z7483 u80 80),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4921 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1197 56),(R Z5671 u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6780 u80 80),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3594⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1499,Z5960,Z1499,Z1499⟩,⟨Z2656,(R (R Z6912 u40 40) u104 104),Z2656,Z2656⟩,Z3880⟩,⟨⟨(R Z570 u28 28),(R Z5225 u106 106),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1744,Z6248,Z1744,Z1744⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7166 u40 40) u55 55) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4266 u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R Z5464 u106 106) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1990 7),(R (R Z6584 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3315 u120 120),(R Z7689 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5004 u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5725 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2450 u107 107) u109 109),Z6810,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,Z3651⟩,⟨⟨(R u1 Z392 1),(R (R Z5126 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1580,(R (R Z6012 u40 40) u104 104),Z1580,Z1580⟩,⟨(R u56 Z2683 56),(R Z6994 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z653,(R Z5283 u107 107),Z653,Z653⟩,⟨Z1788,(R Z6328 u80 80),Z1788,Z1788⟩,⟨(R u121 Z3059 121),Z7213,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4476 u106 106)⟩,⟨⟨(R Z940 u20 20),(R (R Z5484 u109 109) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 Z2141 46),(R (R Z6682 u40 40) u104 104),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3376,(R (R (R Z7743 u28 28) u40 40) u104 104),Z3376,Z3376⟩,(R (R Z4817 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5565 u109 109),Z1077,Z1077⟩,⟨Z2251,Z6731,Z2251,Z2251⟩,Z3471⟩,⟨⟨Z247,(R (R Z5062 u20 20) u84 84),Z247,Z247⟩,⟨Z1379,(R (R Z5785 u106 106) u117 117),Z1379,Z1379⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6844 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z462,(R (R (R Z5156 u20 20) u84 84) u106 106),Z462,Z462⟩,⟨Z1637,Z6114,Z1637,Z1637⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z7071 u80 80),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z720 7),(R (R Z5363 u90 90) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1864,(R (R Z6430 u40 40) u104 104),Z1864,Z1864⟩,⟨(R u126 Z3199 126),(R Z7300 u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4904 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1124,(R Z5630 u109 109),Z1124,Z1124⟩,⟨(R (R Z2294 u76 76) u106 106),Z6755,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,Z3547⟩,⟨⟨Z298,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z298,Z298⟩,⟨Z1447,(R Z5822 u109 109),Z1447,Z1447⟩,⟨Z2629,Z6879,Z2629,Z2629⟩,Z3837⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5188 u20 20) u84 84) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),Z6188,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2954 121),Z7126,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R Z5396 u90 90) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1924,Z6512,Z1924,Z1924⟩,⟨Z3245,Z7520,Z3245,Z3245⟩,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4938 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5678 u107 107),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u46 Z2370 46),(R Z6787 u80 80),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3613⟩,⟨⟨(R u7 Z335 7),(R (R Z5104 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1541 126),Z5974,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2661,Z6925,Z2661,Z2661⟩,Z3885⟩,⟨⟨Z620,(R Z5248 u106 106),Z620,Z620⟩,⟨Z1757,Z6268,Z1757,Z1757⟩,⟨(R u57 Z3021 57),(R Z7173 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4294 u90 90)⟩,⟨⟨(R Z887 u20 20),(R Z5468 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2018 71),Z6614,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R (R Z7696 u28 28) u55 55),Z3323,Z3323⟩,(R (R (R Z4790 u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5013 u106 106) u109 109),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5753 u106 106) u107 107) u109 109),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2486,Z6815,Z2486,Z2486⟩,Z3703⟩,⟨⟨(R u1 Z402 1),(R (R Z5132 u20 20) u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1589,Z6022,Z1589,Z1589⟩,⟨Z2706,(R (R Z7029 u40 40) u104 104),Z2706,Z2706⟩,(R Z4046 u76 76)⟩,⟨⟨(R u46 Z661 46),(R (R Z5288 u109 109) u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1815 u107 107),(R Z6342 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7249 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4506⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5498,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2151,Z6694,Z2151,Z2151⟩,⟨Z3384,(R (R (R Z7759 u28 28) u40 40) u104 104),Z3384,Z3384⟩,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4869 u76 76) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5600 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2255,Z6736,Z2255,Z2255⟩,Z3500⟩,⟨⟨Z268,(R (R Z5066 u20 20) u84 84),Z268,Z268⟩,⟨Z1388,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1388,Z1388⟩,⟨Z2589,Z6850,Z2589,Z2589⟩,Z3803⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1655 u80 80),(R Z6130 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R Z7075 u80 80),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64)⟩,(R (R Z4134 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5374 u90 90) u106 106) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1869 u104 104),Z6450,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z3204 126),(R (R Z7445 u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4908 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z5653 u106 106),Z1128,Z1128⟩,⟨Z2306,(R Z6764 u80 80),Z2306,Z2306⟩,Z3568⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5834 u109 109) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2643,Z6888,Z2643,Z2643⟩,Z3859⟩,⟨⟨Z547,(R Z5201 u90 90),Z547,Z547⟩,⟨Z1715,Z6212,Z1715,Z1715⟩,⟨(R u121 Z2958 121),(R (R Z7136 u28 28) u55 55),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5423 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z6526,Z1957,Z1957⟩,⟨Z3259,(R (R Z7559 u40 40) u104 104),Z3259,Z3259⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4951 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1235,Z5691,Z1235,Z1235⟩,⟨Z2407,Z6793,Z2407,Z2407⟩,Z3617⟩,⟨⟨(R u7 Z340 7),(R (R Z5114 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1553,Z5988,Z1553,Z1553⟩,⟨Z2665,(R Z6938 u80 80),Z2665,Z2665⟩,(R Z3976 u76 76)⟩,⟨⟨Z626,(R (R Z5269 u106 106) u109 109),Z626,Z626⟩,⟨(R Z1762 u106 106),(R Z6294 u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u57 Z3031 57),(R Z7193 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4364⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5473 u107 107) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2023 71),Z6638,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3335,Z7714,Z3335,Z3335⟩,(R (R Z4798 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5019 u106 106),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1358,(R (R Z5760 u106 106) u107 107),Z1358,Z1358⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),Z6822,(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3716⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1598,Z6040,Z1598,Z1598⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7048 u40 40) u104 104),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z4060 u90 90)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5308 u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1821,Z6372,Z1821,Z1821⟩,⟨Z3114,(R (R Z7260 u40 40) u104 104),Z3114,Z3114⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨Z1023,(R Z5511 u106 106),Z1023,Z1023⟩,⟨Z2207,Z6715,Z2207,Z2207⟩,⟨Z3390,(R Z7764 u28 28),Z3390,Z3390⟩,(R (R Z4840 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4876 u76 76) u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,(R Z5615 u106 106),Z1106,Z1106⟩,⟨Z2259,Z6740,Z2259,Z2259⟩,Z3522⟩,⟨⟨Z287,(R (R Z5071 u20 20) u84 84),Z287,Z287⟩,⟨Z1392,(R Z5800 u107 107),Z1392,Z1392⟩,⟨Z2602,Z6863,Z2602,Z2602⟩,Z3823⟩,⟨⟨Z503,(R (R (R Z5170 u20 20) u84 84) u109 109),Z503,Z503⟩,⟨(R u1 Z1668 1),Z6144,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2941 57),(R Z7080 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4150 u20 20) u84 84) u106 106)⟩,⟨⟨(R u71 Z749 71),(R (R Z5380 u90 90) u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1888,Z6468,Z1888,Z1888⟩,⟨Z3211,(R Z7466 u80 80),Z3211,Z3211⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4914 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1141 7),(R (R Z5664 u106 106) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6770,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3574⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5094 u20 20) u84 84) u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1495,Z5868,Z1495,Z1495⟩,⟨Z2649,Z6894,Z2649,Z2649⟩,Z3864⟩,⟨⟨Z553,(R Z5214 u109 109),Z553,Z553⟩,⟨Z1729,Z6226,Z1729,Z1729⟩,⟨(R u121 Z2962 121),(R (R Z7158 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4216 u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z5444 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6560 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 Z3294 126),(R Z7633 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4770 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4969 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1248 57),(R (R Z5713 u106 106) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2435,Z6799,Z2435,Z2435⟩,Z3642⟩,⟨⟨(R u71 Z366 71),(R (R Z5120 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1566,Z6002,Z1566,Z1566⟩,⟨(R u56 Z2671 56),(R Z6949 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R Z649 u109 109),(R Z5275 u106 106),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1770,(R Z6308 u80 80),Z1770,Z1770⟩,⟨(R u121 Z3046 121),(R Z7198 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4416⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5480 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R (R Z6656 u40 40) u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3355,(R Z7729 u55 55),Z3355,Z3355⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1369,(R (R (R Z5764 u106 106) u109 109) u117 117),Z1369,Z1369⟩,⟨(R u57 Z2518 57),(R Z6829 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3752⟩,⟨⟨(R u65 Z431 65),(R (R Z5143 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u87 87),Z6060,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7056,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4082 u106 106)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5326 u90 90),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1834,Z6386,Z1834,Z1834⟩,⟨Z3118,(R (R Z7283 u40 40) u104 104),Z3118,Z3118⟩,(R Z4622 u109 109)⟩,⟨⟨Z1041,(R Z5532 u106 106),Z1041,Z1041⟩,⟨Z2242,Z6719,Z2242,Z2242⟩,⟨Z3427,(R (R Z7787 u40 40) u104 104),Z3427,Z3427⟩,(R Z4847 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4860 u76 76) u106 106) u109 109),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1074 u117 117),(R (R Z5551 u107 107) u109 109),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2248,Z6725,Z2248,Z2248⟩,⟨Z3447,(R (R Z7844 u40 40) u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5059 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1376,(R Z5772 u106 106),Z1376,Z1376⟩,⟨(R u121 Z2548 121),(R Z6841 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3776⟩,⟨⟨Z453,(R (R (R Z5152 u20 20) u84 84) u106 106),Z453,Z453⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6104,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2868,(R Z7067 u55 55),Z2868,Z2868⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u7 Z714 7),(R (R Z5353 u90 90) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1858,Z6416,Z1858,Z1858⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7297 u28 28) u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4704⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4887 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1119,(R Z5625 u109 109),Z1119,Z1119⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6751,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,Z3534⟩,⟨⟨Z293,(R (R (R Z5077 u20 20) u84 84) u90 90),Z293,Z293⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5817 u109 109),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2612,(R (R Z6874 u40 40) u104 104),Z2612,Z2612⟩,Z3830⟩,⟨⟨Z519,(R (R Z5181 u20 20) u84 84),Z519,Z519⟩,⟨(R u65 Z1695 65),Z6172,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2949 121),(R (R Z7113 u40 40) u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z780,(R (R Z5391 u90 90) u109 109),Z780,Z780⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z6494 u28 28),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z3242,(R Z7502 u28 28),Z3242,Z3242⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4926,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1203 u20 20),(R (R Z5672 u107 107) u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z6782 u80 80),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3596⟩,⟨⟨(R u71 Z331 71),(R (R Z5101 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1530 126),Z5964,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2657,Z6920,Z2657,Z2657⟩,Z3881⟩,⟨⟨Z599,(R Z5227 u109 109),Z599,Z599⟩,⟨Z1750,Z6252,Z1750,Z1750⟩,⟨Z3018,Z7167,Z3018,Z3018⟩,(R (R Z4274 u90 90) u106 106)⟩,⟨⟨Z864,(R (R Z5465 u106 106) u109 109),Z864,Z864⟩,⟨(R u7 Z1992 7),Z6592,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3318,(R Z7690 u28 28),Z3318,Z3318⟩,(R (R Z4785 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5006,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1280 121),(R Z5726 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2452 u107 107),Z6811,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3661⟩,⟨⟨(R u1 Z396 1),(R (R Z5127 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1583,Z6014,Z1583,Z1583⟩,⟨Z2694,(R (R (R Z6996 u28 28) u40 40) u104 104),Z2694,Z2694⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z654,(R Z5285 u109 109),Z654,Z654⟩,⟨Z1791,(R (R (R Z6332 u40 40) u80 80) u104 104),Z1791,Z1791⟩,⟨(R Z3069 u107 107),(R (R Z7222 u40 40) u104 104),(R Z3069 u107 107),(R Z3069 u107 107)⟩,(R Z4478 u107 107)⟩,⟨⟨(R Z942 u20 20),(R Z5486 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u46 Z2143 46),(R (R Z6684 u40 40) u104 104),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3378,(R (R (R Z7749 u28 28) u40 40) u104 104),Z3378,Z3378⟩,(R (R Z4818 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4866 u76 76) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5588 u106 106),Z1079,Z1079⟩,⟨Z2252,Z6732,Z2252,Z2252⟩,Z3472⟩,⟨⟨Z262,(R (R (R Z5063 u20 20) u84 84) u106 106),Z262,Z262⟩,⟨Z1381,(R Z5788 u106 106),Z1381,Z1381⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6845 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3784⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1639,Z6116,Z1639,Z1639⟩,⟨(R (R Z2876 u87 87) u120 120),(R (R Z7072 u28 28) u80 80),(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨(R u7 Z722 7),(R (R Z5365 u90 90) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1865 u104 104),(R (R Z6432 u40 40) u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u126 Z3200 126),(R (R (R Z7302 u40 40) u80 80) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1125,(R Z5631 u109 109),Z1125,Z1125⟩,⟨(R u46 Z2297 46),(R (R Z6759 u40 40) u104 104),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3563⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5082 u20 20) u84 84) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1458,(R (R Z5824 u109 109) u117 117),Z1458,Z1458⟩,⟨Z2633,(R Z6882 u55 55),Z2633,Z2633⟩,Z3839⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5189 u20 20) u84 84) u117 117),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R Z6194 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2955 121),(R Z7129 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4172 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z5402 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u46 Z1929 46),(R (R Z6514 u40 40) u104 104),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3246,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3246,Z3246⟩,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4941 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z5680 u109 109),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2401,(R (R (R Z6788 u40 40) u80 80) u104 104),Z2401,Z2401⟩,Z3614⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u126 Z1542 126),Z5980,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2662,(R (R Z6927 u40 40) u104 104),Z2662,Z2662⟩,Z3886⟩,⟨⟨Z621,(R Z5249 u107 107),Z621,Z621⟩,⟨(R Z1759 u106 106),Z6272,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u57 Z3022 57),Z7179,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4322⟩,⟨⟨Z897,(R (R Z5469 u106 106) u117 117),Z897,Z897⟩,⟨(R u71 Z2019 71),Z6632,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,Z7702,Z3326,Z3326⟩,(R (R Z4792 u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5014 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5754 u106 106) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6817 u55 55),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3712⟩,⟨⟨(R u65 Z415 65),(R (R Z5133 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1591,Z6024,Z1591,Z1591⟩,⟨(R (R Z2714 u84 84) u120 120),Z7037,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5290 u109 109),Z663,Z663⟩,⟨(R Z1816 u107 107),Z6356,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7251 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4516 u106 106)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5502,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u46 Z2154 46),(R Z6708 u55 55),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3385,(R (R (R Z7761 u28 28) u40 40) u104 104),Z3385,Z3385⟩,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4872 u76 76) u107 107) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5608 u106 106) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2256,Z6737,Z2256,Z2256⟩,Z3501⟩,⟨⟨Z269,(R (R Z5067 u20 20) u84 84),Z269,Z269⟩,⟨Z1389,(R (R Z5794 u107 107) u109 109),Z1389,Z1389⟩,⟨Z2590,(R Z6855 u55 55),Z2590,Z2590⟩,Z3805⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5166 u20 20) u84 84) u109 109),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1656 u80 80),(R Z6132 u28 28),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R u56 (R (R (R Z2902 u40 40) u54 54) u55 55) 56) u64 64),(R Z7076 u80 80),(R (R u56 (R (R (R Z2902 u40 40) u54 54) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2902 u40 40) u54 54) u55 55) 56) u64 64)⟩,(R (R Z4136 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R (R Z5375 u90 90) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1870 u104 104),Z6452,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u126 Z3206 126),(R (R Z7446 u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4741 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1132 7),(R Z5655 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2310,Z6766,Z2310,Z2310⟩,Z3569⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5837 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2644,Z6889,Z2644,Z2644⟩,Z3860⟩,⟨⟨Z548,(R Z5206 u90 90),Z548,Z548⟩,⟨Z1723,(R (R Z6216 u40 40) u104 104),Z1723,Z1723⟩,⟨(R u121 Z2959 121),(R (R Z7147 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4184 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5433 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,(R (R (R Z6550 u28 28) u40 40) u104 104),Z1969,Z1969⟩,⟨Z3260,(R Z7577 u55 55),Z3260,Z3260⟩,(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z4956 u106 106),Z88,Z88⟩,⟨(R u57 Z1239 57),(R (R Z5709 u106 106) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2413,Z6794,Z2413,Z2413⟩,Z3619⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1554,(R Z5990 u28 28),Z1554,Z1554⟩,⟨Z2666,(R Z6939 u80 80),Z2666,Z2666⟩,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨Z628,(R Z5270 u106 106),Z628,Z628⟩,⟨(R Z1763 u106 106),(R Z6296 u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 Z3032 57),(R Z7194 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4380⟩,⟨⟨(R Z913 u84 84),(R Z5474 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z2024 u104 104),Z6646,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3351,Z7716,Z3351,Z3351⟩,(R (R Z4803 u76 76) u106 106)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5020 u106 106),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1364 u28 28),(R (R Z5761 u106 106) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2507,Z6823,Z2507,Z2507⟩,Z3718⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1600 u87 87),(R Z6044 u80 80),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z7049,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,Z4064⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5317 u90 90) u106 106),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1822,Z6380,Z1822,Z1822⟩,⟨Z3115,(R (R Z7267 u40 40) u104 104),Z3115,Z3115⟩,(R Z4598 u107 107)⟩,⟨⟨Z1027,(R Z5512 u107 107),Z1027,Z1027⟩,⟨Z2210,(R Z6716 u80 80),Z2210,Z2210⟩,⟨Z3417,(R (R Z7767 u28 28) u55 55),Z3417,Z3417⟩,(R Z4842 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4877 u76 76) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5616 u106 106),Z1108,Z1108⟩,⟨Z2261,Z6741,Z2261,Z2261⟩,Z3524⟩,⟨⟨Z288,(R (R Z5072 u20 20) u84 84),Z288,Z288⟩,⟨Z1393,(R Z5801 u107 107),Z1393,Z1393⟩,⟨Z2607,(R (R Z6864 u40 40) u104 104),Z2607,Z2607⟩,Z3826⟩,⟨⟨Z514,(R (R (R Z5171 u20 20) u84 84) u109 109),Z514,Z514⟩,⟨(R u1 Z1672 1),(R (R Z6150 u40 40) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),(R (R Z7081 u55 55) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4152 u20 20) u84 84) u106 106)⟩,⟨⟨(R u71 Z751 71),(R (R Z5381 u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1893,Z6472,Z1893,Z1893⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z7469 u40 40) u80 80) u104 104),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4915 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),(R Z5665 u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6772,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3575⟩,⟨⟨(R u71 Z324 71),(R (R Z5095 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1496,(R Z5871 u117 117),Z1496,Z1496⟩,⟨Z2651,Z6895,Z2651,Z2651⟩,Z3866⟩,⟨⟨Z557,Z5215,Z557,Z557⟩,⟨Z1734,(R Z6236 u80 80),Z1734,Z1734⟩,⟨(R u121 Z2963 121),(R (R Z7163 u40 40) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z5446 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1975 u110 110),(R Z6562 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3302 126),(R Z7659 u55 55),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4971 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1274 121),(R Z5715 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2437,Z6804,Z2437,Z2437⟩,Z3644⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z5121 u20 20) u84 84),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1568,Z6004,Z1568,Z1568⟩,⟨(R u56 Z2672 56),(R Z6972 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z4002 u76 76)⟩,⟨⟨(R Z650 u109 109),(R Z5276 u106 106),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1771,(R (R Z6310 u28 28) u80 80),Z1771,Z1771⟩,⟨(R u121 Z3048 121),(R Z7200 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4452⟩,⟨⟨Z917,(R Z5481 u109 109),Z917,Z917⟩,⟨Z2105,Z6664,Z2105,Z2105⟩,⟨Z3372,(R Z7732 u55 55),Z3372,Z3372⟩,(R Z4811 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5030 u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1372,(R (R Z5766 u106 106) u109 109),Z1372,Z1372⟩,⟨(R u121 Z2535 121),Z6830,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3753⟩,⟨⟨Z436,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z436,Z436⟩,⟨(R Z1605 u87 87),(R (R Z6082 u40 40) u104 104),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨(R u126 Z2815 126),(R Z7058 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4084 u106 106)⟩,⟨⟨Z705,(R (R Z5330 u90 90) u106 106),Z705,Z705⟩,⟨Z1838,Z6394,Z1838,Z1838⟩,⟨Z3119,(R (R Z7285 u40 40) u104 104),Z3119,Z3119⟩,(R Z4624 u109 109)⟩,⟨⟨Z1044,(R Z5534 u109 109),Z1044,Z1044⟩,⟨Z2243,Z6720,Z2243,Z2243⟩,⟨Z3430,(R (R Z7798 u40 40) u104 104),Z3430,Z3430⟩,(R (R Z4849 u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4861 u76 76) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5559 u109 109),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2249,Z6729,Z2249,Z2249⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5060 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1377,(R Z5778 u106 106),Z1377,Z1377⟩,⟨(R Z2556 u117 117),(R Z6842 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3778⟩,⟨⟨Z456,(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),Z456,Z456⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6108,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),(R Z7069 u80 80),(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5354 u90 90) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1859,Z6424,Z1859,Z1859⟩,⟨(R u126 Z3195 126),(R Z7298 u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4708⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4888 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R Z5626 u109 109),Z1121,Z1121⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6752,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,Z3545⟩,⟨⟨Z294,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z294,Z294⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5819 u109 109) u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2613,(R (R Z6876 u40 40) u104 104),Z2613,Z2613⟩,Z3833⟩,⟨⟨Z531,(R (R Z5182 u20 20) u84 84),Z531,Z531⟩,⟨(R u65 Z1698 65),(R Z6176 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2951 121),(R (R Z7123 u40 40) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z783,(R (R (R Z5393 u90 90) u109 109) u117 117),Z783,Z783⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6496 u28 28),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3243,(R Z7512 u28 28),Z3243,Z3243⟩,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4927 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1222,(R Z5673 u107 107),Z1222,Z1222⟩,⟨(R u62 (R u46 Z2367 46) 62),(R (R Z6783 u28 28) u80 80),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3608⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5102 u20 20) u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u126 Z1535 126),Z5968,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2658,(R Z6922 u28 28),Z2658,Z2658⟩,Z3882⟩,⟨⟨Z602,(R Z5237 u106 106),Z602,Z602⟩,⟨Z1751,(R Z6256 u28 28),Z1751,Z1751⟩,⟨(R u57 Z3019 57),Z7168,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z873,(R Z5466 u106 106),Z873,Z873⟩,⟨(R u7 Z1995 7),Z6594,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R (R (R Z7692 u28 28) u40 40) u104 104),Z3319,Z3319⟩,(R (R Z4788 u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5008 u117 117),Z141,Z141⟩,⟨(R Z1282 u90 90),(R Z5730 u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2453 u107 107) u109 109),Z6812,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,Z3663⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5128 u20 20) u84 84) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,Z6016,Z1585,Z1585⟩,⟨Z2695,(R (R Z7011 u40 40) u104 104),Z2695,Z2695⟩,(R Z4030 u76 76)⟩,⟨⟨(R u46 Z656 46),(R Z5286 u109 109),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1797,(R Z6334 u80 80),Z1797,Z1797⟩,⟨Z3071,(R (R Z7233 u40 40) u104 104),Z3071,Z3071⟩,(R Z4482 u109 109)⟩,⟨⟨Z943,(R Z5487 u109 109),Z943,Z943⟩,⟨(R u46 Z2147 46),(R (R (R Z6686 u40 40) u55 55) u104 104),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3380,(R (R Z7753 u28 28) u55 55),Z3380,Z3380⟩,(R (R Z4828 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4867 u76 76) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5590 u109 109),Z1082,Z1082⟩,⟨Z2253,(R Z6733 u80 80),Z2253,Z2253⟩,Z3489⟩,⟨⟨Z265,(R (R (R Z5064 u20 20) u84 84) u107 107),Z265,Z265⟩,⟨Z1384,(R (R Z5789 u107 107) u109 109),Z1384,Z1384⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6847 u28 28) u55 55),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3789⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1643,Z6124,Z1643,Z1643⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z7073 u80 80),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z5372 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1866 u104 104),Z6440,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z3201 126),Z7392,(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4906 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,Z5637,Z1126,Z1126⟩,⟨(R u46 Z2299 46),Z6760,(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3564⟩,⟨⟨(R u7 Z311 7),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1461,(R Z5827 u109 109),Z1461,Z1461⟩,⟨(R Z2634 u55 55),Z6885,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3854⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5198 u90 90) u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),Z6200,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4174 u20 20) u84 84) u117 117)⟩,⟨⟨(R u1 Z823 1),(R (R Z5413 u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1931,(R (R Z6516 u40 40) u104 104),Z1931,Z1931⟩,⟨Z3257,(R (R Z7541 u40 40) u104 104),Z3257,Z3257⟩,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4946 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1232 u87 87) u120 120),(R (R Z5683 u109 109) u117 117),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2402,(R Z6789 u80 80),Z2402,Z2402⟩,Z3615⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1546 126),Z5984,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2663,(R Z6934 u80 80),Z2663,Z2663⟩,Z3966⟩,⟨⟨Z623,(R Z5250 u109 109),Z623,Z623⟩,⟨(R Z1760 u106 106),(R (R Z6276 u40 40) u104 104),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u57 Z3029 57),(R (R Z7183 u40 40) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4332 u106 106)⟩,⟨⟨Z909,(R Z5471 u106 106),Z909,Z909⟩,⟨(R u71 Z2021 71),(R (R Z6634 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3327,(R (R Z7707 u40 40) u104 104),Z3327,Z3327⟩,(R (R Z4793 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5015 u106 106),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5757 u106 106) u107 107) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2503 u80 80) u110 110),Z6818,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3713⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1592,(R Z6028 u55 55),Z1592,Z1592⟩,⟨(R (R Z2715 u84 84) u120 120),Z7041,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R (R Z4052 u20 20) u84 84)⟩,⟨⟨(R u46 Z670 46),(R Z5291 u109 109),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1817 u107 107),Z6358,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z7252 u28 28) u40 40) u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4556 u106 106) u107 107)⟩,⟨⟨(R Z967 u84 84),(R Z5504 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2160 u58 58),(R Z6710 u55 55),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3386,(R (R (R (R Z7762 u28 28) u40 40) u55 55) u104 104),Z3386,Z3386⟩,(R Z4838 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4874 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5609 u106 106) u109 109),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2257,(R Z6738 u28 28),Z2257,Z2257⟩,Z3505⟩,⟨⟨Z270,(R (R Z5068 u20 20) u84 84),Z270,Z270⟩,⟨Z1390,(R (R Z5795 u107 107) u109 109),Z1390,Z1390⟩,⟨Z2596,(R (R Z6858 u40 40) u104 104),Z2596,Z2596⟩,Z3806⟩,⟨⟨Z496,(R (R (R Z5167 u20 20) u84 84) u109 109),Z496,Z496⟩,⟨(R Z1658 u80 80),Z6136,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R (R Z7077 u40 40) u80 80) u104 104),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u54 54) 56) u64 64)⟩,(R (R Z4140 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),(R (R Z5376 u90 90) u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1871,(R Z6456 u28 28),Z1871,Z1871⟩,⟨(R u126 Z3208 126),(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1135 7),Z5656,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6767,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3570⟩,⟨⟨(R u71 Z319 71),(R (R Z5088 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1481,Z5842,Z1481,Z1481⟩,⟨Z2646,Z6890,Z2646,Z2646⟩,Z3861⟩,⟨⟨Z550,(R Z5207 u90 90),Z550,Z550⟩,⟨Z1724,Z6218,Z1724,Z1724⟩,⟨(R u121 Z2960 121),(R (R Z7153 u40 40) u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4186 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),(R Z5435 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R (R Z6552 u28 28) u40 40) u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3291 126),(R (R Z7607 u40 40) u104 104),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4960,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5710 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2418,Z6795,Z2418,Z2418⟩,Z3620⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1557,(R Z5992 u28 28),Z1557,Z1557⟩,⟨(R u56 Z2667 56),(R Z6940 u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨Z631,(R Z5272 u106 106),Z631,Z631⟩,⟨(R Z1764 u106 106),(R Z6300 u80 80),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 Z3034 57),(R Z7195 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4384 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5475 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),(R Z6652 u55 55),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3352,(R (R Z7723 u40 40) u104 104),Z3352,Z3352⟩,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5021 u107 107) u109 109),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1365 u28 28),(R (R Z5762 u106 106) u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),Z6826,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩,⟨⟨(R u65 Z427 65),(R (R Z5141 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1601 u87 87),Z6048,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z7051,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,Z4076⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R (R Z5319 u90 90) u109 109),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1827,(R (R Z6382 u40 40) u104 104),Z1827,Z1827⟩,⟨Z3116,Z7270,Z3116,Z3116⟩,(R Z4614 u107 107)⟩,⟨⟨Z1032,(R Z5513 u109 109),Z1032,Z1032⟩,⟨Z2212,Z6717,Z2212,Z2212⟩,⟨Z3422,(R (R Z7777 u40 40) u104 104),Z3422,Z3422⟩,(R Z4843 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,(R (R Z5617 u107 107) u109 109),Z1113,Z1113⟩,⟨Z2262,(R (R Z6743 u40 40) u104 104),Z2262,Z2262⟩,Z3527⟩,⟨⟨Z289,(R (R (R Z5073 u20 20) u84 84) u90 90),Z289,Z289⟩,⟨Z1427,(R Z5806 u107 107),Z1427,Z1427⟩,⟨Z2608,Z6866,Z2608,Z2608⟩,Z3827⟩,⟨⟨Z515,(R (R Z5173 u20 20) u84 84),Z515,Z515⟩,⟨(R u65 Z1689 65),(R (R Z6152 u40 40) u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2946 57),(R (R Z7090 u40 40) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4154 u20 20) u84 84) u107 107)⟩,⟨⟨Z770,(R (R (R Z5382 u90 90) u107 107) u109 109),Z770,Z770⟩,⟨Z1897,(R (R Z6476 u40 40) u104 104),Z1897,Z1897⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z7474 u40 40) u80 80) u104 104),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4916 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1146 7),(R (R Z5668 u106 106) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6773,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3589⟩,⟨⟨(R u71 Z326 71),(R (R Z5096 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1497,Z5956,Z1497,Z1497⟩,⟨Z2652,(R (R Z6896 u40 40) u104 104),Z2652,Z2652⟩,Z3868⟩,⟨⟨Z559,Z5221,Z559,Z559⟩,⟨Z1737,Z6240,Z1737,Z1737⟩,⟨(R u121 Z2964 121),(R (R Z7164 u40 40) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4232⟩,⟨⟨(R u65 Z853 65),(R Z5454 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6576,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 Z3303 126),(R Z7672 u55 55),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4774 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4983 u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5716 u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6806,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,Z3645⟩,⟨⟨Z387,(R (R (R Z5123 u20 20) u84 84) u117 117),Z387,Z387⟩,⟨Z1574,Z6008,Z1574,Z1574⟩,⟨(R u56 Z2677 56),(R Z6982 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R Z651 u109 109),(R (R Z5277 u107 107) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1773,(R (R Z6312 u28 28) u80 80),Z1773,Z1773⟩,⟨(R u121 Z3055 121),(R (R Z7210 u40 40) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4464⟩,⟨⟨Z932,(R Z5482 u109 109),Z932,Z932⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R Z6672 u55 55),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨Z3373,(R (R (R Z7736 u28 28) u40 40) u104 104),Z3373,Z3373⟩,(R Z4815 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5032 u109 109) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1373,(R (R Z5767 u106 106) u109 109),Z1373,Z1373⟩,⟨(R u121 Z2541 121),Z6832,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨Z440,(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),Z440,Z440⟩,⟨Z1606,(R (R Z6084 u40 40) u104 104),Z1606,Z1606⟩,⟨(R u126 Z2816 126),Z7060,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u7 Z707 7),(R (R Z5342 u90 90) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1846,Z6404,Z1846,Z1846⟩,⟨Z3120,Z7287,Z3120,Z3120⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z1049,(R (R Z5542 u106 106) u107 107),Z1049,Z1049⟩,⟨Z2244,(R Z6721 u28 28),Z2244,Z2244⟩,⟨Z3433,(R (R Z7810 u40 40) u104 104),Z3433,Z3433⟩,(R Z4852 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20669 ok20669)
