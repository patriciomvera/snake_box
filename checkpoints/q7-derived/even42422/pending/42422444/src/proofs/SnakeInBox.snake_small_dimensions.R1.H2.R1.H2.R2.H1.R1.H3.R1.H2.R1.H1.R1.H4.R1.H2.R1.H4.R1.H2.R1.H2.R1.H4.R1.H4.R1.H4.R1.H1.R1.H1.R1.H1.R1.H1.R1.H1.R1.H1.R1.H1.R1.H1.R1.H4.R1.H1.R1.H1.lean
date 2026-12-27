import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27441 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026915282100977708) (lf 8191264187117543702566) (lf 155653)) (node (lf 125355869642884) (lf 123151745187880) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085556881) (lf 125351037157448) (lf 123709085556881) (lf 123709085556881)) (node (lf 1693419988264583256) (lf 16443277380) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 614411) (lf 737291) (lf 122059750096976) (lf 614411)) (node (lf 4228243499) (lf 9150422824656682041388) (lf 4228243499) (lf 4228243499)) (node (lf 16644833497) (lf 116556688998484) (lf 16644833497) (lf 16644833497)) (node (lf 3293455) (lf 96766150443016) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 8456142872) (lf 12013707411) (lf 12013707411)) (node (lf 1126002723126591642) (lf 5771952180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15504007363) (lf 15301853284) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 90169885884436) (lf 3391829) (lf 3391829))) (node (node (lf 10537312397) (lf 774704900767809564) (lf 10537312397) (lf 10537312397)) (node (lf 57730333745221) (lf 954865381355978810) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315693645) (lf 16845553686) (lf 7315693645) (lf 7315693645)) (node (lf 9059893259) (lf 7969732114849716273178) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 1597575) (lf 1138740) (lf 972878686393663536) (lf 1597575)) (node (lf 26940786647049) (lf 112157300195368) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132995624981) (lf 126452293746760) (lf 51132995624981) (lf 51132995624981)) (node (lf 1007723) (lf 1130525566756962392) (lf 1007723) (lf 1007723))) (node (node (lf 112711552966797) (lf 9060728938) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055115281) (lf 8265060173910305767468) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241869901) (lf 7114276950) (lf 6241869901) (lf 6241869901)) (node (lf 3440925) (lf 118756383326216) (lf 3440925) (lf 3440925))) (node (node (lf 83418980732527781374738436) (lf 6040387608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 175926223028272) (lf 116554273030196) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 1130484879457419272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3318163) (lf 7969876226739257507860) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 918820090991247388) (lf 12819095703) (lf 12819095703)) (node (lf 927853687049044106) (lf 1035930177333149754) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 958547) (lf 1130531060154433562) (lf 958547) (lf 958547)) (node (lf 116557561364504) (lf 7969741127546529169444) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 9463472261) (lf 6040387595) (lf 13154844740) (lf 9463472261)) (node (lf 783720904639398026) (lf 8456454184) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1098995421161226388) (lf 1117004865827684428) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 14093884496544902529118) (lf 6124994647185017716744) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1433735) (lf 10469212184) (lf 1433735) (lf 1433735)) (node (lf 3557187603) (lf 94565114232876) (lf 3557187603) (lf 3557187603)) (node (lf 69825364451407) (lf 8456585302) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309873) (lf 90169349013516) (lf 3309873) (lf 3309873))) (node (node (lf 13745439023113) (lf 1008922871206674456) (lf 13745439023113) (lf 13745439023113)) (node (lf 5570601027) (lf 737332) (lf 5570601027) (lf 5570601027)) (node (lf 1108013067185963174) (lf 1130534357481406472) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506539) (lf 90170020102166) (lf 3506539) (lf 3506539))) (node (node (lf 1335331) (lf 10469572636) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 116561118134336) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 16845684774) (lf 2056439) (lf 2056439)) (node (lf 85771235688476) (lf 972878685588357156) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 1368199) (lf 14228185172) (lf 127556100358206) (lf 1368199)) (node (lf 130303739125925) (lf 918828887084269612) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882073) (lf 1117004865827848268) (lf 66526426882073) (lf 66526426882073)) (node (lf 3514795) (lf 828752500516749320) (lf 3514795) (lf 3514795))) (node (node (lf 14026940557) (lf 1026915279751708696) (lf 14026940557) (lf 14026940557)) (node (lf 16644571321) (lf 9150611975841031946284) (lf 16644571321) (lf 16644571321)) (node (lf 17248821471) (lf 16643981402) (lf 17248821471) (lf 17248821471)) (node (lf 3522875) (lf 972878683977744396) (lf 3522875) (lf 3522875))) (node (node (lf 102815008792731) (lf 737304) (lf 102815008792731) (lf 102815008792731)) (node (lf 97926090784102505085681668) (lf 16643981364) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638249700) (lf 1130494775867523092) (lf 15638249700) (lf 15638249700)) (node (lf 3539321) (lf 1044936278686892054) (lf 3539321) (lf 3539321))) (node (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 7449747535) (lf 136352327729216) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 1130517867491098672) (lf 2007269) (lf 2007269)) (node (lf 123154631229480) (lf 7674638259462424887334) (lf 123154631229480) (lf 123154631229480))))) (node (node (node (node (lf 286739) (lf 11543863340) (lf 8781695105466144456742) (lf 286739)) (node (lf 88859811084653856798556166) (lf 102260621656104) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123159329751184) (lf 8456421448) (lf 123159329751184) (lf 123159329751184)) (node (lf 136905775456441) (lf 16846028880) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1663115) (lf 123154631311456) (lf 127557845188696) (lf 1663115)) (node (lf 11879702699) (lf 864785694911365164) (lf 11879702699) (lf 11879702699)) (node (lf 52233044189211) (lf 1008922873220038740) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162391) (lf 12349145096) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 1026922976333217816) (lf 14161207443) (lf 14161207443)) (node (lf 8523358271) (lf 7114129460) (lf 8523358271) (lf 8523358271)) (node (lf 57731139264581) (lf 15436071014) (lf 57731139264581) (lf 57731139264581)) (node (lf 3539285) (lf 7969741118750436147220) (lf 3539285) (lf 3539285))) (node (node (lf 4228112411) (lf 85767947091996) (lf 4228112411) (lf 4228112411)) (node (lf 48933703852041) (lf 1026922976333447226) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906676909) (lf 1130534358420930582) (lf 15906676909) (lf 15906676909)) (node (lf 9060024344) (lf 96767358402586) (lf 9060024344) (lf 9060024344)))) (node (node (node (lf 1335443) (lf 102263641817146) (lf 8191237171017337569328) (lf 1335443)) (node (lf 10920940888539839889416) (lf 116555346772008) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 51132995510293) (lf 16643981384) (lf 51132995510293) (lf 51132995510293)) (node (lf 1007725) (lf 76974940848136) (lf 1007725) (lf 1007725))) (node (node (lf 7527046286980976582794) (lf 16644137080) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11215908654132681310224) (lf 9150503889449974857772) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321693) (lf 1026943867054456918) (lf 6510321693) (lf 6510321693)) (node (lf 3227941) (lf 7674755336560062316552) (lf 3227941) (lf 3227941))) (node (node (lf 116558702747794) (lf 589848) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691389105) (lf 116555346772020) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 1130494775062216712) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 127553281785876) (lf 3514795) (lf 3514795))) (node (node (lf 15100797085) (lf 1008892084880834588) (lf 15100797085) (lf 15100797085)) (node (lf 113263322349706) (lf 12483280954) (lf 113263322349706) (lf 113263322349706)) (node (lf 974899) (lf 1130500274499485732) (lf 974899) (lf 974899)) (node (lf 9060433944) (lf 93469494558756) (lf 9060433944) (lf 9060433944)))) (node (node (node (lf 10000375941) (lf 125353386082376) (lf 13960151120) (lf 10000375941)) (node (lf 1417261) (lf 123153758814248) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151126) (lf 112157300310092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249018049) (lf 7674521149379438624776) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695919) (lf 105557411561496) (lf 1695919) (lf 1695919)) (node (lf 102266595197074) (lf 1008900880974168108) (lf 102266595197074) (lf 102266595197074)) (node (lf 123160269275294) (lf 1026943867054456922) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473717) (lf 7969741114352389636108) (lf 3473717) (lf 3473717))) (node (node (lf 1261021641035644936) (lf 14227767320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161633475) (lf 123152416636980) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 1130493675819008012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359091) (lf 6494001593950499291158) (lf 3359091) (lf 3359091))) (node (node (lf 3422904355) (lf 112160655638556) (lf 3422904355) (lf 3422904355)) (node (lf 130306155323589) (lf 1026926274868363328) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 1130500274902138922) (lf 2056419) (lf 2056419)) (node (lf 85771235803164) (lf 104464611000356) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 40133852274697) (lf 6040502283) (lf 122058944790596) (lf 40133852274697)) (node (lf 130303739076749) (lf 1008900880973856812) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526426865737) (lf 1117004866230616140) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211529) (lf 7969732104954111623176) (lf 3211529) (lf 3211529))) (node (node (lf 1450129) (lf 102258474123288) (lf 1450129) (lf 1450129)) (node (lf 1531963) (lf 1116987273641803820) (lf 1531963) (lf 1531963)) (node (lf 17248821457) (lf 126458870415456) (lf 17248821457) (lf 17248821457)) (node (lf 3440961) (lf 118756651761676) (lf 3440961) (lf 3440961))) (node (node (lf 837756402579759242) (lf 123152416636952) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125908377247941) (lf 7527136375461634375738) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076801099) (lf 138001058529300) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391869) (lf 7969876227838769135638) (lf 3391869) (lf 3391869))) (node (node (lf 55528357437477) (lf 126454307012636) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027448523) (lf 112156226453576) (lf 14027448523) (lf 14027448523)) (node (lf 8121147479) (lf 2007224) (lf 8121147479) (lf 8121147479)) (node (lf 837764092583575559) (lf 909828290939273254) (lf 837764092583575559) (lf 837764092583575559))))) (node (node (node (node (lf 1106053) (lf 9328721972) (lf 8560081977201117233194) (lf 1106053)) (node (lf 126455515504774) (lf 1116998268757737512) (lf 126455515504774) (lf 126455515504774)) (node (lf 6107603027) (lf 136347495645256) (lf 6107603027) (lf 6107603027)) (node (lf 136904835801273) (lf 16846274670) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 81000833945388945089052676) (lf 15301640203) (lf 8560226109981379395658) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 1008900880974020652) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 1117009263874359380) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 999900281473581064) (lf 3490073) (lf 3490073))) (node (node (lf 1220629) (lf 1026926274868150296) (lf 1220629) (lf 1220629)) (node (lf 106115691405471) (lf 954875276826345524) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076771388835266596) (lf 16644030584) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490135) (lf 855785094202769428) (lf 3490135) (lf 3490135))) (node (node (lf 6375858207) (lf 774704901304713244) (lf 6375858207) (lf 6375858207)) (node (lf 50032947060803) (lf 1026922976333479994) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826438324327) (lf 1130500273828397082) (lf 69826438324327) (lf 69826438324327)) (node (lf 9328558104) (lf 7674728324857902694426) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 872488965) (lf 102263641948218) (lf 127555160834096) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 704552) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726246480931749908) (lf 8265096220299510841420) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2105595) (lf 6124985639985762959368) (lf 2105595) (lf 2105595))) (node (node (lf 1187975) (lf 85765396856856) (lf 1187975) (lf 1187975)) (node (lf 105564995961004) (lf 8486457131592242069548) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826911) (lf 123153758814294) (lf 1826911) (lf 1826911)) (node (lf 3457321) (lf 8560226073697495678984) (lf 3457321) (lf 3457321))) (node (node (lf 5838675991) (lf 112156226453528) (lf 5838675991) (lf 5838675991)) (node (lf 141300197744817) (lf 123151745466420) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777123) (lf 1130507969201946632) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457381) (lf 6051225692985136201750) (lf 3457381) (lf 3457381))) (node (node (lf 15101075613) (lf 1116978477548339228) (lf 15101075613) (lf 15101075613)) (node (lf 44535388921869) (lf 105561572573248) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 1130514568150859812) (lf 811091) (lf 811091)) (node (lf 126453166161944) (lf 828759099465662500) (lf 126453166161944) (lf 126453166161944)))) (node (node (node (lf 13221666949) (lf 136347495497735) (lf 972888582535184458) (lf 13221666949)) (node (lf 59926403964965) (lf 125352782102568) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106603593) (lf 1008918473831350348) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195139) (lf 828747002958528520) (lf 3195139) (lf 3195139))) (node (node (lf 3288473613) (lf 7113867288) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 1116987273641672748) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53332690018385) (lf 125351439925338) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408183) (lf 7453250294686092181516) (lf 3408183) (lf 3408183))) (node (node (lf 1261056275853246472) (lf 123151745466392) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 42336097181763) (lf 125351439925300) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500754985) (lf 1130507969470382092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3539315) (lf 828759098526138390) (lf 3539315) (lf 3539315))) (node (node (lf 12013838499) (lf 8486457122796149047324) (lf 12013838499) (lf 12013838499)) (node (lf 1062963875027697860) (lf 123158187999296) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763)) (node (lf 1026906483658555403) (lf 118758262374436) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 79174032212100) (lf 1106006) (lf 8560199085085080240196) (lf 79174032212100)) (node (lf 1062944631225090188) (lf 94566456131628) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287234073) (lf 14227783764) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 5771788312) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957843482) (lf 1116987274044571692) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 136354475212896) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 6124994653782087483412) (lf 3342661) (lf 3342661))) (node (node (lf 15944730714125) (lf 15301640216) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276964839618) (lf 864793390150582330) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 109412288176133265261609034) (lf 1130517865612050452) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506557) (lf 122055857782806) (lf 3506557) (lf 3506557))) (node (node (lf 88255274378863047984037892) (lf 837764092583575592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16040714443) (lf 116554004594760) (lf 16040714443) (lf 16040714443)) (node (lf 1040503) (lf 138004682702958) (lf 1040503) (lf 1040503)) (node (lf 918828887084204043) (lf 104464745218086) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 1597573) (lf 9328836660) (lf 118758665027626) (lf 1597573)) (node (lf 57727112241189) (lf 7114129448) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 123153758814280) (lf 14295916691) (lf 14295916691)) (node (lf 9187586568371679461560) (lf 1130534361910591562) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 112710479126669) (lf 15436177510) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 94566456295468) (lf 16040452263) (lf 16040452263)) (node (lf 104576584816600607743361050) (lf 1117009264277127252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 7453367386077380771848) (lf 3277083) (lf 3277083))) (node (node (lf 46731190542357) (lf 105561572507672) (lf 46731190542357) (lf 46731190542357)) (node (lf 864796144299262110) (lf 13690830900) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 130307766132901) (lf 138001460928574) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440987) (lf 999900282278887444) (lf 3440987) (lf 3440987))) (node (node (lf 1826975) (lf 8264916049926136627228) (lf 1826975) (lf 1826975)) (node (lf 99739700883462732043010058) (lf 102263037837370) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407076245678) (lf 1130514567479771162) (lf 131407076245678) (lf 131407076245678)) (node (lf 112159246352408) (lf 6494001601647080685604) (lf 112159246352408) (lf 112159246352408)))) (node (node (node (lf 2483134469) (lf 105559156588555) (lf 8781623053369664536624) (lf 2483134469)) (node (lf 102816082665643) (lf 125351037190184) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 9150539935839179931724) (lf 117112149942421) (lf 117112149942421)) (node (lf 140754267570412) (lf 7969660047360073564168) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 1302667) (lf 85767678558232) (lf 1302667) (lf 1302667)) (node (lf 105564995944592) (lf 954857687458938924) (lf 105564995944592) (lf 105564995944592)) (node (lf 53332690001999) (lf 126450951569494) (lf 53332690001999) (lf 53332690001999)) (node (lf 3440941) (lf 81373255860236) (lf 3440941) (lf 3440941))) (node (node (lf 86871553228934) (lf 13690830872) (lf 86871553228934) (lf 86871553228934)) (node (lf 17248559289) (lf 136347495612468) (lf 17248559289) (lf 17248559289)) (node (lf 135805324288167) (lf 1130517864806744072) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359083) (lf 8191048005539336503318) (lf 3359083) (lf 3359083))) (node (node (lf 123158188507292) (lf 954848888547246108) (lf 123158188507292) (lf 123158188507292)) (node (lf 100344237589254090412032012) (lf 9150503900445091135552) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023669) (lf 1130500274633703462) (lf 2023669) (lf 2023669)) (node (lf 774704900767711243) (lf 855785095276511268) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 188423) (lf 112156226453515) (lf 1044953873154637912) (lf 188423)) (node (lf 11068532857727317475340) (lf 1032232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526963769431) (lf 1026932872340865100) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326211) (lf 7674539163777948139528) (lf 3326211) (lf 3326211))) (node (node (lf 5436219409) (lf 94562832187416) (lf 5436219409) (lf 5436219409)) (node (lf 1396180759832051734) (lf 123156845821996) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 1585320401323098192) (lf 15435874394) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391803) (lf 96766418878476) (lf 3391803) (lf 3391803))) (node (node (lf 85231410240267290920763402) (lf 8456421400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 15435874356) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731139051561) (lf 1130525561656688652) (lf 57731139051561) (lf 57731139051561)) (node (lf 3424633) (lf 909828289865531414) (lf 3424633) (lf 3424633))) (node (node (lf 15235080355) (lf 1026906483659030556) (lf 15235080355) (lf 15235080355)) (node (lf 1062963875027648652) (lf 126456722931776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 958565) (lf 138001058758704) (lf 958565) (lf 958565)) (node (lf 102263909990440) (lf 8781695104366632828964) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 9664798852) (lf 125351037190155) (lf 118760812511306) (lf 9664798852)) (node (lf 3288719399) (lf 837764094731173932) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930389) (lf 1035944469373599828) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 8560036922513145774088) (lf 3162383) (lf 3162383))) (node (node (lf 3422773267) (lf 126450682724376) (lf 3422773267) (lf 3422773267)) (node (lf 102816351084699) (lf 105560230330420) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181459491) (lf 15301689444) (lf 7181459491) (lf 7181459491)) (node (lf 3178833) (lf 8559982885914686996500) (lf 3178833) (lf 3178833))) (node (node (lf 10478164980977407000588) (lf 136347495776280) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276964839556) (lf 102263037689914) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1941613) (lf 1130500273559961622) (lf 1941613) (lf 1941613)) (node (lf 3408255) (lf 6272631660065350516762) (lf 3408255) (lf 3408255))) (node (node (lf 125355869642914) (lf 94566456066088) (lf 125355869642914) (lf 125355869642914)) (node (lf 44535523156041) (lf 1117009263874179144) (lf 44535523156041) (lf 44535523156041)) (node (lf 16645021926) (lf 1130517868430622782) (lf 16645021926) (lf 16645021926)) (node (lf 94563771711499) (lf 114360350015526) (lf 94563771711499) (lf 94563771711499)))))) (node (node (node (node (node (lf 286725) (lf 1026915279751708683) (lf 7969930279830390702118) (lf 286725)) (node (lf 1368103) (lf 426024) (lf 1368103) (lf 1368103)) (node (lf 123159329751244) (lf 7114244168) (lf 123159329751244) (lf 123159329751244)) (node (lf 1693419988130267224) (lf 16845930564) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1155211) (lf 1138778) (lf 127557308317776) (lf 1155211)) (node (lf 4228243495) (lf 837764097147093036) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 1008922871877861460) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326223) (lf 7969786148149640167432) (lf 3326223) (lf 3326223))) (node (node (lf 14161191059) (lf 864793387331960856) (lf 14161191059) (lf 14161191059)) (node (lf 1564735) (lf 6040387636) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 15435907174) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 7969732111551181389844) (lf 3424597) (lf 3424597))) (node (node (lf 86321998758028) (lf 85765396955164) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166948361) (lf 954865382698156090) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693613) (lf 1130514567211335702) (lf 7315693613) (lf 7315693613)) (node (lf 9060024331) (lf 7969741122048971030554) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1204363) (lf 102263910105146) (lf 1044936280431722544) (lf 1204363)) (node (lf 57727649128485) (lf 13690830888) (lf 57727649128485) (lf 57727649128485)) (node (lf 51133264076869) (lf 868424) (lf 51133264076869) (lf 51133264076869)) (node (lf 1007707) (lf 1130534362850115672) (lf 1007707) (lf 1007707))) (node (node (lf 6346382602072256233604) (lf 9329164394) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91880723694654925561987088) (lf 8412634126500250615852) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869853) (lf 737366) (lf 6241869853) (lf 6241869853)) (node (lf 3490077) (lf 122054918258696) (lf 3490077) (lf 3490077))) (node (node (lf 117108525670547) (lf 123151745351704) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475369022) (lf 1008922871206674484) (lf 21475369022) (lf 21475369022)) (node (lf 9003056068993060733092) (lf 1130485978969063432) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3408225) (lf 114359142055956) (lf 3408225) (lf 3408225))) (node (node (lf 14966579351) (lf 954848888547082268) (lf 14966579351) (lf 14966579351)) (node (lf 927853687049044106) (lf 12483117114) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007735) (lf 1130534358689366042) (lf 1007735) (lf 1007735)) (node (lf 9060401176) (lf 8560036937906308562980) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 10000343173) (lf 123151745351687) (lf 909834889216999492) (lf 10000343173)) (node (lf 837765199746654346) (lf 1026943867054456872) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1098997070629994644) (lf 112158642454604) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 14093884496544902529086) (lf 6493929528659879837704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1695879) (lf 1116978477548142616) (lf 1695879) (lf 1695879)) (node (lf 483379) (lf 11543429164) (lf 483379) (lf 483379)) (node (lf 15034212558) (lf 16643981398) (lf 15034212558) (lf 15034212558)) (node (lf 3375413) (lf 7969732107153134878732) (lf 3375413) (lf 3375413))) (node (node (lf 48929945346069) (lf 1026937269984591896) (lf 48929945346069) (lf 48929945346069)) (node (lf 13624713411) (lf 136347495645236) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365787996326) (lf 1130484879725854732) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3539307) (lf 7969732112650693017622) (lf 3539307) (lf 3539307))) (node (node (lf 2617548835) (lf 7822338307344378200092) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871749) (lf 105559156768832) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 1130514568285077542) (lf 2023651) (lf 2023651)) (node (lf 918820090991050763) (lf 999900283352629284) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 130854635290686) (lf 1122313)) (node (lf 130303739125901) (lf 954857684640104492) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332425) (lf 112158642618444) (lf 53332287332425) (lf 53332287332425)) (node (lf 3547567) (lf 90169080578056) (lf 3547567) (lf 3547567))) (node (node (lf 1187977) (lf 94565113888792) (lf 1187977) (lf 1187977)) (node (lf 2031801) (lf 1026915281496997932) (lf 2031801) (lf 2031801)) (node (lf 141302345441489) (lf 1032282) (lf 141302345441489) (lf 141302345441489)) (node (lf 3350935) (lf 107761535320076) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 8456454168) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289283) (lf 1032244) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644907238) (lf 1130496974890811412) (lf 16644907238) (lf 16644907238)) (node (lf 3187075) (lf 104463671476246) (lf 3187075) (lf 3187075))) (node (node (lf 29140078338083) (lf 1026906484061798428) (lf 29140078338083) (lf 29140078338083)) (node (lf 6375989323) (lf 12885934144) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 1130525564072607792) (lf 2007253) (lf 2007253)) (node (lf 126453166161960) (lf 7969786164642314584102) (lf 126453166161960) (lf 126453166161960))))) (node (node (node (node (lf 548883) (lf 94566456066059) (lf 828759099868315690) (lf 548883)) (node (lf 95668720124038) (lf 102261695397928) (lf 95668720124038) (lf 95668720124038)) (node (lf 123159329734800) (lf 123151745499208) (lf 123159329734800) (lf 123159329734800)) (node (lf 136905775325369) (lf 16443441240) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155085) (lf 15033491552) (lf 127558247841886) (lf 1155085)) (node (lf 11879702695) (lf 918828887084433452) (lf 11879702695) (lf 11879702695)) (node (lf 51133398212635) (lf 125358553464916) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 909828288926007304) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 102261695397912) (lf 12013756563) (lf 12013756563)) (node (lf 4228341807) (lf 589876) (lf 4228341807) (lf 4228341807)) (node (lf 55531981545509) (lf 16643981418) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 6494019607249497178132) (lf 3359063) (lf 3359063))) (node (node (lf 6375596059) (lf 1008892084880736284) (lf 6375596059) (lf 6375596059)) (node (lf 57729796874249) (lf 102261695627322) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906480301) (lf 1130493676758532122) (lf 15906480301) (lf 15906480301)) (node (lf 9328459800) (lf 882806692369694746) (lf 9328459800) (lf 9328459800)))) (node (node (node (lf 1597587) (lf 102260621656075) (lf 114361021104176) (lf 1597587)) (node (lf 10920940892388331929608) (lf 14227767336) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 102762974726248130400632900) (lf 1032264) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007709) (lf 8190984947447971807240) (lf 1007709) (lf 1007709))) (node (node (lf 7527046286980775231620) (lf 1106046) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 954857684774584364) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820749) (lf 123152416637014) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 8560199052099731406856) (lf 3211559) (lf 3211559))) (node (node (lf 116558232961156) (lf 8456306712) (lf 116558232961156) (lf 116558232961156)) (node (lf 12953575609) (lf 14227767348) (lf 12953575609) (lf 12953575609)) (node (lf 61029942616103) (lf 1130496974085505032) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375461) (lf 8560199058696801173524) (lf 3375461) (lf 3375461))) (node (node (lf 15101075615) (lf 1026906483658752028) (lf 15101075615) (lf 15101075615)) (node (lf 1679437) (lf 1116994970625966138) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 138001058660388) (lf 1007715) (lf 1007715)) (node (lf 6039994379) (lf 7453250307880231714852) (lf 6039994379) (lf 6039994379)))) (node (node (node (lf 11074117765) (lf 126452897726536) (lf 14497022040) (lf 11074117765)) (node (lf 26941055131685) (lf 125351439925288) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104419557713788950) (lf 13690945612) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 17248821441) (lf 7969669054559328321544) (lf 17248821441) (lf 17248821441))) (node (node (lf 7600842271574581133446) (lf 4832165912) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 29140480991253) (lf 1026915279752085548) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160269275294) (lf 123152416637018) (lf 123160269275294) (lf 123160269275294)) (node (lf 3506485) (lf 8191102043237306908684) (lf 3506485) (lf 3506485))) (node (node (lf 1261056275853262868) (lf 1117009263874179096) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 15235375299) (lf 15033172020) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 1130494775330652172) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391859) (lf 91269531746326) (lf 3391859) (lf 3391859))) (node (node (lf 6644129827) (lf 954848888681562140) (lf 6644129827) (lf 6644129827)) (node (lf 114912724033677) (lf 1035933474257322048) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 1130507971483648042) (lf 2056403) (lf 2056403)) (node (lf 85767946993675) (lf 7969849213937586257956) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 40134926016521) (lf 9328869462) (lf 127556503011396) (lf 40134926016521)) (node (lf 792728653582860428) (lf 94565113954348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972287513) (lf 116554273046612) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 8560027915313891016712) (lf 3227913) (lf 3227913))) (node (node (lf 1712273) (lf 4832264216) (lf 1712273) (lf 1712273)) (node (lf 34638576050203) (lf 94566456573996) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564909264) (lf 15033253984) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473729) (lf 122055186694156) (lf 3473729) (lf 3473729))) (node (node (lf 837755303000948874) (lf 15033171992) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 117111747289221) (lf 864793389076840506) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076801067) (lf 1130507970007253012) (lf 61030076801067) (lf 61030076801067)) (node (lf 3416479) (lf 111060741341206) (lf 3416479) (lf 3416479))) (node (node (lf 55528894308389) (lf 10469851164) (lf 55528894308389) (lf 55528894308389)) (node (lf 14966989007) (lf 1008918473160097864) (lf 14966989007) (lf 14966989007)) (node (lf 991351) (lf 2056376) (lf 991351) (lf 991351)) (node (lf 837764092583575563) (lf 972878685722574886) (lf 837764092583575563) (lf 837764092583575563))))) (node (node (node (node (lf 1138821) (lf 116553870114827) (lf 1044936280029069354) (lf 1138821)) (node (lf 1035923583015338118) (lf 112155286896680) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107619411) (lf 8456454216) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360920) (lf 1130517869235929162) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 81000834017446539126980612) (lf 15301959780) (lf 8560289163674697580624) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 94565114118188) (lf 12819226795) (lf 12819226795)) (node (lf 104576584825608357357961290) (lf 116556689129556) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3522841) (lf 1044936277747367944) (lf 3522841) (lf 3522841))) (node (node (lf 29139004465171) (lf 105560230330392) (lf 29139004465171) (lf 29139004465171)) (node (lf 864796144299262110) (lf 112156226453556) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 107598678076773038304034852) (lf 137997837049864) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342681) (lf 12349243412) (lf 3342681) (lf 3342681))) (node (node (lf 1302683) (lf 7527046286976412385308) (lf 1302683) (lf 1302683)) (node (lf 58829979623499) (lf 1035930175722438714) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324303) (lf 138001058578458) (lf 69826438324303) (lf 69826438324303)) (node (lf 102258473893899) (lf 8560172040397571784730) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 1409359877) (lf 102263910383674) (lf 8191264192615101841456) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 136347495612456) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400518164) (lf 8486457149184428113996) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056429) (lf 6493920521460625080328) (lf 2056429) (lf 2056429))) (node (node (lf 1302673) (lf 85766739034136) (lf 1302673) (lf 1302673)) (node (lf 97318457409680) (lf 954857686116761644) (lf 97318457409680) (lf 97318457409680)) (node (lf 53332690034775) (lf 125351439925334) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195179) (lf 8560262102494514708488) (lf 3195179) (lf 3195179))) (node (node (lf 5838659603) (lf 1026932871938015256) (lf 5838659603) (lf 5838659603)) (node (lf 17248559295) (lf 125351037157428) (lf 17248559295) (lf 17248559295)) (node (lf 128108608643239) (lf 16442785800) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506533) (lf 6125012669280108625942) (lf 3506533) (lf 3506533))) (node (node (lf 15101075601) (lf 8412553052910864777244) (lf 15101075601) (lf 15101075601)) (node (lf 42336231399437) (lf 7822338327135587500096) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 1130517866685792292) (lf 811059) (lf 811059)) (node (lf 1105944) (lf 96768029491236) (lf 1105944) (lf 1105944)))) (node (node (node (lf 13221798021) (lf 136348502523976) (lf 1044946176573243466) (lf 13221798021)) (node (lf 26941055082509) (lf 15435874344) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526426882133) (lf 123158993305676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 7010456377123196321800) (lf 3227907) (lf 3227907))) (node (node (lf 5435957261) (lf 327704) (lf 5435957261) (lf 5435957261)) (node (lf 1387172460461588500) (lf 94566456442924) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12986944728738600517712) (lf 15301640282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424567) (lf 7969759128750899150860) (lf 3424567) (lf 3424567))) (node (node (lf 1269787) (lf 125351037157400) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 15301640244) (lf 55530236715075) (lf 55530236715075)) (node (lf 57731273269289) (lf 16845471756) (lf 57731273269289) (lf 57731273269289)) (node (lf 3252619) (lf 96767089967126) (lf 3252619) (lf 3252619))) (node (node (lf 15235063971) (lf 116558702215196) (lf 15235063971) (lf 15235063971)) (node (lf 936861435992506508) (lf 1008911878103760960) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1728691) (lf 1130517867088445482) (lf 1728691) (lf 1728691)) (node (lf 10469212171) (lf 127554355527716) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 79174032212100) (lf 136348502523990) (lf 8191291225207982391364) (lf 79174032212100)) (node (lf 1062946280693858444) (lf 7084387488397454164012) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769369) (lf 1117009263874195540) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260685) (lf 91268592222216) (lf 3260685) (lf 3260685))) (node (node (lf 1812111379) (lf 6040223768) (lf 1812111379) (lf 1812111379)) (node (lf 11585104749883086422042) (lf 102261695397940) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6778806339) (lf 15033417824) (lf 6778806339) (lf 6778806339)) (node (lf 3195211) (lf 6272568606372032331796) (lf 3195211) (lf 3195211))) (node (node (lf 51129237069845) (lf 125352782102552) (lf 51129237069845) (lf 51129237069845)) (node (lf 954875284410613892) (lf 9150449853951027707962) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 109412288176133265261609002) (lf 1130488178931875862) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539325) (lf 127553416003606) (lf 3539325) (lf 3539325))) (node (node (lf 125905692565667) (lf 1008900880973791272) (lf 125905692565667) (lf 125905692565667)) (node (lf 16040845519) (lf 1008922871206674504) (lf 16040845519) (lf 16040845519)) (node (lf 974951) (lf 1130511271360757822) (lf 974951) (lf 974951)) (node (lf 954857688062918700) (lf 107763280150566) (lf 954857688062918700) (lf 954857688062918700))))) (node (node (node (node (lf 1138823) (lf 6040223755) (lf 127554758180906) (lf 1138823)) (node (lf 26940786663433) (lf 589864) (lf 26940786663433) (lf 26940786663433)) (node (lf 116562394103954) (lf 15301640264) (lf 116562394103954) (lf 116562394103954)) (node (lf 9445854496202495295672) (lf 972891876976427088) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 112711552868493) (lf 1117019160754192486) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 7822338316140471222316) (lf 16040583343) (lf 16040583343)) (node (lf 104576584825607806998102042) (lf 123151745499222) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293467) (lf 8191237149027105013768) (lf 3293467) (lf 3293467))) (node (node (lf 46732801155093) (lf 112155286896664) (lf 46732801155093) (lf 46732801155093)) (node (lf 105565935485086) (lf 1117004865827602484) (lf 105565935485086) (lf 105565935485086)) (node (lf 128108474179749) (lf 2056309) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473755) (lf 1071957876316946452) (lf 3473755) (lf 3473755))) (node (node (lf 10671579287) (lf 8412490002516081475612) (lf 10671579287) (lf 10671579287)) (node (lf 99740291179273090748661770) (lf 123157785346106) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040706222) (lf 1130517866014703642) (lf 16040706222) (lf 16040706222)) (node (lf 112155286503435) (lf 828753601907441700) (lf 112155286503435) (lf 112155286503435)))) (node (node (node (lf 4630618117) (lf 1008911878707740736) (lf 12752191550) (lf 4630618117)) (node (lf 102815948431523) (lf 126450683035688) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 112156226535500) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826975227967) (lf 8559955857719852957704) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1433739) (lf 85767946993688) (lf 1433739) (lf 1433739)) (node (lf 1466419) (lf 94564040491052) (lf 1466419) (lf 1466419)) (node (lf 69825498701911) (lf 15435874390) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 82472767504396) (lf 3457325) (lf 3457325))) (node (node (lf 86871553228934) (lf 112158642372632) (lf 86871553228934) (lf 86871553228934)) (node (lf 17248559281) (lf 8456421428) (lf 17248559281) (lf 17248559281)) (node (lf 1108016365787996386) (lf 1130522262853320712) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3391851) (lf 8559982887014198624278) (lf 3391851) (lf 3391851))) (node (node (lf 1008911880251736208) (lf 85767678918684) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 100344827939109294114947084) (lf 918839885556187200) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056437) (lf 138001058676774) (lf 2056437) (lf 2056437)) (node (lf 85771235524636) (lf 12349374500) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 319495) (lf 13690830859) (lf 1071984267011932264) (lf 319495)) (node (lf 97318390292645) (lf 136347898544168) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348761) (lf 125358016593996) (lf 53332287348761) (lf 53332287348761)) (node (lf 3350935) (lf 8559982879317617229832) (lf 3350935) (lf 3350935))) (node (node (lf 9731940489) (lf 954857684640038936) (lf 9731940489) (lf 9731940489)) (node (lf 1396180759026647062) (lf 1008900882987483180) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 15101321433) (lf 868442) (lf 15101321433) (lf 15101321433)) (node (lf 3440955) (lf 7969786150348663422988) (lf 3440955) (lf 3440955))) (node (node (lf 85232590957989897477251082) (lf 123151745499160) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 42336097181701) (lf 868404) (lf 42336097181701) (lf 42336097181701)) (node (lf 66527500509225) (lf 1130534357749841932) (lf 66527500509225) (lf 66527500509225)) (node (lf 3449251) (lf 936849887629803542) (lf 3449251) (lf 3449251))) (node (node (lf 12013887651) (lf 10469687324) (lf 12013887651) (lf 12013887651)) (node (lf 1695823) (lf 1035933475868033088) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 1130507971886301232) (lf 958549) (lf 958549)) (node (lf 9060286504) (lf 828755801064947750) (lf 9060286504) (lf 9060286504)))) (node (node (node (lf 106507) (lf 7114276875) (lf 122059347443786) (lf 106507)) (node (lf 4228259887) (lf 8412553061706957799468) (lf 4228259887) (lf 4228259887)) (node (lf 136354476007636) (lf 116555346821204) (lf 136354476007636) (lf 136354476007636)) (node (lf 3211535) (lf 8781397851398063046664) (lf 3211535) (lf 3211535))) (node (node (lf 5570256915) (lf 7113965592) (lf 5570256915) (lf 5570256915)) (node (lf 1126004372998078634) (lf 12885426228) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504023779) (lf 1117018059967381604) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 6125057704176870785044) (lf 3342673) (lf 3342673))) (node (node (lf 10537361557) (lf 8456585240) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852101) (lf 918836584605384762) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315742821) (lf 138001058545686) (lf 7315742821) (lf 7315742821)) (node (lf 3441023) (lf 6493992588950267789338) (lf 3441023) (lf 3441023))) (node (node (lf 1026915284114751620) (lf 116553870114856) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750395977) (lf 116556688949320) (lf 53331750395977) (lf 53331750395977)) (node (lf 2039929) (lf 1130522266477199422) (lf 2039929) (lf 2039929)) (node (lf 94564040146955) (lf 118758396592166) (lf 94564040146955) (lf 94564040146955)))))) (node (node (node (node (node (lf 548869) (lf 11543085063) (lf 8191291208715307974694) (lf 548869)) (node (lf 3154452519) (lf 136347495333928) (lf 3154452519) (lf 3154452519)) (node (lf 1008921229322190992) (lf 704584) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 141303956300009) (lf 16845979722) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1269899) (lf 9060728922) (lf 130855843250256) (lf 1269899)) (node (lf 7449468967) (lf 864785693569187884) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189267) (lf 123159530176596) (lf 52233044189267) (lf 52233044189267)) (node (lf 3195157) (lf 8560081958509419560968) (lf 3195157) (lf 3195157))) (node (node (lf 10403111059) (lf 918836583665713176) (lf 10403111059) (lf 10403111059)) (node (lf 4362592315) (lf 123151745351732) (lf 4362592315) (lf 4362592315)) (node (lf 1035953273856082082) (lf 1117019159479009382) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473749) (lf 6494001592850987663380) (lf 3473749) (lf 3473749))) (node (node (lf 1302559) (lf 918820090991149084) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 116560715481146) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315497005) (lf 1130517865746268182) (lf 7315497005) (lf 7315497005)) (node (lf 85763786211339) (lf 8191102050933888303130) (lf 85763786211339) (lf 85763786211339)))) (node (node (node (lf 1335435) (lf 954865381221548043) (lf 104465416306736) (lf 1335435)) (node (lf 57727112224777) (lf 1117004865827602472) (lf 57727112224777) (lf 57727112224777)) (node (lf 51133264076821) (lf 136347495776328) (lf 51133264076821) (lf 51133264076821)) (node (lf 1007675) (lf 1130534363252768862) (lf 1007675) (lf 1007675))) (node (node (lf 7526974222789667537028) (lf 16644104312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215841098488869093392) (lf 918828889097732140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321749) (lf 136347495645270) (lf 6510321749) (lf 6510321749)) (node (lf 3522845) (lf 127552476479496) (lf 3522845) (lf 3522845))) (node (node (lf 117108525670533) (lf 125351037042712) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926223028272) (lf 1026937269984591924) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 1130488177992351752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440993) (lf 118757188632596) (lf 3440993) (lf 3440993))) (node (node (lf 14966841503) (lf 85767678754844) (lf 14966841503) (lf 14966841503)) (node (lf 113263389532298) (lf 102263037968442) (lf 113263389532298) (lf 113263389532298)) (node (lf 974947) (lf 1130494776941264932) (lf 974947) (lf 974947)) (node (lf 5771558923) (lf 8781397866791225835556) (lf 5771558923) (lf 5771558923)))) (node (node (node (lf 11074084997) (lf 123154362794056) (lf 999906881764573252) (lf 11074084997)) (node (lf 837764100167843978) (lf 123152416636968) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 52232775720983) (lf 1008918473160212556) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902398014) (lf 828744803935240200) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433759) (lf 94560953106456) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 1116987273641639980) (lf 12550824099) (lf 12550824099)) (node (lf 123160269275294) (lf 1032278) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391797) (lf 8560027917512914272268) (lf 3391797) (lf 3391797))) (node (node (lf 48929945346057) (lf 1035944469373550616) (lf 48929945346057) (lf 48929945346057)) (node (lf 14161584323) (lf 8456454196) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 1130485979237498892) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 8191093041535610290198) (lf 3285391) (lf 3285391))) (node (node (lf 2885984291) (lf 918820091930968092) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 12885606464) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 1130525563401519142) (lf 2023635) (lf 2023635)) (node (lf 954848888546885643) (lf 1044936279626416164) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 40134925950981) (lf 1117009263874179079) (lf 114362363281476) (lf 40134925950981)) (node (lf 130304007577765) (lf 94563771777068) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526963769429) (lf 136353133035596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3383707) (lf 7453223270889304653832) (lf 3383707) (lf 3383707))) (node (node (lf 11879456905) (lf 11543085080) (lf 11879456905) (lf 11879456905)) (node (lf 16644571321) (lf 126455380754476) (lf 16644571321) (lf 16644571321)) (node (lf 15101272273) (lf 136347898544218) (lf 15101272273) (lf 15101272273)) (node (lf 3375425) (lf 111060070252556) (lf 3375425) (lf 3375425))) (node (node (lf 6862900449933387776138) (lf 1026943867054456856) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311491) (lf 136347898544180) (lf 125907840311491) (lf 125907840311491)) (node (lf 16644907236) (lf 1130500273425743892) (lf 16644907236) (lf 16644907236)) (node (lf 3219847) (lf 8191210135125922136086) (lf 3219847) (lf 3219847))) (node (node (lf 55528894275619) (lf 125354795368476) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449731147) (lf 1116998269160849472) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 1130534360165761072) (lf 2023543) (lf 2023543)) (node (lf 327691) (lf 8560081975002093977638) (lf 327691) (lf 327691))))) (node (node (node (node (lf 548899) (lf 102263909990452) (lf 96768432144426) (lf 548899)) (node (lf 1035923583015338118) (lf 12482723880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728595) (lf 7114276936) (lf 1728595) (lf 1728595)) (node (lf 141303956185305) (lf 16443490398) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 42334217805837) (lf 15033171979) (lf 130857453863016) (lf 42334217805837)) (node (lf 12819243183) (lf 94563771940908) (lf 12819243183) (lf 12819243183)) (node (lf 52232909905947) (lf 126458065109076) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408153) (lf 936849886690279432) (lf 3408153) (lf 3408153))) (node (node (lf 14161240211) (lf 12482723864) (lf 14161240211) (lf 14161240211)) (node (lf 8523341883) (lf 136347495497780) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076773038304280644) (lf 1032298) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408215) (lf 828759098391920660) (lf 3408215) (lf 3408215))) (node (node (lf 4228112407) (lf 1026906483658653724) (lf 4228112407) (lf 4228112407)) (node (lf 57730333745161) (lf 102263037804602) (lf 57730333745161) (lf 57730333745161)) (node (lf 130307430383788) (lf 1130494776270176282) (lf 130307430383788) (lf 130307430383788)) (node (lf 94567060045848) (lf 12349292570) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 1597603) (lf 102263910252602) (lf 118759067680816) (lf 1597603)) (node (lf 1400875) (lf 6040502312) (lf 1400875) (lf 1400875)) (node (lf 102762974726248130400632852) (lf 954875276960628812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 5534689829625983565832) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 1032203) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 954857685043019820) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820701) (lf 15033172054) (lf 6241820701) (lf 6241820701)) (node (lf 3227943) (lf 7969930263337716285448) (lf 3227943) (lf 3227943))) (node (node (lf 116558702747780) (lf 954875276826345496) (lf 116558702747780) (lf 116558702747780)) (node (lf 141300197744825) (lf 1117009263874179124) (lf 141300197744825) (lf 141300197744825)) (node (lf 13208400242012188368994) (lf 1130500272620437512) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3391845) (lf 8560262109091584475156) (lf 3391845) (lf 3391845))) (node (node (lf 12953297041) (lf 1035913683047710748) (lf 12953297041) (lf 12953297041)) (node (lf 44535388921925) (lf 105558888218688) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 1130507971080994852) (lf 1007699) (lf 1007699)) (node (lf 9328869400) (lf 7969759141945038684196) (lf 9328869400) (lf 9328869400)))) (node (node (node (lf 13221601413) (lf 1105992) (lf 14899675230) (lf 13221601413)) (node (lf 26941055131661) (lf 15301640232) (lf 26941055131661) (lf 26941055131661)) (node (lf 1777753) (lf 1117004865827717196) (lf 1777753) (lf 1777753)) (node (lf 141303889002688) (lf 8191029983444245594120) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1187857) (lf 116553870016536) (lf 1187857) (lf 1187857)) (node (lf 1387172460461703204) (lf 94565114265644) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14966964382) (lf 15033172058) (lf 14966964382) (lf 14966964382)) (node (lf 3522869) (lf 828755799320117260) (lf 3522869) (lf 3522869))) (node (node (lf 10330573011789929414664) (lf 116556688949272) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1017928978064244931) (lf 1117015860944044084) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 57731273498665) (lf 1130496974353940492) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424627) (lf 8560036930209727168534) (lf 3424627) (lf 3424627))) (node (node (lf 11208532131) (lf 954848888949997596) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 12885639232) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 1130511270018580522) (lf 2056371) (lf 2056371)) (node (lf 85771235835932) (lf 107763145932836) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 40134926082057) (lf 123154362794070) (lf 130855037943876) (lf 40134926082057)) (node (lf 1062946280693907620) (lf 11543150636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865689) (lf 1008922871206690900) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 8781388844198808289288) (lf 3178765) (lf 3178765))) (node (node (lf 14027202705) (lf 112155286732824) (lf 14027202705) (lf 14027202705)) (node (lf 11585104751532957909034) (lf 136350985551916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1117015860944126048) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 127552744914956) (lf 3522881) (lf 3522881))) (node (node (lf 837756402512576650) (lf 123153758814232) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311429) (lf 8265006138411358617658) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 16442884116) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441021) (lf 114359276273686) (lf 3441021) (lf 3441021))) (node (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 13690830920) (lf 16040730831) (lf 16040730831)) (node (lf 8523800679) (lf 114361558327376) (lf 8523800679) (lf 8523800679)) (node (lf 837764098019508268) (lf 1044936279760633894) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1204357) (lf 116557561364532) (lf 107763548586026) (lf 1204357)) (node (lf 26940786663461) (lf 5771952168) (lf 26940786663461) (lf 26940786663461)) (node (lf 102157552558725185994768402) (lf 15033172040) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9445854497302812360888) (lf 1130522267282505802) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81000834017453136398098442) (lf 15436144742) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 11543314476) (lf 16040452267) (lf 16040452267)) (node (lf 104576584825608357357961242) (lf 136353669906516) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195163) (lf 104462731952136) (lf 3195163) (lf 3195163))) (node (node (lf 46732801122323) (lf 12885426200) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565935583406) (lf 1008918473160097844) (lf 105565935583406) (lf 105565935583406)) (node (lf 128108474425541) (lf 137998105485324) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359067) (lf 936849887495585812) (lf 3359067) (lf 3359067))) (node (node (lf 1302679) (lf 7822194192156302082076) (lf 1302679) (lf 1302679)) (node (lf 58829979639883) (lf 102261695660090) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902862) (lf 1130507970409906202) (lf 16040902862) (lf 16040902862)) (node (lf 102263909990424) (lf 8560226083593100328986) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 2483101701) (lf 12482723851) (lf 7969930285327948841008) (lf 2483101701)) (node (lf 90068884532267570048622602) (lf 8456421416) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119311307530437) (lf 954875278302806092) (lf 119311307530437) (lf 119311307530437)) (node (lf 2105589) (lf 7010429355525432049672) (lf 2105589) (lf 2105589))) (node (node (lf 1433745) (lf 918820090991050776) (lf 1433745) (lf 1433745)) (node (lf 864788446912544912) (lf 116559775957036) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 69825498701915) (lf 15301640278) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260715) (lf 8560289124092278980616) (lf 3260715) (lf 3260715))) (node (node (lf 5838725143) (lf 1035940071326973976) (lf 5838725143) (lf 5838725143)) (node (lf 12953526449) (lf 7114244148) (lf 12953526449) (lf 12953526449)) (node (lf 135805726957799) (lf 16845438984) (lf 135805726957799) (lf 135805726957799)) (node (lf 3539301) (lf 7010456384819777716246) (lf 3539301) (lf 3539301))) (node (node (lf 105563720745104) (lf 105563585773596) (lf 105563720745104) (lf 105563720745104)) (node (lf 44535388872717) (lf 8486421113790339317824) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1130534359360454692) (lf 679987) (lf 679987)) (node (lf 196619) (lf 7969786163542802956324) (lf 196619) (lf 196619)))) (node (node (node (lf 1105927) (lf 136347495497739) (lf 999913478834339920) (lf 1105927)) (node (lf 11068262641749675245580) (lf 868392) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48934106603545) (lf 9150593979034708475980) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260675) (lf 7231817306008113594376) (lf 3260675) (lf 3260675))) (node (node (lf 3288473609) (lf 94561490010136) (lf 3288473609) (lf 3288473609)) (node (lf 4228177943) (lf 8412724198492798189612) (lf 4228177943) (lf 4228177943)) (node (lf 1585320401457348696) (lf 125352782102618) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522871) (lf 8560054939110678544396) (lf 3522871) (lf 3522871))) (node (node (lf 50029725442067) (lf 7114244120) (lf 50029725442067) (lf 50029725442067)) (node (lf 46734412128323) (lf 1117018059967332404) (lf 46734412128323) (lf 46734412128323)) (node (lf 66527500738633) (lf 1130514566540247052) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 7969786155846221561878) (lf 3375481) (lf 3375481))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 1062963875027697804) (lf 125357211287616) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 9224480056518695862450) (lf 1130525563669954602) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 85770362912779) (lf 8191291207615796346916) (lf 85770362912779) (lf 85770362912779)))) (node (node (node (lf 79174032212100) (lf 9060728918) (lf 8560289157077627813956) (lf 79174032212100)) (node (lf 1433647) (lf 837764093523214380) (lf 1433647) (lf 1433647)) (node (lf 66526426767385) (lf 116556688965716) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293453) (lf 7674593206973476683784) (lf 3293453) (lf 3293453))) (node (node (lf 5570207763) (lf 123151745187864) (lf 5570207763) (lf 5570207763)) (node (lf 105015911276699) (lf 12482723892) (lf 105015911276699) (lf 105015911276699)) (node (lf 7181492323) (lf 1117015861346893920) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 82473304375316) (lf 3457357) (lf 3457357))) (node (node (lf 1279072873654468628) (lf 15435874328) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1026932878448541828) (lf 1035930175722291258) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 109412288167125515646877738) (lf 1130494776001740822) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359103) (lf 7969930271034297679894) (lf 3359103) (lf 3359103))) (node (node (lf 125905692565637) (lf 11543085096) (lf 125905692565637) (lf 125905692565637)) (node (lf 1071978771065200842) (lf 1035944469373550664) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 974935) (lf 16845881406) (lf 974935) (lf 974935)) (node (lf 954857684640038923) (lf 8191237165519779430438) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 1204359) (lf 9328869428) (lf 855785096081817648) (lf 1204359)) (node (lf 57727649128487) (lf 112156226453544) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 1117018059967332424) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 1130525566220091472) (lf 2056315) (lf 2056315))) (node (node (lf 95118293049477) (lf 868363) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 918828887755554860) (lf 1450033) (lf 1450033)) (node (lf 6510321755) (lf 125351037190230) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 111059801817096) (lf 3375389) (lf 3375389))) (node (node (lf 46732801187861) (lf 116553870278680) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015844126878) (lf 112158642372660) (lf 105015844126878) (lf 105015844126878)) (node (lf 130307497435301) (lf 1130480481410842632) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490139) (lf 104463537258516) (lf 3490139) (lf 3490139))) (node (node (lf 12819095707) (lf 94568469331996) (lf 12819095707) (lf 12819095707)) (node (lf 99740291233317385855918090) (lf 1008908579568877626) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131407076245678) (lf 1130522264061280282) (lf 131407076245678) (lf 131407076245678)) (node (lf 116553869885447) (lf 91270471270436) (lf 116553869885447) (lf 116553869885447)))) (node (node (node (lf 2483200005) (lf 12885426187) (lf 909831590682116158) (lf 2483200005)) (node (lf 102816082649251) (lf 7114276904) (lf 102816082649251) (lf 102816082649251)) (node (lf 1098997070630109380) (lf 1008918473160179788) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 69826975096895) (lf 5682272789415183171592) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 1695883) (lf 1026906483658555416) (lf 1695883) (lf 1695883)) (node (lf 434227) (lf 1008900880974135340) (lf 434227) (lf 434227)) (node (lf 52232909938767) (lf 868438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 6051225687487578062860) (lf 3178801) (lf 3178801))) (node (node (lf 10134634630) (lf 116554004594712) (lf 10134634630) (lf 10134634630)) (node (lf 1153027620231119024) (lf 123151745499188) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9076870068535266394278) (lf 1130525561388253192) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441003) (lf 6125057705276382412822) (lf 3441003) (lf 3441003))) (node (node (lf 123158188507280) (lf 85767947354140) (lf 123158188507280) (lf 123158188507280)) (node (lf 114912724082885) (lf 954868680159297600) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 1130507971215212582) (lf 2007251) (lf 2007251)) (node (lf 837755296490422283) (lf 909828290805055524) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 1122439) (lf 116554004594699) (lf 114361960628286) (lf 1122439)) (node (lf 97318390292621) (lf 837764092583641132) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 126457528238156) (lf 66526426882121) (lf 66526426882121)) (node (lf 3416479) (lf 6125057697579801018376) (lf 3416479) (lf 3416479))) (node (node (lf 1187981) (lf 94563771711512) (lf 1187981) (lf 1187981)) (node (lf 1573049) (lf 1026915280154820652) (lf 1573049) (lf 1573049)) (node (lf 141302345490641) (lf 136347495776346) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473723) (lf 8191147079233580695564) (lf 3473723) (lf 3473723))) (node (node (lf 85232590957989897410068490) (lf 125351037190168) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 136347495776308) (lf 55531042054213) (lf 55531042054213)) (node (lf 136904835916005) (lf 1130485979774369812) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473785) (lf 972878684648833046) (lf 3473785) (lf 3473785))) (node (node (lf 15235113123) (lf 1008892084881145884) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 12885770304) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 16845766704) (lf 958517) (lf 958517)) (node (lf 9060401192) (lf 828759099599880230) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 221195) (lf 9329000538) (lf 127556905664586) (lf 221195)) (node (lf 7449485359) (lf 837764095804915756) (lf 7449485359) (lf 7449485359)) (node (lf 15034163412) (lf 14227816532) (lf 15034163412) (lf 15034163412)) (node (lf 3244303) (lf 93467615510536) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 426008) (lf 10134659219) (lf 10134659219)) (node (lf 1126004372998078618) (lf 112155286896692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789635) (lf 125352782151780) (lf 15369789635) (lf 15369789635)) (node (lf 3277139) (lf 6272631656766815633428) (lf 3277139) (lf 3277139))) (node (node (lf 10537361549) (lf 16643981336) (lf 10537361549) (lf 10537361549)) (node (lf 57729796874309) (lf 112162668904506) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742797) (lf 1130507970141470742) (lf 7315742797) (lf 7315742797)) (node (lf 3506559) (lf 828752501724708890) (lf 3506559) (lf 3506559))) (node (node (lf 125355399856260) (lf 5771788328) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502292496) (lf 6040502344) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 13872496543863466164312) (lf 1130525565012131902) (lf 13872496543863466164312) (lf 13872496543863466164312)) (node (lf 94567328858156) (lf 122056931524646) (lf 94567328858156) (lf 94567328858156)))))) (node (node (node (node (node (lf 548871) (lf 11543085067) (lf 8560226090190170095654) (lf 548871)) (node (lf 6912548903) (lf 8456142888) (lf 6912548903) (lf 6912548903)) (node (lf 114912791199888) (lf 136347495612488) (lf 114912791199888) (lf 114912791199888)) (node (lf 136905775456473) (lf 16443375696) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1400971) (lf 8456454155) (lf 122060286967896) (lf 1400971)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 52233044189259) (lf 9150593983432754987092) (lf 52233044189259) (lf 52233044189259)) (node (lf 3277077) (lf 855785093397463048) (lf 3277077) (lf 3277077))) (node (node (lf 12013723795) (lf 102260621656088) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 126450682888244) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876069) (lf 136354877866086) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 91269397528596) (lf 3490133) (lf 3490133))) (node (node (lf 2080595991) (lf 954848888546983964) (lf 2080595991) (lf 2080595991)) (node (lf 57730333810761) (lf 102260621885498) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906676941) (lf 1130525562327777302) (lf 15906676941) (lf 15906676941)) (node (lf 85771235328024) (lf 93468823470106) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1597579) (lf 102260353220619) (lf 107763951239216) (lf 1597579)) (node (lf 57727649128457) (lf 116554273030184) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933972254741) (lf 8456585288) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 828739306377019400) (lf 2056379) (lf 2056379))) (node (node (lf 7527046280383705464964) (lf 16643981323) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681342992) (lf 112161729380396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321741) (lf 8456454230) (lf 6510321741) (lf 6510321741)) (node (lf 3195173) (lf 130851011411976) (lf 3195173) (lf 3195173))) (node (node (lf 85771907383428) (lf 7114129432) (lf 85771907383428) (lf 85771907383428)) (node (lf 21475369008) (lf 1035944469373550644) (lf 21475369008) (lf 21475369008)) (node (lf 9003074085041038983332) (lf 1130493675550572552) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490145) (lf 122055723565076) (lf 3490145) (lf 3490145))) (node (node (lf 12953313437) (lf 85767947190300) (lf 12953313437) (lf 12953313437)) (node (lf 112163810721930) (lf 136351925076026) (lf 112163810721930) (lf 112163810721930)) (node (lf 974931) (lf 1130496975964553252) (lf 974931) (lf 974931)) (node (lf 9328836632) (lf 828755800930730020) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 13221568645) (lf 123151745351691) (lf 13557497930) (lf 13221568645)) (node (lf 837765199679471754) (lf 15033172008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104422856315822162) (lf 1035940071327088716) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 17249018081) (lf 82472499068936) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695903) (lf 3489988632) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 94566456410156) (lf 12550824083) (lf 12550824083)) (node (lf 15034212510) (lf 136347898544214) (lf 15034212510) (lf 15034212510)) (node (lf 3424565) (lf 91268860657676) (lf 3424565) (lf 3424565))) (node (node (lf 48929945329673) (lf 116555346771992) (lf 48929945329673) (lf 48929945329673)) (node (lf 15235326147) (lf 1026943867054456884) (lf 15235326147) (lf 15235326147)) (node (lf 1908841) (lf 1130488178260787212) (lf 1908841) (lf 1908841)) (node (lf 3482023) (lf 8560027923010472411158) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 8486421093999130017820) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 1116998268757917760) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023603) (lf 1130534359494672422) (lf 2023603) (lf 2023603)) (node (lf 954848892238331932) (lf 1071957877390688292) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 22541666230281) (lf 1117009263874179083) (lf 118760409858116) (lf 22541666230281)) (node (lf 130304007577741) (lf 94564040212524) (lf 130304007577741) (lf 130304007577741)) (node (lf 53332287332377) (lf 13691240524) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178761) (lf 7674584199774221926408) (lf 3178761) (lf 3178761))) (node (node (lf 14026940553) (lf 1116987273641295896) (lf 14026940553) (lf 14026940553)) (node (lf 16644571321) (lf 11543593004) (lf 16644571321) (lf 16644571321)) (node (lf 17248821465) (lf 125359358771296) (lf 17248821465) (lf 17248821465)) (node (lf 3408193) (lf 114358605185036) (lf 3408193) (lf 3408193))) (node (node (lf 711654513434574986) (lf 1035951066443415576) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 864793387868880954) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930564976683) (lf 134702523645972) (lf 59930564976683) (lf 59930564976683)) (node (lf 3375485) (lf 107762206408726) (lf 3375485) (lf 3375485))) (node (node (lf 29140078370853) (lf 1026906485403975708) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449862223) (lf 112155958018120) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 138001461477438) (lf 8523817079) (lf 8523817079)) (node (lf 1138728) (lf 12349390886) (lf 1138728) (lf 1138728))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060286516) (lf 7969786166841337839658) (lf 77978150488493595035746308)) (node (lf 126455045701766) (lf 12885426216) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839167571) (lf 737352) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185273) (lf 16846143582) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 80999653353768227677749252) (lf 1117015861950873696) (lf 8191291228506517274698) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 94564040376364) (lf 16040468655) (lf 16040468655)) (node (lf 52232909840411) (lf 14227947604) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424537) (lf 972878683709308936) (lf 3424537) (lf 3424537))) (node (node (lf 7748434236364146507923) (lf 102263037575192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691405487) (lf 8456306740) (lf 106115691405487) (lf 106115691405487)) (node (lf 107598678076773038304280612) (lf 136347898544234) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424599) (lf 7969786154746709934100) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 10469310492) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 1008908577555562554) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1130496975293464602) (lf 1957999) (lf 1957999)) (node (lf 94560952975371) (lf 8191210137324945391642) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 7158066364012550996100) (lf 1008908580441292858) (lf 122057602613296) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 123151745466408) (lf 58827831877675) (lf 58827831877675)) (node (lf 102762974708232082422267924) (lf 954875277229064268) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1711434936395595868) (lf 6051198663690790535176) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1187979) (lf 774704900767711256) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 8412670155297269645356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241755165) (lf 1117015860944044118) (lf 6241755165) (lf 6241755165)) (node (lf 3309863) (lf 8191291192222633558024) (lf 3309863) (lf 3309863))) (node (node (lf 47830836387863) (lf 112155958018072) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953575601) (lf 6040502324) (lf 12953575601) (lf 12953575601)) (node (lf 108203214782563847118798886) (lf 138001058430984) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424613) (lf 8560289130689348747284) (lf 3424613) (lf 3424613))) (node (node (lf 15100780689) (lf 10469408796) (lf 15100780689) (lf 15100780689)) (node (lf 51132727140427) (lf 12885491776) (lf 51132727140427) (lf 51132727140427)) (node (lf 1007667) (lf 16845668388) (lf 1007667) (lf 1007667)) (node (lf 123154362794008) (lf 8560054952304818077732) (lf 123154362794008) (lf 123154362794008)))) (node (node (node (lf 11074183301) (lf 1138760) (lf 15570763880) (lf 11074183301)) (node (lf 24741897609229) (lf 1117018059967332392) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332287348821) (lf 112158642487372) (lf 53332287348821) (lf 53332287348821)) (node (lf 3187075) (lf 6125012661583527231496) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 5771690008) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 11543461932) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1843297) (lf 123153758814298) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 93467883945996) (lf 3359031) (lf 3359031))) (node (node (lf 1261056275853262856) (lf 6040502296) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1613893) (lf 123153758814260) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 1130500272888872972) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473779) (lf 93468555034646) (lf 3473779) (lf 3473779))) (node (node (lf 11476967587) (lf 8412670146501176623132) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 105561572720704) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 16845717546) (lf 1859795) (lf 1859795)) (node (lf 1008892087766876188) (lf 114360215797796) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 79790579942186610048679940) (lf 7114244107) (lf 7674755369545411149892) (lf 79790579942186610048679940)) (node (lf 1062946280693907596) (lf 1116987273641361452) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769417) (lf 116555346788436) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 6494001586253917896712) (lf 3195149) (lf 3195149))) (node (node (lf 1204243) (lf 116553870114840) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909018) (lf 11543756844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 123153758896224) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 5682272796012252938260) (lf 3547567) (lf 3547567))) (node (node (lf 1286173) (lf 125351439925272) (lf 1286173) (lf 1286173)) (node (lf 125908377182341) (lf 8486367067296275890234) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830516477995) (lf 16845537300) (lf 58830516477995) (lf 58830516477995)) (node (lf 3473789) (lf 118757322850326) (lf 3473789) (lf 3473789))) (node (node (lf 88253503491431971867082756) (lf 10470015004) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972619) (lf 112158642372680) (lf 14966972619) (lf 14966972619)) (node (lf 8523800663) (lf 134705745166440) (lf 8523800663) (lf 8523800663)) (node (lf 94567060275244) (lf 1071957877524906022) (lf 94567060275244) (lf 94567060275244))))) (node (node (node (node (lf 1335429) (lf 5771788299) (lf 114360618450986) (lf 1335429)) (node (lf 22542605918217) (lf 6040387624) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 1117015860944044104) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812229816) (lf 1130525565817438282) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 95118293082253) (lf 15435874315) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 1116987273641525292) (lf 12819226791) (lf 12819226791)) (node (lf 104576584825608357357895706) (lf 14228111444) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244315) (lf 107761266884616) (lf 3244315) (lf 3244315))) (node (node (lf 29139004497941) (lf 1116998268757737496) (lf 29139004497941) (lf 29139004497941)) (node (lf 105565935583390) (lf 112157300195380) (lf 105565935583390) (lf 105565935583390)) (node (lf 130307766132933) (lf 137999716098084) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391835) (lf 972878684514615316) (lf 3391835) (lf 3391835))) (node (node (lf 1564831) (lf 774704903586414620) (lf 1564831) (lf 1564831)) (node (lf 58829979607107) (lf 12482986042) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902830) (lf 16845586458) (lf 16040902830) (lf 16040902830)) (node (lf 9060286488) (lf 8781650062872800903194) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 1409392645) (lf 1116994971498381370) (lf 8191291214212866113584) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 123151745499176) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307530389) (lf 116561923440716) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105581) (lf 81372987424776) (lf 2105581) (lf 2105581))) (node (node (lf 1695889) (lf 954848888546885656) (lf 1695889) (lf 1695889)) (node (lf 105564995960976) (lf 9150539918246993887276) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332690034719) (lf 125352782102614) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309867) (lf 8781695088973470040072) (lf 3309867) (lf 3309867))) (node (node (lf 84023517438318590189256710) (lf 112157300195352) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 141300197695665) (lf 704564) (lf 141300197695665) (lf 141300197695665)) (node (lf 131407277777063) (lf 1130514566271811592) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457383) (lf 84672461881366) (lf 3457383) (lf 3457383))) (node (node (lf 123155906789520) (lf 918820090991411228) (lf 123155906789520) (lf 123155906789520)) (node (lf 100344827939109294114947140) (lf 112163071557696) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 111830139851395718072385586) (lf 1130496976098770982) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 85771235426332) (lf 8560081973902582349860) (lf 85771235426332) (lf 85771235426332)))) (node (node (node (lf 73735) (lf 112155958018059) (lf 999917876880851032) (lf 73735)) (node (lf 11068532859376786292772) (lf 16643981352) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287348809) (lf 1008918475173527628) (lf 53332287348809) (lf 53332287348809)) (node (lf 3318163) (lf 84671522357256) (lf 3318163) (lf 3318163))) (node (node (lf 5435957257) (lf 864785690750451736) (lf 5435957257) (lf 5435957257)) (node (lf 1396180759832051750) (lf 1008900881645305900) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 1585320401457348688) (lf 126450951569498) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3359035) (lf 828759097855049740) (lf 3359035) (lf 3359035))) (node (node (lf 50031738724379) (lf 704536) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 125352782102580) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500738601) (lf 1130517865075179532) (lf 66527500738601) (lf 66527500738601)) (node (lf 3408249) (lf 12349259798) (lf 3408249) (lf 3408249))) (node (node (lf 12013854883) (lf 85767947468828) (lf 12013854883) (lf 12013854883)) (node (lf 1062962225558880396) (lf 1026926276613275712) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 991349) (lf 1130534359763107882) (lf 991349) (lf 991349)) (node (lf 9328558120) (lf 8560226089090658467876) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 9664798854) (lf 8456421387) (lf 114362765934666) (lf 9664798854)) (node (lf 3288719403) (lf 7527109346167288709164) (lf 3288719403) (lf 3288719403)) (node (lf 103972048137830297584173080) (lf 1008922871206723668) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3326221) (lf 7969741112153366380552) (lf 3326221) (lf 3326221))) (node (node (lf 1812127763) (lf 125351036878872) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 918839882200645684) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181459523) (lf 126459138850916) (lf 7181459523) (lf 7181459523)) (node (lf 3490125) (lf 6125012668180596998164) (lf 3490125) (lf 3490125))) (node (node (lf 1279072873654468620) (lf 868376) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1026937276495052932) (lf 12482838586) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 109412288176132714901618730) (lf 1130496975025029142) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3383707) (lf 8191291199919214952470) (lf 3383707) (lf 3383707))) (node (node (lf 94569074278532) (lf 1116987273641295912) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712209) (lf 14227767368) (lf 1712209) (lf 1712209)) (node (lf 16712130791) (lf 1130514569895690302) (lf 16712130791) (lf 16712130791)) (node (lf 94567060389932) (lf 111061815083046) (lf 94567060389932) (lf 94567060389932))))) (node (node (node (node (lf 1335431) (lf 425995) (lf 12349472816) (lf 1335431)) (node (lf 57727112241161) (lf 1008918473160097832) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132995625029) (lf 15435874376) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 1130534362313244752) (lf 1040507) (lf 1040507))) (node (node (lf 112710479093893) (lf 1138794) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416605737) (lf 918828888023990316) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869909) (lf 126450683035734) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 114358336749576) (lf 3391773) (lf 3391773))) (node (node (lf 46732801122309) (lf 5771952152) (lf 46732801122309) (lf 46732801122309)) (node (lf 1581121) (lf 116554004594740) (lf 1581121) (lf 1581121)) (node (lf 9003074085041039229124) (lf 1103463281693196296) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3539291) (lf 107762072190996) (lf 3539291) (lf 3539291))) (node (node (lf 14966579355) (lf 85766739230748) (lf 14966579355) (lf 14966579355)) (node (lf 113813212455107) (lf 125356808634426) (lf 113813212455107) (lf 113813212455107)) (node (lf 958563) (lf 1130525562596212762) (lf 958563) (lf 958563)) (node (lf 116553869885451) (lf 7674593222366639472676) (lf 116553869885451) (lf 116553869885451)))) (node (node (node (lf 4630683653) (lf 9060401224) (lf 972881985465417790) (lf 4630683653)) (node (lf 6862972516324592599178) (lf 737320) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1098997070630109332) (lf 13690912844) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 69826438225983) (lf 6051207670890045292552) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1302663) (lf 1035913683047514136) (lf 1302663) (lf 1302663)) (node (lf 3959857203) (lf 1026915279752052780) (lf 3959857203) (lf 3959857203)) (node (lf 69825364451415) (lf 136347495776342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 828752500785184780) (lf 3211569) (lf 3211569))) (node (node (lf 10604437638) (lf 116554273030168) (lf 10604437638) (lf 10604437638)) (node (lf 5033730115) (lf 7114276916) (lf 5033730115) (lf 5033730115)) (node (lf 1071984270166999206) (lf 1130531058946473992) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3457387) (lf 828752501456273430) (lf 3457387) (lf 3457387))) (node (node (lf 123158188490896) (lf 1008892084880998428) (lf 123158188490896) (lf 123158188490896)) (node (lf 130306155323595) (lf 8486457142587358347328) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007219) (lf 16443031590) (lf 2007219) (lf 2007219)) (node (lf 837755301926486044) (lf 936849888569327652) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1237127) (lf 116554273030155) (lf 118760007204926) (lf 1237127)) (node (lf 95119232770189) (lf 94562832252972) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106505241) (lf 13691076684) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 6493992579054663139336) (lf 3449251) (lf 3449251))) (node (node (lf 11879456909) (lf 1008900880973791256) (lf 11879456909) (lf 11879456909)) (node (lf 16644571321) (lf 125355869110316) (lf 16644571321) (lf 16644571321)) (node (lf 15101321425) (lf 8456585306) (lf 15101321425) (lf 15101321425)) (node (lf 3506491) (lf 8560081960708442816524) (lf 3506491) (lf 3506491))) (node (node (lf 87421711769747) (lf 7114276888) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 8456585268) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355080093924) (lf 1130488178797658132) (lf 136355080093924) (lf 136355080093924)) (node (lf 3506553) (lf 999900282413105174) (lf 3506553) (lf 3506553))) (node (node (lf 8338730055520019054755) (lf 10469720092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 105561572851776) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 1130514568956166192) (lf 2040053) (lf 2040053)) (node (lf 123154362794024) (lf 96768163708966) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 352267) (lf 1106010) (lf 118761215164496) (lf 352267)) (node (lf 3154468903) (lf 102266124582956) (lf 3154468903) (lf 3154468903)) (node (lf 16644776148) (lf 1117009263874228308) (lf 16644776148) (lf 16644776148)) (node (lf 3260687) (lf 828759097586614280) (lf 3260687) (lf 3260687))) (node (node (lf 10403094675) (lf 136347495333912) (lf 10403094675) (lf 10403094675)) (node (lf 1126004372998013082) (lf 116553870278708) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15369789603) (lf 136354743648356) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 6493992585651732906004) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 1032216) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535120437257) (lf 918836587021303866) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742765) (lf 16442900502) (lf 7315742765) (lf 7315742765)) (node (lf 3539327) (lf 90170288537626) (lf 3539327) (lf 3539327))) (node (node (lf 1026915284114751620) (lf 6040223784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123709085573325) (lf 123151745466440) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583272) (lf 1130534361105285182) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 1008900883859898412) (lf 127554489745446) (lf 1008900883859898412) (lf 1008900883859898412)))))))
set_option maxRecDepth 524288 in
private def p27441 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18cc2a385570a422d4232ec5d705861972687c2c314aa18748f28d0f0bae17ac32e8b5ea3cb0b0c5af85dd14aa187431382ef0dae1ddc36191e51bce364c0ce831d052e0a345af8dbb1bb2085416651e58b76172431985cb16be25ec16682cf03c207ac088811b19fa324c2908611087d447e313831f062a343430e82c305de1b6c3ad86d30dae1ddc3618d1914aa447c8778215059a2d6a8f1cd0f19ba12fc65f51e18bd617fc16b821d06411d663ad8758a3bf1a0405651dd9af6066c6c951db8e221ca43be47018ed61c028ecc5dd057e0b3a5efc31f17be0c2486651d78c4e2f7c5b851d58c4e29f41868aea97bf0c141868bdea23f4724190911f0dad474e2948594a3a317bc25d8644a39f0afc16651cd810a189c122824300520314855513d8326458a0cdc19b2279472e042862701fe05fc0b551c985860c34177513781ba44da8e3c3ed0b3544d689a89f49b1f363c2b68d98a26b45bc89f91351b76085410d8dab1a5e01d6071804500e943168628d24a38b0fb406551c3897e361a8e0c2211b4946fe14d859a9b4f17746d351bd818e166a8ddc3db0b35369e15f91a89a93369c6a48d4ca35b01140df464f80b609f405686790c9e1af431391aca3730e941e083ab006202428dbc7530d5946d606a80d11a3946ce10a821b1a4d369e129824d1b4d06860d091b08cd71d4c33551b180be04fa8ccc05b043646628d7c56d1b8546b618a831f055146ae06c80aca3530b3488882eea34f1ddc36b51a581d613940de51a381aa03448bc91491a394686063831c878302241d28d53078238228cfc5dd059a445c2ff519d888a32826a4c24b1a91466e02181bea33300cc03751978eca19ba89cd139054942e62db862f21721d228cac6650c89464e2eb86652245452e2db914b0e551aae35587650d65464602d9184a31f02b4048918d8cf21d8c336407380e6462e0208043030545261f491488d070f94702465b815a196c34151898cfa02b28c3c05b1b8146160e38208a293020c8a451838526091a89ec085227946064ba897f0b2225da8bfc04521910a9e06c83e1054d1b0636083e11a7145f604782a30cde1d9435f46c184fa45e4153c0ad0d020a9c32bc6570d8145ee03e807f1b1d45e606c80d51a7144de0418181226d1a263b18688a2ef07ac5365175852e45ce030820aa2e31d1434c516f852e45b63138197063945ae0f58ca8a2d3189c1948314a2cf0a4c18e5165852e0c728b1c17d22a545868ab915d8c66189c1378273010e0a4c8ae515f84e645760e78246a2b70fbc26651598eca19ea8abc19722ab189c146832f0631454e3139151810a05a28a7c6270639036e06d8070a29b067485546858eca1a128a5c7770e9145063138087228145261e083a48d5f195c3575147808201c28a2c7790e771dac39d51438d5e02b432b8680a27b189c89e51418526090a6f8d0c31c49080689f8df083f307e400b8200a27f189c1958314a27b04140b6513b854644e605686bd0ec619e289bc049014544d631380bf01820c72899c627226302cc05a831ca25f10ec095512d803200b40fb47758bda190c332c7750cca1d9e3b3862ea257237422e88d8a157189c36ac08502d90c5e2f390aa862b0c5c06283148cc7198c36a465d85de1b5c36c86650cba1b0c3aa86d1059a17fc10c82d6a223444436b41d983ae07642ea51298bc618e2893c4a909a944960ab8174a247179c88a51178eae1b163b586c48cbf1d6432f86e90641135e31784d7222e1da2890c1d3005d447e33286e4a23b17c4322511b8dca1b3e3bb86cea233134c38091178ed61c8a88ac61f0c891b1e36383230cbe1ba2889c77522231ddc361510f859e436631790d90d8d18062eb8600a21b04c416c474d8e9a16da38ac6a10e071d6c38146918e2a1ddc34e46618cc21a42725c06d08be392a885c7770e29442632f86d305b1441e2db87190eb61d32882c6ff0e171ddc38551038c4e0bf417f82c50481440635090ff8eb61b1a87ec5f508b643ee0988448a1f30a4c11f50f78522090287ac58706d20f42879c5fd21e3134c205c7590eb61c92201c403016e102a877c5f106120b5a876c5db08a2103c21550eb802a00ac1b941d183a2073c18050e985fa0c0404381cf05260902873d0e71d41186e323861aa1cf438474f50e5824e00a40fe43018c4e0c02871c0b7018e06da870c3871d49437e0718072a1bb02f4061802ea1b718bc39790d98eb61db20e9c1d103a6175286bc611090543562c58adea1a70fcc06550d18bee18620dfc0e3219106e60df80b30371433e2ef861aa19b189c5d250cb80ba039403a50c980ba01d2863c0e9066a0ada274c4e90c71431669b848f1a79131e3258638874302241a183a08987131c06384c2a187066426f90c187d6132285fc05d01ce01ca1d0c3bd07d20e822dec5cb0b7a18e285ec4a10c460e4c2be8493217718bc38a90b98eee1d9a85bc5d70bfe143c85ac7570e5b1dac39650b38b9616f4858c58b0c7142be31184a107261262856c49d092942ae2ff864321531d54853c7770ee942962eb85e908c21802086c10d02cd42868508c852147114c65650a188b21194638509f8bae156c2378602a13b175c2f58600a137105c20c802ea13315fc52a50978c4a0b0c18282ec842707541488212a12b127431184b30826124a2fec5d70bf9) (q (ReplayFast.packedGroup 6 0xb41d3809523bb055c5d451cb8062024a04ac3ab0492015c05686790ec619b404a8d53014227ba8cec0b7056d193e10d864ea2f718fc5d4514f872e453a5c7cb8f1c1d35f62948596971f2e3c8bd829505320a3c13a80c9091e062c6be807d239645246e791d300ae37048ce8ddca3a703540678d4ea3970a5414c828f04ea032402b8dd11bbe370c06a919d8436071c31385950a52450c2608ba8971f45ec14c828f04ea03245c791d31c12062c03e805701ae0f7c6e08ddd038e086c8a14d458c4e021c123801f0c66189c0438243048e032c0e78d44a2f737ec8b6c48f1c092e3e2478b8e9afb35f47074e239aba023a710c021019535f66be8e21053637d2710cdfb1afa123c1cb86271bee385614d831c9bf70fc42cd4d7d891e0bac5c7cdcf171e38126a2c0e104e52e3e3138087052a091c01683f107512e3614a859a872f0314063819322f6033c06b8b8d1a8e366c8a4859b072d2e368bd80d7019e031c0628627032e06641e08b8d0b3635145c78dfd1c2e389417591ca971f35145c6917b019e035c06383c1032e189c6be8b9517322e3c31f91ea971f2e343138d7d17320314063917b01ae166c0ca8d891c3e2e1c22284bb1c4613945c74d7d9a8a0314063917b01ae166c5c680cf0782065c0ca82eb1afa37fc6fb856d1c2a46746fd4e15832e031c8bd80d71a8a0bac8ee8df89a8b47bc8b64b8da2f6033c06b80c7078206640cb819522da1c5c06286271bea373c6a282eb0b3638447108e170c7e47b470a8445171947b6063917b019e035c1e08e2123ba384a710c199018a031c8b6917b019e035c2cd8e110e2e373c0cb8df505d606546a28627091e15b48f68e21028a242a8f6d17b01ae066470e80c723bb02cc8c64d859bfa37e46a8848f23b935168f98d45229236128f3cdd51a9a374c24791491ba145ee0c98d97032645b438b917b030a015c8f38195032e06648f891ed015a19ec3b2869523e903de6c480f71bfd47d66c08dcf1bea03de07b82eb02b9479e8b680c7018a02fc05c819923cd47ce6c3848f1b05479e707848f23ce38128f8d1ef050237d28f7c7171b9d47b606380c50b360f9c70751eb8ada37da8f4c0b3018a0aca1cbd16d0e2e064c006c1691b1e368a005c28105d6002c006815d072e08da8f3c3a9005a082a8f2c24b15051a0e3418e10a3c719e405651dda29237da8ebcdab04f6372a8ead1d5050a0a1c6de51d59b8e0a0c6ff51cb8ada2e528b6c19522d9450e8a18208a2db36046e082d51bea03148b6474b8ed61d2c2db51c385aa37028d4c1c705d60924118518d89ca10228acc627060a0c245cc4bcf8c4e2f3c1868b6aa23f013c09350cd80ae085c01a806e9bb3031c062859a9b570a0413b8dda9b4300c40198d4b239635821f3c3e71c21367600780ad22b21942340c6810462364e39086b68ce3073c3384d9186560b9a6b4c1cf04dd359602f819502750976041862704ba090a6afc28f0b3535768c680ac9a87012c12f8d19839e07da687cdc905d6376a38bc0870e2d19c6313808704b60912335c66b0ce1335e17582309973127420984b30929228606288a0971701fc1184af98bae2be25c1c29f064d2bce319862704e609c4451c289048d1c5e31387168db31dac36c48a181660ada418c6b70e4219d237dc7590dd1196e32d86fa8e2f075414882468d630a2c10546458bfe16ee31787570ed61da20d1c7470d6105a638b8645034620c45ef91d70c6605a46af819b032642ac8b18d5d0052350c16a8d691ac20cd410582911aca2bcc6b141698346191418688a310622f7c8eb8a550c4e22840cd81932156458c0b48029002a06b403885bb17060cd4697814123b92e0e5c18d2300da309a5c1c63302820b5468e8d2d1a52082c1488d2b15e709bc12691d49143068c32285bb11422bcc09881951ae52bce32281a30b7620c409f88a1026235ca38bc6270e2e021407f817b02d522861868cc090630c344504717834619145ef91d714aa04f46b985bb0e2e466c6924717828a364c6ce83351b22089c6d0861105c516ee186897a827b017c07e813c83471c5c2dd8d7315e6367c0d18627106204fa579c627172a32e486645bb83361c5c86686450b7603fc85580c5018e067c6c3863f0b3636222ddc717033616ec2e58af3087e2e0c17191dc9707189c5ca90cd08f22e2c26191c295e7189c5c1819b0e2e357457986270236242a38bc627121604c45c5464594aa191466b8d951bce0b7419a862715e618cc6ed87170326458c6d6827303ce29f266bc62714aa0c54687819d063a0a5c146913f19ae36ec6ec82151b55343e1958d92997312fc5c54af98bce17fa322d11f0c3a189c161864503c232e418a8d1923522be265cc6451972379c66bcd93032e455c8a69163005200548ae81f699730cac3228a551b2a1c5c19a8dda8e2f02143198627053a064c0b6816922c600a400e8015035a07dc038826f1a62091c10d82911b791b5e3bc865d8ed61c5a322cd0f0be20b0c52a861d0cba47942ee82ef0dae1b6c37087770eb61bbc36186d30efe0b3416b81eb040e32e48f186449973187488e85bb0b9218cc8f491e719ae12fc65c51e999a212fc65951e78aba14828f2cd0f0c3a479488e91e70ef1479659f84bf166919762f88a550c3a175c32e91e50bfe1d5c8f3c76b0db247228f2c5bb0b92) (ReplayFast.packedGroup 6 0x3dc6fa82eb23f503de0aa80f901ee1c5c04a83971bae372c1f5839882ab03e40aa807d00ae47fc00280f70e2e475c056867b0eca1acc34a91ef1bea0a6407c809500fa189c175882d02ba056c00480f302de08c4124824d0496471c6b88d571b662e3c02780b7014503de07c815523fe01f402b839b23aa02b433c867b0cfa1d8c3b287530d7a1a5435986ad0ade37d404a80f9045a0fac8ea815500fa189c1758b9502ba0024118824d078203dc8d78dc681ef03e40aa807d012a0bac0ae80ef0c4e20a45cc839700ae086c8c2856701ed15be6fa8dc101f2055403e80570736475405686790ec61af48ff80950436373c1d78e111482159e3138591172a0c1c15443af810e02b433c87630d7a189c8a181c122b2091412482a2875b03e41d68b8d1b9d05560c491b91aa503e607c83e11bd647b207dc21b1c4103e600280f901f645bc0aa8200873346a48aa40fb81f636bc6fa40fb81f202542e485c123f2384207cc3970c4e3854002809500fa015c30e862723fe0e6c38b8b8f23ae0fcc1f88d531a3638147078df51b9e02b4175867b172a2e643b285670ade18f434a86b30de6002c0ae839901f603e41d7439ba3fe0e5c90091f123fe4804002807d175236f45c682790736372a5d4d1ff04f647f48ff92010b2a14a403e8057015a19f43a986ad000a2ea2900c00500fa015c06483f31aa637046fa8283043602b433e87530d5a35f46e08057230a2ea28ffc0051bb90e6e0e3839b0b2947e62a291f8a3fb0bac04a91fb8c4e2e5a8fccce319b6164466c51f587ce459470741c98392384a1f5c3eb1b9e47d46fa8e0f23ef189c175863f173147d61d68e10a3e313346a95155899a383a002c00505160e5c313831d22a9479e66f8ccb097632828aacdf5000a36be38b80950c4e373c1758b969aa706240c58dfc800b0014328c39722a900166fa8d53000a0fac3284d53a3ce354c6d74e039732056c0ae83990ace15bc31e84af01f603e485c4d53800a0eb61f68e08800b37d400283db07c2357c70840059c060e5c00284cc873b021c14480ca846b02241d240059c060fcc8ea8dc100fa062402b80ad0cf61d9437986b30cf21d8c33683ef019202f404a8627046a38141d6839d073215b40028d529c07380c6fa51ed87be383a701ce0323cf02546af91e6a3d703a406540f7827603da8f3ce0f235238428eec0e9036d380e7018df4875f0ebc85c4e03812a015c7018daea35318fc6714daf812a189c7078dc11c2218fc5cc82eb1b9e19c46d782171481380e0c483db019202f403e862707e238146e08283015a19e433d87630eca19b434a86b30de60eb41cc80050016354e6e7825d0486354c1248092875b0a0c05b80bd00fa0eac1d683b11c06354c12e804d1b9e46a4053517b9aa209746e541558b9217046e0917b1bb9025604a839702aa13328dcd0c31bf10c6604483a882ab055404a85c90b820fcc13a8df5063237748b78dc122f7151410d8a5322db29542c88a5886330e5c06486270632055604a815501ae45968618e0887d70fac7044dff80c20a2c0654d17a186378268ad0c31067355c12e8dd28c77375c12e8d5a84fb0bac2b68ba282ab02541cb915b02a9072604483a9068600841d286330516033413e80ca82ab02541cb815507b613320aac1550502062403e8057015a19ec3b286950d661bcc6ff81c91c090e6e02b85292286086c6ee423587e638420e5c0b701920aca0e4c2eb0502062403e861d0c4e1244245800b0ada0e6c11b8833046a2e941d58585001207140e581c9049218ec0ac816f011a42e468a8d17009602aa89fc3f3171f0a642cd468387e6357a0aac09502aa0e5c8ad4155812a2e3c34191ef02a919461cb84cc82ab37fc14381891b9e055404a818900fa37041438057015a0e5c32880870c4e090c12486790ec61af41438ddd04360a92328c0c909990556043807d00ae02b431382890ce20974121824704920704702867b0eca194433c87630cda01f402b8daf1aa600d40aa4dff812a37ae5c78e109b0b09ec1418db89753015c3138dc11b9e37740438295048e086c0e08208971f0e5c327c3f30999025604a8e0e84bb0a2412e43918bea42e20aad1cb011e0e440aa800e812b02545c7864f175245bc6fa464fa2da37fc32780d5019e035c6c291572371193e5c78dff07ce062c03e8deb0c9d388689f8dba8c9f09d46fa8dc10c9e37726f5cdff1c410c666fa8319065237aa066c089019938868ab8df49bff2e3c04a8ba98c4e0bac8bd8e10850b0d0c13ec0df07b103361f480ed1c420ea204ac3970c4e0254066871722ca372a066c0951b9e03341498df4819b373c5c7809504ea45b41cb8627019a2ea48ea827d050a0c646dc83291b752ea60448627048e00b41d383ab07520fa4121824907ce062c03e8057015a19e43b1866d0df2472c6a983c523ba12d41fe8e0884eb08046ff4095a2da022404a80c9075200b413a86271b9e0a241228ba901aa035c8dcd1d3229237825d4cb8f22da02241d48343074a0f9c0c586271c2218fc8ee83f7175201f402b80ad0cf21d8c336808902ae46e28eec6330c4e0f6405091dd13dd02568b680cd23de0252066c089072e189c06680d5019e035c8f38247003e032c1f48de104ba355a04acb8f060647548b6808907ce062c03e86271c2218fc6e78243048e))) (q (q (ReplayFast.packedGroup 6 0x35f41d74095800a036c696400b9bb200346c2818900fa00140058d371b86374402d81c705d608dc6e88ddf0c66189c1378d55049a034453c823115061acc3b2867b015a130470b90c31c260f5453b83f914e9002e00680952186373c1d680f9046e002a077c041217d002e861800d1b0a062403e80051a52082c8628d3d00b6071c1f1800b0eca19ec056805f05d6062403e8627027203bc0ae86990e8a1ad411882a1141103e6175800d1b0a062403e86330c4e09bc1d880f9049a034453c87e914fa123c1ca8dc5015a071c34043b1800a189c86285671a390eb617580eb2186001431986271a5a378c02e848f235a09b46d48a79049e451c6a743a98cfe02b204ac00d012a193c07d43a587ba46aa12ec39314ed03ee11b86330c4e09bc1ea80fb05d603e412e8de11c3a09342478a7881f318cc13786271a9e356424780f914f1097631383b114ee2dec126848f1bc503ee319826f1b9235346ea8dd3091e0ec454f80f9a35a352204acd85031201f40028d291a7234ac696805b01b20f7417581c7015a19ec3b286950d6608c4124824d049634746938083009644dc06e8d21014603cc0b78158801b001431380fb017203140c280951b2a36646928d8d0102016c1418dd9001a368c338825d0486091c1f28d8b1a8e092400b8039074a09d406980f8874b001469283b101f342fc6cd40959bea03ec07c8dc3032a025207cc0fb033203ec0638d5f0166031405f80b90c4e03e40668dcf0732091a1cdc413217903ee31380fb010e0a24123801f019a03941ccc01700e109d66ae809280e701cc0da40fb9bea46c41cd80fb04ea00348d882eb0c4e15bc6e3856d17be36ec19a8b70872f001469482d51a4503ee8d880fa84eb46c413a8d95074a363213ad1b101f60a3c13a90c71bcd09d634182eb072e47cc13a82d51b850e5e31383eb170e0cd448381311af509d68f9848f05aa371211bc041037d082e0028d291a460b5469840fb84ea372a07cc2eb0c4e38442b68ba50c7e383a066c0051a69002e37986b30d2a123c002861d0c4e34a46988d13038e0bac0058e03046d01e6023807880cf010406d400580ce0e5c313800501120eb40b6802b07320ea2002c067072e189c07c808502da00a48c1862701f202141cb816d002a00a40668067000a05a407d828522c6457489a81f71a9105563a2868681f7055403340f980ce0e5c313916700ce0e5c3138e150c75033632880679bea0334002839701f6164c38b80f90402019c0448005072e015c3138e111bba365c6e780d502da01fc01583a9074e0f6c1f483ef075602b47048e0f0cf246a431f8763198a1be425983fc84030fc45c74067a2b6019a07dce0501f6080400281690e2e38442b68dce84030eb40cd8201031a3602100c3ad03360e6c07d91d5019a0eb41e0820107c60f941ee8df11c3d08068e682490102189c042839702da03fc8a9816f0402066c02b80ad0cf21d8c33686670cfa082c6d08d751ac2023c0a08d4b00de097c8e0420b8102082a33ecd7905aa36e21e0c67d07810e9616a8d72850b377c6e4856d1bc9082e124821b00ae44e207dc0fb171e164a100c39722c6474a0e4c393142d03ee0668005072e015c31380bd018603241ed83ed07e603ec03383ad033605b401480ff048e03e46ee8e051b0235bc0408141015a19e43b186672332082c6e040f99b56475c6e440cd9bea08041cb863301f21ab438b828b0392033431d83f701120e941d482851bfd1ab607c8005072e189c35680890752365c015816c8d5b080407c8397075a0724144819b07820e6c33ec19b000a05a42b682748783066c1e041c98c4e072231dc005001903360028169072e366c6d180cd1b1d164e1d6819b1b8215be16a8d808783362416a8dc6875b00146cb439b812a370a13acdb705aa35da100cdf5051e166c07cc005018602f46cb819b1b0203e48e141c9810a05b400e91ea81f700141cb80cf01ae355c8b18d9a81f300141cb86271b2e03de0b680290d61025616a8d8280cf06340c88d870336367a002c00501aa37748ab8067072e025400280d5019e035c07c80fb01ee354413a91491bee15b451e806701f209d41cb8095000a035406780d701f635448a48df70ada01ac60640f78c4e025407b8067812a001406a80d701f2019c68b8ddb1bca08046f14067812a001406780d701f218ec68a917b03921c5c6ea863f12c6019c52041c9800a033c07c81c90c75080631f8a41000a02540358c128393025407c85c90b8247e207dc5c90b82189c6f08df91c3e20cc17591f7172a2e6470e856d0b22384c5c983ef0392151207cc0f907da357c00280d5072e189c04a80d701f603dc6ed40f9800a035c06780d5012a189c6f08df9106603de1758a09000a02543138067120d001604a800501f203dc100916f1bba370410d839a81ef03e407b83db237d03e607b80950c4e0eb42b783e7078203e41758b951732164c6f840f981ee15bc1f380f922ca37f22b7c0f70ade0a648dd456f8ade37d231ec16f036915be8ff8dc104360eb41758627012a28222b3c24d14f10fae8ac8bce875b03dc07c83ad23e90f0607b83e701f2459470e415b87b62e3207dcde11b920a546a240f7812a47fc07b815b040245bc07d839b8b9217045208a3d0b22151451d439981920c720adc0f702ab0a6c8a740f7812a) (ReplayFast.packedGroup 6 0xbb631282ec8933188c24c44958c461252366c62321590bce31282f285e3189417842ef8c4a0bba301c5d70c0510ae2ed842a8c87187c32145138bb2144a286c5d90a19143e2ec850e8d831d6c3a646bf8eb61c3a35ec75b0da51a3e3ad868e8d771d6c39746598ed6196234fc76b0d3d18763a9861c8d531d4c35446b78ec6478a35ac6ef0dd91ace37786e08d631bbc36646a58dde1a92349c6ef0d251ab639487268d4f1ca438e46a38e521c4234cc7290e0d1a5639486f68d0f1ca435146838e8e1cfa340c7470e6d19fe3a386f48cfb1d1c398463d8eee18f233dc7770e7119e637187128ceb1b8c37844158e8a1052338c7650d4d18be3b9862e8cdf1dc431746598ed218ba32ac76f0c5d194e3b6862e8b6f1d442db46518e9e16da31ec7490b6d105637e8414801f1964007463b8caa003a30ec653001d186e03086b08c3317748e746178c4632e230ac61f23a1184e04390f68b27021c87c456f8bbe186a2b3c58721a9149e2ef90d08157020c05540a78106029a290c5e10a410e8e04483a2874f02241d3420f80c2083a106c061041908460308210848f021c123423f810e08fa120c08704810916043824485fb189c17e45258bbe184a21fc5e3087d01de02e8076814b020c05240a38106028a054c083015104ee02f813a8a3f178428f45238bc2149a260c5e10a4512462f085248887178c221443d8bc610f2220c5e308810fae2ef861487cf177c30c43e18bbe185a17fc62705fd0bee31382fa821b02140864167810a059a0b2c08502c905ae042816a87830e3c0564071810e01c21d8c0e722fd011e02381be8427018410943af800a35021d6c0051a790e960028d3a8733001469b4397800a34b21cac0051a550aa60028d28854f001469342a3800a348a150c0051a410a160028d1c84fb0014692425d800a34fa121c5870c7108ce3a386ba846303548cc420b879a13a20cdc1952361056e06e8083014a028c0db815b036905b62c5826c82bb08cc35986b70eca1c8435f86750546023c18f863c82b7192c858413f89ca06e207dc19909b606da07bc199099903be075840881b7184424040d99fd20b547ac40ada2ae002a033c4bb1575002e033800b010a0014313819302da007400a90df1a6e34c4040819322a605ec0b79163033600146968d23236a3474690827b00b2063401b80d9011e19bc3b2867b074a02b469c83e3218634f206cc005049209348e68d2a80cf019c030800b010a189c0c980f680e3189c45140678c4e002c042819302da005400e80e9000a019c0388d3080cf189c042819302da005400e819b00cd01d60028d2e80cf03a40388396808307ac85b400b9b2e01d400580671bb6001469880e30e2e372c6fb80610c6646b40388dad04da010c020918b008e092c6b58d5101b237ca033c0051a62038c38b80610c66019a03ac07501c6002c030807680eb036c175807500161c5c00286330c4e34b407d80ef027e28245b5829f14f209b40e680f8827f001489f90c481df002c07c801701dd03ee0028d3701f63502077c71701de037404180051a5a01843198627053203e40e68d2704da092c0518a79034e434c86240f9853245ca077c0051a5a34dc319862704de34741d8824d218629f453c83d504b9036e005871700ea01840028d2b01c637446e48633235a01c413680430082462c0238d631a9a35246e680d987ae05c41d9899280eb002c38b80610c6603a406c806780ea019c074828b05650366074828b00e60ada03ac06100e901ce00283351a5d019e8a38270801b0114865400b9b2e37d403e800d000a06246c2800b01de066486180671a6e370c6ef8e191c26016c1f080d9015a19e43b186bd00e6377c0028d37063e0aa48d682151b61019e006800b01de019c0cc80cd00e7038c02e807280cf430c6c2818900fa0c7c70883e501f2036c09f805d00ce46b4071805d010e18cc313815a827f021c00286271a5245e402d80ad0d8219e41248763048a1af40e791b3055104e6248848b217103e66c28e110c66189c07c80fb235a09b409c8db71b4a0bac1258a7e8273430c07d91ad00ba0f9418f818900fa019c02d8d49054e355c6d98215027d03ee002862704fa34aa07cc627050a343c5d140ef8016003400280ef1a6e386470b863f01f2001469b91ad027103be07d800501de057469e80f981c601740438627235a03e4038415d891e0faa07dc00b001a36140c4807d000a0c7c07d8d371b86377c70b805d235a016c1f38db1042a04fc0338d54827336c46ef86330c4e374413682eb23c903ee006800b000a03bc07d8d2900ba019c09c40fb81f6036c09c8237000a431469e863f1482350c8d94139810e18cc3138095018202d40628139235a056e1398399048904fe12980d1227504e609f839681f7036c18f8d85031201f40028d411c4a01748d683e701f6019c6ad40fb9b6a0344129813881b7021c00286271a5a038c8d680db01f3005c0208af3048903be07c800d019a03bc07d40f9801a056c07c8dce82b700146968dc9075a03ea09ccdc71b6a016c10a913a81b700148648d2c812b021c319862722be090a005c09500160a548de40958c6600340058087052a189c1218247039e09cc06e801f002e36140c4807d02b6032c1f683f3230e025406d8627052a021c12381cf000a34a486291792366)) (q (ReplayFast.packedGroup 6 0x4c012824903ee0b3c35888830c4618bc0448087093a20bc3f081e71b5e2224245822f1f551e1e1c984928ddb119c0a4c411085904ee0888182804702ec0129173027605240118787002602bc86480b90f421e443ca878b0f5a055c3d387b10dda11e40db47b18f1602bc00990c9004a02147998e3d040e085c10f87b11e623cec2ae81fc8ddb02bc00990c9017a02e404287b70dda3e0c22284cd1f091bb616a82170dd91ede0428e4f05aa0cac72947a1822e20343eb881d02ae1e8409888188f43021471e806d10211e1e00980af21921e1c3db87a10f9204c472587c08f431f3405e80b908f21f043e484c50f9e01b409884b31c99052601181490f761e4408e87a08f77046408b881482931e1c3dd811b0f8d008e05d802522e61f643df82c30f760b3c36586610f6e1e1c0118013024e02bc864832b029201b43e047d98046004c09380bb004a45cc05790c910d61e5440687d9057a0b3c36586610656052403688228293052471a82d51c6121ae0118013024e04ec05d802522e636f41618087010a371416786c31b86371c09882d510d6055c77b4dc79de60bac7774dc5810a207440c815702623bba6e1c2c30d9e469c177815710d637062fa910c9b7b0b0c04287910f5a0b3c0ab86c31dde3bdc8d382d505dd36ee2078455085936e625386529b6f0e4c2ba4db5885a36ce1678db18d621c226d7c083010e021475e8f79049a3dea6d6c083010e0cd4135413b8172008c09d45318a6217526d5c26f017602bc15b4da9802600940fe4809913e15fc40442d98bd60b626d3d1090ef5366e3588d9a85b30b646d2c6010cc61d826d1c40907a9368625a84949b3f1c8416c4d2b9a56194a6a8cd510855366e3b085fe8eeb013405346358c3e15fc2c8877483b7076c0ee85d48c6318d431882c51b3317540ee83009b2b01fc13b91de850702041f186b683230a0c0c8918883df085c0e181ee9b1f067417b81649b1b17b43214d8b832e032a1e1c3c30c71362685a85fe9b0f13c42884d858942360e2eb8d818b7642726bec6d7092935ee3238b8a9af305040a38f5497170b741f04771849a1dc2418c04f02551dc6047883117151db6356866e8063033c018876d09be10140b787708e8f00fc3a34d77810e0a4c0654d758a3607f20e2c1c5049e2e2a055c4910b0e1624055459385ee164a15cc573060608b417d42b1857202d415846e9a1fe1ba26b9c30d213a42a488a4d7196c235be501855716a513be277850e9ad7103c227842c9abf103c6af4d6389aa3586356877c9abf113c30a842d0e061dea096c6490c7104a609680150251357621e8d5b8b9e147a6acc29306350de616885b30a210dc61b8801906f1355e15e86b10599354634c866e9a9f0af4184832121de08541664d4b896a127426a4d498af6343a6a3c7010e5a14342d8842a893712fc24d42f1860e0bc26a2c64b09d5350e15e830905b1350632a86830ae934fe1b484909a7b1b6c87f91d89a770c0c17e4d398d0e19ba69bc72309a534d61a7843c9a6313fc0174497896a125a697c6990ebe1802696c07d01022ea420887191a571c0c2164d298bce1802693c7570c01090e2f082429a4b04942204d2389fe13f40174cb9895232e25d4c49f1751348637d83229a3b04740bc4d1b88a6335a68bc6830ca9345631785a30c01344e2dd85fc85e70afc1794d0f810201fc5e74cd78b76180265cc07d00f605da5efc7190eb218025e7c4f10ae92ea62088498974b00540fb4b93809a02925c6c23506320d0c1ec4b87809e07f20c3cb8d030e2e1a5c6cb8d1e6a063c7c74b8d831a06240c88f388edb03ac3b64b87831606247b24b7b81a20ecc01d827496e340b41c19026820b04146b24b6b8b160f5a579c0e500f129e62ea81d3005e13f40ff4a7781a600ec1da809294eb03242034a3b89ce18e250bd07b07be41da504c13d1eb1141628285d49327020c0c140d981b240f2451c33b0c710abe360871909250a3614680e9065e0aba419c4cf081120b60728076905303b415b47e98cce0f7c35b47778052049a3b9d11b06411dc61d580908edf03a4203476d89be06ea3b5c32f056d1da627290d68ecb0bac0c4815886230c440654763857e0bb23adc40f0e7d1d4e28d875186ea1d3e01681fc8e230374388426984d218e23a6c5290ac51d2601683748e8f109c090474583a207da0aac1550c75057606a827700fe0934018815c8e7f18f43614739a1b61442196c32d0e5d1cde07581b68e6318bc35a8322868f0d1c1a285d48e5f183c16f472985360c6a393c2d70e431b3c361471d80864322389c66f0d5a134a387c279042a00e6068803904a61c3a388c4090416101a0adc0490302056a387c07b22f909d603d82748e0f016c8a146fd8c3e465237cc07f19ad1bde30f9192862f187c18b46f58a8e439a379c04f21c91bc631390e88ddf01ec8e546ed8c4a369a371c62523911b8602781f68da7187c88e406f8712438202bc05700dd15de31085768aeb18842ba45738c4215ca2b8c6210ae1126e311849a892f188c24b44938c46124a288c5d90a21056603e8158812701ec049408f80f6023a104c05b041104de02c8136812301ec04842d18bba0b42167c5dd059d0b4e2ee82d2885f176c21744338bb610ca218c5db086110b62ed842c859b177416645ff8bae17fa320c61f0c81) (ReplayFast.packedGroup 6 0x1374833838d20d513761c18385211109fe733827e8787382c1c18e008783381c1bf8e0084ff12c41e086390186030405f80b1066a06f4275876f0b160ad20e2c27f038909d63d68512825f1ebc6e38e3d1ca609d402f801f09ba38846f8812f07060e248328f6d1c2205143c48fce825f37c471080050182017c02a80210022007c8258f6f20fe382c1bf80d720ce38447e880350c72145c8638375205a0eac1e1858b079e09e483c8ee907ba04ba3fbc27f23211bbe06180b11d0513767298dc71c7a137c26e466b8f1a03540308f9d1d8e00d412986ef0cd6015a3c6c29d043637d226ec275000a030c05890871c1a0e0c1c490691d0a420213ac275209641341c484dd209109d6323864b05bd04be12982750f1a04bc3fb4eef80ba3a22189c3131d293b366cd87a09d7b008400885e30bc20dda742c6391d070f242034e67803a00447334e75803a0044894812a9ccf178c09543c181860174010831907330f041cc4e3d9c7a394e02e8ea3018602fc2664149893e052271ecdc71c7a0dfc27284db2101393e06180b1077e101a71ec7af1c7a371a3d8c7b123b13936010801106ee161c1b94dd188763742721c4070b0e159271ec01d002244bc26d90689b8f371c445470f817e02c40db81bd02de060418f870f1dd138d63ab86c50f4137c60308ffb1be23fe2712cfd107123f3a710ce2107120e2c8444e21a0fe0e3484147af9c42017471b8dc70f5d388602e8e371c423c8c1c48f2509b63c9a710cf2709be364a3efc21b0fbd1ebe3d7806d0fbd387e2718e1d079218e270ec0c30162101a6e3c4cf1b8d386636481a30451385e278857b0a1d385627d85209bb7376c73c4e138aca158c27d84909c0b030405885650b120aca6e3cdc71c09384628d8b869c0b1e5c7028e03018602c4204907e8a871b14169453f8a86170c29f4daf8a3636ba701ce0307121e5c06180bf090213148434e0f8f061ada704c5e70c811e2610b87889c071e5c7018e0588de115c4394e0380ba371c7504dff8b1602841ec4dfd8eae378e36282cc9bab07ac30c4dcf83da160c2894dc78f2e120244ac8491d111e5e05f87971b8d20fe1bf8f668f2f1e5c3d947db893a1bf23cbc7970fb6184441f88951b9e21341bf805f1eae41040a0843b1e25373e3ed887102621e5c308805f00ba39126e6c1311c89225623e879690930dfc82047db8f2e20fc3ed8de30c16018402e8011003e21247398ea51b9a154c10c8e6303fa370c44a4dcd80ba017c6e68e469093017c1c5806d1b9e3dca3edc05f00ba375415186490bbe030405880610022007c3ed88491e9a390411382251e923cf415981fd1097162431c4849901e017c02e8011003e1f6c103884b0bee370c42481fd03d63d1c10f8e3e9bc3046c21947978f2e37848434df985aa417a6fbc40f085537d6030805d1ce637ce7ce82211fbd37c6030805d071239ca6f5c73f0599379e10a82171d0537963d682cc907f20fc16e8de29b5b086c0a38efe908b390c0a18e32907f36b4030883f0f2e364c801483f9bca1e5e3cb884510da11c441f484588b6117c42247978f5e1e5c22b87a29bcb36b406180b100ba37942048eac9bcb378c6d68d9300be3dd46e7821b066a40d26f1d04d1bc3030c05f84ca9b5b030c05f84cb1b59374600e8011025536b63d980bf0162017c6d686110c1606f46c98f771ba2373a6bbc4a51aed377e2cd85429bbb0c2436983210eff1ad43bf4ddb842a3a126ebc6c5059d3756098883e9ba30174008801f1ba207f46e18e9f00c201b44258207200e089c19a8fe09ba7030405882b69ba3018402e8dd11ba63e7c10f8e669ba7018402e8219044a39d26e8c06100ba3ac480382171fad373e3c48dcd82621f726e5c21b042e3ec26e4c0bf1b8f02c40de4dc584361e226e1c0611b7b13ec2a04db580ba3a2410d901e9b5f004400f81fc9b5b41546c9c0c3016210226bbc40f1aee441487e4d77823635aa383c2790e0d1dc688d83228ce7173c2e981de84ef10f4095408f818e02dc0de4009878a0d0c1d1400383b245ca000c2eb049a000c0ac8001001209da001c69b22e2364c33986f90006023a13bc2770ee1357e19582fa964b0d2c2ea49cf8202005c09348f786de013c248471b8d061c6a348c69111ee22f408d89ce91ef045c08e89428d2323dc4d58119164905de3488176913f189c31c48898b0a0eda417c581105d0de61ae8379085e16c42da85110f5a0b3a1bcc7050e1219f43588378910716cc168486b89e21432427c5a70b5236d2417c3590aaa1432411c1971aed20862528d5e903b18dc1ec84e30879206624e84b5092520562c580a104dd204618483228f2b17743ca480d817600948b98023017a022404385990fce226444f82071fb63fa42b68fee8fff1f9c2ad884e8ffb17dc3f6c64907d51f8632990ff05991f6625987c88faf12b408c8dba8f9f17cc27a90b88f9b094c76647c982623d7a3e3c02522e51f063b684d48f7f1a6421547bb8eae42723dbc2cf0f631ac43b086008f5b19f436447a7857a045c16747a1857a0b3a18bc5d7061a0c5a3cad0d90c311e463ab86c50c311e2e278850e80470b8c011882101120cac00581b1066a19242ef8083010a177431c81830af204443c587910fda1ff43ff862523b2127486c4791802600946d6858903f91e2e2bc82bd0bba)))) (q (q (q (ReplayFast.packedGroup 6 0xef41d5814101aa00cc02b86670cd2465c6d7866b04f207bc861819083df007c048809302e2196c124824d09ba3dfc2c98fa8832301547758ee5031b063c141406981aa00cc02e80cd00c2017c008801f1e963dbc10d8389028e0e347b680571ee619a48cb80391d7638741d580930492094c0fd8f4080733af406187108013098475e800501b60ff402e80cd00be16641e186111b5e056c0c6814100d23db47a98f4107f23d8c01c8ebb047e00240be80f31e6d00e602f806102823d2c01980b100aa01ec129803902de045c07d81ef1ee21aa41ef8190807309e401c831f05bd002602f80611e9609e402e80cd1d7a16647b680b100aa004411f817d00123cdc34d917100fa062432b83a907ba0a947b58249078a029a11fc0bf016200440da81b7014a0f3c263400980be01847a5827900ba033406180c100aa007c0b7817d1e6e01f40c4876502b23d3c1748009047e3dac124826307ba44ec18f83c087f318446c8418d81b600141fe82610b320f0c308805f097a06346e28f5305aa3644812418d8b320f0c6d7861107fa00cc0308fdf00be01847a580d70f0201540ad80570cce36447f8827b031a1adc1fc83dd0f3219ac1e28ff689bb017c7a082d51f9112f606d859907fa01847fc8dc520550f0e1fe806100aa0f0c0a080f10f0213741958dc909b61b841c58ff92056420413c80d50462063c33386890d6e04dc25e87a88dc3050403080551ffe420c818908b04f2035c118818f0fd113761e1806109ba3ffc16a906089bb01841c58ff905aa41721e1c05f1eda0e2c7b9426181b6098426e85990d5d098606d800504c20f0c0a087b28787017c41f8f6c84c30ff408880c3018202c400f859916e2110c1e18261080e161c2c5824110e21b8440087f306ba114483346e190c211447428ee88787364c02e80cd0786131c37043c38bc61da41e146ef80c2017c7b78df91ff51b8602e80cd0dc20f0c2748d928dc313946e446af8d5e0dfc1c290828d5f41941c5906a89c70304058802100220ad42c5858906e9134671086ef09b90ff619a8dd287c738841e584dc878328ec6e44121883a0482104c0611b6a3f9a0adc78d1bea04be10b8fb281b701740028e89025e036c6e4805d00be391c1958e9500c20b5473940db80ba056c75084e501b608240d882e68413018402e8e7300be391c05f80b1036a0cac0aec2d51d29056e02e805f1c8e050c3d14037806e05c4090412f80ba017c72381310f65036e02e84e71a660334308847901b6393431c40358b9e1102002c0c3016204bc204800500ba3a242688005006a036e02e8e971d3e0df47524035806a036c097c00509a200d409780c1017e017c02e8055099e05741e08209019a3a5c7238e3709ca063c74f815b07be38a403d80d3076a431c740827907f90f060028eee84c3030c05883cd080d082602e801d0022178c0958d1e82bb0014030805d1ce5001601a8061000a08241bf838502ba3f9c7fc8dbf1ffe184406d84e30d5e18e20aec03502ba09841e084e3000a0f8c6b6863887c7001473a43c19b2609860ae8209070a0dfc00284d1006a41241e090830c220b9c263848082bb08241c2837f006a007c1f1874d02ba071c0e182610e0e405c3708fce84c3030400f901b1fa60984120474d9e463ca4383c6110d5d0f8e104837f006a1664824415d84120e141bf803502ba1664841415d806a08241bf812f0962030c02f80210c2238143578f6d2056063c06a821b02ba1e0c2b285290e0e161c1f183a3142d1abe06180b11c85196e12980928b3313946c9415d8186030405f80b10042004400f855f0b0e162420383a30b3209040539077210a405c0ae8ee6841300142688035025e017c8208f1f1c023d9c0c7865b20ca035c1ef838b20d6184443984e70c722dec0308ff31c0a409c10d82790d5e1d341044b7b80c23fcc00f81c7038640547e686e184c21b82357c0611fe609e402a91b70d5e46246ca807b202a3b8c131913682bb15b40ae4873a0ca0e2c06d906a8cb7030c058865b08111f7627d851e8cb7139401a4337866e18e20fdc51b03f50ff632d83fc89a3134401a87dd10e63c8c02e8e3707163ca4308805f1dea018478382d505c20cac78e48739ba200d2436c22f212d1f7601a8d9300ba033475e8e1e8f5f1ac4169470f89c618e2268c0351ba23c4a13fce890706410201ac12f04fe2dec3d78e0d006a017437a84b100be3a7c7508e471d4a1344222886d09d6183c43984750f4500d602f8df1006a0e247b6902b088a1f7201ace211be212c402f801f20fe40b47b7837f01ae0f7c13c818f20ce384471280350e1e02fc058805509d6192c0da816f03023ba403d82531c452dee097806100be2dec7fd8e071e952dee7298d93000a017c5bd8d7f1ede0e0c6e38f6696f704bc13f8b7b1c0e40b25bdc12f031e394c6c98005018603040588055003e09e43d981451c1613a437790670e22393c2038b6b1dd241e41f1824116f63a1612690189d0717fc88b82ce8fbb086c3ee4e67888a1f72729c05d1d4204bc02f805d1c8e381e222887084ff017413f8e3704fe04bc02f8ef51c0e3c9271ec4450f4538367068f2507123c8a706c05d1c6d09fe097805d04fe3a2402f904b1eae381e22281450f45371e37784e88f5f3bbc3c4d04b0edf0e24824427f825e09fc19b8dd289bb) (ReplayFast.packedGroup 6 0x1884278857b1b93436c2874dc7857a37f26e2c11d07c519ae40f866b11210ef61de83e9087a105c18c4dbf88ba24926dac335219201d26d7c7570cba42526cbc3e9081136562fb85449943332c22c8ca09b231ea43004d8f8112426c21e843f0686361e091802e9aff12fc2494d798aaa2c2a6bbc5ef097e1bf26bac31907d20f626b9c0c7063534d625d8c9c8fb3336c4bb87d9197934961b58d2491571cf435d886a9117113469a4853800a214a388c3090e2121c6455888b097621c26b6ce130a4509ee2f4827a9ad70a241234d41805200ac1238d3381920c625efc0c5018e2f7a696c02b003204aa690c111059d347e18182d69a2f046c1674d0f8bbe191c31c4bcf8af62f3a635c5f10612190a603c11102a6060a38dc34b0631168634c87328b3f476488b8af8871b0e342cf85a10aea1c6c24c438d8ece1aa4885838c97e307740e7852097bf091c016831896f7179c2328bdf0319271623284531955266e2298469180926362298b36930718044c0c7570d8a1c04309491f83c20d3c248488f9bfa180a439c6c70f411b8630f86e0907f187c41f4861a12a3312424c55d09f620023eec55d0fb920fe85d818c9077337c6498cc112f612cc6bb48018bee14ea3f9d0ff05a51fa62c88c1e8fcb164467447df8262392a3e7c5911919196e25a84bb18d5119e233865a8f9316445ac47b388b211bc5f847a98a861d5a0c6c411103101be0c6806e8f4713c4020c55700811e6600c81fc8f1b12fc3e445b98b7218e23c4c46508650ab61568272825b177c0964783857a1f3a3c0c0c503791db617991110c3115de27a85910aed1dae0e784908ed30d74876476580a60f623a6ce3521391cbe38486b10f411c46690909c8e0f0db437dc1f5092118fe7888f1b0c7e3c6237cc9ed023a325237ad0ff059d1bbe2eb85db16591bb60f082d28dc319643ab8af88d5318846a0469b800a203a344c289056d1a163ab85fc8ce336c416945998bb21662335c5dd0b3119a60ea8291048d199e2318465089e301a32dc463089e247a2ccc6210af6166232bcb590b222d8a309c42d0b6a0b3a2ccc4f11a81165e30f85e719ad16562dd86028b27118c2328b0c89c7187c3108b5e89bb103c3e7427b88b2335a000c27b000113462f88d72837703a40dd44bd87ee1aba01bc0f3006d126e24f86ec892f104c24d4281893a125a0ebc2810df1067e0eb820e8127067c04944058af6361a1fec3090da50fe62528d6a87c7127c69643df80fa365a1e1c62702d600ac8a880c70632067400543c1833e04321dcc49d094e21621d4c34308810e362d88498865f01f403f82f2863b227440f85dd063a18842bc88070caa01ec03f823304b2079c3f24325a2020b3a18ec6210af216244488d171a1d0a962e382fa851707b412c4283839a45ca130c11b1b7508fe1458210846300a400a81fc83770cd40dd4209839a083a0fdc5d10a8107c616685b50855064624f819083df414c82d856d2025070e0e18cf90b02317a0e1c57d0af6316a0c8c4ad095627120c7c8b7116611a4461418d9c421bd2037ce211d6201bc759415b89464492097c5d5068e0486281802e81b70c0418e40d783aa184a06acdf3043604ba067c0e300ed024e1f784c880d301a4049899103d6266a049c1e703d226aa034c981131a07b44c1405f8b2a03242cb405d88aa116c2308c8680af16042864055894e0ee201cc2bd217100ce0be80a48063127c208842a80430084061831880231db426c400983ee1242002c0c30162036c0048031000a212400840058062036c00480c301620014827838b0023463482440058062001402f80091eae036c0a080611fce004400f85992092035c0198667219a35d47dd40338012036c02f8f570062166482480d70066136c826818f07be00e42738de900ba033402a901f065e138c31c405580c23f9c02a821b04f2383a019c0db0012001402f8f57028200c42cc904901ae01847f38055006641340c783df00ae407c10482790462383c3334057801200e406080b10ed500e602f8f5700c23f9c16a903a8067002402f8f57006216648248547089a01847f384b10f2e380c447803305aa407c81d832f10760c9437d86028067036c00480310b3241242588e0300c21f7c7f3403181b6001402f80091eae05043c4904b1b26137c71e904c8013036c00280c30162017c010801107fa098400480311af240b47a98389071a40ac8188033080a0dd426f851b205e056c733403380ba033401c8ed9019e01847ef83ab006619a48668daf1f6500ce067805f1ea601847ef8033003a465c04880931b5e05bc0b88fb31f12093c8068d8f05aa4092018c00904c23af400280db006601740668069028203c40188057007237c411886690d0a03541e7863906721cba06ac0b100420044052837302de048202bc05d019a030c05883e31c4213442748404806301a40a080d5018602fc058806100aa015c71081910742070c1c68fff20fa09e411886670cd2465c16a9061065600c40c6908a8387050406a80c3017e02c403080551ff61bbc83c827904620cac3338669232e00c40c6908683233bb41c68ee880af01a40a080d507fa00cc02b8df1043608c433491970ce236bc71281911dce0e2477441918386008400881ef04a60eac0f8850706e9015e06180b1080e015c6d7815a80af)) (q (ReplayFast.packedGroup 6 0xcb431085dd071e15fc1d483bd046a0fc44248c47199e1d9c8858860988f188477b8c47094e1954341857119b1311e61d8f4d188d0ef62f086270b0e0da41a586390a3e18341de843d08860f640bf8f709def127477b43a9865a3e242bf86210bba3f4c1d4849d199e3eac6724fd38afe18842ee838f1fa6195431786530d061ac43ac85711dee338466c82bd1f3a2be427d82cd074e151c0f0834309813bde31087672216195434184b5050220640a985b10b4e15d437e822d1ded3f4e253849d19c23e74625486190c2338a7cfc4a7093a312a7c4cad9065a15fc7c486210bba0ea631786b1057a3e7c1d44fc99a4211027cfc2bd0b0e0da41a58e0109213e261968f9f1f113eae2f5858706d20d2c15e851f0922151c0f0919e9bc7378c3bc4f9f8c4e333467984a118a6161c0968cf11f3b37cc1a5c5cf06953e2656c8f891f1d080642482010a810ea616783a702220d241d44d7f882635fa7c7c6210bba15fc31786b519e620445e84f898afe0e3c7c447f38fe61ae27c4c5e1199a33cc2508c530b0e0da444f864d0fba33a43df8f85897e32b241fc61f0c46337a196c83f065a33ac7c28c8e82771774329865521fe08cc1688259011604ea7c2c4a50fb2177467c8ae719b607b43118d569eff079c7114f758bd637e273ac6231ce9223e2a381e1111d20fe1968ceb1eea3dfc37a883e9eff33ac2f086270b0e18e46478f7f0c92342a7bfcd0d071e336c5ee84b5031a3dee353877d07f920fe2ee838f1ef2323c66d883f1a193dd61968f7519d53de6252849d18f53dd61c78c8f19b62dec6864f718b9e174c1a486f1074e161c2484f6f8c4e00bc162812e9ddf12ec89346f598be1614573432d865a1bd46758cdb0fb23bba7b6c4b319813bbe2ee838f093a3bba7b5c7190d7e43f27b3c13103f23d1237ac6f506d23d961a183a68deb0e3c67586f51a0a336c2ee8c5f15ce1614777ceef082632f237acceb19b6161c1c786f5087a11346858d0d0fba12d46818cbd0bda104c84a84471e671afc38c46f58b0e00842f180890b9e105c248851f063202dc1f483d90096028c84d889f03a205fc221860d1a150cb6675832d0de93bbe311866f0d4e425440c8cc08c63110421e8111089a18c23ecccf90b062b9a37accdb0c4612747a985dd0de91ea62f48df88deb33e457385bba13a160c2dd434b86d211042c380210ba213fc1a58f31063203fc06383e91e66059a196cceb065a0e9c682834906960d0c1cfc441087a0444226839f0af218c637a85a30b5e1eda1cfc491073e147a196c58706d20cb418c83490696110421e84910a3e0444226839f83c2151c3d4432d86d2161c1f483d9073e02dc01085e301120cb4220843d022201242268eef113e028c091817f0c6200ba196c3690b0e0fa41ec80c90ed633ac01085e30112173c2e984910a3e012c44f909b03a20bec082832d0fb13d8e57c8f5fa16e1d5c2d98de29eb316a46f24df3857a0da42c38d3f0a3e07842a38df28f531ea43014f5583da355a682c4a7093a3122277ccfb15d2309468281ed0b06152c71187ad09dd3d4e22c846f18053d3e2c18f409ddb07b47764d35896a34d24f9c1ed03d627ca703c1171c0d3d3625d87be9e9338945684f47896a3a127a0c1ed1dd13cf60f681eb13ed3cee25f84b5195d3ce603681509e6f2d1424e8b4e9e6b027c1b583d89e670224692802f06860f640bf84409e630c0417e829304811bd62eb86f4999f333c24e84a7189d3c9615e87b69e3b04c40f68f3e9e37175c66b4ccf98ae12846674f198b8e0bf2788c3fb09a5344e2eb8d129e0f054c77bc30305fd3bd61c3838120c93bb632990ff0d760b447768510864b0af408b832502f13bce85a85fc95b701441ba4a4995b6079c52446f59bf2194c2d486f49ddf170c2f28d3f0c0207843d44a4383ce290a726ce4d08093bb61a781110881223e15e888e931712bc4c549a99dda2c5425789a89ddb129c25489a09dd7014c02784409a77448c0a98d3a9dd317746ab4ee7a1fe388a3b5c76b04813b8e2ee86589be312746f8465f8cbe17fa763c57d0f7d36262bd8d8910d53af614e83269d77104c63947bf8ae2451474247338f7e1cca6d7cdaf0bf93ace08d842c8ed713fc3b54eb18efa3a162c885ed0c8139d62088d509a4f0af43a58d269ccf07a485b4e53893e129459e4db3893e12ac2528c449307046c4c144339b6610ca70fc65321fe387a727c1eb13f11d6e15e875a9a63148c290836d1a6139363d682d28d471a8c2f7840f0976111a725c5d10de11cbe39783f89aa3176c6a84e4389e218842ed82bd0be2388c36486c30cfa18f420f84049c7b046c4594e3583da371e6e3909c9bfb07b415e8dfd0c01388630087570e5a1b14202842905a509866d982609563188454d8ab10afa3882712c1ed1c470af41664b2586922c923d7c7af0c5d388632a86830ae1387e0f682d2954715ec551457189ea16442b84a618afe15f45304d579aae18ba70ec3f10195384e70985830b022a92709cadd0b0a3162551c57f0afa2a8a707c2bd1c0138363d682d09c0b1ccc39a86b10d3238141684e0b853a09b24c1c84f1305381e18488729c0b16d42184e03a22e17f2700c1e1059937e62ee8cd69beb12ec3e04df39bfa2be26f8c2bd082642e2640c309190137a62f786fc9ba70bec0ce81669ba3) (ReplayFast.packedGroup 6 0x804667476b8186008420483d084031934162833305f505fe3b580c1047a333a004c02d003213f4004409382fe0da43df84030b2e024c261820116951efe0bf83691f111bde5a18459165d135e59a88fb090e104c87e4487967e12cc59a417f89ae024c0bf8b4b0b2e130c20182018916121c37b85f704011bde58c8b4116b62c2c1c986f689170ef45a284b31675121e59b8b1916822d6c5b18b5909661efa1dec4bb096a2cba0bfc58706960ef424390f507ae04940bf8099087a102430680c30916147a7d5c0c104813e7659b861516c53e5e5a58f8f88e6116447844d789ae3e260498b6109c6165c2eb8b4b1be619643ab8b37214a23f27b6c875032e0bf2763ca030ab62c2a26bc4d70c6205fe2c385cf0ba6105c69f86f102fe1afa58bc585162d37ce253849d162535d617e82ff010e313a68ac2bd184d344e042808705fd341605780b90379333e627802f194f058c798484d800a2132627c2c5058e00ba4c9c0851325310e1dc831c8917161c27e848b01061afa613c5dd221d1b1e36382ce97df188c310895e910b1164239895690eb060c06e81bc9013188c3108cdc8deb1d8468a46bf9aea0f5a32ac767221642ba318c4810879135e24084428127130c04944c987263bda1cfc5e10c4e0b1427f85d481270e7c04983879a1a15fc5774093873e0e1c2ee809306d2333c2648cdf189e304c31083fb194e115c00844c98bba132426b862306d20d3c32a867f0c6212cc2098457217a2fba26bcc2708ae3302264c5dd0c460da41a786550cde19fc35684d7099218c637a83691885135e1b48c631d8e135a049c093199e338c2ee8d0d198a132631187672216194c35f84b3212a104c1c990fd1275024e26480930b0e0f5c4048631093a188c87a83f70bba0042404c09f01060d2c2c38ce5110a37ca264cd0d09920da46678ce30bba188432a867f06d20d3c63386f587260edc1fd8c2a899334342648ccf0dea331431087a88993161c04983d71012343431085dd0ca61d6443a85e9099121d643a809f0106161c37a848b0a3e151c447c5eb1a25202604f80830b0e1bd424e8885091634fc447851e8deb1164239895889af3db4269439f873e0da426b85978dea15f42bf8aa689af0e7c1c385dd0b2e135c4048d051946115c6074d059a0a129c30f866f0d5a3dc426984bb19453dc61fd8c0e9a0b0da462548098bba127430f87671dee429c1c984b51d0a0da46328c5d187e17bc320858f1091135e1cf8369070e341466d861f0bba12d440484d71d8f0fec611480986d2317a2cbc39f06d20e1c40485971d8d21fe2378bfc8b2f12742ee8ef70726165c22c846f17cd20262f3861f0bba341432987591ea618021cfc38701260e7c43f8d8f10123d3666d857f159d20262bc85e10c4e18e42438125101218b425a87970916147c248860d03ee10f416281d1039e10340a9817f05f612541eb83030d4e1bd43be857d0afe185454e4d8f9a1615fc5764c6198c215f42bf8aa898c32ba42c28c6090ff363c1cf838710fe187c2ee8c4b19b63384253862f0ece328c35890a709763a1466c84fb0aba383c260487f8126161c1eb809f01060d2c2c3887f19c237ce24584871a7e05fc3a24d8f873e0e1c04984b5093a187c2ee862f0ece19bc35890a722161ab46f98f4d1dee3a141c98c6518ba13ec2ae8c3f0982185c0f081531b1d3d3624e861f0bba194c35f8f4c87cf15741f34f4d896a32f420990fd12ed37ce2c390f507ae0fdc2698631889a10f422185cf0ba605fc3788d3e873f0e1c0498631073e37cc732c6f50afa312a6f9c5791be60f5a1cfc62d0af20e7a318c3871cca18c4763c5dd1896129c65184590b2d1bde1fd908e8c6312d424e861f0bba18bc3b386f70d62442c181849d0c62392c2e98d870d99399604983870b0e0f5c7328df3813e020c43f848b1be539962c3849d073f12d42f384c90eae1d54362865d214e44541818e4b0d9a054c17e85d30ba20e7a725c40d0b6a3f22704c4bb17851efe1c987be870f0e1c6794d8f8de20aec1664d8782a60bf21c3c3871999311e2e284350a49122e2e784ff09fa361c2204387891633ac1c38093188d35760f382cc988f0da43138ad918a6311c6788c15072604b428e896b148e011c0f3806d1cc9122e67583870126122c37685dd0c3e314c1c984a10ece32b48858d7e891717742c383d706961bb42454d5b8a3e392c291448b8c3e33c43ee8cad00be1f9467484bf0f7e3a143bc865909163e5c0bf8487888611043068d5a870f1bb4243834f06d21bb42ee861f18a630541c98386988f2b6462984a11f1d1bb62bf8ad88ae3103421e44878dda179c2c384c90c3e17743ab87550e761964853848709f637ca243c7e519d2382424385708ddb187c2ee86ed0942314a376c62f0b2e1b8431886b1089a151c2e784430982044437644c98c0217fc22685471ab90e1e25086550b2e1b8433f832d870e0eda049c089065a0fbc04984c9075303140d29102869717842c3889e840313ec2ae8200865b0cb41c78f8907520d2c1de823507e221245778acf096a2a9c7638ae486970ea47c48021071e311c5788ad30bd60d2c1d3802d0032363c2268f4d0c010d2e569838f0b0e0da41a5851f0a8e17fc7a6c7570cba42545634c4787523e241968acf15da0e3c2ee8ef71f3a15f455343a99f12))) (q (q (ReplayFast.packedGroup 6 0x104425a90bd144512de31085dd0b2e19bc35384f9096e325a27cc5dd0c4219bc353862f0d6219643bc855d0b5a13e46d086059aba28fa2d6c7cf18d62f0208fc11f02a611ee17e8197073d047e31085970cde1a9c08f847b096f319c7e98ce288f712dc55c411f8c4219bc353847b023e13e223dc4b715622a6c1c98aac873f0c046ac82fc857300241a5860f0c1a161c00e83510aba00dc0498f6f073e054c15c85d1058a07dc2488365189e21c43cb439f9ede00241a586050b0e007404988fb0e8a12441b2878908f6174c6278d93073d11ee23d8f3085730ae427bc62d1f560e1c7a6857f1b4212d457286a71d610ae631085dd09ee129433786a705722bbc27cc4a51b422b3a15cc5dd0562047c5f18a59057230aa08fc621094a1d9c33d866f0d4e047c6d08cd889ef177424d8ab5096f325c31087670cf6047c646449b893a31f21a8c3510b2e00dc2ee8093107e00441dbc659076d11ee014847a876f34343bc83b70775121e68683bb87fa2f721a8c037012600241a5860f191e18341a843b7896a336a1a8c2b115ce2f7452a8c2305730a7c231902084c3046c13040378bba002404980370c920d2c62882b91912315c67784ab0c4218bc35882bd14920b3215cc61f0bba002401b8649069631441a8862f0d622b6415e82b886a3002401b864906960d4201bccf3006e33ac0498c850bba333462984111f0a42f21a8c09306a100de6798587006e3dbc1db80bf9ab60db41b280bf01820c6c3c443b79ede002401b85dd076e33ac31085870dda19643bc88fb0aba1d143f2849106ca1e241818d8d19d10db62c38d5b06da00747e44037876e00dc67585dd19961bb433786a702a6333467984111f0a12521dbcda3006d0ea65948b1f0c4209ea1d1c0b709950d568508354871b0fbc1d1435b86ae43b21aac38d191d0d4664284ab18a50cb608d849a85730b340f38a46831711b44c141598bd2346a08fc6350b2213d415c40f38bba188c32990ff1c4600f415e866f0d4e00e427c8623217a1b04857818b09ee03cc7f7403781263212008cdb3185d0026004801114c2024c1d4811f1be6056458d8b0d165a2d0c5ae8411072600da0f1c41106ae0fec01b803107261c042438d3682b300440048093023e37cc53083a909c61bbc6c0411f87522c545828b4d16460d4459e40118012004208ac463006f0d5c1fd842b076e19fc382401185d205bc01b832d1b6617741ad8c61101204546088c4d08c60fec008411598c2177431786b10cde1a9c34c809302de319402e84110bba0ba42168e75022a047c1ab835510aa214454b8c25217a42bc25b81590d2e18740f18e2286b736cc2ee846506b639942d687ba871b18847ba435b88ca188c1ad85790bd6247a1adc62308ca3dd21a8c3570bd634ba196ccf1199636cc2ee8c510c5e1ac433786a71fd611a44e28beb18162a44421884707260af42f584111752309c16690bd217203cc08f81e3031613dc7f7403781260cb47f08c2f1f12177433786950f6631fc5fc8c9110ca2adc4338c39057a0fec1c9888907760d6c1a88c3108e2177431786b1184e0b340f1824f071a03cc0aa8036986330bc2ee8f8900211ece7f08c2f1f121ecc7ba432d9fc230bc7c485dd1862321c5f98c77190617ac1c98cd70cde196434a8757065a17fa7edc4631fb5247e20885dd057a18043ab86c50e021d2c166803109da247a697cd2f00613fbe0ac91710c753fae6d98f749fd343c43004fe19fc216142be8ab29fc330d42bf8a9a865b0e041964b17a1761b32530ca61162e29aa7edc3571ce91b3620886cc814f060c06e80a69fa710448574373802e00b41b945ad8e02196431185ad0c423f4c2154ccb8c4618846654c2f9fb6129c24e8c2e9fb730c42508c768de323ec378852096f70e4c5bd483f8c4220fa2d7c6f50d620b342d785a919ad36862088da098a331442be857f15413146628858515ad3f5e27f84fd199d3f4e624835718193f2647d85870a3e14841b281d1199d3eae647857f15693e26311862118f53dbe2c38019013e0db435f4d199a3207dc7b6c2c505f5368e24f8ccc982f0af42f582d691f7174427f8f308f130bf417f82a5058a32ba1cfc5870bc2189c2ea839f058e437418c83d50106313c05f80c1063511ee0958f6c88370a7c19043a987522c345a6846316590ea61d4859308de2bfa1d4cb0508d22c8a061c0b9075100760418089015e02f46d1400981260024061801c854b021400d8d74840312943c440c386da030c1008f3102c604aa100c2c70255030e1b68021805204aa00ec8fb00120db41b2834b0b0e264c00e80b106660a9401040b197e232ba010c0931326161c1a58c17199e32bc05880c3004210241ea817d06660bfa00ec8fb06960ce40048515132623ec049836d06ca0d2c02e83330ed6158c00e85c705fa058c100401d982e333c00e841b08f5305e014841b073d1dae03080d70ccf313c17d401f803e077c11e80ca88f717841cf8f6f21ba0184060859b0a89017623d8667110a252c02e8c7288f7305c851876a8403024c23d8d65040132be7d58cce982f31b4643845d17e52cd604280b901760c6c6ba48fb8c9a0d2a3dfc085004a3cc23b5cc1708a232ba100cf5d1fd60b5481f417f81621daa04cc4bb096a328a004c58700120d2c2c386bf0106027c04c817f0ed6) (ReplayFast.packedGroup 6 0x17745ab4351869e1442033c47b02a61a5c363806715862b3c1a888e48d8f1a5c2ec847b02a61b1c376849d01322d040f686648ddb20fc32c877901320ff236bc45b0f811b1e3828bc5179a24541a8c41306a11a5e23d85d902a61bbc41f87672216338c30b8cc48d2b07b409d4067896a019a332c3fd2226388a23dc00908f61a5c004847b1a0a1bb408886650dad11ee00486951a0a11ec332c303220602d43c0447b8cca1bfc2ec847b1a0a1bb408882bb0d8e1c8a394c4b50976253a391c705178a2f342f787da8e0b12d470446658dfe19941848afa8ccb176441f8b410cca3e7237fc47b1a0a1bb408882bb0dfe2d8a376c6ed10e91bfe41f8c270ddf127467146ed818a065c88146d796a6177436b86ed1a6a127437746fd89e215ca378c49d19a51bbe6f48cb48ddb21cc5e446d790e62f5a332c49d0cc909660f687f304b1190e0f586428d47189c6cc8f308d2f1f642bf8ade8d2b15ec3ec449b894a126a33dc1e9118d196e6928363189d190e71187ad0f1518d631186211599187615e860583da17b66f2878a8b5b1b14346458fa176185a297c2070a5d14f687e88d489f30c641e943f187e22c9418c44f78862168443544c983da1f82245c1e71495118e7128aa4885b07b456743bb95263d5458443b786ba39d21bcc11b03da0de21c3c2bd08260e421b6caa31c250d467b5861683c717646e8418d8b42144a0bfcb3b1202122c87e41158532000a079c0f317fe115449140bf82123592058cf33212900de1f78234801300dc004409387d208d201bc037012602fc08a855d006e024c058834b0c1a2d2c5958b6316b60ac402f87c91616118c81c8a6d15f60a7c5014115806e2d2c01b8093165602c42c3801d02fe0d3c41f803716821294208811508c610ac37f910b031a12d46d0879702a60db20c6c3871ce9045625285db006e203c52f8b0f16120db42bf84b502a62c5a058c0b1006e045458a411fa216125208ac093016200dc58880b1006e2c4c2ed8093002202c408a883f006e298458e8af7096a1d9c85383fc816300dc04980b081e71144235895081632d2c1d58a61002220fc08f83ab00222cac1d58a6101e602c4584411f968a2c8458185db08c619bc3518b2e822b00dc04980bf8c920d2c5a58b1914c2004405f8b0b165603ce23181e2817f00445a28b2116060d5c1fd8463165e0ef488c90ec81630e4c2ed84111dee04545874021802e008201bc093001202c4324834b0022132401b80bf0b2e20fc2ee87670e16047c0798c7a823f20fc2ee86530e061d9c385864919b6047c29285e510760af41a840bf907e02fc0498009016219241a58011006e17742be87670c5e429c88586b10bda0edc1c99095031a2b1c7bf8a34876f0eec1db85ef09761904742858f109233621ddcabb1efe28b205fc093001202c4324834b0022132401b8649069620fc05f8c63186a31242f882bd0b2e0d4625a84110bba42e437e876709da0c0c8858da102a63c641a840bf8c920d2c2cb883f0bba1d9c85384f7107e1774324834b0b2e194c381862f0d621d9c385910b09f617dc29280bf089a0eec208842d09f2046c0a98351127513e6208842d1b42046c49d44c9801202c401b80930c920d2c008855d0b2e177441f86590ef213e429e85dd0bda16b460784c9185516b623185ac8bdb325c2648c7c8b5b0fec2ee862f0d62196439184d30b5a0d5c73a8d51159e28fc2da8d5c8b5b196c64b453d991e308c7ed8cda89f3317c27bcc6718963d1c62e44dd98e2115c5fb44b787f62fda1ddcc2d018224b2053c0a7057301340c1411f889a03cc208842d023625da079cc6f128e030620984b321f902fe54f8e2303ce2872058c83f01e600dc2ee80090126047c05884fb0bee0ae42cb80110c5e1ac405f80c1076f2b4c71181e71481030627d85f7017e177441f85970cde1a9c633839310c102fe41f8597017e177432c86e710222f3205fc5dd0b2e19bc35386590ef20edc0a983508163047c41f8037012602c400880bf192e338c2cb84111a1217743c140bf8bba20fc2cb809300221d9c33d86590ef202fc66c85ed0b2213d43218573060608b417f8153077502fe77b84b507263a141fe8bb48163047c0798037012620fc7b780bf02a613dc042817f069e13741b2816302c2161c25b80b10ba213e429040b1907e161c7b780b105f60c6c0608d3109f3078477444dd8bba127432c866f0ef21a9c26e8c97082239d423187831841137624e84b51b423a143e78c6b177d05fe7b7858702fe3f5c28f44b78126129463e43bb8bba19bc35386590ef20edc1dd82bd096e2f2c26e8bc2896f0c2463586150b22327a1ddcaad18f22ef46408634876f3bdc6d084b507260ff45d9411f81e6047c01b43518bba18bc35884b506a218dc292844d0f810d4637885210576380215cc0090bee370c27d85871ede0db4290851f003a05841b28ccf1a320734394853c823f024c7bc883f0bba047c2cb83b6823f024c7b780bf02a6047c7bc8fab070e3d3425a8da10dae0eea05fc587017d047e7bc883f0cde1a9c6478cdb1b423432079c0090572165c1a886210aba00dc2ee809302de0ba4008862f0d62047c15d84b700fa03cc5778d5d14b103ce31085dd0b2e19643bc85ad0bba188431786b1184e13e45538acf100a17c420880f289f30b342ee860503ce)) (q (ReplayFast.packedGroup 6 0x7b470684048a7b1134423843e8a03056428084f10af6188409d82bb0ba614f4377849d0b261ea441d45938bb23bb229ec5010a7a1c142c9453d94ce299422c853c8b27140403386951f1e164a264c6210bb21322280c0670f6613c42bd86210bb2140456285f51be22b42280c7b30276174c0ac8067057607b416686c90cfa10141a78630827704ec2808cea8cab18842508654908f044461348059eb2143a39fc4130c42109423088de8a0313c4310813b0e7d048628081208fcb104c3378d770d4e0c0c6c384948d77155c52244278ca643fc35d84268f7712fc32e4571869e15c22d7c5eb0fb50e1e2f7813107fa476c224413b870e04ec2d78459100a1f9424e86231e9e2b023d4c47308b223721c3c13b0b5e11cc22c88050fca1274311815911ba15ec22685d903da194c87f86bb05a6101408883868b5f1eec40287e50276002424e86230b5e2b0423d87a88b5f17642c185ae908715ec41dc6231ee919763ab87550cba429c69d84948fb713c42bd87da900b04ec7c787e5027617643dd8a6b0b0612743118d808f771f942c9813a8a7b29942598413213a1d54385853c8b2715ec24e86230b251bde0f685830bb21eec20687f28d2b1bdc34a47f383da17ac15e82cd0d921ac433e87610a22222c30047e59682056409d8f4d0ddf1bbc3158acf0bd607b43f2880509e21fcc20685b508820d3c407cde5080920162f58ca11bf91fce2ec87ba8fcb17ac08887f31b211bbe2f586ef0c6a2aec22c8df88ddf1a5465086211e810d462ec81ed0ca61aec87f82d3059a04442d9835108810ea60f682bd0ddd0e1e1a7844282771f9403387b3070e054c09d4387893a188c1aa85d907520e1c40243a986aa16c427883a9197d201624e8623100904ee03387e50f66127431183550bb20c04116813b09e2203c1c3c1ed070e2b1209dc35502762ba2407c7b3093a188c033880586aa17646ab47c98af61f223f9c45910fd1f960338ce08fb7155c73347d99c863ba23e7c2bd0be21b023d9c06716c10d562c1857b15d105661aa81590dfb002467341598dfa0d540048c8b094a1ecc56e86210bae056455f47b38dfa00241aa8c8b08ca12943d9415988f605623d9ccf90bae18842bf8d808dfb0d54004869780ce33fa34ac5830bb21a542d7c1ed0b5d1a562718d808b2b38945b0458f91561bf2212c5eb1a4d0ea640485d90d2e13c42c78cdc86ab0d5464283a90b2a1ecc310857b084a1a523d9cad7195607b42298dc6884b18ac2f585d909e2108c0f68abd08a6103c69344239c42108c2128e4c8d2b1764329815921fe389455e459586aa321459883a908a62d24278857b0c4229a42ec86951b010ea60338cf08073103c278857b0c42176415e85f50f6600e21aac00908f60d5425285d9075211942ca85af03da18d40ac8ac28b2b0d541d48465094a1764033800909c635c42ca45938bb236021d4c355094a176403388090752194c87f86bb0b26113c65f8ac503da109e202842705a5164e2ec84a500ce20241d4865321fe3d242c98e750a16388a2c9c5d9094a202432990ff1e921044711872303da2b121d4c809094a176459c8b430b2612cc3e0435580ce3254004847b093617641aa83a88f9317f485a878a823f047c361475b835a032a39fc73f15b1019e033800919ce019c3ad8cea8f770af46f547b389e218842ec840f0c7a1cac361840508520b423cbc5ef082612fc6be91148f070e4c6bf475b80ce1d6a3c0c029194d1d6e3ad8ad88ef3333424f8c848eb713c4310873f8bb233345a58cad03da0af420986ef8bea37aa36bc63d0e561e2a363ca1f094228da34bc7230ca51a562ec8e53093e07b464d8e230bea1d6a320c5f5057a1cfa2b4ce25156505fe15e8d16827307b4363406780ce19242ef800902fe20fc34a8d3516a6177409c8cd11966127420987830cb21c3487e896e82730024033817f0d2a2d4c69a84c3107e19242ef87830dda04e424e8c9d1596257409881f91472079c7a241398bba17c469a8139193a1b5c4ae41399dee19643bc86410ad204e465a4695907e32dc66a8cfd15c62d5c20984b3093a15fc2ee86590e1a43f44b9417f8012019c0bf86ef09861a5424e8ca30d2a127421684bb0dda1a5424e8f6712c11a5630f85d90c92177c44f85790ca643fc3cb87810d2a38945604695896a176430f8767221619643bc870d0826185c84a869702a604e411685b30d2a43f447147978c3e17642ef8649113e15e432990ff09e21e5c77b81391c4a2b0a3cbc61f0bb2177c324889f0af21e2632990ff1c4a2b3a3c1c579113d1e067128acc827707b415e813a8ddf05fc03386490bbe227c2bc86ef107e176432c87810e1a337c66080c112f51e0627885d90ca61e043c184130e451e0e3a28ac68f032b4c3a2c1ed1dcd1c8e15e85f50d81135e2598cc482ff00240bf84d70e0b12745a044d78c3e176423d86590ece1c34885870509ae2cfa382c61f0bb213c45a08b37082604e440c417f8bb2138c59d8b5f0af62d1479b84130cb21c340bf46ff9ac64452376c1051aca00a41638f308d8f393c5384139893a1d9c88586590ef217bc30a861702720c0c0a982bb05f91a5e30b8f070c29019e004806708f71f642bf857b15bd019e23d8153107e002403386971a6a2f546698cb51ef6185a34bccb719aa185c24e86a70cde) (ReplayFast.packedGroup 6 0x173c0048d790bd617f43ab872d10d60d3c3c581e109e21cec34d87bf2136007c17d822d047a09ec2ba401f8bca0c6c14b80c9003d0e6e2aa8a94869b07bc0044005800a38d43f74241845a13ba0f7c1a902f60e7a0eec03903de11ec0ee82411a1620242ec839b0ba60aec21f843d069a04441a78ce11c9a309c25084848737189c00480390bc607bc23d81dd0482163431c8d0b0bb233840d484e105c20e7c82b815302f610fc206839b0caa12fc620424187e20b8412043f18ba610f4692836310a62cd4627424180121bb47ae81a9035e0e7c0bd84431e2e0dac8648e8f028225f20eec1ef0012191c34b80090072191c3138d0f03de163417b859302c2133406483f306360bec0bd80d7048210fc22181dd188e36542b0439b99ca1954634434d96722d0c5b284bf16722d0c1cd8b1a83df00e400485e30c4e07bc15ac58d147507be1a68039001211e40f7885302b107be004803903de0bec17e816106aa11e415a8d0a86ab005c00c836b013e090406491a509f10ad6004803908f207bc17e8b6105c2229417d80d702c20d344c981af234a136c0be81bf06aa11041b18caf039e08f415a85651e7a18aa1aac4f116c20b8406b822d1012178c2ec8627081a17142e7843521360f4c0e7823d071e0fc415a8bcf0a8a3444341855f0be218fc32882cb0c550d36004803908f2049424482c503fe1bb4170864109e207bc1aa817b001211e442982bb02220bfc116808716c20b3c3648683069a13be1c78574891318d40f7c039001211e40f785d305ea214c2f2848902b213bc0c145e5816a02cc18d448983de0b1401c812503fe0444004847905c21bb417a82bb10120d542f28b6119c2309c2fc81ed1efa12247e145f9958a2bc43c688e68bcb030c29ec4cd01920c6a0f7c00909ce07ba277c775088107be01c86270012178c31c858d09de34943df830308f20d5442981ef0b8617942fc82f702c20c6c05a80c905360a5c6858ce102f611041b18ccf0a7e007c2a381e10f161cac39a870b0d6a0c8c48b8bc706f22f9217bc00903520e7a0f7c039001211e417086ed10a6189c2f186390b1a13bc69287810f7e1a8c2ea8a7902c20bdc320831b01920a6c38d865b0aca07bc79e8d7089df002401c8479081a17142e784170d76058417b880905c20c6c064829b052e0c642a284ef0abe14f40f746bb80123cc4180823d03520c6a2c9c17b0b251a5e2e38b8a869b17442e9812508760d346274485890a2aa232dcfa71f8e15b47de464195d22d7465f8f1d12f105662e9899302b114f629e8d708c6b05ec17e44ef89de2d72315ce611f363f147df838b1b96286a2ddc4a10e6116562aa85571435164e22183c909d513265ad8e3515cd122e0d8800886f312fc1bc44238bb216ea1ddc635167d00e623d80390bb217ac41f83bb0b26108c24584c919b5164e5368acf0993127c6fc4423907e176424581ed084637e2245c83f1682127c66b43bb8bd62ad46fe8b2a87230c241904379882643ea01cc37900720aec1aa85d910120e441dd848b15d2337424f8f5489170d541c883bb101213c424583510a79122e652840f09150eee4048c73156e324463f84130b250e4640485d916862cb45ae8b3906a2127c2788390807300e400486271a1e15e46478cdb0c46127c20883ba807300e42ca43b783da18843ec8c12807300243138d0f0af20aec01c83b714da104424f84f10c42176473a865306ba1c8c54643b7893e1324208849f09e218842ec83b707222c0201ccacf168207b401c8ca28b2b2ad463e84f10c422cac2b4cc710753104c1d4448583d22892224c1ed0bb217c47748e250cca0af435884850b6d0eee2ec8d5106ba0eea061c1610185019e24f806686f311ec2ca862b0c820de424f8c6f128e17bc25f84130262112438686c50ad22ca21bccc0d12be2b3463d8379167d190666f849f192518ae31585d909e2196c320849f18e225242f784bf082604c4224870d0e960af459546418c5631f45678ca3181e17bc20786950c822d0234ac559147d196e671849f192d190627885d903da0af436b463183da2d8a2cac47b0b2a18c432085d9076e188c0338c048c830edc61546318c46176464b806718e1165623d883f0bb21e245a0459389e20ea62ec83a88a7b17646858aed198616542788640891717643208f4888031634687427b871e09ea1a8c4111d7509ee09d817d07a504ee20083ff0195019e25f87e4801304ec37e813b00ce002413d8cfb06a2116465943518012019c09d827b19f62b745a8848b1b8d09ee004847b06a2188409d86f104f632d2280c2bd0a7a3dd213dc5d704f50d46004813b0d2d056632d84408277019c09d82bb06a205645a48ced15ae07b416686b10ec217ac35d85fe82b30d4409d82bb0ba605642808593089a10fc21e8111069e18c420288df08ea2a42318c5930a020d4447a84751609164e2c9850102b213c42bd83510276174c2ec87f315921cfc55e459382760d4428082bb0bd62cf427886210bb218043ab874b08262cc2280c06719e20d46033850106a23d4c4bc847118490d46280859306a218c424e86359c6a2b32318c13b0b260d4415d800908f6176437a86b1059a07b431a8f7486a3164c280806715d204ec1aa81590ba6202466e849d06a1164e2808a6b0b06019c5ae85d909c62cfc24e8d80880b))))) (q (q (q (ReplayFast.packedGroup 6 0x160c4324873a29614321e5c3cb172521c64ea811b13610fce2ab8cb487a70fcc1e9896c90d707ac188452f8be614ba433c305212e0c841168e0a90cb07b439446859a8e1a123a4c0170e91218614b800290ab07ac39448538b121482071c0e3036d21461b4843c908f210c6ed8e6a9087210c10d82171f6d210e7d182211fc920ee0e68b86847b179c2c1823c905f17a425990f2902329ec52e81eb13e120160ca834300151fce028843c85db0c3416182ec8f0f104c3c347ef8b0e148a14acbdb061a2dba123c295048d1f963f28fc5204608547f647e58fca088c10c8fdc8fcb3ec410e8f9a8eff1dfc40847d981d613aa3e6c5db095a19623dbc64708f214922a4c5490f6e295a3e3ca4f140a07b44fb47bf83ce07a45aa45498f7e29342a48a528f7f15442ab8cf68f6f33fc2a68d068f67156467f40cb8f8e032a3d4c02706e91e46751848f1d391e3628d81fe8f170dd401581268f1302cc06384068eeb00543ba478194da476453f477b80a600bc1b381fe8eeb00ac1ba4347805a00ac1a346778cea19da148c0e700ed07560ea829122e50e361a1838c8ed7016402d82da8e7f0a6410847358236375a395c46d095a3c6a394c7290b4a2012394cf5f0bfd10962ee84248e4711346e341ff80a607fa390c111087d1c6e251865888c7014c264406380c60bdc23144898be21222386ca550e0f15f451147058be2369c36946fd8b160ac20ecc1d9041d1bde19986388de31bc437343f9a3b236c41fc46f58bde369c30a46f18db20bba377c11d0f410bbe15f82ee8ddb162401a84908daf02845b546d58b161c1a35ec57b10d51aee2c38d3e8b5316242d4455f8c3e157a246c62709191a8e2eb91e08d37085c6d644d389a6358488a46978942194a1adc4ab06b5196e08b87b68ca3342c2be8c648c8309cc13882ab048d18fe25a86d2855b025c1564635810602241eb42a5817202ec18d82a48c5713f41b3851e80030344000461d882210c22fcc4190da917961d3800a8b5313fc0f985208b272fc4123458f83261b521fac4c307e912c62588be48ad300bc0b18d74872b12ec3894257845e095a142c397072a0a122afc6230c4a2e6227cc367082e1102277c5a92229138680587cd1f4d132604484c889bb13748078edb049e3ed226ec4dd0496094c76944dd9d8609347d644db860e0bba1cad141226a09341ca44d980522e92264c343005d04de1d384fd06861242078c0f1026d123601680290daa453406381958632002a0afc6d90e961234177410f82be065408744b1860a2eaa249c3070645122671187211a8512161848488876f0edc7308dcb1f350ede24283b6890f129c2434489861a2dca243c3fb09b1121611082151ce1119e7498463a046086c7f64449a13600bc091843e884f02841ea4423860a243a1f9c72912b612fc4a843f188ce13721e9c963077712cc4ac43b79fba372c73f434785920d1a1d4c05102550d5635e877a869b040408185d485ef0bdc7ee821f1cfd0c463c88af8861f12846bb42f7843a089c73842b5861e0c420f7c2b503de11ac2288958856b31d44a6845f17f507be60484551255019e245806683bb2cdc22e8b0a82b301045154067800a019c23d80c302b20774546847511b9077622e846111b105660ac81dd180611d44aa41dd83ba155423a861d11e107762788621160217ac37b415988ba118449440c3933631c4230894880cf11ec0338aed1a1620245b08ce11a2213c42248be080cf0014226800900ce030c2e285c703de10fa061c009089a35ea033c067000a077455a40678012191c3138d0f08f60014226806702b2030c00486271a1e191c17b8593096207bc21f8443069e311c2a38b5b1b9e1cac853848682b3113400486271a1e191c0ac80c38ba60b141638d25087a0d8c1e490dd09d6030c2664159889a00243138d0f0c8e1efc17b81610b2613340f780c907e610fc221831b0b8a173c20b834f06d6311c17d876b0a8e08b42a2858f0c3a195a033c47b000a0ad40ac82b50012191c22680670576171c29285470c0a0d545854067856a18842ec806703da0d3424f8426869b0edc228846b129d019e1a68355161e019c580435588a211ac478434d9606114459742b59f12323c63e8b2b09e215a20acc15912aa114449341dd83ba237422888d883bb11ac22a8a8c82b311ac22a8c02807309d416640058916001200fc5f508260e4c25084bf06f23ccc249400583ba11ec1a682b503ba00e400f834d213a1d5c3628005057634840ac434d803e077484e875709c60aec5ad85eb0bb213c43a58b4108262cda15ac83f0bb20ad42aa86030eae1d6439686c507520eec1a68652856b0ad41aa84a11086108c54943a98bb21884278878b105e07b454f8a9d082610921aace35151d0ad671a8a8a84f713c4417401f856a07741aa803903ba007c15a883f08f6132427885d90c061d5c396886b069e09ec21e43559c6a0e6a15ac01f03ba17ec6bc82e10aca416200fc0390bc60024313801f05690d362508462847b07b47b1401f83ba13240ee801f047a13c431081dd00720d3423d85d9213a1d5c396886b069e110413dc40d084908f627886210aaa0e6c60283a9181d007e5ad81dd00720d3423d8d790bd617f43ab872d10d60d3c220841705ee058400f809f06aa0bec8d2831b1a660f4a00fc2f702c2) (q (ReplayFast.packedGroup 6 0x28e684d8440946b27ac2be89c8808b01140fe49d5905203244ea4199833213aa4c5c4a7131528be23a845d12ad28966738cb5097634023d7c5dd095a04743d74995932a27242548c52940b02cc0638408940312d42598c08827304e450381e903d629c24fbc4af125927ce42388c1023a23f2065c0cb1d7127560768408923f247c68849c590a2173c35d46f182a61bc24dac4711e711ea61848b788027004c3d449b1991e15f461b46f18de20c8a4d6c9b515f6045c48a499b8afa2c624a5c57b0dc123fe5be8581173d230e2f58e82823f055c08f91d890e307ac01c4837906e24fc08e88f289df13bc4388119022e2cb2277c94b1186047447f44db860e13bc26d480d901a25f24cac4a7095e27824c8c237008e25e614883d892df1dd4220486b861a1852421c30d0da5095e2bf82568f0f12843c347cf8aae21aa0e2c1c51085019e2838066800b141c00243cb8c3e1f3a152c4ad1a3900060c48000850b45741424027804e0a92024c1810091038607083ca82bf18940af45ed8af617b227bc57b09ed0de62f783788c0b15fc30247cf8bba1f3a145c583051509662c18258854b004c15240dd97fa304c25d8c0a8067037401943c5809e4482026c04d06860f141ba4331866218e23d6c7ad12de0e0c1bd8e9e92df41941c48e968f5b1eb48334895912a41224b1c4790c8e13aa090c125024604824afc29704211a16253835f08ca1a12269c4bb09a52536182892a92832464004493b82620c3416186f492570b0c6e0410988f210fa07ec0fd021210fa493c58b2251248e27d86ba8dc3175c37049198b16227a425c5e110951f9e2a982071ffd1eb63f3907e8a1f143c3d68918923f341c2c88d0a9157079c0f48b5287e3161445540f387e203cc5f9894108be31b247cc43b11f106f607481bc829704c40a5412b80a210ec875812a92330afc168419d852e067418d490f8a2e158233bc4790add19162f580918bae191201dc03b06c219dc04848758b0607b439686c510ea143a481c11b155d0b567cd8fb905aa3cfa39fc4a71e2100e615f80388a6f14dc39f48f980a234b41bb408b8116093427043fd87fa240c08c811d11f1240e4a28117164d22fe06e80a8915f192c44f45ad860a0c345d8415b809e012c0c140ff9a72056a052c0ff02cd012606e80490149052e08b814b0b5a1e8244dcf711895152e2a585531499220e69184c085d71cb436288830a1d089611290091fb2085c75b422585d639ec1128fa48b5716ac85b48998b4e168c2568d2a9127162c139487d805600640934847908e046408d89ae908f274c08b8b2a906f20dc4e68117164120de08c811b134d018604480610532387231ac6351dbe3b141258ed4901b27b408b8b608fff18dc19e47fd9eb63c540a08e8c8fef333404c8ce28fdb33a425a8d088fcf0dfc75047e38b16101a32dc2bd0cb51eee2c484908f23104c3dd477fa1b23dfa374c22f05d91abe15e87350eae42921e8c3d107ae028e07080a28d57189c89444278b16109a14dc29b1b1519561e28f648847108c184830d120518d631a9011049e3eda31ac253049a3eba29ac2890a690a3e076828f238914d612d82b28a6314d4298441b88361ba46ae4295852a0c145d0459d86120a52258c4b114e60c3454444b186120c14541442388462462242c4850961166e1868b6c8adb005c052826a8a9b15342b68995023626422b6c1170232298a2a6c8db115e047446a44cb89963f147f682171d25132e265821f04323982265cf9b044a39c2233c301033a0bea1fec8bf13a2046c4d642f785ee119a175c219043e39b2174c84705d60714174884705d6071472f431381ce1c72175c8470446089410c8e6e85d3087472e42b786fa41fa0ffc377005a07fa106c4ad095e30ca0fdc57d0ca9075e2c383690c69006e3ff801a838f1dfc1fe40db8106021c31b82708197093c1268efe8177171c2e8853a80c717d40988d9e804b151c357401b804a22a400d80db05b9006e00d80b9017a02bc05d80cb01b6151c05d80af056e018c3f340db8a8e036c01187fd1019036e05c80bb0a8e021c0428d1301b6171c0e341c5843e089c1128f98804b075c01281c5017602e404380850a8e0c6c06d820d0b8e226c0e3c32b0fd900960e280bb004a151c8b980bb0172021c04281fb01b507160eb81c51a26071c41b41c5838a075c1748899041b02ec05e859d004a083448b42e9817a02ec2cd8848838f021c0428e7d038e395a0fdc5c703f507160e281d7815e004c86441c58a9a071445441c785d63a520e2c0851cae021c73e80891d3a02f405d80b90a8e17dc0e283eb0c8e166c2658ea70f2215b20e2c5f70a5202ec0438025010a151c8b985410ba207141808022838b02ec01291731ce6004c48780871cfa08640e286ab0fed07160438e7d038e021472b80831c5202ec05c824f038a075c17483128a9b1f8c449854d0fcd15b62b6887c922f3a9c2958e728fc71f8c05d8013004a08347398219121f07f473149018b0e34c247dce1905a1239e2c3851e806b0da401a86ba91b318842be84af0cb1190e2bd8642918f3bcc35e48558aae215237dc58906de1bea160c27101be0292089c2c102260b3a455c4a90cb122962f58d9b1c45222e5008b4703d229a23a7c0530e9e0dda444c9f314862b5243fd16b145d21d62d982cc90cb) (ReplayFast.packedGroup 6 0x17602e9058848f091c29f465786ba0d64496441f8bae13c46c4841f0c7918ae25186448c030c3449545bf803619122d6c5d711321caa2cec63704d913e627c8afa8a9f22746a488908a47371c47e45018cae2d6a27cc6af17890fce1f98a3081fb03f46b24499895622d2106c9eb0f4e25da0f8c1f1041a271a229c4af13c91086523845914610b6616c89d30952321216cc4a5095a278214ac2bd014d06460c88c37095e274a10cc59d052902ee2df80ba83e308344e841c997760c145bf419d9316287c25489848037006c2a7409782c615a40c18301012e139c199808f1045036654d8f74814f12b408e84328037029c21081f10bf6006c2a380d9137a13ec2c485a9078a214c31581e108921c8c76340d9884207c42a380d908a626dc05380d9033a10842a384fb10a607840f885a900361bec558845315363b1c5d782bd1c46140436186b10d8a148c36787610dce0c243518a1a833b07c42a380a701b213ec2c4885308a610840e489bf03e2108405380d90a8e13ec42981e108a62a6c2eb819d1d8d07262f185fb098e0b8c8d68074833b388c3588b230c5d036621080d78bf626f2053c499084217ec4de84fb0a8e0b6405385c50ba6150406b82fb033a0c02053ca8f14be233c16c8ec7093217ec0f88421137a0b842a3845300361d346e3821902220c0c27c8441014e0dbc082866714ba0e9c06b81e70392036216cc1f10842151c2fd89bd08a612644678a490b5a2a3c10cc2bd0bd6371c30082d90432232a24cc4990362297a24cc8cf03e2151c21085fb137a114c7cf849918152a3e2108a8b961a24a252fc4210a8e07c42fd89bd08a626dc467c5d708422ca454d8767221607c42a385fb137a114c52f8a8f119e2a6252fc4211616108454d85d7165218bc3588f7f1435297654584a1151d292657e84a11605233e52f8a928843156c4678a490a8e108427d88530f623b1a524c55b119e156c0f885470842114c2cb883f1446361451f4983987e319c1bc8c4a803f2f745db8be3122a2f1400f8bcc8c03369460b445389f62c7a214cb5b14da2bd43748b62884315545244025804a3a5c1be8e9e83e307c45fb81f10ab628aa0f8c1f10842114a0f8c1f11d8d1086763846903e329742a381f10bd618043ab87011b8e3c940f08429084238542c38b1683e3260c5f785eb0c021d5c38086c509f63c6c2bc851f1c2a0d3c0f081f09653308c2bf8a94964f18943108a7c91cf0d944734b2593362d6a591cc230afa2fb258fc36911cd2c764bb857f11c92c5e018842b0956312a2a8d09913e9153e2a78a1b0aa2307a2a7c55b0a9e294a291cd0d0afa319a1e2c01506de148c2a3862b0bc2006c28f85cf0b92170c1e24285850a002a291c01b0a8e148c290836f15712c568d680470a452c3e1838d76938f12ac4e34b05894e3c6a1d1c0b307450a161cc8284919f117423a88ce8fe71fcc21f4abb8bce127425a8fe8878b0f14220498d931a23bc2308b1e9133046444c411f8826128c08f479789461e5a4dec7b3157526de58289b713792aee3d487570d8a306c58582bd059a07ac50d46ff81ba12d425f8bfe88db11b437f46f582621bd2382c131097e1c1250acabb01422ba24b7c11d1d051ea62f585fe8e671ccc60d45ad8f5216b45b347a9860a1ea2465c8cb02622852122c1db048921363ba884c82cf04340b380a512dd12662508bea82ef05dc24c414b88b6052a586c46118092c26558843e960b128c2578be8960315e489449b7894226da57bcdd5143526fe4df84af09522faa4dfc9bf094e26da53ac0b514e92bbe0cd8f60836b02dc06381b495d310fc20c858e95ab3d4479f82211c89163e2c78182957710fc2218419082e163c55d4ad3961a23ac2308b0095a3307449284611801284e71181e114252b361a784259c961092563cc11124211845fe4347868e0dd255dc2b906e920be24e882e94273af444941c98392284a06fca191c7902a606f80a8947304c47b4484d909a28e21e2c84d078904864268120910721344414463909a118a147c84d051d0a6e426829a8eb721343ad4ab9909a348a3bdc84d0ef5199e42686668ad321342b444c9909a132215ac84d0569112642684488277213409d4ab7909a313a480c84d120104be426812e90472134411439d909a0e72017c84d005d2ac6426909a9433047408c88ea8393072450c4aad86be246a552c57b18451cce2c18a948d0b24640334321864208b414e88148b4f162c096405789560d7c34285a50b4e1ccc02b4aa3823624a2229c45318092a7e2c580a104e12a7683a9071091e3e4a47bc36f11ee110254dc623181d2a5e1b1843c8d1303a434447b183c2371a37fc11b0f610c2e2f8830d0dfd0816161820506160b5a548c5e10b12131a546cf051c66085c77f4a899c82085471f4a838f6e11e42e2843e94f716248944a798bc216242744a73857a098234bc6230d2d29c615e88c29127028444946858b021a12535c43b075129a62fb83e0897b088473b42b980a20ae208ac4bd210502ee2e885c70b9a174c2a08115017512f625e8ea494cf3ec43088fb494c713fc0e68520911722244454a618f6637ba52fca8d151612fc3c347b38f6629762ca8c1b1493156c52647b398521ecc52b4a4584963afa3cbc1570f2d290e577829f17c5290614f8aec947701fc03d80811da1))) (q (q (ReplayFast.packedGroup 6 0x121c205909e83bf16a40f9823b0a72077a041c087010636aa1b0c5b108610d0627a85910a5d079615e896e837f06fc237845d187906fe5f3845917d5063e2fd856282ab08dc57982728227268425089a681eb26bc2518b4081871884278850d007b15c431e401f8c4213c44394005800a06fc4bb400f8bd618840484005801e030c002400f803e00140df800f0bd6006c2ff8759089a44ac2bf844b114a07844e285d7007a11744978697129d00f648d86971241003e00281bf001e006c2f5844d0bf6055422e88b3007a2b42007c0f5037e007c0028113001e36fc4a9400f8bd6006c2ff87570db2003c03384f28227006c2f585ff0eb2175c1b6811312661a5c4ae41138bd617fc3ac85d7001e23b434b88f281eb06fc00f88d7122216bc464403d8c4217ec2bd809109462b1c22e894e803f007c002801b083e10944c685eb0bfe1d5c362803d0dde252201ec5fb031d003e2f585ff0eae1b143d088a5007a1d5436782bd0ed61cec31085d70af613c46a48d8903ca03d43e686450e96044c23284a3068218ec00784150cea11741b04425884a112e475845d11e110962f5801b0bfe1d5c396844d057a3a0c0888443069e1af4212836908961194497845d1235112e45c845d1165109636285fb0b561174568441f800a11d4230801f0bd6006c2fd85ff0eae1b1456987a7137505562f585ff0eae1b1431085ab0af636241a7844302221e844d2862b165d007e002801f037e107c06140f5807a17fc3ab873b0c42175c2788d491b1207943a580f5068205543a3441f8bd6006c2ff87610d6a1d5436787570db21b143968759089a175c47e82bd1c461e8450981e10222264c21f8443069e1af44b8858906de219c1068905120e0b962be8696841b2ac42e9844b0476080c68f82fa837f001423a8b0c803f2454002847508c22eb2002c01f000a244c4688b5b003617ac2fe87550d9e1d5c36281bf061225ea002c005003e006c2f585fd0eae1b141068b5a800b0b9400d85eb0bfa1d5c362801f16b605fc00287c91efe28a2002c01b0bd617f43ab86c5003e2d6c71181e1000a1e84088803505ca1d642eb859709f23dfc573400585ca006c2f585fd0eae1b1400f8b5b000a292c7bf8adc85cb007c5ad801b0bd617f43ab86c5003e05fc64785fb003617ac2fe84250eae1b143b086b50a160b9420f801f14a9142e00d85eb0bfa1d5c36284250ec21ad45098759003e175c0e1850b0482316434b8cd08a17109400d85eb0bfa1d5c36287610d6a284c00f81c30eb2175c27cca210d2e28f2212c01f17b909060f58e22803f109400f8241003617ac2fe87570d8a175c46088d9127213e44a486ef11f913e647e85230f4207840888034884b007c00d85eb0bfa1d5c3628711084a1d7c33087550d9e13e4585806d029e14060988b3689f31e9c0df830913dd10964c787a714050e4628d8dfe803f007c00d891511a617ac2fe87550d9e1d5c362897f061223f40dfc5eb1c46197c10a8c16821f0a7c561401f821e007c00d85eb0bfa1d5438587570d8a06fc5b18b3706f22d020dfc17f0ce5043e00f84f8820f224c3448a9e803f041c00f85fb05ca090400d85eb0bfa1d8435a87550e161b3c85387570d8a1d642eb810f037e29b414f839116c506fe5b18501061213ec37d8b0b037e01b47438b3703423732087c2bd1c461e840f08111006a260c2be86971946043c67141078bf60b9400d85eb0bfa1d5c3628a030f4204445188131020d107e71187a103c204442c486ed008e107c193401f803e090220fc29d076e0754136401f803617ac2fe87570d8a2bec3d08e230222078401a801e8483107c120801b12e217ac2fe87570d8a27943d38b52883f090400d85eb0bfa1d5c362872d0c4215ec70b841f084a20bc45887cd11dd109620f801b048217ac2fe87570d8a1cb470b882f0af6188459585ad135d107e00d85eb0bfa1d5c39686bd0d8a188420f842511f9107e00d85eb0bfa1d5c39686bd1c2e15ec12086c50c421c442f585fd0eae1b14212850b135e208c2518d82848309044b8801b048217ec1728cb5026215945774241883e006c2f585fd0eae1cb470b81e90af621542f585fd0eae1cb439d8a6d04822c6413d80d6883f006c3338a2b083e280a463c2711ad609ca333c667140522d60468ee0913b083c00b81be913304940918ab890db00d435d81250246075c55c484784364072264cdff0992109a417c1eb083e23343d38986904717ac2fe87610d6a0c9c2f585fd0ebe1984098814f044227fa3e4c8e302fe2aca3cac9f3108e2522388cafb135a1e82339c711192d14062808c6b16c5107e2bd909d0eaa18842f582bd083e37e2120c57b0481037e50c80df133d09063e484f1118e07841a78240893312b424c44f989f22f022d5cb3313b21e9c4a9444b956208ec339410f86123702083c7550e16112c2068f571aca46c4083810e8a172cdc212cdc7069e142c21244658bba236202bc46500ad168e2d185aa8e571164417472392021abe27e88e680e318cc139807104e103fe31280fe8b5718a42d5465b8bd6196a045c29d01151a8e3128794800b006c30187550d9e21940028a8489e7235443688e884832a7c12086d6800b238c0028ac1129a29f21a9c35309e61432302c2bd0c09199e30187570d8a1cb431084f1159a1af229fc4a31625) (ReplayFast.packedGroup 6 0x12ac14942b58b0209ec3e44091841a003c0e18091056a215451142c18bce263c3d189ea856b215437084af131d024662d845301210a4e2c08ee284f71f3c5be40918bce187c0e18090841b08345b1405799d6317c02b8c8e841b003c2fd8d71041a2be43ab872d16322d6c13d8b0a8153429c33a88ff0152334a106c00f16a5077e2d1859b012106fe1cd8ade83432cc447a8379167906760f38fb083231e240cc413781aa1de473140db8b9e226422040978bc214842e486388063129c370400f801e06440184079956e1124017843b012d00c62f5801b107e00462df870d0121003e0c8800f003617ac2ff8759110a0672007c191001e001400881a1057a17ac00d85fb0bfa1d5436780310b120ab409b807914f6036c0f281df037d07963dd88990dd9077e53d80db0b120ab42f0836706de100c55b820d03ca14542b185d50a62077c1fa82b50ad1079606d8ab710a616a455c84490246025a0cec5d719d633341728c52806317ac2fe8759033a002459385970bae2b646dc8aa680230044007800503624282008c00f000a00442c485e1034204dc156801b0bd617f43aa86cf00f2131c41f801b0bd617f43ab82bd0bae00c41a787bb09da13ec149874a8063006c2f585fd0eae1c0401881e48527006c2f585fd0eba1a041608411192e0a4c61b42c199c6336c1a08cd883cb1da46254031803617ac2fe87570e0207941498031199a0db46074293990a31f425b8aba80f3172400587bb060601e460b8075236645a41cb41e599c600c464b41bf867609cc13682370cd20cec19c83b680230644008800f091600120d0c1911f2e2c642f5819116b6266c5ad8621160a2d2a0c8c00f01b306c400240a9861a18fa043c11d109e26042fe400f810e064400d80a9191e26c400740a98bd6006c05485ff0eae1b1451a86ef164902a62f58087003602a458c898d161617f43ab870106b62cda054c087032202a400d80d8815302a44f540d98bd60792054c01b001d02360728272810f021c04681bf003617ac2ff8757010e0a4c046888507e1021e06c80a9011a0a4c04389951eea188462f40878036180c3ab862d0db216242fd8d6d06de0b04043822d06ce319c1768b7d156e30fc3c88c4a81b30a4c0d0839908ca129c1b680d888cb0234149801b0c061d5c1f8c9e108ca33aa1ccc01b0c061d7c356808d0afa33ac61180990e7d0a4e4d78b190bd6006c2ff87570bae23645ad41a18342286c237801b0bd617fc0d08a230ebe1ab42438a1a83430234523419d8bd6380c7bf40a98152023400d81a10b2e06741498805073211bc54d89bf0c890e664cc8aa1095e19143118ac88527100c30187570d8a3dfc4ca8ad9152a2a9c44783fb1c3506767cb819c8343023420180a90036113430187570d8a06842cb8f7f0526265454a8aa707f611342fd888f05c637b2149c08d15b10686226819d8bae006c3018757033a26a4271888e833b18a45a589af14da0fc458c40a9803602342c2819d0dc22962046c0050c9602342c4884b0b96172409b88f70f76002c160815522660a4c5c983990129023600d85fb034202a441685eb08ea0b8c6cd87f71efe26bc58c8b0b11fa02343f444759406263c23a811711a511d62f58ecd140506860d088bf0bf60b8c0678475104621ca23ac8d31436288c4c789f508ea22d20d0c5eb000a006c2f085fb089a17f41718757019e1b143fb88c90ffe06844588f7f1165232603a84c69167234c3d3898e9163280c47e8b3702622b52439cfc11d1e088481048679436280c4c7882f88ea196a411ca2f151520160f388a48fef29b44ce87a711c91f9622d8eee8997132c86587e48fd301b471346c78d8e295a315c62b14a91de606a8e73042a3a02363ca4117c114160e985048b7f1de436340118b2e00442df47c98f9229322dfc55f0b7d1f262c08a228b0b27d42c28a228ef312742538a1c8ccf40ac3338e808edf342c2bd8cfe8e2b1c543eb40ff894603fa3b5c35712651ce62ec87388ed300c461b467599ce160462945918b2224a22d2c0cb1df9166e2d28674884b1094256849f13bd126e24d8778860b0c14184859a848f19a4123446785f6119c18d4747923a2ab4492473b861a0c245b447379b2e0f5a388c0c91ae51bfe2958ff08df71bec67f4305973a0c145e942b7856e3bd437f906a856f422415b90668dff0dec84146fb8b023192160c2c104d91a2649c858112e119d62ec8dc88a4724c40368a1c80bb15943d9805c890718cc00588050a450176241805c8ce7123c755466786fe409a31dce2f042a38c2315c57b1499142e285904a8b2316444b545af82823d5a2d6c05306e916ae21e81d71561135e26b8c228b230fec49c45718c9229a213fc27f209512f625e8de71cd2086c7da44bd9fc612f47d0437780a20dda29fc4e90e6d07fe28d81fe8a5f39cc1c48ff88a470f6411a4115816a03140db40dd8dfe03745008c18804b009408a450d889a0e0c5b882211f99142e3b78e8889f30da420144638b0e44a204cc09908c513ce036814c89af1fa46154463995a33cc25f87f68133026426b87f688bb03248d0418d86ba06343b4444ba1c603ba212cc7d0946274a20fc47508ba254a089c113095e14fa20ac415134e127c4d14415895a128c590440b912620546ff8427039e021c029834308c615a46a0436d88de)) (q (ReplayFast.packedGroup 6 0x24a416d8c1b0bb2177c08b84991232303c5bb8aa501fd1266494811700c6305425482db1836176454d8a950e66387a202cb0b05b62bdc60d43239856018c60a803d09320c8a031c06313822c2c15e803d12521e9c36186cf1b823012161c7711b81018e2ef82db1836191c200868516ee30141618b0b007a0b6c60d8a1b1252018c120440185b6306c5f68581007a17646158c05061e303a01ec2db183630ac2ef8309061a2ebc5bb86490c4e12dc01e80090d0a100201ecc2305b6306c6158b0b096e2a540f682bd0be22a6c4e084d3182a13545fb8479007a045c494403d89e207b42ec82d1080a00f436144d589e2176454d811d05a21b0c31e840f1809134e16d8c1b161612dc54a81ed0e660af42ec8a9b09521f820bbc413097e05da25bc4b7138230ac1848baf14360b6c60d8b0b04821ac40f5830d16ee189c32485d915362a943d7862f17ee249c4db44b798560c245d78a1b05b6306c585824121fe19241868b770bb2177c3428bed0b021a5c607436d8bee0db224cc6e506ab429c30a8c0485af17c416b83550da5122e18686f485b7301449481310916307c61585f116160af424c82db040e286a24cc48b183e30ac2f88b0b057a177454d8663184613d42db8413181d122e58585f70aba13ec14c8473180a36f41018929152a308c61585f1057a04c416d86d10d8a1b6439a87a70dd22fdc4e08b770f6e002214cc4fb0aba17dc2a0828305322122112c4d704490b3e3628701059e16d4759436786ce2f5223acfd11f9e0e2473143a18286391a0b4c16912e10e36567829f147d089e1c683a109d5087623a82271d4a08747394227844e086c7ff4475a0623a0410f8fde873b18dc15888a1073a09c2239c55d10a50486090844088cb3a2c748848f1ca1116622c8dae88a7027c0fe44498c96090a218c4310892235a0a3c1470d3605147784449853e2392218c29f122910b605f843e821f28c40878bc4881b0ac441480ed081910a6064919c837b22840de440d81921f8a1fac1d5047e09aa1f8c3f10a96156467b43f18a96294a046c237011a01da1cdc08f01dd0e6655383fb15b10e561b487ee86df00d4007436d8aba0faa1b3ca4d053e2b7a0f9c37303e50d6e2d4802f03ea1c8a0f9c58909fe07cc24841e586d207920a4d10502910c06127900c85e7145406d42d9a3ba0cf2165c4c307590b0614f8a6c85730ae48bb89f4857307a40f68a0285271cdc20140cb9d72032c1298f0a82d305a446281eb11a90a3e09282b90881070e3128621121506860e1844906d6049422140a38c3e0e52025c04b014505a60f6867a82c708dc8bf80e707b1044e00e8004813f027c3b2405d82c60c02020c42d168100762ca80f50362010402e81130b161ea43ab828f069e0d8c1b5801d0e5a1af436c80f5008201742f181130b1602845ad81a10306054c0b488a3102a224c11681cf05e600bc0b18ba28343044409181a1005d0a3e07a804102261b5c1498dfe83431b145ad854303d647640f08a9f0476282a089c0f50082019c07a81b103420d3c3d487570e5a1af43aa90a70225068607a81b10f521d5438590a70eae0174160844108861034226855f0bd61cb42ec828f022613c470b874b05960682160c0f5022206c43d48755214e0a3c3ab429387d203ba147c6c50e5a044c70b878106ce18c2089cb5b10ea2b5c53e8ac110d6044a11ecdd9051e37ec21341738b8216e202ec5fb02e6141c171805c808300440f088a50022078402085eb216e13c45ad41df805a1e620d0c1a116c60ef414941a183422d3a0b9c1b101eb00142ca80f516c622940f58a588227219457540f586da08f4089858b01ea05cc2f188af06b6252a0b9caf906da1d5c2bd861f0bb205cc16c865882e703d411e81130b16077c45740f58582179c1b68d89069e08f457c81130af61d5c36c86c50c3e1b843e6817306b6192c859843d08821134088874d01e905ce5c28b2b0dc605cc8ec42c186da15ec16089ae86db2d6c57c87570d8a090452a423d847a2be43ab86c50fed08f62f3823d16b61f6c501436795f21d5c36c823d08510d6e1ad849d094627821adcccd0952277a0efc5fb05c604a43ca8d668227141c0ef85570226288a0efc1df05d70b940f088a483bf2c64089c2e503c2044c2c082eb0e51044e6b7858105ca078408981de86730d7c21842eb8aaa035a172c01100090ad624c89f7116d0abe32b874685272cdc87d88fc84f710fc3f9878b087908361b485aa8387105c54b41778c460aba0acc4a302ed02a62f784d2812305bc41b40578c46188451e40418b022c62018c86513e9004600d803100220834020885514b101062c08c66806300440078d0080230044106800f00820ad402b803104f6288a02bc20d002201040488b9b0f9e291a020c00f18b60104253801101222be43aa800f01521b82020c091001e339a008c09115f21d5c396820d001e070c02b815905ca179c30f829309e20104008429395f21d5c39685e719d6295425381eb0082144c17585b1069e044422080990ba6197466d415998b62be43af86ad19ce25c451284a708e6135202bc00f0386024457c87570e5a08341ad833915f21d5c2f3861f0526015c278815886b7003c62d8c8b19f2339c5bd8cd28673288c0f58e1705d624dc08d8c3485cb288c0f58e1718bd02460d880908527) (ReplayFast.packedGroup 6 0x15c42ef919b041e00441db828d1146145c57288ab05a910be2b88c8d036210ac2b88cbb13d212b45398974885715c45ac43f58ae20fdc5ac83f507ee15c44ba811b1919108621f8c708233046447e43f78c9215c400882071fce257c11f833c87eb19241f085c50e410fce0f5897087cb039c0ca43b583ce2afa0a3c3e5028e0ed40a18a8887cb2a3431d822104363bea1dac14710890ece1108fba870f0ba4008438180da28da16bc2bd0cca0c246ee821505ad028e22b80a285970af439387a0815b02b4221429985320e02157c69106b20d7415789c3022e2c42142c3b700210a0e2a2858d0cd2089e8b982830ad9071e028887d024e2b6c28a834c809311e432385cb087a0424113804700920a120dfc5830d4505d604c82ca8023015c0ba85e3076a0e1c0e380111282192452b801d037e2932008ca31038e05d40088a5711a6015c523845b076a189c3248b011406177452c861f093228fa008c1c714060ecc3d88010838f28c451f8a0f00ae291c25981c714b106fe02b8a3f02ea291c0df8a30870f280c02b8a47070e234a1daca0d1462015c5238a03057e234c2458a588767015c210401f8bb2007a04ac53701290ec610483f4867312ac19c43918bc6131a1c0c4fb08e50a1e313812c84c3127c30e41dd83ba2d82061c57b0185007e2bd801e83ff014c0ff405794b2015c507828711a505d651582611405015e0d888d31406263c51f84a3070205d4088805707223452130c8d304c2127c51f43af86ae00f2130c2bd04c228c21c8c62b0af217842638a550aa200643834387931e052c518438190ce295a0bac98f140628c415e87a7022e1b0c36586cf0d0e1a646e087d7060628ac08485d3147e128c0ba815302ae0bf45064287850e28c21b7c6f50b6a0e1a143c309147e1c1415e8a0284af06b403b422f81ce17920c4c5eb0612006c32f40d18afa36da01fc1ed09e215fc15f822f0c321db440786c90d8600fc1198683234e0a2c12b85730aea1d8c068817107660a1c1f28189231d0d865218a5886b710c4469427586b216042ac81eb04ea09021a4cd11060e2f82191c671085d0096012803c85cf225401e40b18162030216fc4f10e710b0635d800e85570784088836e84ef1344484406383c2018a038c55d00e109c62558dbb1bc20d5c602426f89fa124212fc8471d0d096e5408af1060e2a1a09cc13914a22b8c0f38b56810f12b4043423d8c7a142421541e9963e0da40eb80da83cb113c30f85db1be907760ee8b4116c634a447e8b370eaa1c2c1bc41bf8bd2006c395845907ee0e3c87a408da35a02320cec5590c85065e0ab86e281c7065c071416d8bba1dfa07fc9fd03d22992018c1f900622b7c5a982e7033900c60df80ff057200c44528a6c806303fc0df8031057207e415881e515f60b040b641e581fe06fc43240318062280a0dfc0ff03f206fc6b882df033a155c71a88d308c20fca0cec2b106ce067452640ff85621b1c0fc80ff02db0b9c7d84103870200f207cc3830079037e1fd803c817b28140db40ad8252049c081843c815701b401e409b871600f204bc68d02a100ee1da803a812b298c07c408f8bee11fa038c5f70a4900ae06f891d1372045c57f40198b921b542c480190a3e00ac11b80cc805703348648af3016a025413740198b120064038851b04be00aa038c5cd0b9217042e585890906055406640198b921b5400a8589003209c4055816d0caa02b200cc5890a360064015c3d90762033200cc09b0b921b5486480cc802b02842c485e100e20054016802b00320d9426486d709d213941a4862704ee163a00ac071014216242f0801507fe13a48b08194802b02842c483d500e2023c06481a9002a10a418d840a811f16245c64071802a023c05e80710d5e025a05ec42701d6124a04bc015011e0c62038c01501de0e440834015802a01c428d86d71bfe0fa40d880ee8113189c5ef90aa80e30224050889303ca16242f088a30b9617042e485cd00e2123424180290752060a00ac089014216242d486af06b608f400a8641012e0ccc2b44089811202bc05e81b1092508f62f08589235a096c40a82ab11460cec19a823d0b82172412e83af07d614ec191425b835a028435781b103ea16a42c4825b06c2032418c84938812109a1b0c5e1012a164c37b856886430d8408891d90d861b148d386e706421d8a1b0c0a10de2060a177c3070142124c37386c50db2476460382ee85a30b4470286cb0a221a641b04499896612743e044838bc2124431985d488db146c1b843e7a0be0f9c74a44058aca2982065c0cb0b49100600b877687cf0e2482e43558a5e3fea191c01b123d03fe07f87c685b7049455840ff81fe1efc79e8a6e84031eb401e40ff949e1efc57040e7803203343138237219202dc07391310905035e2fb83e6807b00f4614801b185600f461480d7161600f46148af90eae1b147078b0b007a30a42f3800f01fe2ddc2cf8111006a2fdc236892881ff00f461480ff175e2be43ae86810eae1c042f3820109da13ec60f84d70a5908062f0803d1852003c2c388af182a2c2c35d849117ee0d3c551820081ff00f46148af90eae1d8435a87550d9e1b1450d8d4f1615018e4118dc6807b00f41918bae807b10046158063182a00f416d8c1b0bbe192407f89c10d0a2ddc20283550d8503fe58586490802)))) (q (q (q (ReplayFast.packedGroup 6 0x15347878221042a38e444e8f0880d301c4086806902d2052c444410d8f2a3c0a07fc335021103c608480f30bbe07e48d68587074a0cdc32481f900e2082407991ad074a00442ef821d03fe00f43d68a050a7d03ae3ca8f26818700440848335097902fe2c5803f000200e400880490b4e130c00c80bf01860a8415381eb0d21030e2c5823702aa25e205fc1df0462359402c8237008e1afa02cc3ad074a1114151403f800200e408486490bbe250402c803f01420cd42c78231112500fe01c80590092177c32489410002126c2ee8011017e030c07581c3121a0afc30c86c30d96469c34c832f007e103c07888df11c2238c22785f5047a17b2078c90d037e25c201fc94311b6251c3ce803e81d7004401c80590c92012400085df1282066c05f80c303f2046c642845b02623d0a061c1e703d6240c0b440bf83f202fc0798f02817f079c0f5888910220fe45574001807204a402c85df0c92013c024813d002203cc8cd83a50b4e0004035d19b00d605a202cc0f301fd013e41884d904620064858403980b200e420080bf041a013c4e240bf80b200e420082570de60192035c1e70fbe2a52032c01102120cd408a9173026d00e612b8011087e110c2e585d3017e0da42d381f9007203ac143803d02d209fc23a403980b210fc20c816b08860da42e585a70c92311c2a3834f009202fc12b8011025a11ec1e781f9007a01943ef890d02d200e47818f811d8605c445e40598c92177c4a08059087e110c57483cf0b790166024864901e2004402c803d00cb117c22b8965033a25a202cc1110212177c3248941004606840e08049033603c412b8011021a07e401e80590fbe05a202cc47b057a17d47a18e6905a60164098813502661b24361890d0cfa1b3c1028971234e0cbc385806500d617742ac83530186143c6ce89690b6212e4223414383ce07ac56f4001821205bc008832b066a06040bd8fcb097a3ed47618f8103aa00047d6410d924e466c1d240ff8c920a2412140f18486172c428404980920042075c10901c207546af4049809219242fb85250a8e2cdc0758643197903ae02486490bee14942ae8cb481c30cd40a340c78426067c4af82fa817b14642b04049809223f405e87a10d921a0465d8c050aa625641a08954817b32ec024820701fe22e447e8111023a24f40678143017a110c07080c71d9205c47c181930219031e1098209047e0ec426e88dc817b042407f8c05009222e408888fd023a24f40678cbb040e17ec0758143018e0cac0cd90c3030e06147a580f10d1619e423b84cf01790616084832b0bbe083c108802d019204540ca84431506243c2634143980a0d54109819f12be256417d83e7061a2432063c8b9022223f408e893d0bf6041408680c5018e06141088f4b01e21a2c33c883308ed03ae05a821101d60d52086c10d087d01266028cbb00da012410380cf0286083c0148d6507423a820a1ce770286066c7204049980a01b465d855301fe042402480cf03de10041078207080204a460285df024e39e473b82a90c12384423881c71cba2d2c4e2887e83df01b41038e31011b04541084049966e30140368cbb0aa603fc0f78207057a23ec0f081eb03ce27644cb8589011a08ac09489c500920e42115ce39054211ac1c889ca83df033c602806d197603fc084822b025238e423585f3040e0cac1658e310426067c0f782fb061a2e02115c109180a01b465d8553040e0af43d3832b11f61b240f081eb034608ac14e828d0566172c31985c9045e002c21e82730d760132159c649109632d2146c2bd180a154c036820711f6079c5614257808e466c22141f38a3a07e20bac4ab03d616041af82d0828f051c25e40ff83e6192407f85250bee32ea07fcc050a8e095c06781b102ea162c2c381f9051a01b415984711cd20adc07f8b32856f07ac1da42b3969632ac3218ca882eb033c0ba812c851b23f446e89530c0a255212bc1b1180a07cc65d855d04ae23f4497827512a5095e2018c05019e01b465684711d5a0fec61f41f38c92177c2948c0504ae0acc2b080150b120a34894808d098e07cc1078382856719242ef85250b8242c415981b108050ace0378047056d095e0d882b30b96192429485c50a4a15841218c05166e255c036840307462af41cc847104ad0e8e2a981e7040e38647bf42b3980a042459b895700da154c1fa83f705660e8a1fbc43f180a154c29485df1556081c235811b05123cb4784860903b10fd66028b3712ae01b42a9811115860e8e0f382d30d92068c10382288707100c10383550079095e12b8eac85ab344c01142b38222046c210428d82120cac1174289819e0e92084c3f7021109fe1e48402824f3fec73983831fe504262b8810919d215c41fa8109024e34241448cbb0976115c78b905707461c7413f42898c9215c41fa8127051a34241f085c30b8e171460282b306060c341448b748567208421e8bf485130bec19e828901d20acc29a87ba851b0044215828d03d60fd416986c90cfa19248678547085607ac70b85711a050a362b88cf6824f04242b88ce90c92433c2b885610a36049c2158cbb15ca294c01e845703ce3f02093c64907c217044258649219e15c42b041098c920f842e085c5036210bc0848927152209ea084c64907c21714217843d219e04240d88051024e00a43c680fd0b82) (ReplayFast.packedGroup 6 0x1fc02b83df239a44f46a64057903e343c18e80570c8e177c037808d0486216c2508880811b224403d807f05161d1435c406f811a200c342806e811b090c037c7f109421fea02bc05700fa02043fc87eb065e1b7c35387fb092e202a02bc83500fa01fc3b681e700ad015602a81b100dd02266a0808880ef177c68790b1063a218c255885a80df01544538077103e02c40378001089a02342d380ad0149023603e807b0f721e3c04687f881630f0c1ef40ad815a1e146e287aa815b01f403d811b07c609c43e587090d4a0a92052c07d00f61f0c3cd8857011b1c54152407780aa229c000847900de01f403d88130f3e1fd43e2811700ee20943138325094612bc2d3885880df000423c8863103e0004226808d00de06c43c2406f80021134046807b00fe046c12c806f0002113408d807704e206c43de87d10f86189c224408d895a023435090ff0e06029408e8612814b23f43eb8816811b12b403e807b054a04640bc4055911a229c03e8055093a0c7440f808d0f4a185c38f86b3065e0a1c3c9408d811a207c24e831d010201f40529095050221da052c71f0d660cbc32480a510ba1aac41340a5810202c2046c08d11fa02040588816811b020403e8ba90e321c0c19687b480ab015443440779a7a0cba02ac7ab1036192403e807f00ee217c420808d10560cbc3b686db0dba078487f867f0d0647640888055006a21ec6a4887880ab020403d885907720fec02a831d069e44a42e58440811b206c3d5807710be19242ef862702961f2c8948941188501de2528a7280df1c24358817e80d73c347a881411cfd01a6285803c80cb02841498dfe8093081c67440439ad209ca01fceeb03f900ee15c8ade80573eac0c58b1c80271dbc32880151b1d001e2f885f5198d0006067804900220004015800701e600f4009819b0fbd004e201859120fd001e01580070002095c03540078c9200ec02380070a2e0334894400780861924000807703aa001c01f80130e9245d411791290b1a09ac04e81811611010e0848047000e01a4008403b808e0004015803d080601ba003c649000e00ec21e851d0a3605cc292403b800e19242e285cb0a4a14648944007807e19242ef81f903be36a4021843d0886172c16d883b225209a40e78265235a00041d38a3b049200ac201803b09861eb40038a1707ba420201dc02b0092066c00880dd0fbe0f4a003c03f088604240cd841d0022019404680071d5e401410d9036800f05bc0698a77065605ec01d866d030e001c19f86b7206609e4800408d9d9638ac10d8edc80cb3a6c7fa821b2051010e0ef80010b5900fe01f91ad007e000402180530ea600fc02186490a4a311c2e0843f0de61474096404380560004035403f807e110c01f804300c901ae201820080cb10040158064807f0234324800100d601dc023803f015a10b405240ad800204240358329045e02343248077008e00ac00885df10fa2b6c19b851704fe017c0378224814b00ac00880490212038406183d3007a115c4b382071ff902363248109000201ac03b8329008e00fc01580110bbe17dc292840301fa08bc0e380e107a616447ea8eaf042e401203bc23f0c3601c43a4406b80560004324806b00ee01c43a4811522e501de015808c80d7011c09b801080b3115c01e4043808602b201fc4c3005700ac0d8805900d600fc1e080a5087d01ae0d88109005601641e18001002219242ef8d450fb2131c19a81ab00ee059a02cc1b1021200ac12b804901fa000400886490bbe01ac6a280590fb2131c195833500ee09ec2e285cf0ba6149417e8561080e03241f6828280ef095c0388a79080e032410880bc80d706c4084802b04ae0004008864906560cd4117812d00d601c44258077017b04dc26c911f017a2a0a03bc211019203da035c02b00020424195822f025a00fc0d8864904f617142e785250b1a06cc19a85610c9e13342a280c903aa089a01fc0010c920642015c1b10336000400880490c9200fc2fb80710a4a0dc42a3806b00ee00ac157845f147101de0248011000200fc32480710bee14942a3806b025200f40088077009101ae1b8812911fa00f4344806b017e114479086570ed502fe4968275128501ae15a88fd0d2207ac0c68275125900fe09480010022012401f83fd03e201ac05f8077819e01da05fcb0714e62fd203bc06d08be38e2035c1f107fa23f401e8935128a0af41ab8451086500fe0848001002200fc148803d00d60dcc10782070fce39cc236833501a901ae1488001002200f4103812714ea084201fc1090002004401f804706e6083c01e806f08da01a619a8136807f00f406787ac8003033c00040398b0e2642000c00111fa01240cd80bf0021000600080390b4e00fc14880cc807f04243248d450332133419583ef001500e601c8001007e01240cd801100d202dc1ff807700d605a405fc7df007901ae23a803c80d301a401c8001007e19240848049033600442ef80bf0522033407884c7066a082c1e481370406032c221843d022201ac2e282d30a4a1b242a381a3045200f42868fd0819704dc0ea812901d61e5478080cb03d604e425f8aca81d704a407540f1a18602fe00080f71a8901a60d88000807300042c38991007100fe0fc91ad007303342244001817e00fc00080390022012432480f301e203fc0348fd103ce)) (q (ReplayFast.packedGroup 6 0x1400d82c1072a075c179401b803a003c0028015003600f406c849b001202f42af85fb111e00ac0ee4005803a003c0028923031e0e52002c01d001e00f404684690bf6161c6b6834f0036180c3ab8701000a126c6fb803d08d217ec0ee808713b50016007801b08d2180c3ab86c5000a17ec00c801103ba3dfc070408d8022208c00e801b0bf6003c2f585ff0ebe1ab43ab86c5000a077464b8f7f156a00646428d4b0081007600e800480c712fc020401d803a00f420f80630182023400e81b10145018e08c80c100820074031808d1a521d5c3aa86c50db21c2c71180a90af222bc0488379097e09da048cabf01222e22054c01d1a521d5c3aa870b0082175c07580a913b20de445e40a983620302051c9e70cb625ca031c0c10362023400e801b00c6279c15e85eb1d06045c4b940638036192c04680a300c603d40208af914e21d5c08b86d9032e2432051c01b003a278c15e8af90eae1d5485382eb0db2179c32585d701ea26cc020831710860c34176856b02bd023600e8b5280db413c10f8e88808301040464057819e3912020c96100da066c02083ab007a338c261805716962cbc1de813107f6039a02bc05700da333202bcca30082015c0008ce3007a0fec25380a906061774036847d0756192411791290af2028a073c4031eed0106020806d836201b2020c04101ee015a020c11900ae1924036819b0082250462289311876100c098889b019e03f472440419896015c03680cf01ce000401e80410b4e338c03a81350c221a5412e404199c604d402081371c462d0209ac135199104de01e869519c61b24361867d214e385c5ca91e7108504d65c8895d12763272073c6490486161c1b485cb0882039c0c086be81fb148c01e408d979a02345a040d38c3e1774086409988e200f2046cce30612258415e82c31945020620d801080af020404c8ce1179a004402b808d0312338a02bcce100da00540078b4103c2015c45240818102338204ccce1003a334c04c8acf19c22d0401e801103ce156c4524099823216240368ce1002a003c0f08b4119c6006c1888b970c4e131c6668af90ebe1ab4625803d08de121a048c25105d9022e1ae803c80db258401e806d19c2277c4178b4080db277c04580910132095c008806d1d41026622f8ca2812300440948b41022e022c036809108d631f2048c0cf1c71022e045809908f204a45a080911e261844067813f01a50266671808b179a2d04008809905ad03d608c89188123045c08d89cc811702440458ce101ea334a045c09101163382031c06305c9022e5a089df00360af407e808b18f90246000844d007a04d423c8137134e23f45908b2f01221f5c098870913fe1a4c27941379946258409b8001026a11e42128a72826f000409a8479007a11344e6893f012204c43d386cb0272289a09ac137026a338a09cc66109e504de01e8b2f1936275c4a787a7022e1b2c33089b5145904d601e8001089a04d409b89a711fa1f9409887250d1e053c03689fe826f04d409b8961022e277a09bc137117612a430f87a11a2a1b0c2bc90a710d60a1c4864137807a0004226814b02621e843658661029a01b44c44135807a00042268b4b13ba256c08b87a702621b2c33083810299046608c85e10bbe1012099c37b0079049e1bf803c823b07740a180108233177c1714113860e1cc2086c3090e6104263138d0e81ff0b7433b40fd914a0aac53840f788fa000206ec1e101b902f623480bc80f7138403d8a451dad03c60fc83868197032c84140e1956a03844ce40eb8c461c6a070c469010d0306411801b003a180c3aa870b19ce25c466980c1196903762fd8dc703b9035648b8ea48187030c83140d39e4638dc1c58f28819742142958ff88153115c05440c38dfe418200cc019152102fe8d68047092102f62378c84806b00d489d40b186d62ac2056c35f03d616040ba85b30b6a14442d08338814b090c2b0409388f20002046c38d1799022e08e88c28103044c669407f82360b3a03ec24d04a63ea203dc4e10116093c7d840458086011203bc3f1007901c67f382070021015619581b8806b015401a831f000900d602a8035002217ac2ff80578ab600f201ac83d006a015400e8890806b1d5c362869f103e00d44038f7f002100d602a807d00f6388c3d081e10222003c00a80350fa60a94431405580aa20f40388057100d01c6008807103ce207a038c29f00f601fc12a82330dd62e0a02bc07100ae1f54443807d010201ec0524071812622344538647011a020403f80710e861d0435986a7016201dc05684a30cd502b645385df00aa01f4040807f107221e41788599105612bc48c885880ef1624453864700e21d0c359807680e3229c323807d010201fc05680b10aee153c44b8071110211e45d48862816301f4040887b092e21ba056c54f0e3e1acc2c488a70c8e01de2ef8055113e01da049c08d00fa020403d8093110e02960ac841310ed024e03e808119721a7488582811101023602b87d280ef01f403f883505e220f202bc8a700aa015c03b4089857a1c1203bc07d0102223441e88ad11020a0425a8f7a80df110420b83a680af015c03b806f1a1e098c03e807f02fa3e1a03bc07b01023b9403785df0c8e42c401b809312c601da037c08100f601fc31383df00de35340448d5480df44f41ef405780f6) (ReplayFast.packedGroup 6 0x28407a805b1039019602181b1003a01040b08153004e0904002822d032213c403280d10e821a9c042d0af0339019611d82390b16028407a813b00b60f6200fc01f05f608b411c8241000a010c0d8801d0082072c0ed819102c2054c01385d903f6019424f812080cb13c42ec86a9071e067409d8426803f01040ed824103ba007417c82bb0082054c002801f03221c642ec857b09e242bc0ce8a9f03c2188c16686530d86127c31e85f102e9007e12081dd003a0be415d804102a600142ec90ff032213c416681fb03c22a7c1e58184803b010c3138241000a1764020801f05fe0bf4116823b05760b1c0c884f1003a034439e8623000e1b0402ec413038d00762c580a1003a060c1ec84c91e6a0ea200fc0430362007c0d2853c803f010c0d8802704820014042801f051e01740c8806504360672032c043010a007c0d88027051e090402e8065042a0c0c02080050af602348cd82e10e22022411a8393028a29ac09f408d8c4e010c042801f0362009c147805d03ba085407b83030082060c21f823709ce028c046826706360b8414b8089076e128406940658246053a02ec6270b160284032801d0306074409184c8803f010402186270482001400f858b014200740c183d907aa04441a783a9071e01741168191179e1cf43818176803f0c0c0208623008606c412080050bb207fc00f8159037e16ec5e04159808609040ff80410c4606c400285d906be127c0ac417784c2048200fc043036206bc07b8041004e0904002839f0e220c6c15d85c70ba20a6c14b8191000e076c2a28549003d0346068819c81ef06a40214085808606a42e9804303620e7a021c041032202140cc8043030e062c0ce83930482001427885d902ee16d415d881905fa1a9c181877d0c7d021602180fd0c9a072412840438316061c12080050bb207740c884f104a603f43268241000a17640c381dd032213c412980a10b16189c042823b1eda03dc0214085848200142ec818702a607740c884f104a602140d084b50c3e04842f882bd0822441c36642538322127415e8177833a0e4c0bb81c684a3028407e858b030606b419d83330816010c17e8293058e016c1d44241808207742ee81910c420054009819d0726128433786a7030e35fc0e341ab82de082c0d1c1c10642077201bc015000a00440ee80370dce1b14120403781ea193431381c1014200542c58107003a0c9c01b8452823f3cac797848f1df10476171811c811306ac0c28089034503ae0f7857901d6065c0b7811f038d07be0d881ef0f29093e0558e60823b04742b281f90f663f120f7c1b103dd093675a86731cb507be04981ee8497151c04ac5f71b7a212427d80bb012a18cc31b8c47001d092611e8010848b173c29d854107da2e3a07fc45b09760c241b7407781fe13e403b41d3847a33da07fc54703a6024c07f41d3840605fe01e8010811f11fc04783ea828b41447458145141105e60e98179096605fa0ccc49d0942066201ec553007908f62ac803c84670df401e422b870a00f2114c3890079089e22f803c82ef17bc0bb4147868a051a112c6670079079625281e4843f125438f86a70d661df426d41a1890206820c7c1970946010203ec18f00fa3b3c1258ed880fb01f4180421d85c6413a10dc359007904d60ef8231026a00ac164419f805600fa0c7cfa91d8209347d9405d858e01720acc731033d034e0ac80d3031d085e25a830a800b001467f4215800a25f2003c005000d082e0028348840b001412d4203800a341a100c0050df107fe00286fa83fb001436341f1800a13ba0f7c005101907ae002848483b700141a841d9800a20220ebc0051b1d074e0028f3a839700143b741c9800a22a20e3c0051985070e0028b72838300145f041bf800a30e20d9c005155106ae0028b1a83470014620419f800a2ee20cec00518c906660028c54832f00144f64191800a342a0c7c00514b506360028a86831700146784189800a2f920c3c0051a2106160028c6882ff00146634179800a33d20bac005193105c60028a8082df00145d3416b800a2b120b3c0051465057e0028a6e82b300145084121800a325200cc00501da00643b740ed800a1942033c00500ce0d2c67f4013800a004a060c00515d901e62c3836504dd011611b800d008901ce090800e80cb224c2c580a30c4e2a7c11d81a100b637fc06080ed00c9016e1b18078806f0a7402140358e760722019c1cb08ba1ffa00bc0530ea1002e0ac8633002e09cc11b81590c66005c136871704e602744498249072e01d4154805b04f246cc18f832b0066002c13e8235006e468c6a983db0069005e3198159055a189c03988c7002e36d2039c23700e505668d680cc82ab1dcc6e0414f805221320a5c5dd0ecd027e0218273013e08c4264407986d601e20a3c43906ed050e2998539001d04fe8229043091e3e2a09ecadf14da21c453f41399caa123c74c41378b16264208cc119068d013e08c804e826b0464282412f8232091208bc1190d0903f608c894081ef046419840eb823222ba073c11910c1038608c90b081bb04640ec40d982320d32060c1190e1d02f608c812e8153046426340a38232227a001c1190005024608c81da811b046413440878232228a015c11903a5007608c84e88037046431c400f82321752002c00510460372002c01d001e))) (q (q (ReplayFast.packedGroup 6 0x466c1734037800a00cc00f864907d61714220831302e6024c2018a05077e4304020817b027e1194115904e8067001400080930c9218440078045006602942014033800a00040678611003e0b9a017cea32102049c834401f800a007c0968027819e033200fc005004e00cc04a8005007e0004017860b004e18cc2bc8435069e024c324819f003e03f407083cf025e004401b807d047a159a01bc6350279007e00280010eea10d4319802f0c16067c019803f019e009c2c68037003e03240018386803f001400084350c6600bc305819f006600fc013843b132602ec05e809d04d608e400f40378e92046404e824704d500ce0028001005e182c21a8633004e037401f80370066012c28e80428097001401b8033000200bc30584350c66009c06e803f033e010e0e28010807f0cd40174037865600ba019c005000200bc30584350c66033c0cd803181ba391c0ae8e728027004c744402f800a009c04980cf1d1209fc009c013209d009e002800f121d007600e8027093600c401780ab013205fc646811b00fe025a018c0050a8e149c013847c805f2cdc57d80ff16c5009e002801d0a8e05fc01385f707d618dc11e802f144a2f545a982d71a0100be002824b0fb9009e6848bd901fe32ea00ecb4b17a233cc65682bd061204c40aa82230911001e00383bb12d9001e25f8006802b3a1c7dc82212039004e04d9048801301b47f34007896a2542002c00703ba00240028013002a019a009c1dd0bba004c0204007806e01040eb80068027071c0c3819d0826004a003c00700ba077400381c7003a12fc0c3401d8c46052c88581910f0e0672009c4bf217a0642003c007003a001400983690b0e002401380330a8e0f1435783d1036a0c62013c013000a0da42c38009124607f401381630562089402583d707d20c62003c187000e05bc0e3805b161d001e00480050026063c250800702d606cc0b8820502be17bc25f886d222a0afc0f08de2800f05bc250818f000a004c0ee803f03c221b40ce4005801200c40c3816f000e067400381ff000a176401b802f09420102003c00703ba0474026804305de061a021c043001206ac021800903860afc0c48bc5000a06340f68215059a1b0c3678600809b010c0b7403f8c321b0c85382bf060e106c0b385ef00c64452003c11d000e00fc0c3819700821e5c0e3403f800e002410540078012001c0b7403783820026020803703ba00fc0e38009030e12fc075403f831e188c00481ef1a2900de0d88009838e061c00480410316127402c8216801305bc01b803f03ba013402081d90322004c2ee8009031e02044918005039613c43298187038e104c1e5408182f207640c88009031e07840448081000a072c05181e30206062c11987128103004c0fa84810419013607681d9032207742ee8009031e1d9c8858187038e01043c1819c807f00240c7818700220774060861f03ae05b201bc20302fe00ce2b1821c803311540a48378802700640908013030e187c01981b1031607940e3403383ba004c054401983ba00640c78013040206443108d148063001c018402f8c3e044a00ec0370039006600981dd0bba006400e80370322188409081c1030e0674255810c803304840f581dd057a00640e08081018100660e081eb02de077400985dd0346067425586250e61004e00c81c7002604840c581dd03e21cba00cc1910afe071c06080130032065c003816f00820704090840f0c5a055c0c384bf043d003e049800f005e000420185a70c921844201844b01de00cc894400f819e0004308800f05cd00ce07e8032801f003c0008611012600fc0db90e301f6064c0418040807f00042ae80930c2200bc32491290af20d3c2a3803f0b4e03f40fc8fbb002222ac09e403f800210ec2ae80930c22033c21a804d030604143a4803f01221ff407b4091820a164474485af1e250136026817d0082130c068400f800218440498649001e02dc05980b5015e007c16c400f819e000430882e70162000430880930bee157401780cf086a039c04882f5001e140c01f80e9050902c60178093000218442ae80cf05ce10d405980b1046206b4048810b23ba050c14240b1816e0b9c05980b5015e024400f81648123010405b80b3098a020e0688343063100be0178045819e01d2017c5cb0c2210fc8cd80cc80530d8c1b585a70b1615742fb801b1a1e020c307860d008a10fc014802f020208c412b8143050a275403440298052024401580bd153e273a022c58b0036183430785a71a1e011408381b8808b162c04180b10aba051c0228111016a03240694111839e15742e98467142a06e207bc01111fa0fcc7df40d3881201a2068d04d1f1a123c82340a9831e07c468a400783ba001c03340a38322076416f408d9f2a424c2479090811300a416281d1039e374a042cea9091e3aba03cc2291d11019e0e08187032e381c10a40658982056c0fb401d8c4e00740548008803b07040ee801d030e0c2415e808080bb12840ce405b8bba0772021c009000e06c401840378c6e001c0334027a25a01e2004c0070011007e0d3875a803b0304003c191048200142bd80070606010402181b10bb2071c0c38037061e0672003c04100ba010c0d8801f003a01040a980270482001403282fb1eda174c15d800700b6064431185d909e21b0438c808480b7) (ReplayFast.packedGroup 6 0x7400681291e26001400e8795001b033c002801d006201d40088017010600840068019011e004c063806505ed00660418005003a00c422680190a2e0dc407a8117008201bc02a806b02d1008617384e50009005e0088e89005602ac025903a801b001400e8021006204ac47c801700a2013c02d820f0995001e455803a800b00340038004801b003401240078046137c0068025000e020480f4007a09a018c0034023a096412409990412092011c01a400d805e00a40068005006200e401185610b86162405f400d805a003457980230066170c3dd8560805300bc01480750062014c01c8028805f00bc0118031006e0174034802d80c201ca003d04b005a001c01880230b82017c8248065007d017e0168133006a2bcc820402d805a00de017802300620012016cd09005a00e4002402d80e2407c01b82970192083c01681950412084c03f859d00a7212c2b04037842201c2002c005008e412c820813305224122002c005005301a4825840301e600a41b480770ac2413a002c0752096017c01b80110052001474483b3203d00160ef805306ea07e4002874e80e70394006823700e500d603c904a80533a2407c90408003037c000400580520012000c0010069020e084800481030004087407f80020d8203ec00106b501ce000839c80df00041b3406d80020e6a033c00103790196000840c80c30004214405f81ae001202ec00113a9016e1b6800480b30004182405594ce0012026c0010431012e000842280870004258404180021bf201fcd0f000900e62b78004806f149c0024033a19e0012018c647000900be2fb80048057000418a40278aba0012012c0010561008e1f08004803f1834002401d88f2001200cc51b0e9d005e53588f9000a181c28a80d8801f0004055801d1d25002e00082dc800f001c4ac805912d9001e11380991961000e0dc80018032001400b80270c92212c0028003000e0004226800b057a029c1d7808b18b5002e0028017004e169a001c0050006002c3ca80170022009c003800f13ca02b42d389c8801f0014008800f0016230405580030f2a005c09480010c22162458a8e3b007a0a644f44017800a002c0088007000211340018795002e006400f899d03ce0c8c20789da803f00140038001089a0a5200cc0050006002c3ca80110002001c22689d312921e9c05586cb0cc205340988c70802f0014001800b001e1e5409480010c22005c1158f28802f005c0024007800a001c001800111fa11f40f7800b0252006402390eb1aca004405585011c5900660028003000211f40f788fd003e27f44fd8a070032010200fc0050002000c005812908fa07bc78f800511fa02ac00bc001001e000c005812908fa07bc71b80050c220a4479482331e45003e0028003001604a4000847d03de3c4a005c005000600040d8847c800f009c00288fd001e002c324824316a6001c536400b800a192400580e0801f000c5958011166e23f405580050006000423e81ef025223f400780170fae26ac01c8e36802f00140f78001089a1c243498150801f09240028003000211f40f78b37082a2cac207808b09ee2d6a003c011000a0004055823d115607e40678e6b0c223982001c005002e0094000800f0c22182c21a800701260154871811507ca000c6ef4017800a007c0008025001e011c308860b086a1924066892701ba212c00b8387000a0004007801f0c9218440128047019a249c42587751aca182c02f8435065200c400880ab005e00ca00fc01f23d200140008025086a003c305801f0172184402380c504220334015401f803e00140078007012606ec0028025050e07cc0638005001e000401280470c220e1a00fc005001e000401280470c22182c21a8023019a037400f802b870e1364015877a803f00140078007012606ea007c005003e00140008025008e004c007860700ea10d4008890f01ba158428d8087076d00ce8c0908c804b00140008025006620b4308800701261924071833c8067001401280010c220b9c0028001004a184403a800f012619242b08463080500960678024805f05fc0e94025804a001400fc0070126112a003c1a7000a00dc019832b05aa06b400080cf0c16007c04980410986001c05d803f019a01cc2e785411002075403082fb0bf200ba01fc0bb048a110403981810c660a4a017c02f007e010c025822b010a3962025d06f091e3e42021c09b046604e201fc03f013608cc74d403f9d5e08ac839402f849a2a74093808c800f00140498041003e1924003802f0882172c894840301fa0f342fc8182805f00140c081ad006e0cd40678033003e024c20180ef052607a4064858b03f208441c34007800a033c019801f0126130c01787ed000e031c0bf805f01960354093906a800f00143248037065600cc000803f045e024c00f80cf098600bc3f6800705aa0cd430580430246049421b817b01ba012c53d813500be0ba406580d522da049c836404b81e2036c441802b00c9010e00f84410bf2007c01980cf033605fc0378042807f00140498001003e00dc06784c3005e1fb400383350656182c019819b0c9207a407e840b03f200fc22085bd0bf2060c0bf83c70087093408f81411ee500fe21b818107b218cc0bf805f01ba04bc31a80c305d227e418689f0806f001401b801f006619241f585c50882)) (q (ReplayFast.packedGroup 3 0x4dc2c58045225200240008011001a000c002847d002e001c2c581d5002a2a7c0e68452800f00940fc8019000e02ac0678e60802b0034036400f800a007c067800e8003033c006801b0806412400e8fe712be08fc10480c7002200540008058803700440678003001a001400d80fd018e002200dc003001a033c03a800500560084109823f0422082440a80b501920054204804d00860b9c01e807b079e413c00f801a804301d4002802101c2002600f800880433f9c015802504be081c026401d803a00441038c5c803b037c0248010803307e40b4807d1f61005e27d8027163d004e20185912091000e001800d800a) (ReplayFast.packedGroup 2 0x5819b002200340028001019e000c02d800f12d5000e0068067002a41240068005000600240038591015639140988cac801307e400c888b049d001e2c580a1013d0016008800d000a100c00990490156037c61f813100ad0016002800d0002004423e8017000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27441 : (runProg 6 (evenMask 217) (s27441,get4 s27441 0) p27441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h30 h35 h56 h64 h76 h80 h84 h90 h91 h94 h99 h100 h107 h109 h110 h117 h120 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27441 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4230,Z7620,(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5081 u84 84) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2071,(R (R Z5674 u100 100) u107 107),Z2071,Z2071⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6602 u35 35) u99 99),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4639 u56 56) u109 109) u120 120),(R (R Z7824 u35 35) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5233,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z5767 u109 109) u127 127),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3388,(R (R Z6832 u35 35) u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1498 u94 94),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2547 121),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R (R Z7088 u35 35) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u80 Z689 80),(R Z4904 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1832,(R Z5542 u107 107),Z1832,Z1832⟩,⟨(R u62 Z2789 62),(R (R Z6208 u35 35) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨(R Z3895 u76 76),Z7316,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7693 u28 28),(R u65 Z27 65)⟩,⟨Z982,(R (R Z5144 u84 84) u117 117),Z982,Z982⟩,⟨Z2143,(R (R Z5701 u100 100) u127 127),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6692,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z293,(R (R Z4718 u117 117) u127 127),Z293,Z293⟩,⟨Z1194,Z5261,Z1194,Z1194⟩,⟨(R u62 Z2356 62),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3454,(R (R Z6865 u35 35) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z462,(R (R (R Z4841 u76 76) u100 100) u109 109),Z462,Z462⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5374 u90 90) u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z5960,Z2608,Z2608⟩,⟨Z3756,Z7148,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R Z4941 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1919 u109 109),(R Z5580 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2936 57),Z6288,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4012 u76 76),Z7497,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4483 u100 100) u109 109),(R (R (R Z7741 u28 28) u35 35) u99 99),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5171 u84 84) u109 109) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2187 u110 110),(R Z5723 u107 107),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3232 u64 64),Z6751,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4748 u56 56) u76 76) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1245 57),(R (R Z5281 u107 107) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2415,(R (R (R Z5813 u107 107) u117 117) u127 127),Z2415,Z2415⟩,⟨Z3550,(R (R Z6952 u35 35) u99 99),Z3550,Z3550⟩⟩,⟨⟨Z548,(R Z4861 u76 76),Z548,Z548⟩,⟨(R u1 Z1668 1),(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2663 u99 99),Z6028,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3808,(R (R Z7208 u35 35) u99 99),Z3808,Z3808⟩⟩,⟨⟨Z811,(R (R (R Z4999 u56 56) u100 100) u120 120),Z811,Z811⟩,⟨Z1954,(R (R Z5614 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2954 121),(R (R Z6424 u35 35) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4076 u100 100),(R Z7527 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4578 u56 56) u120 120),(R (R Z7780 u35 35) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R Z5197 u90 90),Z1109,Z1109⟩,⟨Z2252,(R Z5748 u117 117),Z2252,Z2252⟩,⟨Z3337,(R Z6796 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z364 71),(R Z4778 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5301,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R u80 Z2490 80),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3596,(R Z6997 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z628,(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),Z628,Z628⟩,⟨Z1734,(R (R (R Z5415 u56 56) u90 90) u120 120),Z1734,Z1734⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z6120,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3864,(R Z7255 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z864,(R (R Z5039 u56 56) u120 120),Z864,Z864⟩,⟨(R u7 Z1987 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6516,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4164 u84 84),Z7583,(R Z4164 u84 84),(R Z4164 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4244 u56 56) u120 120),Z7632,(R u1 Z15 1)⟩,⟨Z940,(R (R Z5107 u84 84) u109 109),Z940,Z940⟩,⟨(R (R Z2081 u100 100) u120 120),(R (R (R Z5679 u100 100) u107 107) u127 127),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3106,(R (R Z6636 u35 35) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4660 u117 117),(R (R Z7828 u35 35) u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5246 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2299,(R Z5773 u127 127),Z2299,Z2299⟩,⟨Z3422,(R (R (R Z6841 u28 28) u35 35) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R Z4820 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1560 27),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2563,(R (R (R Z5867 u56 56) u120 120) u127 127),Z2563,Z2563⟩,⟨Z3715,Z7103,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4913 u84 84) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1836,(R Z5553 u107 107),Z1836,Z1836⟩,⟨(R u126 Z2816 126),Z6232,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R (R Z3978 u76 76) u84 84),(R (R Z7346 u35 35) u99 99),(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4390 u109 109),Z7709,(R u65 Z31 65)⟩,⟨(R Z994 u28 28),(R (R Z5153 u84 84) u117 117),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2154,(R (R (R Z5705 u56 56) u100 100) u120 120),Z2154,Z2154⟩,⟨(R u62 Z3181 62),(R (R Z6724 u35 35) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z297,(R (R Z4724 u56 56) u120 120),Z297,Z297⟩,⟨(R Z1207 u56 56),Z5266,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2364 62),(R Z5796 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3491,Z6869,Z3491,Z3491⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1637,(R (R Z5378 u90 90) u117 117),Z1637,Z1637⟩,⟨Z2613,Z5980,Z2613,Z2613⟩,⟨Z3763,(R (R Z7156 u35 35) u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u80 Z788 80),(R Z4945 u90 90),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R (R Z5585 u56 56) u120 120) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z6360,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4018 u76 76) u109 109),(R (R Z7505 u35 35) u99 99),(R (R Z4018 u76 76) u109 109),(R (R Z4018 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4490 u100 100),(R (R (R Z7749 u28 28) u35 35) u99 99),(R u65 Z66 65)⟩,⟨Z1076,(R (R Z5177 u84 84) u127 127),Z1076,Z1076⟩,⟨Z2212,(R (R Z5728 u109 109) u117 117),Z2212,Z2212⟩,⟨(R u126 Z3303 126),Z6759,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4755 u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5285 u109 109),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5817 u109 109),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3568,Z6967,Z3568,Z3568⟩⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R (R Z4865 u56 56) u76 76) u120 120),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u65 Z1703 65),(R (R Z5399 u90 90) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,Z6048,Z2668,Z2668⟩,⟨Z3833,Z7216,Z3833,Z3833⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5009 u56 56) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1962,(R Z5626 u109 109),Z1962,Z1962⟩,⟨(R u121 Z2958 121),Z6452,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4088 u107 107),(R (R Z7532 u35 35) u99 99),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4591 u107 107) u109 109),(R (R Z7800 u35 35) u99 99),Z159⟩,⟨Z1121,(R Z5201 u90 90),Z1121,Z1121⟩,⟨Z2256,(R Z5752 u127 127),Z2256,Z2256⟩,⟨Z3352,Z6802,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4785 u76 76) u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1447,(R Z5308 u117 117),Z1447,Z1447⟩,⟨(R u80 Z2500 80),(R (R Z5844 u56 56) u120 120),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3616,(R (R Z7018 u35 35) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4885 u76 76) u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1755,Z5510,Z1755,Z1755⟩,⟨Z2731,(R Z6132 u28 28),Z2731,Z2731⟩,⟨Z3874,Z7268,Z3874,Z3874⟩⟩,⟨⟨Z877,(R (R Z5048 u56 56) u120 120),Z877,Z877⟩,⟨(R u71 Z2007 71),(R (R Z5655 u100 100) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3021 57),(R (R (R Z6542 u28 28) u35 35) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4197,(R Z7591 u28 28),Z4197,Z4197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4268 u90 90) u100 100),Z7641,(R u65 Z19 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5125 u84 84),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u57 Z2089 57),(R (R Z5685 u100 100) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3117,(R (R Z6652 u35 35) u99 99),Z3117,Z3117⟩⟩,⟨⟨Z269,(R (R Z4683 u56 56) u120 120),Z7835,Z269⟩,⟨(R u71 Z1167 71),(R Z5251 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,(R Z5784 u117 117),Z2313,Z2313⟩,⟨Z3437,(R Z6845 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z440,(R Z4832 u76 76),Z440,Z440⟩,⟨Z1582,(R Z5363 u90 90),Z1582,Z1582⟩,⟨Z2585,(R (R (R Z5872 u56 56) u120 120) u127 127),Z2585,Z2585⟩,⟨Z3722,(R Z7128 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z725 7),(R Z4921 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1876,(R Z5560 u109 109),Z1876,Z1876⟩,⟨Z2836,Z6252,Z2836,Z2836⟩,⟨(R (R Z3988 u76 76) u90 90),Z7372,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4406 u117 117),(R (R Z7716 u35 35) u99 99),(R u1 Z36 1)⟩,⟨Z1044,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1044,Z1044⟩,⟨Z2161,Z5710,Z2161,Z2161⟩,⟨(R u126 Z3195 126),Z6735,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4735 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5272,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2401,(R (R Z5801 u107 107) u127 127),Z2401,Z2401⟩,⟨Z3512,Z6876,Z3512,Z3512⟩⟩,⟨⟨(R u27 Z503 27),(R (R Z4851 u76 76) u109 109),(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1641,(R (R Z5383 u90 90) u107 107),Z1641,Z1641⟩,⟨Z2640,Z5996,Z2640,Z2640⟩,⟨Z3780,Z7174,Z3780,Z3780⟩⟩,⟨⟨(R u80 Z800 80),(R Z4950 u90 90),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1928,(R (R Z5597 u100 100) u127 127),Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z6380,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4032 u76 76),(R Z7512 u28 28),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4505 u100 100),(R Z7755 u28 28),(R u65 Z70 65)⟩,⟨Z1083,(R (R Z5182 u84 84) u127 127),Z1083,Z1083⟩,⟨Z2244,(R Z5734 u117 117),Z2244,Z2244⟩,⟨Z3319,(R Z6769 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1312 u28 28),(R Z5290 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2459,(R (R Z5824 u109 109) u117 117),Z2459,Z2459⟩,⟨Z3574,Z6976,Z3574,Z3574⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4869 u76 76) u107 107),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1713,(R (R Z5404 u90 90) u117 117),Z1713,Z1713⟩,⟨Z2675,Z6068,Z2675,Z2675⟩,⟨Z3841,(R Z7238 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R u65 Z845 65),Z5016,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1971 u110 110),(R (R Z5635 u56 56) u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4099,(R (R Z7548 u35 35) u99 99),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4610 u56 56) u107 107) u120 120),Z7806,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1127 u94 94),(R (R Z5207 u90 90) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2260,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2260,Z2260⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1471 u30 30),(R Z5312 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,Z7040,Z3641,Z3641⟩⟩,⟨⟨Z657,(R (R (R Z4891 u56 56) u76 76) u120 120),Z657,Z657⟩,⟨(R Z1759 u100 100),(R Z5517 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2740,Z6152,Z2740,Z2740⟩,⟨Z3878,(R (R Z7275 u35 35) u99 99),Z3878,Z3878⟩⟩,⟨⟨Z887,(R Z5059 u84 84),Z887,Z887⟩,⟨(R u71 Z2019 71),(R (R Z5663 u100 100) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z6568 u28 28),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,⟨Z4211,(R (R Z7598 u35 35) u99 99),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4280 u90 90) u107 107),(R (R Z7669 u35 35) u99 99),(R u65 Z23 65)⟩,⟨Z974,(R (R (R Z5134 u84 84) u100 100) u117 117),Z974,Z974⟩,⟨(R u121 Z2119 121),(R (R Z5692 u100 100) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3121,Z6672,Z3121,Z3121⟩⟩,⟨⟨Z288,(R (R Z4700 u56 56) u120 120),Z288,Z288⟩,⟨(R u71 Z1174 71),(R (R Z5257 u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2320,(R Z5788 u127 127),Z2320,Z2320⟩,⟨Z3446,Z6857,Z3446,Z3446⟩⟩,⟨⟨Z453,(R (R Z4837 u76 76) u127 127),Z453,Z453⟩,⟨(R Z1603 u127 127),(R (R (R Z5370 u56 56) u90 90) u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2599,Z5918,Z2599,Z2599⟩,⟨Z3737,(R Z7134 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4930,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1893,(R (R Z5565 u109 109) u127 127),Z1893,Z1893⟩,⟨(R (R Z2874 u117 117) u120 120),Z6272,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z4006 u76 76),Z7490,(R Z4006 u76 76),(R Z4006 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4439 u109 109),Z7729,(R u1 Z41 1)⟩,⟨Z1051,(R (R Z5166 u84 84) u109 109),Z1051,Z1051⟩,⟨Z2171,Z5715,Z2171,Z2171⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z6744,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4742 u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5276 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2406,(R (R Z5807 u107 107) u117 117),Z2406,Z2406⟩,⟨Z3530,(R (R Z6894 u35 35) u99 99),Z3530,Z3530⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u80 Z1651 80),(R (R Z5388 u90 90) u107 107),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2648,Z6012,Z2648,Z2648⟩,⟨Z3801,Z7185,Z3801,Z3801⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4992 u100 100),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1946,Z5606,Z1946,Z1946⟩,⟨(R u121 Z2949 121),Z6408,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4055,(R Z7522 u28 28),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4523 u109 109),(R Z7764 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1101 u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2248,(R Z5739 u117 117),Z2248,Z2248⟩,⟨Z3327,Z6774,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4772 u76 76) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R u27 Z1364 27) u28 28),(R (R Z5295 u56 56) u120 120),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R (R Z2480 u16 16) u64 64),(R (R (R Z5829 u56 56) u109 109) u120 120),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3591,(R (R Z6985 u35 35) u99 99),Z3591,Z3591⟩⟩,⟨⟨Z620,(R (R (R Z4875 u76 76) u107 107) u127 127),Z620,Z620⟩,⟨Z1724,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1724,Z1724⟩,⟨Z2682,Z6092,Z2682,Z2682⟩,⟨Z3860,(R Z7251 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u65 Z853 65),(R Z5023 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1976 u110 110),(R (R Z5644 u56 56) u120 120),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6496 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4136 u84 84),Z7566,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4627 u109 109),(R (R Z7819 u35 35) u99 99),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1135 7),(R Z5227 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2280,(R Z5763 u109 109),Z2280,Z2280⟩,⟨Z3382,Z6816,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4794 u76 76) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1490,(R (R Z5348 u90 90) u117 117),Z1490,Z1490⟩,⟨(R u57 Z2525 57),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3689,Z7066,Z3689,Z3689⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4899 u76 76) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1764 u100 100),(R (R Z5531 u100 100) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2772,Z6192,Z2772,Z2772⟩,⟨Z3882,Z7308,Z3882,Z3882⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5072 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2031,(R Z5670 u100 100),Z2031,Z2031⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z6584,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨(R Z4219 u107 107),(R (R Z7613 u35 35) u99 99),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4231,Z7623,(R u1 Z6 1)⟩,⟨Z917,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z917,Z917⟩,⟨(R (R Z2077 u100 100) u120 120),(R (R (R Z5676 u100 100) u107 107) u117 117),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z6604 u35 35) u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4640 u56 56) u109 109) u120 120),(R (R Z7825 u35 35) u99 99),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5234 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5770 u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3390,Z6835,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z422 65),(R Z4813 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1553,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,Z7091,Z3710,Z3710⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4905 u84 84) u90 90),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1833,(R Z5547 u117 117),Z1833,Z1833⟩,⟨(R u62 Z2790 62),Z6212,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3903 u84 84),Z7328,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4376 u100 100),(R Z7695 u28 28),(R u65 Z28 65)⟩,⟨Z983,(R (R (R Z5145 u56 56) u84 84) u120 120),Z983,Z983⟩,⟨Z2147,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),Z2147,Z2147⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6700,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z294,(R (R Z4720 u117 117) u127 127),Z294,Z294⟩,⟨Z1203,Z5262,Z1203,Z1203⟩,⟨(R u62 Z2358 62),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3456,(R (R Z6866 u35 35) u99 99),Z3456,Z3456⟩⟩,⟨⟨Z473,(R (R Z4842 u76 76) u100 100),Z473,Z473⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5375 u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2610,Z5964,Z2610,Z2610⟩,⟨Z3759,(R (R Z7153 u35 35) u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u71 Z749 71),(R Z4942 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u117 117),(R (R (R Z5581 u56 56) u117 117) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2938 57),Z6292,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7499,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4485 u100 100),(R Z7742 u28 28),(R u65 Z63 65)⟩,⟨(R Z1073 u117 117),(R Z5172 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2188 u110 110),(R (R Z5724 u107 107) u127 127),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R Z3233 u64 64),Z6753,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4749 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z5814 u56 56) u107 107) u120 120),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3563,Z6955,Z3563,Z3563⟩⟩,⟨⟨Z550,(R Z4862 u76 76),Z550,Z550⟩,⟨(R u65 Z1692 65),(R (R Z5395 u90 90) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2664 u99 99),Z6032,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3809,Z7211,Z3809,Z3809⟩⟩,⟨⟨(R u1 Z814 1),Z5002,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1956,(R (R Z5617 u107 107) u109 109),Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z6428,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4079,(R Z7528 u28 28),Z4079,Z4079⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4579 u56 56) u120 120),(R (R Z7781 u35 35) u99 99),Z141⟩,⟨Z1112,(R Z5198 u90 90),Z1112,Z1112⟩,⟨Z2253,(R (R Z5749 u117 117) u127 127),Z2253,Z2253⟩,⟨Z3339,(R (R Z6799 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z4780 u76 76) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5302 u127 127),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2497,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2497,Z2497⟩,⟨Z3613,(R (R Z7009 u35 35) u99 99),Z3613,Z3613⟩⟩,⟨⟨Z631,(R (R (R Z4882 u76 76) u109 109) u127 127),Z631,Z631⟩,⟨Z1743,(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),Z1743,Z1743⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6124,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3866,(R (R Z7258 u35 35) u99 99),Z3866,Z3866⟩⟩,⟨⟨Z869,(R Z5043 u117 117),Z869,Z869⟩,⟨(R u7 Z1992 7),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6524,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4172 u84 84),Z7584,(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4251 u127 127),(R Z7633 u28 28),(R u1 Z16 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5111 u84 84) u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R (R Z2082 u100 100) u120 120),(R (R Z5680 u100 100) u109 109),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3107,(R (R Z6638 u35 35) u99 99),Z3107,Z3107⟩⟩,⟨⟨Z247,(R (R Z4662 u56 56) u120 120),(R (R Z7830 u35 35) u99 99),Z247⟩,⟨(R u71 Z1161 71),(R Z5247 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2304,(R (R Z5776 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3430,(R Z6842 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4822 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1564 27),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2570,(R (R (R Z5869 u56 56) u117 117) u120 120),Z2570,Z2570⟩,⟨Z3716,Z7107,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z720 7),(R Z4914 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1837,(R (R Z5555 u107 107) u117 117),Z1837,Z1837⟩,⟨(R u126 Z2818 126),Z6240,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z3980 u76 76) u84 84),(R Z7354 u28 28),(R (R Z3980 u76 76) u84 84),(R (R Z3980 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4391 u109 109),(R (R Z7713 u35 35) u99 99),(R u65 Z32 65)⟩,⟨(R Z995 u28 28),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2157,(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127),Z2157,Z2157⟩,⟨(R u62 Z3182 62),Z6728,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z298,(R (R (R Z4726 u56 56) u120 120) u127 127),Z298,Z298⟩,⟨Z1210,(R Z5268 u107 107),Z1210,Z1210⟩,⟨(R u62 Z2365 62),(R (R Z5798 u107 107) u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3500,Z6872,Z3500,Z3500⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4848 u76 76) u100 100) u127 127),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u80 Z1638 80),(R (R (R Z5379 u56 56) u90 90) u120 120),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2620,Z5984,Z2620,Z2620⟩,⟨Z3775,Z7161,Z3775,Z3775⟩⟩,⟨⟨(R u80 Z794 80),(R Z4946 u90 90),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1924,(R Z5586 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2942 57),(R Z6364 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R (R Z4019 u76 76) u109 109),Z7506,(R (R Z4019 u76 76) u109 109),(R (R Z4019 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4494 u100 100),(R (R (R Z7750 u28 28) u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z1077,(R (R Z5179 u84 84) u117 117),Z1077,Z1077⟩,⟨(R Z2213 u35 35),(R (R (R Z5729 u56 56) u109 109) u120 120),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u126 Z3306 126),Z6760,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1296,(R Z5286 u109 109),Z1296,Z1296⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z5819 u109 109) u117 117),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3569,Z6968,Z3569,Z3569⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4866 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u65 Z1704 65),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,Z6052,Z2669,Z2669⟩,⟨Z3835,(R (R Z7220 u35 35) u99 99),Z3835,Z3835⟩⟩,⟨⟨(R u1 Z830 1),(R Z5012 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1963,(R Z5627 u109 109),Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6460,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4091 u109 109),Z7535,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4592 u107 107) u109 109),(R (R Z7801 u35 35) u99 99),Z160⟩,⟨(R Z1123 u94 94),(R (R Z5204 u90 90) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2257,(R (R Z5753 u107 107) u109 109),Z2257,Z2257⟩,⟨Z3353,Z6804,Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1461,(R (R Z5309 u117 117) u127 127),Z1461,Z1461⟩,⟨(R Z2501 u110 110),(R (R (R Z5847 u56 56) u117 117) u120 120),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3617,(R (R Z7019 u35 35) u99 99),Z3617,Z3617⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1756,(R Z5513 u109 109),Z1756,Z1756⟩,⟨Z2732,Z6136,Z2732,Z2732⟩,⟨Z3875,(R (R Z7272 u35 35) u99 99),Z3875,Z3875⟩⟩,⟨⟨Z879,(R (R (R Z5051 u56 56) u117 117) u120 120),Z879,Z879⟩,⟨(R u71 Z2012 71),(R Z5656 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R (R (R Z6544 u28 28) u35 35) u99 99),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,⟨Z4199,(R Z7593 u28 28),Z4199,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4275 u90 90),(R Z7650 u28 28),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R (R Z5127 u84 84) u100 100),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u57 Z2095 57),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3118,Z6656,Z3118,Z3118⟩⟩,⟨⟨Z270,(R (R Z4684 u56 56) u120 120),Z7846,Z270⟩,⟨(R u71 Z1169 71),(R (R Z5254 u100 100) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2316,(R (R Z5785 u117 117) u127 127),Z2316,Z2316⟩,⟨Z3439,(R Z6846 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z446,(R (R Z4834 u76 76) u117 117),Z446,Z446⟩,⟨(R Z1600 u91 91),(R (R Z5365 u90 90) u109 109),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2586,Z5874,Z2586,Z2586⟩,⟨Z3732,(R (R (R Z7130 u28 28) u35 35) u99 99),Z3732,Z3732⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4926,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1879,(R Z5561 u109 109),Z1879,Z1879⟩,⟨Z2839,(R Z6256 u28 28),Z2839,Z2839⟩,⟨(R Z3995 u76 76),Z7375,(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4408 u117 117),Z7720,(R u1 Z37 1)⟩,⟨Z1046,(R (R Z5163 u84 84) u107 107),Z1046,Z1046⟩,⟨Z2162,Z5712,Z2162,Z2162⟩,⟨(R u126 Z3197 126),Z6737,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4739 u76 76) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5273 u117 117),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2402,(R (R Z5803 u107 107) u117 117),Z2402,Z2402⟩,⟨Z3519,Z6879,Z3519,Z3519⟩⟩,⟨⟨(R u27 Z509 27),(R Z4853 u76 76),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R u80 Z1642 80),(R (R Z5384 u90 90) u107 107),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2643,(R (R Z6002 u35 35) u99 99),Z2643,Z2643⟩,⟨Z3782,Z7175,Z3782,Z3782⟩⟩,⟨⟨(R u80 Z804 80),Z4973,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1931,Z5598,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z6384,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R Z7515 u35 35) u99 99),(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4506 u100 100),(R Z7757 u28 28),(R u65 Z71 65)⟩,⟨Z1088,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1088,Z1088⟩,⟨Z2245,(R (R Z5735 u56 56) u120 120),Z2245,Z2245⟩,⟨Z3321,Z6770,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5291 u109 109) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2475 u64 64),(R (R (R Z5825 u56 56) u109 109) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3575,Z6978,Z3575,Z3575⟩⟩,⟨⟨Z599,(R (R Z4870 u76 76) u107 107),Z599,Z599⟩,⟨Z1715,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1715,Z1715⟩,⟨Z2676,(R (R Z6076 u35 35) u99 99),Z2676,Z2676⟩,⟨Z3854,(R (R Z7241 u35 35) u99 99),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5018 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1972 u110 110),(R Z5637 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2963 121),Z6476,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4111 u56 56) u120 120),(R (R Z7550 u35 35) u99 99),(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4614 u107 107),Z7809,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1128 u94 94),Z5222,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2261,(R Z5759 u107 107),Z2261,Z2261⟩,⟨Z3376,(R (R Z6811 u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4791 u76 76) u90 90) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1472 u30 30),(R (R Z5336 u90 90) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2515 57),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3663,Z7041,Z3663,Z3663⟩⟩,⟨⟨Z659,(R (R Z4893 u76 76) u127 127),Z659,Z659⟩,⟨(R Z1760 u100 100),Z5519,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2741,Z6172,Z2741,Z2741⟩,⟨Z3879,(R (R Z7276 u35 35) u99 99),Z3879,Z3879⟩⟩,⟨⟨Z897,(R Z5066 u84 84),Z897,Z897⟩,⟨(R u71 Z2023 71),(R Z5665 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z6572,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,⟨Z4214,(R (R Z7605 u35 35) u99 99),Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4283 u90 90) u109 109),(R (R Z7671 u35 35) u99 99),(R u65 Z24 65)⟩,⟨Z976,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z976,Z976⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R (R Z5695 u56 56) u100 100) u120 120),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3123,Z6675,Z3123,Z3123⟩⟩,⟨⟨Z289,Z4704,Z289,Z289⟩,⟨(R u71 Z1175 71),Z5258,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2321,(R (R Z5789 u107 107) u109 109),Z2321,Z2321⟩,⟨Z3447,Z6860,Z3447,Z3447⟩⟩,⟨⟨Z456,(R (R Z4838 u76 76) u100 100),Z456,Z456⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5371 u90 90),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2602,(R (R Z5926 u35 35) u99 99),Z2602,Z2602⟩,⟨Z3738,(R Z7136 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u71 Z742 71),Z4931,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1894,(R (R Z5569 u56 56) u120 120),Z1894,Z1894⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6276,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨(R Z4007 u76 76),(R Z7491 u28 28),(R Z4007 u76 76),(R Z4007 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4442,(R (R (R Z7734 u28 28) u35 35) u99 99),(R u1 Z42 1)⟩,⟨Z1054,(R (R Z5167 u84 84) u109 109),Z1054,Z1054⟩,⟨Z2177,(R (R Z5717 u107 107) u109 109),Z2177,Z2177⟩,⟨Z3229,Z6746,Z3229,Z3229⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4743 u76 76) u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1235,(R (R Z5277 u107 107) u109 109),Z1235,Z1235⟩,⟨Z2407,(R (R (R Z5808 u56 56) u107 107) u120 120),Z2407,Z2407⟩,⟨Z3531,(R (R Z6910 u35 35) u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4858 u76 76) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u80 Z1652 80),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2660 u99 99),Z6016,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3803,Z7186,Z3803,Z3803⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z4993 u100 100) u107 107),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1948,(R Z5607 u127 127),Z1948,Z1948⟩,⟨(R u121 Z2950 121),(R Z6412 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4060 u90 90),(R (R (R Z7524 u28 28) u35 35) u99 99),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4543 u56 56) u120 120),(R Z7768 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R (R Z5192 u84 84) u127 127),Z1103,Z1103⟩,⟨Z2249,(R (R Z5740 u56 56) u120 120),Z2249,Z2249⟩,⟨Z3328,Z6777,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z361 71),(R Z4774 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u27 Z1365 27) u28 28),(R Z5297 u127 127),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨(R u80 Z2487 80),(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3593,Z6988,Z3593,Z3593⟩⟩,⟨⟨Z623,(R (R Z4876 u76 76) u109 109),Z623,Z623⟩,⟨Z1725,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1725,Z1725⟩,⟨Z2686,Z6100,Z2686,Z2686⟩,⟨Z3861,(R Z7252 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1977,(R Z5646 u127 127),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6500,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4142 u84 84) u100 100),(R Z7568 u28 28),(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4635 u109 109) u117 117),(R (R Z7820 u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5229,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5764 u109 109) u117 117),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3384,Z6817,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1495 u94 94),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2535 121),(R Z5858 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7082,Z3696,Z3696⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1829,(R Z5534 u109 109),Z1829,Z1829⟩,⟨(R u62 Z2777 62),(R Z6196 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3883,Z7309,Z3883,Z3883⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5078 u84 84) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2041,(R (R Z5671 u100 100) u127 127),Z2041,Z2041⟩,⟨Z3071,Z6588,Z3071,Z3071⟩,⟨(R Z4223 u109 109),(R (R Z7614 u35 35) u99 99),(R Z4223 u109 109),(R Z4223 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4241 u56 56) u120 120),Z7624,(R u1 Z7 1)⟩,⟨(R u27 Z922 27),(R (R Z5086 u84 84) u90 90),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R Z2078 u100 100),(R (R (R (R Z5677 u56 56) u100 100) u107 107) u120 120),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3102,(R (R Z6632 u35 35) u99 99),Z3102,Z3102⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4646 u109 109) u127 127),(R (R Z7826 u35 35) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5243 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2296,(R (R Z5771 u56 56) u120 120),Z2296,Z2296⟩,⟨Z3413,Z6837,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z424 65),(R Z4815 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u27 Z1554 27),(R (R Z5356 u90 90) u100 100),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2556 u117 117),(R Z5864 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3712,Z7096,Z3712,Z3712⟩⟩,⟨⟨Z705,(R Z4910 u84 84),Z705,Z705⟩,⟨Z1834,(R (R Z5548 u56 56) u120 120),Z1834,Z1834⟩,⟨(R u62 Z2792 62),Z6216,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨(R Z3975 u76 76),Z7329,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4383,(R (R Z7698 u35 35) u99 99),(R u65 Z29 65)⟩,⟨Z986,(R Z5146 u84 84),Z986,Z986⟩,⟨Z2149,(R (R Z5703 u100 100) u117 117),Z2149,Z2149⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6708,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z295,(R (R Z4722 u56 56) u120 120),Z295,Z295⟩,⟨(R Z1205 u56 56),(R Z5264 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2360 62),(R (R Z5794 u107 107) u109 109),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3458,(R (R Z6867 u35 35) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z484,(R (R Z4843 u76 76) u100 100),Z484,Z484⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5376 u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2611,Z5968,Z2611,Z2611⟩,⟨Z3760,(R (R Z7154 u35 35) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4943 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5583 u117 117) u127 127),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2939 57),Z6352,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4015 u76 76) u107 107),Z7500,(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4486 u100 100),(R Z7745 u28 28),(R u65 Z64 65)⟩,⟨(R Z1074 u117 117),(R (R Z5174 u84 84) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2196,(R Z5725 u109 109),Z2196,Z2196⟩,⟨(R Z3234 u64 64),(R Z6754 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4751 u76 76) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),(R Z5283 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2449 u107 107) u109 109),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3564,Z6957,Z3564,Z3564⟩⟩,⟨⟨Z555,(R Z4863 u76 76),Z555,Z555⟩,⟨(R u65 Z1694 65),(R (R (R Z5396 u90 90) u109 109) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2665 u99 99),Z6036,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3823,Z7212,Z3823,Z3823⟩⟩,⟨⟨(R u1 Z817 1),(R Z5004 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z6440,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4083,(R Z7529 u28 28),Z4083,Z4083⟩⟩⟩,⟨⟨⟨Z157,Z4581,(R (R Z7798 u35 35) u99 99),Z157⟩,⟨Z1115,(R (R Z5199 u90 90) u107 107),Z1115,Z1115⟩,⟨Z2254,(R (R Z5750 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3341,Z6800,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4781 u56 56) u76 76) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R Z5304 u56 56) u120 120),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R u80 Z2498 80),(R (R Z5837 u109 109) u127 127),(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3614,(R (R Z7016 u35 35) u99 99),Z3614,Z3614⟩⟩,⟨⟨Z646,(R Z4883 u76 76),Z646,Z646⟩,⟨Z1744,(R (R Z5417 u90 90) u127 127),Z1744,Z1744⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6128,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3868,Z7262,Z3868,Z3868⟩⟩,⟨⟨Z873,(R (R Z5044 u56 56) u120 120),Z873,Z873⟩,⟨(R u7 Z1993 7),(R Z5652 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6532,Z3018,Z3018⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7586,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4260 u90 90),(R (R Z7636 u35 35) u99 99),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5112 u56 56) u84 84) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2083,(R (R (R Z5683 u100 100) u109 109) u117 117),Z2083,Z2083⟩,⟨Z3114,(R (R Z6642 u35 35) u99 99),Z3114,Z3114⟩⟩,⟨⟨Z267,(R (R Z4663 u56 56) u120 120),(R (R Z7832 u35 35) u99 99),Z267⟩,⟨(R u71 Z1163 71),(R (R Z5249 u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2308,(R (R Z5780 u56 56) u120 120),Z2308,Z2308⟩,⟨Z3433,(R Z6843 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4823 u56 56) u76 76) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1566 27),(R (R Z5361 u90 90) u100 100),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2581,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z2581,Z2581⟩,⟨Z3718,(R Z7118 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u7 Z722 7),(R Z4915 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1838,(R (R Z5558 u107 107) u127 127),Z1838,Z1838⟩,⟨(R (R Z2821 u117 117) u120 120),Z6244,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨(R Z3982 u76 76),(R (R (R Z7355 u28 28) u35 35) u99 99),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4392 u109 109),(R (R Z7714 u35 35) u99 99),(R u65 Z33 65)⟩,⟨Z1023,(R (R (R Z5157 u84 84) u107 107) u109 109),Z1023,Z1023⟩,⟨Z2159,(R Z5708 u107 107),Z2159,Z2159⟩,⟨(R u62 Z3191 62),Z6731,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,(R Z5269 u109 109),Z1222,Z1222⟩,⟨(R u62 Z2367 62),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3501,Z6874,Z3501,Z3501⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4849 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1639,(R Z5380 u90 90),Z1639,Z1639⟩,⟨(R Z2634 u35 35),Z5988,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3776,Z7168,Z3776,Z3776⟩⟩,⟨⟨(R u80 Z798 80),(R Z4947 u90 90),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1925,(R (R Z5589 u100 100) u107 107),Z1925,Z1925⟩,⟨(R u57 Z2943 57),Z6368,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R (R Z4020 u76 76) u109 109),Z7508,(R (R Z4020 u76 76) u109 109),(R (R Z4020 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4502 u56 56) u100 100) u120 120),(R (R (R Z7751 u28 28) u35 35) u99 99),(R u65 Z68 65)⟩,⟨Z1079,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1079,Z1079⟩,⟨Z2242,(R Z5730 u109 109),Z2242,Z2242⟩,⟨(R (R Z3315 u120 120) u127 127),Z6761,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z334,(R (R Z4758 u76 76) u84 84),Z334,Z334⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5288 u109 109) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z5820 u56 56) u109 109) u120 120),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3570,(R Z6972 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4867 u76 76) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1706 u99 99),(R Z5401 u90 90),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2670,Z6056,Z2670,Z2670⟩,⟨Z3837,Z7225,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z840 65),(R Z5013 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,(R (R (R Z5629 u56 56) u109 109) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2960 121),Z6464,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4092 u109 109),(R (R Z7539 u35 35) u99 99),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨Z161,(R Z4594 u107 107),(R (R Z7802 u35 35) u99 99),Z161⟩,⟨(R Z1124 u94 94),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2258,(R Z5754 u107 107),Z2258,Z2258⟩,⟨Z3372,Z6805,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4788 u76 76) u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1469 u30 30),(R (R Z5310 u56 56) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,(R Z5848 u117 117),Z2507,Z2507⟩,⟨Z3619,(R (R Z7020 u35 35) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4888 u76 76) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1757,Z5514,Z1757,Z1757⟩,⟨Z2735,(R (R Z6142 u35 35) u99 99),Z2735,Z2735⟩,⟨Z3876,(R (R Z7273 u35 35) u99 99),Z3876,Z3876⟩⟩,⟨⟨Z882,(R (R Z5054 u56 56) u120 120),Z882,Z882⟩,⟨(R u71 Z2013 71),(R (R (R Z5660 u56 56) u100 100) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3029 57),(R Z6551 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4200,(R Z7595 u28 28),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4276 u90 90),(R (R Z7660 u35 35) u99 99),(R u65 Z21 65)⟩,⟨Z971,(R (R (R Z5129 u84 84) u100 100) u107 107),Z971,Z971⟩,⟨Z2105,(R (R (R Z5690 u56 56) u100 100) u120 120),Z2105,Z2105⟩,⟨Z3119,Z6660,Z3119,Z3119⟩⟩,⟨⟨Z271,(R (R Z4698 u56 56) u120 120),Z271,Z271⟩,⟨(R u71 Z1171 71),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2318,(R (R Z5786 u56 56) u120 120),Z2318,Z2318⟩,⟨Z3443,(R (R Z6849 u35 35) u99 99),Z3443,Z3443⟩⟩,⟨⟨Z450,(R (R (R Z4835 u56 56) u76 76) u120 120),Z450,Z450⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5366 u90 90),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2589,Z5878,Z2589,Z2589⟩,⟨Z3733,(R Z7132 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4927,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1885,(R (R Z5562 u109 109) u117 117),Z1885,Z1885⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6260,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z3996 u76 76),Z7390,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4411 u56 56) u120 120),Z7723,(R u1 Z38 1)⟩,⟨Z1047,(R (R (R Z5164 u84 84) u107 107) u127 127),Z1047,Z1047⟩,⟨Z2164,(R Z5713 u117 117),Z2164,Z2164⟩,⟨(R u126 Z3200 126),Z6739,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4740 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1232 u120 120),(R (R Z5274 u56 56) u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2404,(R (R (R Z5804 u56 56) u107 107) u120 120),Z2404,Z2404⟩,⟨Z3522,Z6881,Z3522,Z3522⟩⟩,⟨⟨(R u27 Z512 27),(R Z4854 u76 76),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u80 Z1649 80),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2644,(R (R Z6004 u35 35) u99 99),Z2644,Z2644⟩,⟨Z3783,Z7179,Z3783,Z3783⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4988 u56 56) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1937,Z5603,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6400,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R (R Z4039 u56 56) u76 76) u120 120),Z7518,(R (R (R Z4039 u56 56) u76 76) u120 120),(R (R (R Z4039 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R Z4507 u100 100),(R Z7760 u28 28),Z88⟩,⟨(R Z1097 u30 30),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2246,Z5736,Z2246,Z2246⟩,⟨Z3323,Z6771,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4768 u76 76) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u27 Z1358 27),Z5292,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5827 u109 109) u127 127),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3579,Z6980,Z3579,Z3579⟩⟩,⟨⟨Z606,(R (R (R Z4872 u76 76) u107 107) u117 117),Z606,Z606⟩,⟨Z1717,(R Z5406 u90 90),Z1717,Z1717⟩,⟨Z2680,Z6080,Z2680,Z2680⟩,⟨Z3858,Z7244,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1974 u110 110),(R (R Z5640 u56 56) u120 120),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2964 121),Z6484,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4119 u127 127),Z7558,(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4618 u107 107) u127 127),Z7815,(R (R Z190 u84 84) u100 100)⟩,⟨Z1129,(R Z5223 u100 100),Z1129,Z1129⟩,⟨Z2262,(R (R Z5760 u107 107) u127 127),Z2262,Z2262⟩,⟨Z3378,Z6813,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4792 u76 76) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1485,(R (R (R Z5337 u56 56) u90 90) u120 120),Z1485,Z1485⟩,⟨(R u57 Z2518 57),(R Z5852 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R (R Z7046 u35 35) u99 99),Z3675,Z3675⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4895 u56 56) u76 76) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R Z1761 u100 100),(R Z5527 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2744,Z6184,Z2744,Z2744⟩,⟨Z3880,Z7283,Z3880,Z3880⟩⟩,⟨⟨Z909,(R (R (R Z5070 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨(R Z2024 u99 99),(R Z5667 u100 100),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R (R Z6576 u35 35) u99 99),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,⟨Z4215,Z7609,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4284 u90 90) u109 109),(R Z7688 u28 28),(R u65 Z25 65)⟩,⟨Z977,(R (R Z5140 u84 84) u109 109),Z977,Z977⟩,⟨Z2136,(R Z5696 u100 100),Z2136,Z2136⟩,⟨Z3124,Z6680,Z3124,Z3124⟩⟩,⟨⟨Z290,(R (R (R Z4711 u56 56) u117 117) u120 120),Z290,Z290⟩,⟨Z1182,(R Z5259 u107 107),Z1182,Z1182⟩,⟨(R u62 Z2351 62),(R (R Z5790 u107 107) u109 109),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,(R (R Z6863 u35 35) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z459,(R (R Z4839 u76 76) u100 100),Z459,Z459⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5372 u90 90) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2605,Z5956,Z2605,Z2605⟩,⟨Z3739,(R (R Z7138 u35 35) u99 99),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4934 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1895,(R Z5571 u127 127),Z1895,Z1895⟩,⟨(R (R Z2877 u117 117) u127 127),Z6280,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4009 u76 76),(R (R Z7494 u35 35) u99 99),(R Z4009 u76 76),(R Z4009 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4459 u56 56) u120 120),(R Z7735 u28 28),(R u1 Z43 1)⟩,⟨Z1060,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1060,Z1060⟩,⟨(R Z2183 u110 110),(R Z5718 u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3230,Z6748,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z326 71),(R Z4745 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5278 u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2412,(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),Z2412,Z2412⟩,⟨Z3545,Z6918,Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4859 u76 76) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1654 u94 94),(R (R Z5390 u90 90) u109 109),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2661,Z6020,Z2661,Z2661⟩,⟨Z3805,Z7202,Z3805,Z3805⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4994 u100 100) u109 109),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1951,(R Z5609 u109 109),Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z6416,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4067,(R Z7525 u28 28),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4555 u107 107),(R (R Z7777 u35 35) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1105,(R Z5194 u90 90),Z1105,Z1105⟩,⟨Z2250,(R (R Z5744 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3331,Z6793,Z3331,Z3331⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4775 u76 76) u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5299 u117 117),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2488,(R (R Z5833 u109 109) u117 117),Z2488,Z2488⟩,⟨Z3594,Z6989,Z3594,Z3594⟩⟩,⟨⟨Z625,(R (R Z4877 u76 76) u109 109),Z625,Z625⟩,⟨Z1726,(R (R Z5413 u90 90) u117 117),Z1726,Z1726⟩,⟨Z2694,Z6104,Z2694,Z2694⟩,⟨Z3862,(R Z7253 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z856 65),(R Z5029 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z6508 u35 35) u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7578 u28 28),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4636 u109 109) u117 117),(R (R Z7821 u35 35) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5231 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z5765 u56 56) u109 109) u120 120),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3385,(R (R Z6822 u35 35) u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1496 u94 94),(R (R Z5352 u90 90) u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2541 121),(R (R Z5859 u117 117) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3703,Z7083,Z3703,Z3703⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4901 u56 56) u76 76) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1830,(R (R Z5539 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u62 Z2780 62),Z6200,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3885,(R Z7310 u28 28),Z3885,Z3885⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2054 u56 56),(R (R (R Z5672 u100 100) u107 107) u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3092 u64 64),Z6592,(R Z3092 u64 64),(R Z3092 u64 64)⟩,⟨(R Z4224 u109 109),(R (R Z7615 u35 35) u99 99),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4243 u56 56) u120 120),Z7625,(R u1 Z11 1)⟩,⟨(R u27 Z926 27),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R (R Z2079 u100 100) u120 120),(R (R Z5678 u100 100) u107 107),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3105,(R (R Z6634 u35 35) u99 99),Z3105,Z3105⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4647 u109 109) u127 127),(R (R Z7827 u35 35) u99 99),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2297,Z5772,Z2297,Z2297⟩,⟨Z3417,(R Z6839 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4818 u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,(R (R Z5358 u90 90) u100 100),Z1557,Z1557⟩,⟨Z2560,(R (R Z5866 u56 56) u120 120),Z2560,Z2560⟩,⟨Z3713,(R (R Z7100 u35 35) u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z716 7),(R Z4911 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1835,(R (R Z5551 u107 107) u109 109),Z1835,Z1835⟩,⟨(R u126 Z2815 126),Z6224,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3976 u76 76),(R (R Z7336 u35 35) u99 99),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4387 u107 107),(R (R Z7705 u35 35) u99 99),(R u65 Z30 65)⟩,⟨Z989,(R (R Z5149 u84 84) u109 109),Z989,Z989⟩,⟨Z2151,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2151,Z2151⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6721 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z296,(R (R Z4723 u56 56) u120 120),Z296,Z296⟩,⟨(R Z1206 u56 56),(R (R Z5265 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2362 62),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3489,(R (R Z6868 u35 35) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4845 u76 76) u100 100) u117 117),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5377 u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2612,Z5976,Z2612,Z2612⟩,⟨Z3762,(R (R Z7155 u35 35) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4944 u90 90) u109 109),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5584 u56 56) u120 120),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6356,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7502 u28 28),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4487 u100 100),(R (R (R Z7748 u28 28) u35 35) u99 99),(R u65 Z65 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5175 u56 56) u84 84) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z2210 u35 35),(R Z5727 u109 109),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 Z3302 126),(R (R Z6757 u35 35) u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),(R (R Z5284 u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R Z5816 u107 107) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3566,(R (R Z6964 u35 35) u99 99),Z3566,Z3566⟩⟩,⟨⟨Z561,(R (R Z4864 u76 76) u117 117),Z561,Z561⟩,⟨(R u65 Z1695 65),(R Z5397 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2666,Z6040,Z2666,Z2666⟩,⟨Z3830,Z7213,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z823 1),Z5007,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,(R Z5623 u107 107),Z1960,Z1960⟩,⟨(R u121 Z2957 121),Z6448,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4084,(R Z7530 u28 28),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z158,Z4583,(R (R Z7799 u35 35) u99 99),Z158⟩,⟨Z1118,(R (R Z5200 u90 90) u109 109),Z1118,Z1118⟩,⟨Z2255,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2255,Z2255⟩,⟨Z3351,Z6801,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z367 71),(R Z4782 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5307 u56 56) u117 117) u120 120),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u80 Z2499 80),(R (R Z5840 u56 56) u120 120),(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3615,(R (R Z7017 u35 35) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R Z647 u109 109),(R Z4884 u76 76),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1746,(R Z5509 u100 100),Z1746,Z1746⟩,⟨Z2729,(R Z6130 u28 28),Z2729,Z2729⟩,⟨Z3873,(R (R Z7265 u35 35) u99 99),Z3873,Z3873⟩⟩,⟨⟨Z875,(R Z5046 u127 127),Z875,Z875⟩,⟨(R u7 Z1997 7),(R (R Z5654 u100 100) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),(R Z6536 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z7590 u28 28) u35 35) u99 99),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4266 u90 90) u100 100),Z7639,(R u1 Z18 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2086 57),(R (R (R (R Z5684 u56 56) u100 100) u109 109) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3115,(R (R Z6644 u35 35) u99 99),Z3115,Z3115⟩⟩,⟨⟨Z268,Z4666,Z7834,Z268⟩,⟨(R u71 Z1165 71),(R (R Z5250 u100 100) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2310,(R (R (R Z5783 u56 56) u117 117) u120 120),Z2310,Z2310⟩,⟨Z3434,(R Z6844 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z436,(R (R Z4825 u76 76) u127 127),Z436,Z436⟩,⟨Z1581,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1581,Z1581⟩,⟨Z2582,(R (R Z5871 u117 117) u127 127),Z2582,Z2582⟩,⟨Z3719,Z7124,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R Z5559 u109 109),Z1871,Z1871⟩,⟨Z2825,Z6248,Z2825,Z2825⟩,⟨(R Z3983 u76 76),Z7367,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4396,(R (R Z7715 u35 35) u99 99),(R u65 Z34 65)⟩,⟨Z1032,(R (R Z5158 u84 84) u107 107),Z1032,Z1032⟩,⟨Z2160,(R Z5709 u109 109),Z2160,Z2160⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6734,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4734 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),Z5271,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2368 62),(R Z5800 u107 107),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3505,Z6875,Z3505,Z3505⟩⟩,⟨⟨Z500,(R (R Z4850 u76 76) u107 107),Z500,Z500⟩,⟨(R u80 Z1640 80),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2635,(R Z5992 u28 28),Z2635,Z2635⟩,⟨Z3778,Z7170,Z3778,Z3778⟩⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1926,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1926,Z1926⟩,⟨(R u57 Z2944 57),(R (R Z6376 u35 35) u99 99),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4022 u76 76),Z7510,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4504 u56 56) u100 100) u120 120),(R (R (R Z7752 u28 28) u35 35) u99 99),(R u65 Z69 65)⟩,⟨Z1082,(R Z5181 u84 84),Z1082,Z1082⟩,⟨Z2243,(R (R Z5731 u109 109) u127 127),Z2243,Z2243⟩,⟨Z3318,Z6766,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5289 u56 56) u109 109) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2454,(R (R Z5822 u109 109) u127 127),Z2454,Z2454⟩,⟨Z3572,(R (R Z6975 u35 35) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R (R Z4868 u76 76) u107 107) u109 109),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1712,(R (R Z5402 u90 90) u127 127),Z1712,Z1712⟩,⟨Z2674,Z6060,Z2674,Z2674⟩,⟨Z3839,(R (R Z7231 u35 35) u99 99),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z843 65),Z5015,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,(R (R Z5631 u109 109) u127 127),Z1969,Z1969⟩,⟨(R u121 Z2961 121),(R (R Z6468 u35 35) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4096,(R (R Z7547 u35 35) u99 99),Z4096,Z4096⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4607 u107 107) u117 117),Z7803,Z162⟩,⟨(R Z1126 u94 94),(R Z5206 u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2259,(R (R Z5757 u107 107) u117 117),Z2259,Z2259⟩,⟨Z3373,Z6807,Z3373,Z3373⟩⟩,⟨⟨Z387,(R (R Z4789 u76 76) u90 90),Z387,Z387⟩,⟨(R Z1470 u30 30),(R (R (R Z5311 u56 56) u120 120) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),(R (R Z5849 u117 117) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7037,Z3620,Z3620⟩⟩,⟨⟨Z652,(R (R Z4890 u76 76) u117 117),Z652,Z652⟩,⟨Z1758,Z5516,Z1758,Z1758⟩,⟨Z2738,(R (R Z6144 u35 35) u99 99),Z2738,Z2738⟩,⟨Z3877,(R (R Z7274 u35 35) u99 99),Z3877,Z3877⟩⟩,⟨⟨Z885,(R (R (R Z5055 u56 56) u120 120) u127 127),Z885,Z885⟩,⟨(R u71 Z2018 71),(R (R Z5662 u100 100) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3030 57),(R Z6562 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4206 u100 100),(R Z7596 u28 28),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4279 u90 90) u107 107),(R (R Z7668 u35 35) u99 99),(R u65 Z22 65)⟩,⟨Z973,(R (R (R Z5130 u84 84) u100 100) u109 109),Z973,Z973⟩,⟨(R u121 Z2117 121),(R Z5691 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3120,Z6664,Z3120,Z3120⟩⟩,⟨⟨Z287,(R (R Z4699 u56 56) u120 120),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z5256 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2319,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2319,Z2319⟩,⟨Z3445,(R (R Z6856 u35 35) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z452,(R Z4836 u76 76),Z452,Z452⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5369 u90 90) u117 117),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2598,Z5898,Z2598,Z2598⟩,⟨Z3735,(R Z7133 u28 28),Z3735,Z3735⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4928 u107 107),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1888,(R (R (R Z5563 u56 56) u109 109) u120 120),Z1888,Z1888⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6268 u35 35) u99 99),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨(R (R Z4002 u76 76) u100 100),Z7396,(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4416,Z7724,(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5165 u84 84) u109 109),Z1049,Z1049⟩,⟨Z2166,(R (R Z5714 u56 56) u120 120),Z2166,Z2166⟩,⟨(R u126 Z3201 126),(R (R Z6741 u35 35) u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4741 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5275,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2405,(R (R Z5806 u107 107) u127 127),Z2405,Z2405⟩,⟨Z3524,Z6883,Z3524,Z3524⟩⟩,⟨⟨Z515,(R (R Z4855 u76 76) u117 117),Z515,Z515⟩,⟨Z1650,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1650,Z1650⟩,⟨Z2646,Z6008,Z2646,Z2646⟩,⟨Z3789,(R (R Z7181 u35 35) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4991 u100 100),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1945,(R (R Z5605 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u57 Z2948 57),Z6404,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4052 u84 84),Z7520,(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4519 u107 107),(R Z7763 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1098 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2247,(R Z5737 u127 127),Z2247,Z2247⟩,⟨Z3326,(R (R Z6772 u35 35) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z341 7),(R Z4771 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5294 u117 117),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5828 u109 109) u117 117),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3589,(R Z6982 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z609,(R (R (R (R Z4873 u56 56) u76 76) u107 107) u120 120),Z609,Z609⟩,⟨Z1723,(R (R Z5407 u90 90) u127 127),Z1723,Z1723⟩,⟨Z2681,Z6084,Z2681,Z2681⟩,⟨Z3859,(R (R (R Z7250 u28 28) u35 35) u99 99),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5021 u107 107) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1975 u110 110),(R Z5642 u127 127),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6492,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4128 u84 84) u90 90),Z7559,(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z4619 u107 107) u127 127),(R (R Z7818 u35 35) u99 99),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u7 Z1132 7),Z5224,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2265,(R Z5761 u109 109),Z2265,Z2265⟩,⟨Z3380,Z6814,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4793 u76 76) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z5341 u90 90),Z1487,Z1487⟩,⟨(R u57 Z2524 57),(R (R Z5854 u56 56) u120 120),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3677,Z7055,Z3677,Z3677⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R Z1762 u100 100),(R (R (R Z5529 u56 56) u100 100) u120 120),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2745,Z6188,Z2745,Z2745⟩,⟨Z3881,Z7284,Z3881,Z3881⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5071 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2030,(R (R (R Z5669 u56 56) u100 100) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3046 121),Z6580,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4218 u107 107),(R (R Z7612 u35 35) u99 99),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4303 u56 56) u90 90) u120 120),(R (R (R Z7690 u28 28) u35 35) u99 99),(R u65 Z26 65)⟩,⟨Z980,(R Z5141 u84 84),Z980,Z980⟩,⟨Z2141,(R (R (R Z5699 u56 56) u100 100) u120 120),Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6688,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z291,(R (R (R Z4712 u56 56) u117 117) u120 120),Z291,Z291⟩,⟨Z1193,(R Z5260 u109 109),Z1193,Z1193⟩,⟨(R u62 Z2354 62),(R (R Z5791 u107 107) u109 109),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,(R (R Z6864 u35 35) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z460,(R (R (R Z4840 u76 76) u100 100) u107 107),Z460,Z460⟩,⟨Z1606,(R (R Z5373 u90 90) u107 107),Z1606,Z1606⟩,⟨Z2607,Z5958,Z2607,Z2607⟩,⟨Z3741,(R (R Z7145 u35 35) u99 99),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4940 u90 90) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1898,(R (R Z5574 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u57 Z2935 57),Z6284,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4011 u76 76),Z7496,(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4478 u100 100) u107 107),(R Z7737 u28 28),(R u1 Z44 1)⟩,⟨Z1070,(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),Z1070,Z1070⟩,⟨(R Z2185 u110 110),(R (R (R Z5722 u56 56) u107 107) u120 120),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3231,Z6750,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z327 71),(R Z4746 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1242 57),(R Z5279 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2413,(R (R Z5812 u107 107) u117 117),Z2413,Z2413⟩,⟨Z3546,(R Z6949 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4860 u76 76) u109 109),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R u1 Z1666 1),(R (R (R Z5393 u90 90) u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2662 u99 99),Z6024,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3806,(R Z7205 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z4995 u100 100),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1953,Z5612,Z1953,Z1953⟩,⟨(R u121 Z2953 121),(R (R Z6422 u35 35) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4068,(R Z7526 u28 28),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4559 u109 109),(R (R Z7778 u35 35) u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5196 u90 90) u100 100),Z1108,Z1108⟩,⟨Z2251,(R (R (R Z5747 u56 56) u117 117) u120 120),Z2251,Z2251⟩,⟨Z3333,Z6795,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z363 71),(R Z4777 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5300 u56 56) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u80 Z2489 80),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3595,Z6990,Z3595,Z3595⟩⟩,⟨⟨Z626,(R (R (R Z4879 u76 76) u109 109) u117 117),Z626,Z626⟩,⟨Z1729,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1729,Z1729⟩,⟨(R (R Z2713 u100 100) u120 120),Z6108,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3863,(R Z7254 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z859,(R (R (R Z5033 u56 56) u109 109) u120 120),Z859,Z859⟩,⟨(R u7 Z1986 7),(R (R Z5649 u117 117) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6512,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4162 u84 84),(R (R Z7581 u35 35) u99 99),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4638 u56 56) u109 109) u120 120),(R (R Z7823 u35 35) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5232 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z5766 u109 109),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3386,(R Z6829 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4797 u76 76) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u94 94),(R (R Z5353 u90 90) u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2542 121),(R (R Z5860 u56 56) u120 120),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,Z7084,Z3707,Z3707⟩⟩,⟨⟨Z683,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z683,Z683⟩,⟨Z1831,(R Z5541 u127 127),Z1831,Z1831⟩,⟨(R u62 Z2781 62),(R (R Z6206 u35 35) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3886,(R (R Z7313 u35 35) u99 99),Z3886,Z3886⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2058,(R (R Z5673 u100 100) u107 107),Z2058,Z2058⟩,⟨(R (R Z3093 u28 28) u64 64),Z6600,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4228,(R (R Z7616 u35 35) u99 99),Z4228,Z4228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27441 ok27441)
