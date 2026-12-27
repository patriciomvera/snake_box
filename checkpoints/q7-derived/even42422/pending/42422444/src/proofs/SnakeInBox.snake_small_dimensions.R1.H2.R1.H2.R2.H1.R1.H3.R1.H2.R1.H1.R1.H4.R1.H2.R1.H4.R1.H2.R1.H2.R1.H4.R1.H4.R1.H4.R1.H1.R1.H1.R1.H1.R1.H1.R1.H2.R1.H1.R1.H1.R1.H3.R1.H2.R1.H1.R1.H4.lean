import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31026 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109960223064118) (lf 7969849220534656024624) (lf 90117)) (node (lf 126455045701766) (lf 9371846803936382615596) (lf 126455045701766) (lf 126455045701766)) (node (lf 129207314768067) (lf 8486529204579442917448) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906480301) (lf 138001997611078) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 1144037459715145824) (lf 1044942872669569092) (lf 42334217805837)) (node (lf 3691421747) (lf 1035940071326974004) (lf 3691421747) (lf 3691421747)) (node (lf 123709085524113) (lf 9371972933313251541088) (lf 123709085524113) (lf 123709085524113)) (node (lf 974951) (lf 8560181037701221892104) (lf 974951) (lf 974951))) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 532528) (lf 1144026463994478646) (lf 532528) (lf 532528)) (node (lf 1126020867820175514) (lf 1103512759985618956) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162371) (lf 8560181039900245147660) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 136353133035596) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 8412616123096857378880) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 1130512369261789222) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 8560262110191096102934) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335443) (lf 981890277923356679) (lf 891817192172601406) (lf 1335443)) (node (lf 1417261) (lf 8634085127377715462188) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 8412697194487219961932) (lf 121510062301387) (lf 121510062301387)) (node (lf 1144045712696983758) (lf 1103512764549021776) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 918828892453707908) (lf 125354795368476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16644571321) (lf 1035951066443415604) (lf 16644571321) (lf 16644571321)) (node (lf 14698569875) (lf 1130484879457419272) (lf 14698569875) (lf 14698569875)) (node (lf 136904835801273) (lf 7453151215494289850380) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1237129) (lf 15704342580) (lf 1237129) (lf 1237129)) (node (lf 6644359235) (lf 1144037459110920246) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701855) (lf 134702523662358) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195149) (lf 7969669061156398088212) (lf 3195149) (lf 3195149))) (node (node (lf 1286289) (lf 126458870415456) (lf 1286289) (lf 1286289)) (node (lf 44535120437257) (lf 1035933474257272896) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 1103490772168654896) (lf 131407143526599) (lf 131407143526599)) (node (lf 900805692213133323) (lf 936833391197290522) (lf 900805692213133323) (lf 900805692213133323)))) (node (node (node (lf 10000343173) (lf 1117002666804314123) (lf 1044943977549987910) (lf 10000343173)) (node (lf 4228259887) (lf 119852807667764) (lf 4228259887) (lf 4228259887)) (node (lf 8707854107422429315212) (lf 1026940568519524436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 7305586267904576503816) (lf 974931) (lf 974931))) (node (node (lf 927837191354318982) (lf 9150422815860589019164) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685107357) (lf 918836583665713206) (lf 12685107357) (lf 12685107357)) (node (lf 7986733079) (lf 1130512367248523272) (lf 7986733079) (lf 7986733079)) (node (lf 2105565) (lf 7453178237092054122508) (lf 2105565) (lf 2105565))) (node (node (lf 85231410240267290920763402) (lf 109963645616186) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55530505183301) (lf 8486367067296275890234) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214430691536) (lf 1130514567479771162) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3195163) (lf 7674755343157132083220) (lf 3195163) (lf 3195163))) (node (node (lf 1351843) (lf 900814488306352172) (lf 1351843) (lf 1351843)) (node (lf 128107668906183) (lf 9371972915721065496640) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121032805) (lf 138002266783818) (lf 8121032805) (lf 8121032805)) (node (lf 15033491552) (lf 101166076379172) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1237127) (lf 1008926169741606923) (lf 7969876249829001691198) (lf 1237127)) (node (lf 35737416622125) (lf 1035933474257109044) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893198023) (lf 1144042956669141076) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 972878683709308936) (lf 2056403) (lf 2056403))) (node (node (lf 1712273) (lf 1008892084881096732) (lf 1712273) (lf 1712273)) (node (lf 106115691405471) (lf 918844280247222326) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101272265) (lf 1130488178260787212) (lf 15101272265) (lf 15101272265)) (node (lf 141304358953199) (lf 8560081960708442816524) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 15944730714125) (lf 139650862661696) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026932878649893058) (lf 1116994970223018042) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15772442787) (lf 1103496268921569316) (lf 15772442787) (lf 15772442787)) (node (lf 3244351) (lf 972878684648833046) (lf 3244351) (lf 3244351))) (node (node (lf 125905692565667) (lf 1116987273641377836) (lf 125905692565667) (lf 125905692565667)) (node (lf 8560262142083443769480) (lf 1026930672914825288) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 60480320979018) (lf 1130534361105285182) (lf 60480320979018) (lf 60480320979018)) (node (lf 1053936877918584843) (lf 1071957877524906022) (lf 1053936877918584843) (lf 1053936877918584843))))) (node (node (node (node (lf 155659) (lf 136348502523958) (lf 7969876242132420296752) (lf 155659)) (node (lf 15772016813) (lf 9150503889449974857772) (lf 15772016813) (lf 15772016813)) (node (lf 1053962173263995074) (lf 9150620998433449492552) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8523735147) (lf 1130534361642156102) (lf 8523735147) (lf 8523735147))) (node (node (lf 81000834017453136398098442) (lf 1117019159478976519) (lf 936857580453101638) (lf 81000834017453136398098442)) (node (lf 12550824099) (lf 119852807913524) (lf 12550824099) (lf 12550824099)) (node (lf 1008921229322190992) (lf 9371999954911015813216) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130791) (lf 972852292611670024) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 136350985551916) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575601) (lf 128649974677558) (lf 12953575601) (lf 12953575601)) (node (lf 14832853197) (lf 134702523645972) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 8560199054298754662412) (lf 3252619) (lf 3252619))) (node (node (lf 1302683) (lf 15301640276) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 9371846814931498893376) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273252903) (lf 1130517866820010022) (lf 57731273252903) (lf 57731273252903)) (node (lf 3228009) (lf 7674638252865355120666) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1089541) (lf 1026926274868150283) (lf 1044939579503476798) (lf 1089541)) (node (lf 3020193804) (lf 9150611975841031946284) (lf 3020193804) (lf 3020193804)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144045712428351662) (lf 1103512765085892696) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 647215) (lf 7379472334386467536924) (lf 647215) (lf 647215)) (node (lf 34088820293658) (lf 1035953265466703924) (lf 34088820293658) (lf 34088820293658)) (node (lf 48384216547348) (lf 1130493675550572552) (lf 48384216547348) (lf 48384216547348)) (node (lf 9187586568371679461560) (lf 8559955859918876213260) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1220745) (lf 12885426230) (lf 1220745) (lf 1220745)) (node (lf 15235326147) (lf 1144039658134208566) (lf 15235326147) (lf 15235326147)) (node (lf 105785658228184424664121374) (lf 1130514567211335702) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211535) (lf 891813891221798932) (lf 3211535) (lf 3211535))) (node (node (lf 15100780689) (lf 126459138850916) (lf 15100780689) (lf 15100780689)) (node (lf 57730333810761) (lf 8265123235300205346880) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266394278) (lf 1103496269726875696) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 1116978477548142603) (lf 828753601907441700) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 972891881070067792) (lf 11074117765)) (node (lf 7449600047) (lf 864793387331960884) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 1144034160575987796) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 828753600028393480) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 9150449837458353291292) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 1035930175722176566) (lf 1564735) (lf 1564735)) (node (lf 6510288981) (lf 1130517864806744072) (lf 6510288981) (lf 6510288981)) (node (lf 2007229) (lf 8781343810401557757964) (lf 2007229) (lf 2007229))) (node (node (lf 120407194837147) (lf 128655343566906) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412128261) (lf 8043681238323460374586) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806339) (lf 1103509462390210586) (lf 6778806339) (lf 6778806339)) (node (lf 3195173) (lf 7305649325995941199894) (lf 3195173) (lf 3195173))) (node (node (lf 12013854883) (lf 1026915279751774252) (lf 12013854883) (lf 12013854883)) (node (lf 128107132035269) (lf 9371999937318829768768) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835916005) (lf 134705745166440) (lf 136904835916005) (lf 136904835916005)) (node (lf 16644104312) (lf 7674737337554715590692) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 1188959098322862084) (lf 1053962166686400523) (lf 972881979425620030) (lf 1188959098322862084)) (node (lf 3288702993) (lf 918844280247222324) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 8634085152666482901082) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 7231979435594699227144) (lf 1728691) (lf 1728691))) (node (node (lf 1812111379) (lf 9150593952646429409308) (lf 1812111379) (lf 1812111379)) (node (lf 140200551866543) (lf 1026930672914726966) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794139) (lf 1130500272888872972) (lf 1794139) (lf 1794139)) (node (lf 1153061709118619886) (lf 891813890684928012) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10537361557) (lf 123158724870216) (lf 10537361557) (lf 10537361557)) (node (lf 1026932878448541828) (lf 9371927876426256826426) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57181383442500) (lf 137999715909668) (lf 57181383442500) (lf 57181383442500)) (node (lf 3227973) (lf 7305766419586253045782) (lf 3227973) (lf 3227973))) (node (node (lf 1026915284114751620) (lf 8043645201829859950636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 1144024264971288648) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407546245323) (lf 134703328510020) (lf 131407546245323) (lf 131407546245323)) (node (lf 109960223064116) (lf 7969930279830390702118) (lf 109960223064116) (lf 109960223064116))))) (node (node (node (node (lf 77978150488493595035746308) (lf 102260219002891) (lf 7969930285327948841008) (lf 77978150488493595035746308)) (node (lf 12550791331) (lf 1035922479140995116) (lf 12550791331) (lf 12550791331)) (node (lf 44535388921869) (lf 9372062992111659581512) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361574202983892762670) (lf 138002266046538) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112711552868493) (lf 1144042956669141003) (lf 1044943972181196870) (lf 112711552868493)) (node (lf 3557179412) (lf 136347495596084) (lf 3557179412) (lf 3557179412)) (node (lf 696403) (lf 9371999957110039068772) (lf 696403) (lf 696403)) (node (lf 8121139304) (lf 5682263784414951669772) (lf 8121139304) (lf 8121139304))) (node (node (lf 85771907383428) (lf 12885426228) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526449) (lf 1026940568519524406) (lf 12953526449) (lf 12953526449)) (node (lf 14832738461) (lf 1103496267847827476) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 8781587004781436207116) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 17046683732) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 8412634137495366893632) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029808136231) (lf 137999850127398) (lf 61029808136231) (lf 61029808136231)) (node (lf 3252619) (lf 936849887898239002) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 1008916274136809479) (lf 936856486981271620) (lf 4630585349)) (node (lf 12684992677) (lf 9371981911925203976236) (lf 12684992677) (lf 12684992677)) (node (lf 114912724033677) (lf 8634103159368411021388) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449747505) (lf 1103512766159634536) (lf 7449747505) (lf 7449747505))) (node (node (lf 1433745) (lf 837755296490635292) (lf 1433745) (lf 1433745)) (node (lf 105016045559963) (lf 1053968763756265524) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376071239) (lf 1130500272620437512) (lf 6376071239) (lf 6376071239)) (node (lf 2056411) (lf 7010438364923710062604) (lf 2056411) (lf 2056411))) (node (node (lf 1515657) (lf 14630469686) (lf 1515657) (lf 1515657)) (node (lf 14161633475) (lf 1144042956669141046) (lf 14161633475) (lf 14161633475)) (node (lf 6510329944) (lf 1130534358420930582) (lf 6510329944) (lf 6510329944)) (node (lf 3326223) (lf 1071957876316946452) (lf 3326223) (lf 3326223))) (node (node (lf 1843393) (lf 128658296356966) (lf 1843393) (lf 1843393)) (node (lf 3837319128084159971396) (lf 9371927879724791709760) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 9076870067985174806694) (lf 138000521216048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1105974) (lf 7674638258362913259556) (lf 1105974) (lf 1105974)))) (node (node (node (lf 13221798021) (lf 123151745449991) (lf 118759604600920) (lf 13221798021)) (node (lf 16040468655) (lf 1116994970222805044) (lf 16040468655) (lf 16040468655)) (node (lf 6375989323) (lf 1117015860944044116) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 7305703361494888349704) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 8043681221830785957916) (lf 9731940489) (lf 9731940489)) (node (lf 34638576148527) (lf 918839882200645686) (lf 34638576148527) (lf 34638576148527)) (node (lf 8120967257) (lf 137997836861448) (lf 8120967257) (lf 8120967257)) (node (lf 2089087) (lf 7453232280287582666764) (lf 2089087) (lf 2089087))) (node (node (lf 120409073901723) (lf 112163071557696) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926681115943860034904068) (lf 8633977048683239768122) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15504023779) (lf 1103478676735262756) (lf 15504023779) (lf 15504023779)) (node (lf 3227943) (lf 828759098526138390) (lf 3227943) (lf 3227943))) (node (node (lf 1351717) (lf 864785690750533676) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 8265060189303468556360) (lf 128107668971721) (lf 128107668971721)) (node (lf 1117020816129425608) (lf 1130511271360757822) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 94561490010123) (lf 855785095410728998) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 1188989885118226438) (lf 1144034160575987723) (lf 8560181070686570725444) (lf 1188989885118226438)) (node (lf 106114751766673) (lf 1026930672914726964) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510223433) (lf 9150612001129799385178) (lf 6510223433) (lf 6510223433)) (node (lf 2023543) (lf 7674728314962298044424) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 9371999917527620468764) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287689374) (lf 1144024264971190326) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 51683154083914) (lf 1130512367516958732) (lf 51683154083914) (lf 51683154083914)) (node (lf 1148555360443678910) (lf 7305766414088694906892) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 86322065875085) (lf 136352864600136) (lf 86322065875085) (lf 86322065875085)) (node (lf 6912794691) (lf 9371981919621785370682) (lf 6912794691) (lf 6912794691)) (node (lf 125909316706469) (lf 1103478676869480486) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 7674728322658879438870) (lf 3293511) (lf 3293511))) (node (node (lf 10846928735012479320070) (lf 7527172396562072010796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 8634058121173113978952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1130534361507938372) (lf 16040943819) (lf 16040943819)) (node (lf 119852807651339) (lf 891813893100847152) (lf 119852807651339) (lf 119852807651339))))) (node (node (node (node (lf 1597573) (lf 1116994970222805003) (lf 8560262124484747264048) (lf 1597573)) (node (lf 128654538801314) (lf 8634058105779951190060) (lf 128654538801314) (lf 128654538801314)) (node (lf 43985633099788) (lf 1053954470104957004) (lf 43985633099788) (lf 43985633099788)) (node (lf 140203773485263) (lf 1130534361910591562) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 112711552966797) (lf 105563585773596) (lf 1071971067906211920) (lf 112711552966797)) (node (lf 34638307581975) (lf 1035947767908483124) (lf 34638307581975) (lf 34638307581975)) (node (lf 745555) (lf 9372063008604333998182) (lf 745555) (lf 745555)) (node (lf 141303956299961) (lf 828743704692031500) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256632915856606773254) (lf 14630469684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1597507) (lf 1144034160575987766) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 1130488178931875862) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260681) (lf 1071933684510867468) (lf 3260681) (lf 3260681))) (node (node (lf 15100797085) (lf 128657491050586) (lf 15100797085) (lf 15100797085)) (node (lf 48933166964745) (lf 9371864829330008408128) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777095) (lf 1130534359494672422) (lf 131407277777095) (lf 131407277777095)) (node (lf 9060139019) (lf 7969885237237047148570) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 2483200005) (lf 1026930672914726923) (lf 909835988728627270) (lf 2483200005)) (node (lf 103915728511117) (lf 105557411676212) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707854109071898132676) (lf 9150639015030982262860) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7382630448) (lf 828743704423596040) (lf 7382630448) (lf 7382630448))) (node (node (lf 1695879) (lf 1116978477548355612) (lf 1695879) (lf 1695879)) (node (lf 12550824091) (lf 1144042956669141044) (lf 12550824091) (lf 12550824091)) (node (lf 5973270551) (lf 1130507969201946632) (lf 5973270551) (lf 5973270551)) (node (lf 2056413) (lf 6125012663782550487052) (lf 2056413) (lf 2056413))) (node (node (lf 972878684649324680) (lf 15704342582) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 42336097181763) (lf 864793388674187322) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101305041) (lf 138001058578458) (lf 15101305041) (lf 15101305041)) (node (lf 3227927) (lf 882786897133862932) (lf 3227927) (lf 3227927))) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 9150593972437638709312) (lf 110514274869385) (lf 110514274869385)) (node (lf 57731273498697) (lf 138001461477438) (lf 57731273498697) (lf 57731273498697)) (node (lf 13422878792) (lf 882806693040783396) (lf 13422878792) (lf 13422878792)))) (node (node (node (lf 188423) (lf 136347495596039) (lf 130854232637534) (lf 188423)) (node (lf 12819226791) (lf 105558753935412) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 1117018059967332436) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 855785093397463048) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 8633977032190565351452) (lf 1187977) (lf 1187977)) (node (lf 96114251527134608856825886) (lf 1026926274868150326) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 66526426865737) (lf 1130534357481406472) (lf 66526426865737) (lf 66526426865737)) (node (lf 69826908110942) (lf 8781397853597086302220) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 981886983952629915) (lf 125357211287616) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 125907840344261) (lf 8486421110491804434490) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772475619) (lf 1103489671851704356) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 792716004097916950) (lf 3178801) (lf 3178801))) (node (node (lf 55528894341157) (lf 981879282806997036) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560262142083443769540) (lf 9150503904843137646664) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136355080093896) (lf 1130517868430622782) (lf 136355080093896) (lf 136355080093896)) (node (lf 94563637493771) (lf 936849888703545382) (lf 94563637493771) (lf 94563637493771)))) (node (node (node (lf 221195) (lf 1053965465221333003) (lf 8560226106682844512324) (lf 221195)) (node (lf 864788446912544912) (lf 1144024264971190324) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573321) (lf 9150639022727563657306) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 8781532959386884407304) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 109962706092076) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 1026932871938015286) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 1130517865075179532) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018081) (lf 7453376395475658784780) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 123158993305676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007083520195) (lf 7527172407557188288576) (lf 127007083520195) (lf 127007083520195)) (node (lf 9003074085041039229092) (lf 1130507971215212582) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244363) (lf 8560181045397803286550) (lf 3244363) (lf 3244363))) (node (node (lf 88859811120685952352403462) (lf 8412616112101741101100) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206375243971) (lf 8486511190180933402696) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726093) (lf 1130517868967493702) (lf 15906726093) (lf 15906726093)) (node (lf 139646432870411) (lf 1044936280431722544) (lf 139646432870411) (lf 139646432870411)))))) (node (node (node (node (node (lf 155653) (lf 109955995058187) (lf 8560145030894435418160) (lf 155653)) (node (lf 126455515504774) (lf 918828887621337132) (lf 126455515504774) (lf 126455515504774)) (node (lf 981897982156300482) (lf 8634103157169387765832) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1067481769849749676) (lf 1103509465343000646) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 80999653353768227677749252) (lf 1144037459110920203) (lf 7969903275824812474438) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 1053954470104891444) (lf 3959857203) (lf 3959857203)) (node (lf 1008921229322191048) (lf 8634112177562782056544) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798647) (lf 7969930263337716285448) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004465171) (lf 125355869110316) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953575613) (lf 119852807913526) (lf 12953575613) (lf 12953575613)) (node (lf 9224362949183415074970) (lf 1130534357749841932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 8781541968785162420236) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 139651667968076) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 8486403099391829803072) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61029942616163) (lf 1103492970520854566) (lf 61029942616163) (lf 61029942616163)) (node (lf 3277145) (lf 7305649328194964455450) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597587) (lf 981890277923356683) (lf 936853188446388286) (lf 1597587)) (node (lf 26941055082509) (lf 9150593961442522431532) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323595) (lf 8486484170782192386124) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144045712696983726) (lf 1130534362313244752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 253963) (lf 126454307012636) (lf 253963) (lf 253963)) (node (lf 1531963) (lf 1053965465221333044) (lf 1531963) (lf 1531963)) (node (lf 119860928987282) (lf 1130485978969063432) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854497302812360920) (lf 7674512144379207122956) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1515671) (lf 16643981364) (lf 1515671) (lf 1515671)) (node (lf 13356277955) (lf 1035953265466703926) (lf 13356277955) (lf 13356277955)) (node (lf 6376087631) (lf 138001058545686) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 7674539170375017906196) (lf 3244301) (lf 3244301))) (node (node (lf 1581213) (lf 128657893703776) (lf 1581213) (lf 1581213)) (node (lf 57730333745221) (lf 1053947873035190336) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805726941383) (lf 1130512369932877872) (lf 135805726941383) (lf 135805726941383)) (node (lf 918820090991050763) (lf 8560226083593100328986) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 11074084997) (lf 1144024265575612488) (lf 1071965575314260038) (lf 11074084997)) (node (lf 7449485359) (lf 128649974431796) (lf 7449485359) (lf 7449485359)) (node (lf 8707854109071898083468) (lf 1035947767908483156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 7969669054559328321544) (lf 974899) (lf 974899))) (node (node (lf 1187857) (lf 9371783744745506291740) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 981886979388424246) (lf 12953559213) (lf 12953559213)) (node (lf 7986536471) (lf 1103492968507588616) (lf 7986536471) (lf 7986536471)) (node (lf 2105533) (lf 7674539165976971395084) (lf 2105533) (lf 2105533))) (node (node (lf 85232590831888008332066826) (lf 12482936890) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 42336097181701) (lf 9150449853951027707962) (lf 42336097181701) (lf 42336097181701)) (node (lf 1859683) (lf 1130517866014703642) (lf 1859683) (lf 1859683)) (node (lf 3244315) (lf 936830092662407188) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 94563637559340) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125705) (lf 8634112159970596012096) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258185) (lf 134704134553680) (lf 7047258185) (lf 7047258185)) (node (lf 15301927012) (lf 1044936279626416164) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1368199) (lf 1026940568519524363) (lf 7969885257028256448574) (lf 1368199)) (node (lf 4362477615) (lf 1053947873035026484) (lf 4362477615) (lf 4362477615)) (node (lf 16040714443) (lf 1144050653250650196) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 101164197330952) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 1116978477548601372) (lf 14027202705) (lf 14027202705)) (node (lf 140200686117051) (lf 109956800512054) (lf 140200686117051) (lf 140200686117051)) (node (lf 16711950553) (lf 1103472078054785036) (lf 16711950553) (lf 16711950553)) (node (lf 141304358953151) (lf 8781442889593360089100) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 1946370068) (lf 112163608428616) (lf 1946370068) (lf 1946370068)) (node (lf 918844288368394372) (lf 1144016568389894202) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 1130517866685792292) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 101165136855062) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565637) (lf 1144008871808253996) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262142083443753096) (lf 1035937872303784008) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7382851682) (lf 1103490773510832196) (lf 7382851682) (lf 7382851682)) (node (lf 1144008871808172043) (lf 7674737338654227218470) (lf 1144008871808172043) (lf 1144008871808172043))))) (node (node (node (node (lf 286731) (lf 139646432886795) (lf 7969885249331675054128) (lf 286731)) (node (lf 12550774947) (lf 9371864818334892130348) (lf 12550774947) (lf 12550774947)) (node (lf 1053962173398212802) (lf 9371981927318366765128) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8523735143) (lf 1103496271471706186) (lf 8523735143) (lf 8523735143))) (node (node (lf 112709673787525) (lf 1144040758250029158) (lf 8560226107782356140102) (lf 112709673787525)) (node (lf 12550824083) (lf 123151745450036) (lf 12550824083) (lf 12550824083)) (node (lf 1008921229322158224) (lf 9372063005305799114848) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783975) (lf 8560262102494514708488) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182981046450943836164) (lf 139649520484396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17248559295) (lf 136347495596086) (lf 17248559295) (lf 17248559295)) (node (lf 14832853149) (lf 138001058529300) (lf 14832853149) (lf 14832853149)) (node (lf 3260675) (lf 8781559983183671934988) (lf 3260675) (lf 3260675))) (node (node (lf 1302679) (lf 15435874388) (lf 1302679) (lf 1302679)) (node (lf 48933166964805) (lf 918839882737614912) (lf 48933166964805) (lf 48933166964805)) (node (lf 61029808365607) (lf 1103500667102363686) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309929) (lf 792718203121172506) (lf 3309929) (lf 3309929)))) (node (node (node (lf 872488965) (lf 1053947873035026443) (lf 1071961177267748926) (lf 872488965)) (node (lf 26391299260428) (lf 9371972904725949218860) (lf 26391299260428) (lf 26391299260428)) (node (lf 130305886871693) (lf 8634085144969901506636) (lf 130305886871693) (lf 130305886871693)) (node (lf 9372022478413690945710) (lf 134705744511070) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 81605370723245044590002182) (lf 9150359765465805717532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4161232922) (lf 1053967664244621364) (lf 4161232922) (lf 4161232922)) (node (lf 46734747664404) (lf 1103473177297993736) (lf 46734747664404) (lf 46734747664404)) (node (lf 9445854496202495295672) (lf 8781316788803793485836) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1515669) (lf 13422362678) (lf 1515669) (lf 1515669)) (node (lf 13624729795) (lf 1053968763756265526) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 1130517865746268182) (lf 1843297) (lf 1843297)) (node (lf 3244303) (lf 936849887495585812) (lf 3244303) (lf 3244303))) (node (node (lf 15101075613) (lf 128658162139236) (lf 15101075613) (lf 15101075613)) (node (lf 48933703852041) (lf 8412697187890150195264) (lf 48933703852041) (lf 48933703852041)) (node (lf 8781695141208057757862) (lf 1130517867491098672) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 11543085067) (lf 7305658340891777351716) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 13221601413) (lf 1053954470104891403) (lf 114361558089808) (lf 13221601413)) (node (lf 1450159) (lf 900822184887795764) (lf 1450159) (lf 1450159)) (node (lf 6376005711) (lf 1026943867054456916) (lf 6376005711) (lf 6376005711)) (node (lf 64877763379250) (lf 7305658325498614562824) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3288473609) (lf 9371810766343270563868) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244535) (lf 1053944574500094006) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973385289) (lf 1103500665089097736) (lf 5973385289) (lf 5973385289)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 102814874558611) (lf 136351925076026) (lf 102814874558611) (lf 102814874558611)) (node (lf 97926090784102505085681668) (lf 8265042167208377647162) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 1130531060154433562) (lf 7181492323) (lf 7181492323)) (node (lf 3309861) (lf 7969732112650693017622) (lf 3309861) (lf 3309861))) (node (node (lf 15235080355) (lf 1053936877918650412) (lf 15235080355) (lf 15235080355)) (node (lf 114912455598217) (lf 9372062987713613070400) (lf 114912455598217) (lf 114912455598217)) (node (lf 128108608659657) (lf 134706147819630) (lf 128108608659657) (lf 128108608659657)) (node (lf 16643981323) (lf 7969885242734605287460) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 9740205138888510980100) (lf 1117012562409111559) (lf 7674737355146901635140) (lf 9740205138888510980100)) (node (lf 4362477585) (lf 109956800512052) (lf 4362477585) (lf 4362477585)) (node (lf 53331750395977) (lf 9150593986731289870426) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 7305766411889671651336) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1812127763) (lf 8634112140179386712092) (lf 1812127763) (lf 1812127763)) (node (lf 140200551866527) (lf 1035937872303685686) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909905947) (lf 138001058463756) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099734106302) (lf 909828289194442764) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10537361549) (lf 125357748158536) (lf 10537361549) (lf 10537361549)) (node (lf 1026932878649892996) (lf 9371954898024021098554) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57181383442468) (lf 1103509463061299236) (lf 57181383442468) (lf 57181383442468)) (node (lf 3162439) (lf 7969849206241004863510) (lf 3162439) (lf 3162439))) (node (node (lf 125355399856260) (lf 8412580083304722071596) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829979639883) (lf 8265123239698251857992) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 138001863393348) (lf 16040960235) (lf 16040960235)) (node (lf 109955995041803) (lf 972868785286086694) (lf 109955995041803) (lf 109955995041803))))) (node (node (node (node (lf 1106053) (lf 981886979388424203) (lf 8560226095687728234544) (lf 1106053)) (node (lf 15772115119) (lf 1053936877918912556) (lf 15772115119) (lf 15772115119)) (node (lf 42336231399437) (lf 981896874993287244) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485287) (lf 1103509465611436106) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 95118293049477) (lf 94568469331996) (lf 972888576495386698) (lf 95118293049477)) (node (lf 29140413874196) (lf 139646433132596) (lf 29140413874196) (lf 29140413874196)) (node (lf 6107603027) (lf 9372063007504822370404) (lf 6107603027) (lf 6107603027)) (node (lf 8121139288) (lf 6051198665889813790732) (lf 8121139288) (lf 8121139288))) (node (node (lf 1237015) (lf 13422362676) (lf 1237015) (lf 1237015)) (node (lf 17248559289) (lf 1035947767908483126) (lf 17248559289) (lf 17248559289)) (node (lf 1008927827197264028) (lf 1103509461987557396) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3178761) (lf 972854491634925580) (lf 3178761) (lf 3178761))) (node (node (lf 12819095703) (lf 123159932829786) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 8486421113790339317824) (lf 57729796874311) (lf 57729796874311)) (node (lf 4353927054535982596166) (lf 1103509463195516966) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 3187075) (lf 7674701303260138422298) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 1008916274136809483) (lf 972885284000301124) (lf 1409392645)) (node (lf 11611185293) (lf 9150638997438796218412) (lf 11611185293) (lf 11611185293)) (node (lf 130306155323533) (lf 9371972922318135263308) (lf 130306155323533) (lf 130306155323533)) (node (lf 7047094321) (lf 1130534363923857512) (lf 7047094321) (lf 7047094321))) (node (node (lf 1695889) (lf 864776894657511452) (lf 1695889) (lf 1695889)) (node (lf 12819325107) (lf 1117019159478976564) (lf 12819325107) (lf 12819325107)) (node (lf 7986733145) (lf 134702523547656) (lf 7986733145) (lf 7986733145)) (node (lf 2056379) (lf 7305586270103599759372) (lf 2056379) (lf 2056379))) (node (node (lf 1777801) (lf 15033172022) (lf 1777801) (lf 1777801)) (node (lf 15235375299) (lf 1144050653250650166) (lf 15235375299) (lf 15235375299)) (node (lf 6510329936) (lf 1130493676758532122) (lf 6510329936) (lf 6510329936)) (node (lf 3195157) (lf 7305793440084505690132) (lf 3195157) (lf 3195157))) (node (node (lf 15101075601) (lf 136354877866086) (lf 15101075601) (lf 15101075601)) (node (lf 114912455614661) (lf 8412724209487914467392) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1103509463866605616) (lf 1908841) (lf 1908841)) (node (lf 442379) (lf 7969786163542802956324) (lf 442379) (lf 442379)))) (node (node (node (lf 7231862348606289805445) (lf 123154362794068) (lf 1044953873154637912) (lf 7231862348606289805445)) (node (lf 1433767) (lf 1144016568389681204) (lf 1433767) (lf 1433767)) (node (lf 7449731147) (lf 1144037459110920276) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 7674638242969750470664) (lf 2007251) (lf 2007251))) (node (node (lf 1187981) (lf 8265042150715703230492) (lf 1187981) (lf 1187981)) (node (lf 69823216705591) (lf 105558753935414) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901705) (lf 1103509461182251016) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227999) (lf 7969741114352389636108) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120409073868947) (lf 12885590080) (lf 120409073868947) (lf 120409073868947)) (node (lf 112713432342723) (lf 9150485882748046737466) (lf 112713432342723) (lf 112713432342723)) (node (lf 15772459235) (lf 1130500274499485732) (lf 15772459235) (lf 15772459235)) (node (lf 3260711) (lf 7010555464011580047382) (lf 3260711) (lf 3260711))) (node (node (lf 29140078338083) (lf 900814488306368556) (lf 29140078338083) (lf 29140078338083)) (node (lf 119311039013001) (lf 8412634141893413404744) (lf 119311039013001) (lf 119311039013001)) (node (lf 136355080093924) (lf 1103490773108179006) (lf 136355080093924) (lf 136355080093924)) (node (lf 837764092583575563) (lf 882806693175001126) (lf 837764092583575563) (lf 837764092583575563)))) (node (node (node (lf 13490004101) (lf 1026943867054456843) (lf 8560199085085080240196) (lf 13490004101)) (node (lf 864788446912544912) (lf 1035937872303685684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 101553310987325458780586000) (lf 9371972930014716657754) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523817079) (lf 7969876220142187741192) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 11543150636) (lf 14161191059) (lf 14161191059)) (node (lf 9371810785588751483038) (lf 112155823800374) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 51683154083866) (lf 1103492968776024076) (lf 51683154083866) (lf 51683154083866)) (node (lf 17249067257) (lf 7453340366678639755276) (lf 17249067257) (lf 17249067257))) (node (node (lf 10537312397) (lf 139651399532616) (lf 10537312397) (lf 10537312397)) (node (lf 6912860231) (lf 9150639005135377612858) (lf 6912860231) (lf 6912860231)) (node (lf 130307766132933) (lf 1130500274633703462) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342663) (lf 7969876227838769135638) (lf 3342663) (lf 3342663))) (node (node (lf 10847144907794593103878) (lf 900814489111822380) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 9150566955237920948296) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772442827) (lf 1103492972668338246) (lf 15772442827) (lf 15772442827)) (node (lf 123154362794036) (lf 936849889374634032) (lf 123154362794036) (lf 123154362794036))))) (node (node (node (node (lf 1204359) (lf 1144016568389681163) (lf 8781623053369664536624) (lf 1204359)) (node (lf 128655344124076) (lf 9150566939844758159404) (lf 128655344124076) (lf 128655344124076)) (node (lf 42336164282380) (lf 1117004865827668044) (lf 42336164282380) (lf 42336164282380)) (node (lf 140203773485231) (lf 1130522267685158992) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 774704907479523460) (lf 109961632350236) (lf 8781695128555888640080) (lf 774704907479523460)) (node (lf 65425170161703) (lf 1053962166686400564) (lf 65425170161703) (lf 65425170161703)) (node (lf 680003) (lf 9372063010803357253738) (lf 680003) (lf 680003)) (node (lf 136905775456441) (lf 7010429357724455305228) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671546515) (lf 15033172020) (lf 10671546515) (lf 10671546515)) (node (lf 4765294659) (lf 1026943867054456886) (lf 4765294659) (lf 4765294659)) (node (lf 8523620447) (lf 1130493676490096662) (lf 8523620447) (lf 8523620447)) (node (lf 3293449) (lf 8781695091172493295628) (lf 3293449) (lf 3293449))) (node (node (lf 1581215) (lf 136354072559706) (lf 1581215) (lf 1581215)) (node (lf 57729259986953) (lf 981890277923520576) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777063) (lf 134702523875376) (lf 131407277777063) (lf 131407277777063)) (node (lf 10470088732) (lf 891797394923503642) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 4630683653) (lf 1035937874518523976) (lf 936857586492899398) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 109955995058228) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 9371999943915899535436) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 60480119504944) (lf 7674512142180183867400) (lf 60480119504944) (lf 60480119504944))) (node (node (lf 1433759) (lf 1144000075715231772) (lf 1433759) (lf 1433759)) (node (lf 9224227824150620029082) (lf 1144050653250650164) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376022087) (lf 1103489669972656136) (lf 6376022087) (lf 6376022087)) (node (lf 2056381) (lf 6493947545257412608012) (lf 2056381) (lf 2056381))) (node (node (lf 1269787) (lf 16643981366) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 8043645209526441345082) (lf 46734412128323) (lf 46734412128323)) (node (lf 15101272273) (lf 1130507970409906202) (lf 15101272273) (lf 15101272273)) (node (lf 3277079) (lf 7674737328758622568468) (lf 3277079) (lf 3277079))) (node (node (lf 3422871587) (lf 139654620758136) (lf 3422871587) (lf 3422871587)) (node (lf 119311039013063) (lf 9371954901322555981888) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121032807) (lf 134703329247300) (lf 8121032807) (lf 8121032807)) (node (lf 13690830859) (lf 891813892295540772) (lf 13690830859) (lf 13690830859)))) (node (node (node (lf 319495) (lf 136348502523988) (lf 1071984267011932264) (lf 319495)) (node (lf 16040452263) (lf 981890277923356724) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 1053968763756265556) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 882806691161735176) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 9150485866255372320796) (lf 11879456905) (lf 11879456905)) (node (lf 96114251527134608588390430) (lf 1035933474257109046) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526963769417) (lf 1103463281961631756) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826908110910) (lf 7674638245168773726220) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 981886983818403986) (lf 126456722931776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 112713432342661) (lf 8633995063081749282874) (lf 112713432342661) (lf 112713432342661)) (node (lf 15504007363) (lf 1103490771363348516) (lf 15504007363) (lf 15504007363)) (node (lf 3244337) (lf 855785094336987158) (lf 3244337) (lf 3244337))) (node (node (lf 55528894275589) (lf 1008900880973873196) (lf 55528894275589) (lf 55528894275589)) (node (lf 7969930299079227113608) (lf 9371864833728054919240) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136355080077512) (lf 138001460740158) (lf 136355080077512) (lf 136355080077512)) (node (lf 981879282806915083) (lf 972878685722574886) (lf 981879282806915083) (lf 981879282806915083)))) (node (node (node (lf 614411) (lf 1117015860944044039) (lf 972885277960503364) (lf 614411)) (node (lf 105564995960976) (lf 112155823800372) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556937) (lf 9371999951612480929882) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 7674737322161552801800) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 112161729380396) (lf 12013756563) (lf 12013756563)) (node (lf 4362584112) (lf 1035940071326974006) (lf 4362584112) (lf 4362584112)) (node (lf 120410684874907) (lf 1103500665357533196) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 7674737324360576057356) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302559) (lf 125358016593996) (lf 1302559) (lf 1302559)) (node (lf 127007486189767) (lf 900825484228100160) (lf 127007486189767) (lf 127007486189767)) (node (lf 9003056068993060733092) (lf 1103489671985922086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342667) (lf 7969930271034297679894) (lf 3342667) (lf 3342667))) (node (node (lf 127005338427555) (lf 8486403088396713525292) (lf 127005338427555) (lf 127005338427555)) (node (lf 129207314784459) (lf 8634085142770878251080) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726061) (lf 1103500669249847366) (lf 15906726061) (lf 15906726061)) (node (lf 102258474139659) (lf 1071957878195994672) (lf 102258474139659) (lf 102258474139659)))))) (node (node (node (node (node (lf 286725) (lf 123154362794038) (lf 7305793455477668479024) (lf 286725)) (node (lf 1035923583015338118) (lf 8265060173910305767468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053955576194228418) (lf 9150611991234194735176) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1957999) (lf 1130531063107223622) (lf 1957999) (lf 1957999))) (node (node (lf 81000833945388945089052676) (lf 1053967664244621323) (lf 8560199086184591867974) (lf 81000833945388945089052676)) (node (lf 3557187603) (lf 1117004865827602484) (lf 3557187603) (lf 3557187603)) (node (lf 8265082710607389065360) (lf 9371981940512506298464) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974903) (lf 936823495592640520) (lf 974903) (lf 974903))) (node (node (lf 46732801122323) (lf 126455380754476) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691389105) (lf 123151745450038) (lf 106115691389105) (lf 106115691389105)) (node (lf 1126020317460381850) (lf 1130488178797658132) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 7969903243938975268876) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 14630469716) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 8633977051981774651456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61029942616135) (lf 1130514568285077542) (lf 61029942616135) (lf 61029942616135)) (node (lf 3277151) (lf 828753601236353050) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 1008911878707740736) (lf 972881985465417790) (lf 1597603)) (node (lf 3221594148) (lf 9371954890327439704108) (lf 3221594148) (lf 3221594148)) (node (lf 114912724082829) (lf 8634058123372137234508) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 134704670687320) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 385035) (lf 136349911810076) (lf 385035) (lf 385035)) (node (lf 34638576115739) (lf 1117015860944044084) (lf 34638576115739) (lf 34638576115739)) (node (lf 48933972254741) (lf 1130488177992351752) (lf 48933972254741) (lf 48933972254741)) (node (lf 9445854497302812360888) (lf 7969660049559096819724) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1777815) (lf 17046683700) (lf 1777815) (lf 1777815)) (node (lf 13624713411) (lf 1053967664244621366) (lf 13624713411) (lf 13624713411)) (node (lf 8523604059) (lf 1130507970141470742) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 828753600833699860) (lf 3293453) (lf 3293453))) (node (node (lf 1843357) (lf 136354475212896) (lf 1843357) (lf 1843357)) (node (lf 48933166948361) (lf 1116998268757901376) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 1103492971191943216) (lf 131407143297191) (lf 131407143297191)) (node (lf 85767544340491) (lf 8781587012478017601562) (lf 85767544340491) (lf 85767544340491)))) (node (node (node (lf 13221568645) (lf 981896874993221643) (lf 936859785516154954) (lf 13221568645)) (node (lf 4228243495) (lf 136347495350324) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1053962166686400596) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 675614717204676616) (lf 811091) (lf 811091))) (node (node (lf 1140957193) (lf 7379562406379015110684) (lf 1140957193) (lf 1140957193)) (node (lf 12953559197) (lf 1008908577555300406) (lf 12953559197) (lf 12953559197)) (node (lf 531476438982475846) (lf 1130514566271811592) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 2007277) (lf 693631314737446924) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897410068490) (lf 123157785346106) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042054213) (lf 7527172404258653405242) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 1130522264061280282) (lf 6913040483) (lf 6913040483)) (node (lf 3277083) (lf 972858889681436692) (lf 3277083) (lf 3277083))) (node (node (lf 15235063971) (lf 981879282806980652) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147913) (lf 9371981922920320254016) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 134704671424600) (lf 8121032777) (lf 8121032777)) (node (lf 15436144742) (lf 1071957877390688292) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 1630343) (lf 1035947770123173978) (lf 891817186132803646) (lf 1630343)) (node (lf 35737416605713) (lf 1116998268757737524) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714439) (lf 8412724223781565628506) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 1044936277747367944) (lf 1859795) (lf 1859795))) (node (node (lf 1204243) (lf 8265123215508996046876) (lf 1204243) (lf 1204243)) (node (lf 140200686117039) (lf 981894675969933366) (lf 140200686117039) (lf 140200686117039)) (node (lf 16711885001) (lf 1130494775330652172) (lf 16711885001) (lf 16711885001)) (node (lf 141304358887615) (lf 855785093665898508) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1946370060) (lf 13422461000) (lf 1946370060) (lf 1946370060)) (node (lf 8412634141899923931268) (lf 8265123232001670463546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731139264549) (lf 1103500666968145956) (lf 57731139264549) (lf 57731139264549)) (node (lf 3350935) (lf 1044936278686892054) (lf 3350935) (lf 3350935))) (node (node (lf 94569074278532) (lf 7379562415175108132908) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1053952271081701448) (lf 1663051) (lf 1663051)) (node (lf 7382851658) (lf 1103496271069052996) (lf 7382851658) (lf 7382851658)) (node (lf 102258474123275) (lf 7969885243834116915238) (lf 102258474123275) (lf 102258474123275))))) (node (node (node (node (lf 286739) (lf 864793387331960843) (lf 891809489551409200) (lf 286739)) (node (lf 15772000419) (lf 981879282807242796) (lf 15772000419) (lf 15772000419)) (node (lf 1679437) (lf 9150639012831959007304) (lf 1679437) (lf 1679437)) (node (lf 69826438324327) (lf 1130517869235929162) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 95118293082253) (lf 1144040757645852683) (lf 972886377472131142) (lf 95118293082253)) (node (lf 102266595197074) (lf 126450682986548) (lf 102266595197074) (lf 102266595197074)) (node (lf 1008921229187940496) (lf 9150621013826612281444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2039929) (lf 8781623031379431981064) (lf 2039929) (lf 2039929))) (node (node (lf 10537312403) (lf 442420) (lf 10537312403) (lf 10537312403)) (node (lf 12953559225) (lf 139646433132598) (lf 12953559225) (lf 12953559225)) (node (lf 15101305037) (lf 1130507970007253012) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 7969930265536739541004) (lf 3318163) (lf 3318163))) (node (node (lf 1564831) (lf 15704342612) (lf 1564831) (lf 1564831)) (node (lf 57729259987013) (lf 8043699256020504772672) (lf 57729259987013) (lf 57729259987013)) (node (lf 56631493189671) (lf 1130522264866586662) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162479) (lf 855785094605422618) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1409359877) (lf 1144019866924613643) (lf 891820490707484740) (lf 1409359877)) (node (lf 11879686309) (lf 8634112148975479734316) (lf 11879686309) (lf 11879686309)) (node (lf 121510062301381) (lf 9150593979034708475980) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449944145) (lf 138004279394398) (lf 7449944145) (lf 7449944145))) (node (node (lf 1187975) (lf 900805692213329948) (lf 1187975) (lf 1187975)) (node (lf 3959832602) (lf 1117018059967332404) (lf 3959832602) (lf 3959832602)) (node (lf 48384216432660) (lf 1130494775062216712) (lf 48384216432660) (lf 48384216432660)) (node (lf 2089211) (lf 5682272791614206427148) (lf 2089211) (lf 2089211))) (node (node (lf 1777813) (lf 13690830902) (lf 1777813) (lf 1777813)) (node (lf 14161600707) (lf 1144040757645852726) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 137998776385558) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260687) (lf 972878684514615316) (lf 3260687) (lf 3260687))) (node (node (lf 1581201) (lf 136354743648356) (lf 1581201) (lf 1581201)) (node (lf 57729796874249) (lf 8486484164185122619456) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076843046387410583718) (lf 1103500667773452336) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 1105972) (lf 828759099465662500) (lf 1105972) (lf 1105972)))) (node (node (node (lf 11074183301) (lf 1144026463994478603) (lf 1044949475108126800) (lf 11074183301)) (node (lf 11879702695) (lf 1026922976333217844) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 1035951066443415636) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 828759097586614280) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 7527172387765978988572) (lf 5435957257) (lf 5435957257)) (node (lf 69823350956091) (lf 1116994970222805046) (lf 69823350956091) (lf 69823350956091)) (node (lf 8120901717) (lf 1130522262853320712) (lf 8120901717) (lf 8120901717)) (node (lf 1810621) (lf 7010510422517748121612) (lf 1810621) (lf 1810621))) (node (node (lf 120407060603027) (lf 139650460008506) (lf 120407060603027) (lf 120407060603027)) (node (lf 97926681079912863791333380) (lf 8412616119798322495546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181459523) (lf 1130534358689366042) (lf 7181459523) (lf 7181459523)) (node (lf 3162407) (lf 828753600967917590) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 1116987273641361452) (lf 1466531) (lf 1466531)) (node (lf 128107668906181) (lf 918844280784126024) (lf 128107668906181) (lf 128107668906181)) (node (lf 136904835915977) (lf 138004682702958) (lf 136904835915977) (lf 136904835915977)) (node (lf 17046757502) (lf 972867685774458916) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 9740205138888510980100) (lf 1117012562409111563) (lf 7969885260326791331908) (lf 9740205138888510980100)) (node (lf 11215908654132681342992) (lf 981894675969933364) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436448841) (lf 9371954915616207143002) (lf 5436448841) (lf 5436448841)) (node (lf 2040053) (lf 7969849198544423469064) (lf 2040053) (lf 2040053))) (node (node (lf 10134659219) (lf 9371981903129110954012) (lf 10134659219) (lf 10134659219)) (node (lf 864796144299262110) (lf 1053952271081603126) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909840411) (lf 1130507969470382092) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118619838) (lf 936849886958714892) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12684861595) (lf 126457259802696) (lf 12684861595) (lf 12684861595)) (node (lf 1630279) (lf 9371972912422530613306) (lf 1630279) (lf 1630279)) (node (lf 55531914428452) (lf 1103512761596231716) (lf 55531914428452) (lf 55531914428452)) (node (lf 3211591) (lf 855766398881218582) (lf 3211591) (lf 3211591))) (node (node (lf 125355869642884) (lf 8633941012189639344172) (lf 125355869642884) (lf 125355869642884)) (node (lf 99739700883462732043010058) (lf 8412697192288196706376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726091) (lf 1103509465208782916) (lf 15906726091) (lf 15906726091)) (node (lf 112155286732811) (lf 855785096081817648) (lf 112155286732811) (lf 112155286732811))))) (node (node (node (node (lf 1204357) (lf 1026922976333217803) (lf 8781587024572645507120) (lf 1204357)) (node (lf 15772115107) (lf 1116987273641623596) (lf 15772115107) (lf 15772115107)) (node (lf 44535388872717) (lf 1008918473160163404) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 1130531063375659082) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 112710479093893) (lf 10469408796) (lf 972891875030270032) (lf 112710479093893)) (node (lf 3557064724) (lf 1008926169741606964) (lf 3557064724) (lf 3557064724)) (node (lf 5704933443) (lf 9150639029324633423974) (lf 5704933443) (lf 5704933443)) (node (lf 8121024600) (lf 6124985642184786214924) (lf 8121024600) (lf 8121024600))) (node (node (lf 3691175955) (lf 13690830900) (lf 3691175955) (lf 3691175955)) (node (lf 17248559281) (lf 1053962166686400566) (lf 17248559281) (lf 17248559281)) (node (lf 6510338139) (lf 1130531059751780372) (lf 6510338139) (lf 6510338139)) (node (lf 3211529) (lf 8781623033578455236620) (lf 3211529) (lf 3211529))) (node (node (lf 1302685) (lf 125358956118106) (lf 1302685) (lf 1302685)) (node (lf 44535120453641) (lf 8633995066380284166208) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643271) (lf 1130531060959739942) (lf 128108608643271) (lf 128108608643271)) (node (lf 3219847) (lf 7674728324857902694426) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 1026930672914726919) (lf 107764488323140) (lf 2483134469)) (node (lf 15906218125) (lf 9371999926323713490988) (lf 15906218125) (lf 15906218125)) (node (lf 121509793800333) (lf 9150621000632472748108) (lf 121509793800333) (lf 121509793800333)) (node (lf 7382827088) (lf 5460866824533992112136) (lf 7382827088) (lf 7382827088))) (node (node (lf 1302663) (lf 900805692213346332) (lf 1302663) (lf 1302663)) (node (lf 105015911276699) (lf 1144040757645852724) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376071191) (lf 138001058430984) (lf 6376071191) (lf 6376071191)) (node (lf 2105595) (lf 7453160222693544607756) (lf 2105595) (lf 2105595))) (node (node (lf 1777849) (lf 15301640246) (lf 1777849) (lf 1777849)) (node (lf 8338874188302428700867) (lf 7379562422871689527354) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510280784) (lf 1130494776270176282) (lf 6510280784) (lf 6510280784)) (node (lf 3277077) (lf 7453367392674450538516) (lf 3277077) (lf 3277077))) (node (node (lf 1008911880251736208) (lf 139653412798566) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 119310502125765) (lf 8486511185782886891584) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047274597) (lf 1103512762401538096) (lf 7047274597) (lf 7047274597)) (node (lf 12886007872) (lf 8560081973902582349860) (lf 12886007872) (lf 12886007872)))) (node (node (node (lf 1105927) (lf 123151745449995) (lf 1071975470918910040) (lf 1105927)) (node (lf 1564847) (lf 900825483422728244) (lf 1564847) (lf 1564847)) (node (lf 6375989319) (lf 1035953265466703956) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 7969786148149640167432) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 8412616103305648078876) (lf 11879456909) (lf 11879456909)) (node (lf 69823216672815) (lf 981890277923356726) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287332425) (lf 1130531058946473992) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826975227967) (lf 747674510265991180) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 837756402579759250) (lf 119859653066816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 125907571876035) (lf 9371846811632964010042) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 134702523777060) (lf 15369789635) (lf 15369789635)) (node (lf 3309863) (lf 7305703369191469744150) (lf 3309863) (lf 3309863))) (node (node (lf 55528894275619) (lf 918828887084285996) (lf 55528894275619) (lf 55528894275619)) (node (lf 128107132035209) (lf 8486421118188385828936) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 1130512370872401982) (lf 128108541542600) (lf 128108541542600)) (node (lf 864785690750451723) (lf 891813892429758502) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 900799099506311300) (lf 1035951068658057312) (lf 7969930296323065118788) (lf 900799099506311300)) (node (lf 105564995961004) (lf 1053952271081603124) (lf 105564995961004) (lf 105564995961004)) (node (lf 114912858317001) (lf 8634112174264247173210) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147495) (lf 882780300064096264) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 11543167020) (lf 10403111059) (lf 10403111059)) (node (lf 1144019871287591070) (lf 981896874993221686) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 51683154018330) (lf 1130514566540247052) (lf 51683154018330) (lf 51683154018330)) (node (lf 17249067233) (lf 7674701295563557027852) (lf 17249067233) (lf 17249067233))) (node (node (lf 12684861581) (lf 13690896460) (lf 12684861581) (lf 12684861581)) (node (lf 98531217785703672605851654) (lf 9371999934020294885434) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108474179749) (lf 134702523793446) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162443) (lf 7674737329858134196246) (lf 3162443) (lf 3162443))) (node (node (lf 10847144912192639614982) (lf 8043681230626878980140) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206509478091) (lf 9371927884122838220872) (lf 129206509478091) (lf 129206509478091)) (node (lf 9224444023324234498250) (lf 1130514570432561222) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 136348502523956) (lf 972878686393663536) (lf 136348502523956) (lf 136348502523956))))) (node (node (node (node (lf 1335431) (lf 918839882200645643) (lf 1071953475720167472) (lf 1335431)) (node (lf 128655344107682) (lf 9371927868729675431980) (lf 128655344107682) (lf 128655344107682)) (node (lf 43985633050636) (lf 1144026463994544204) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203773452495) (lf 138002668699728) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918820095555379332) (lf 119857237147676) (lf 1044953867785846872) (lf 918820095555379332)) (node (lf 531454995955236886) (lf 1117012562409111604) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 679955) (lf 1103458883646619656) (lf 679955) (lf 679955)) (node (lf 141303956185305) (lf 7231790286609372577804) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 86871553228934) (lf 15301640244) (lf 86871553228934) (lf 86871553228934)) (node (lf 5033730115) (lf 1053965465221333046) (lf 5033730115) (lf 5033730115)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079)) (node (lf 3326217) (lf 7231799298206673846292) (lf 3326217) (lf 3326217))) (node (node (lf 1843359) (lf 139652607492186) (lf 1843359) (lf 1843359)) (node (lf 48933703852101) (lf 1008911876090396736) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805324288199) (lf 1130507971886301232) (lf 135805324288199) (lf 135805324288199)) (node (lf 10469212171) (lf 7674755346455666966554) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 4630814725) (lf 1117002666804314119) (lf 972886383511928902) (lf 4630814725)) (node (lf 1433647) (lf 112155286749236) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 9372062994310682837068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 6979977264) (lf 666607517949919240) (lf 6979977264) (lf 6979977264))) (node (node (lf 1695903) (lf 7084387479601361141788) (lf 1695903) (lf 1695903)) (node (lf 12953559227) (lf 864793387331960886) (lf 12953559227) (lf 12953559227)) (node (lf 6376022039) (lf 1130511267736879112) (lf 6376022039) (lf 6376022039)) (node (lf 2105589) (lf 7010456379322219577356) (lf 2105589) (lf 2105589))) (node (node (lf 50029725442067) (lf 17046683702) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505150531) (lf 8265006138411358617658) (lf 55530505150531) (lf 55530505150531)) (node (lf 17248821465) (lf 1130511268944838682) (lf 17248821465) (lf 17248821465)) (node (lf 3293463) (lf 7969885233938512265236) (lf 3293463) (lf 3293463))) (node (node (lf 6644097059) (lf 94561624293420) (lf 6644097059) (lf 6644097059)) (node (lf 128107132035271) (lf 8486529200181396406336) (lf 128107132035271) (lf 128107132035271)) (node (lf 7047274569) (lf 134703463465030) (lf 7047274569) (lf 7047274569)) (node (lf 1106004) (lf 936849888569327652) (lf 1106004) (lf 1106004)))) (node (node (node (lf 581639) (lf 136347495596043) (lf 7305793463174249873470) (lf 581639)) (node (lf 16040583343) (lf 1008911876090232884) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 1144040757645852756) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 891813890416492552) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 8043699236229295472668) (lf 14026940553) (lf 14026940553)) (node (lf 96114251522628260181950494) (lf 1116998268757737526) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 12691900407449987481672) (lf 1130484879725854732) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 69826907979838) (lf 7969786150348663422988) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 981886983952621714) (lf 128655746220096) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 125907571875973) (lf 9150503897146556252218) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504007331) (lf 1103492970386636836) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 891813891356016662) (lf 3309873) (lf 3309873))) (node (node (lf 10773132750418740527108) (lf 1026915279751790636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560226109437932765320) (lf 981894675970031688) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 1103509464806129726) (lf 1925227) (lf 1925227)) (node (lf 1008900880973791243) (lf 101166210596902) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1155085) (lf 1117015861950873696) (lf 8560262135479863541828) (lf 1155085)) (node (lf 105564995944592) (lf 981896874993221684) (lf 105564995944592) (lf 105564995944592)) (node (lf 114912724066449) (lf 9372063002007264231514) (lf 114912724066449) (lf 114912724066449)) (node (lf 1040503) (lf 7969885227341442498568) (lf 1040503) (lf 1040503))) (node (node (lf 14161240211) (lf 11543412780) (lf 14161240211) (lf 14161240211)) (node (lf 4362584112) (lf 1053954470104891446) (lf 4362584112) (lf 4362584112)) (node (lf 1126020867820241098) (lf 137998105296908) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17248821441) (lf 7969885229540465754124) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080595991) (lf 126457528238156) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 8043681241621995257920) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9003074083391570215076) (lf 1130511269750145062) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 936831192174034966) (lf 3178833) (lf 3178833))) (node (node (lf 95668720124038) (lf 8633977040986658373676) (lf 95668720124038) (lf 95668720124038)) (node (lf 120410416439491) (lf 9150593976835685220424) (lf 120410416439491) (lf 120410416439491)) (node (lf 15906676941) (lf 1130522267014070342) (lf 15906676941) (lf 15906676941)) (node (lf 105557411676171) (lf 7305766433879904206896) (lf 105557411676171) (lf 105557411676171)))))) (node (node (node (node (node (lf 548869) (lf 123151745204235) (lf 7674728336952530599984) (lf 548869)) (node (lf 12550791341) (lf 8633995055385167888428) (lf 12550791341) (lf 12550791341)) (node (lf 1053962173398221003) (lf 8634112164368642523208) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7449960551) (lf 1103512763877933126) (lf 7449960551) (lf 7449960551))) (node (node (lf 81000834017446539126980612) (lf 1144039658134208523) (lf 7969930297422576746566) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1144026463994478644) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 9150639026026098540640) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114800375) (lf 8560226073697495678984) (lf 17114800375) (lf 17114800375))) (node (node (lf 46732801187861) (lf 128654404042796) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575609) (lf 126450682986550) (lf 12953575609) (lf 12953575609)) (node (lf 15101305051) (lf 1130494775867523092) (lf 15101305051) (lf 15101305051)) (node (lf 3227907) (lf 909804096851623948) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 15033172052) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 9150485886046581620800) (lf 1646665) (lf 1646665)) (node (lf 61029942616103) (lf 1103496269055787046) (lf 61029942616103) (lf 61029942616103)) (node (lf 3318163) (lf 747682206847385626) (lf 3318163) (lf 3318163)))) (node (node (node (lf 873787397950718084) (lf 1008911876090232843) (lf 104465953439806) (lf 873787397950718084)) (node (lf 3221594124) (lf 8634103141776224976940) (lf 3221594124) (lf 3221594124)) (node (lf 130305886871749) (lf 9150566957436944203852) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696787118) (lf 1103509466550960216) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 385031) (lf 139648446742556) (lf 385031) (lf 385031)) (node (lf 4161232946) (lf 1144037459110920244) (lf 4161232946) (lf 4161232946)) (node (lf 48384216547396) (lf 1103472077786349576) (lf 48384216547396) (lf 48384216547396)) (node (lf 9445854497302812229816) (lf 666609716973174796) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14564139159) (lf 12482723894) (lf 14564139159) (lf 14564139159)) (node (lf 14161584323) (lf 1117018059967332406) (lf 14161584323) (lf 14161584323)) (node (lf 8523603999) (lf 1130512368188047382) (lf 8523603999) (lf 8523603999)) (node (lf 3162383) (lf 855785094202769428) (lf 3162383) (lf 3162383))) (node (node (lf 12953297041) (lf 139653010145376) (lf 12953297041) (lf 12953297041)) (node (lf 57729259970569) (lf 1144019866924777536) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394310) (lf 1130514568956166192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 1008892084880637963) (lf 1071941381092261914) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 10000375941) (lf 1008918473160097803) (lf 111063023206474) (lf 10000375941)) (node (lf 7449468967) (lf 139646432886836) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1117012562409111636) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 6493992579054663139336) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 8486367050803601473564) (lf 3288473613) (lf 3288473613)) (node (lf 12684992669) (lf 1026922976333217846) (lf 12684992669) (lf 12684992669)) (node (lf 1777753) (lf 1103496267042521096) (lf 1777753) (lf 1777753)) (node (lf 2007261) (lf 8559982881516640485388) (lf 2007261) (lf 2007261))) (node (node (lf 102815008792731) (lf 126456320278586) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042086981) (lf 900822185693216826) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 137999044821018) (lf 7181475939) (lf 7181475939)) (node (lf 3326235) (lf 828747003898052630) (lf 3326235) (lf 3326235))) (node (node (lf 1368227) (lf 1008900880973856812) (lf 1368227) (lf 1368227)) (node (lf 119311039013061) (lf 9150639008433912496192) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282196222757368004680) (lf 16845832286) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 15435874315) (lf 7305766427282834440228) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1122313) (lf 1035947767908483083) (lf 7969930293024530235454) (lf 1122313)) (node (lf 4362477613) (lf 1144019866924613684) (lf 4362477613) (lf 4362477613)) (node (lf 1071971074416656582) (lf 8486511200076538052698) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1859763) (lf 1071957875511640072) (lf 1859763) (lf 1859763))) (node (node (lf 1543675923) (lf 8486511165991677591580) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117023) (lf 1008916274136809526) (lf 140200686117023) (lf 140200686117023)) (node (lf 136354476007624) (lf 1103478675124649996) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204310388927) (lf 882806691430170636) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 15944663597068) (lf 119860189937736) (lf 15944663597068) (lf 15944663597068)) (node (lf 1026930679425286276) (lf 8486484160886587736122) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731139018789) (lf 134701181026340) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 1071957876451164182) (lf 3195205) (lf 3195205))) (node (node (lf 125355869642914) (lf 864785692092792876) (lf 125355869642914) (lf 125355869642914)) (node (lf 50032947060803) (lf 1117002666804412488) (lf 50032947060803) (lf 50032947060803)) (node (lf 7181451338) (lf 1103500669115629636) (lf 7181451338) (lf 7181451338)) (node (lf 105557411659787) (lf 8560181054193896308774) (lf 105557411659787) (lf 105557411659787))))) (node (node (node (node (lf 548899) (lf 918836583665713163) (lf 8560181059691454447664) (lf 548899)) (node (lf 15772115117) (lf 1008900880974118956) (lf 15772115117) (lf 15772115117)) (node (lf 44535388921925) (lf 9371999941716876279880) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324271) (lf 1103500669518282826) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112710479126669) (lf 1144042957273284714) (lf 8560262136579375169606) (lf 112710479126669)) (node (lf 3557179428) (lf 128649974677556) (lf 3557179428) (lf 3557179428)) (node (lf 1728595) (lf 9150639028225121796196) (lf 1728595) (lf 1728595)) (node (lf 66528373178456) (lf 5534689831825006821388) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 10537312389) (lf 12482723892) (lf 10537312389) (lf 10537312389)) (node (lf 12953559217) (lf 1008926169741606966) (lf 12953559217) (lf 12953559217)) (node (lf 15101304989) (lf 1103490770289606676) (lf 15101304989) (lf 15101304989)) (node (lf 3326211) (lf 936825694615896076) (lf 3326211) (lf 3326211))) (node (node (lf 10671579287) (lf 16643981396) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 65428391780391) (lf 134701315244070) (lf 65428391780391) (lf 65428391780391)) (node (lf 3285391) (lf 891813891624452122) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 981894675969933323) (lf 909834889216999492) (lf 2483101701)) (node (lf 11879686285) (lf 9150620983040286703660) (lf 11879686285) (lf 11879686285)) (node (lf 130306155323589) (lf 9371954907919625748556) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449944113) (lf 138004682096734) (lf 7449944113) (lf 7449944113))) (node (node (lf 1302673) (lf 1026906483658752028) (lf 1302673) (lf 1302673)) (node (lf 12819341499) (lf 1144039658134208564) (lf 12819341499) (lf 12819341499)) (node (lf 5973368903) (lf 1103478674856214536) (lf 5973368903) (lf 5973368903)) (node (lf 2056427) (lf 828744804203675660) (lf 2056427) (lf 2056427))) (node (node (lf 14564139157) (lf 688182) (lf 14564139157) (lf 14564139157)) (node (lf 15235342531) (lf 1117021358502264886) (lf 15235342531) (lf 15235342531)) (node (lf 53332622901328) (lf 1103509462121775126) (lf 53332622901328) (lf 53332622901328)) (node (lf 3293455) (lf 101165002637332) (lf 3293455) (lf 3293455))) (node (node (lf 1843345) (lf 139653278580836) (lf 1843345) (lf 1843345)) (node (lf 57730333745161) (lf 8634058116775067467840) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1130522265537675312) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 425995) (lf 7010555471708161441828) (lf 425995) (lf 425995)))) (node (node (node (lf 13221666949) (lf 119852807913483) (lf 1071971072872398928) (lf 13221666949)) (node (lf 12819243183) (lf 1035930175722176564) (lf 12819243183) (lf 12819243183)) (node (lf 5302214727) (lf 1053965465221333076) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 7231916385199915925512) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 900805693018800156) (lf 5436219409) (lf 5436219409)) (node (lf 69823350956087) (lf 900825483422728246) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288969) (lf 134699301978120) (lf 6510288969) (lf 6510288969)) (node (lf 9445858999802391134396) (lf 7305658327697637818380) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 120409073885339) (lf 109964048269376) (lf 120409073885339) (lf 120409073885339)) (node (lf 97926681115941660810297348) (lf 8486403096093294919738) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7181459491) (lf 1103473179177041956) (lf 7181459491) (lf 7181459491)) (node (lf 3211559) (lf 7969741119849947774998) (lf 3211559) (lf 3211559))) (node (node (lf 1859747) (lf 1144008871808237612) (lf 1859747) (lf 1859747)) (node (lf 128106595131529) (lf 8043699260418551283784) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 1103489673596534846) (lf 136904835899593) (lf 136904835899593)) (node (lf 17046683659) (lf 828759099599880230) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 1188989884648439812) (lf 1144034161180262490) (lf 891820484667686980) (lf 1188989884648439812)) (node (lf 106114751783085) (lf 1008916274136809524) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 8634103167064992415834) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 7305793433487435923464) (lf 2007269) (lf 2007269))) (node (node (lf 10403094675) (lf 9150638988642703196188) (lf 10403094675) (lf 10403094675)) (node (lf 1144019871287689390) (lf 1117002666804314166) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 50033349713947) (lf 1103490769752735756) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061709118554302) (lf 972878683977744396) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14832345243) (lf 128656283091016) (lf 14832345243) (lf 14832345243)) (node (lf 6912811079) (lf 8634112156672061128762) (lf 6912811079) (lf 6912811079)) (node (lf 57181383196708) (lf 1130534359360454692) (lf 57181383196708) (lf 57181383196708)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975))) (node (node (lf 56628540137507) (lf 9150449846254446313516) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 8486484168583169130568) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943843) (lf 1103512763743715396) (lf 16040943843) (lf 16040943843)) (node (lf 5637570571) (lf 882806693846089776) (lf 5637570571) (lf 5637570571))))) (node (node (node (node (lf 1335429) (lf 1053944574500093963) (lf 972874282844225584) (lf 1335429)) (node (lf 102266259734690) (lf 8265123224305089069100) (lf 102266259734690) (lf 102266259734690)) (node (lf 43985633099844) (lf 1035940071327039564) (lf 43985633099844) (lf 43985633099844)) (node (lf 131407411994799) (lf 1103512764146368586) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 112711552835717) (lf 10469425180) (lf 8560262142076933308496) (lf 112711552835717)) (node (lf 34638307680295) (lf 1026940568519524404) (lf 34638307680295) (lf 34638307680295)) (node (lf 5704933395) (lf 9371999958209550696550) (lf 5704933395) (lf 5704933395)) (node (lf 141303956299993) (lf 6493920523659648335884) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3691241495) (lf 688180) (lf 3691241495) (lf 3691241495)) (node (lf 9445602264933595545776) (lf 1117012562409111606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69825498701915) (lf 1130534358286712852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 1044912086343991308) (lf 3227913) (lf 3227913))) (node (node (lf 12953313437) (lf 126458467762266) (lf 12953313437) (lf 12953313437)) (node (lf 57730333745223) (lf 9150503900445091135552) (lf 57730333745223) (lf 57730333745223)) (node (lf 135805726957799) (lf 1103512761730449446) (lf 135805726957799) (lf 135805726957799)) (node (lf 1105931) (lf 8560172040397571784730) (lf 1105931) (lf 1105931)))) (node (node (node (lf 4630618117) (lf 1026930675263766600) (lf 1071964475802632260) (lf 4630618117)) (node (lf 97318390243469) (lf 9372062976718496792620) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886822541) (lf 9371981929517390020684) (lf 130305886822541) (lf 130305886822541)) (node (lf 7382827056) (lf 7969624018563054534664) (lf 7382827056) (lf 7382827056))) (node (node (lf 1433735) (lf 1035913683047727132) (lf 1433735) (lf 1433735)) (node (lf 12819325083) (lf 1117021358502264884) (lf 12819325083) (lf 12819325083)) (node (lf 7986683975) (lf 1103486371437723656) (lf 7986683975) (lf 7986683975)) (node (lf 2056429) (lf 8781325796003048243212) (lf 2056429) (lf 2056429))) (node (node (lf 14564139145) (lf 15435874358) (lf 14564139145) (lf 14564139145)) (node (lf 1613893) (lf 7527136375461634375738) (lf 1613893) (lf 1613893)) (node (lf 15101305049) (lf 1130500273828397082) (lf 15101305049) (lf 15101305049)) (node (lf 3162391) (lf 7674728321559367811092) (lf 3162391) (lf 3162391))) (node (node (lf 1335331) (lf 136355146301546) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 8634085138372831739968) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 1130534360165761072) (lf 66527500755045) (lf 66527500755045)) (node (lf 12885426187) (lf 855785095276511268) (lf 12885426187) (lf 12885426187)))) (node (node (node (lf 73735) (lf 128649974677515) (lf 127555697705054) (lf 73735)) (node (lf 1958063) (lf 918839882200645684) (lf 1958063) (lf 1958063)) (node (lf 7449731143) (lf 1053967664244621396) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 8560081958509419560968) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 8486403079600620503068) (lf 14026940557) (lf 14026940557)) (node (lf 69823216672799) (lf 1008911876090232886) (lf 69823216672799) (lf 69823216672799)) (node (lf 66526963769429) (lf 1103512759717183496) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 8560036924712169029644) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 981871590655615122) (lf 123158187999296) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 125907840311491) (lf 8043699252721969889338) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 1130507971080994852) (lf 15369789603) (lf 15369789603)) (node (lf 3326247) (lf 7969786155846221561878) (lf 3326247) (lf 3326247))) (node (node (lf 29140078338053) (lf 94563637575724) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668906121) (lf 8633995070778330677320) (lf 128107668906121) (lf 128107668906121)) (node (lf 1117020816129425608) (lf 1130514569895690302) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 918828887084204043) (lf 909828290939273254) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 106507) (lf 1053965467167572064) (lf 936856480941473860) (lf 106507)) (node (lf 97318457409680) (lf 1117002666804314164) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085573325) (lf 9371981937213971415130) (lf 123709085573325) (lf 123709085573325)) (node (lf 991351) (lf 8560172030501967134728) (lf 991351) (lf 991351))) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (node (lf 1144019321196232862) (lf 1008918473160097846) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 50033282596890) (lf 1103496267310956556) (lf 50033282596890) (lf 50033282596890)) (node (lf 17249067201) (lf 855760901323079692) (lf 17249067201) (lf 17249067201))) (node (node (lf 14832345229) (lf 119860458373196) (lf 14832345229) (lf 14832345229)) (node (lf 113812943986883) (lf 9372062984415078187066) (lf 113812943986883) (lf 113812943986883)) (node (lf 9003074085041039229124) (lf 138001058676774) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195211) (lf 7969885235038023893014) (lf 3195211) (lf 3195211))) (node (node (lf 10847144912193109417990) (lf 8265042159511796252716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 8412724213885960978504) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906726117) (lf 1103496271203270726) (lf 15906726117) (lf 15906726117)) (node (lf 136347495333899) (lf 101166881685552) (lf 136347495333899) (lf 136347495333899))))) (node (node (node (node (lf 1597575) (lf 105558753935371) (lf 882809992917844030) (lf 1597575)) (node (lf 128655344124066) (lf 8486511174787770613804) (lf 128655344124066) (lf 128655344124066)) (node (lf 114912724082885) (lf 8265123241897275113548) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 1103509466014089296) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 918828891648401540) (lf 123155772080156) (lf 1071975465952723032) (lf 918828891648401540)) (node (lf 16711688377) (lf 1144034160575987764) (lf 16711688377) (lf 16711688377)) (node (lf 14698569923) (lf 1130480481410842632) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185273) (lf 7305577262904345001996) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1237141) (lf 15435874356) (lf 1237141) (lf 1237141)) (node (lf 5033746499) (lf 1117015860944044086) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701903) (lf 1130500273559961622) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178765) (lf 7305586274501646270484) (lf 3178765) (lf 3178765))) (node (node (lf 15101075615) (lf 125359358771296) (lf 15101075615) (lf 15101075615)) (node (lf 57729796874309) (lf 1026926274868314176) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608413863) (lf 1103489672657010736) (lf 128108608413863) (lf 128108608413863)) (node (lf 837755296490422283) (lf 7969930273233320935450) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 9463472261) (lf 1117002667811340360) (lf 108863999950918) (lf 9463472261)) (node (lf 3288719399) (lf 5637586996) (lf 3288719399) (lf 3288719399)) (node (lf 8707854109071898132620) (lf 1008926169741606996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 828744803935240200) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 7379535384781250838556) (lf 1695919) (lf 1695919)) (node (lf 12685107373) (lf 900822184887795766) (lf 12685107373) (lf 12685107373)) (node (lf 6375923735) (lf 1103490769484300296) (lf 6375923735) (lf 6375923735)) (node (lf 2105581) (lf 7305604284502109274124) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 105565599039546) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 8412580091001303466042) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1130512368456482842) (lf 17248821457) (lf 17248821457)) (node (lf 3162395) (lf 891794096388620308) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 864785690750517292) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 8634103152771341254720) (lf 114912455614601) (lf 114912455614601)) (node (lf 66527500755017) (lf 134703731900490) (lf 66527500755017) (lf 66527500755017)) (node (lf 14630469643) (lf 972878685588357156) (lf 14630469643) (lf 14630469643)))) (node (node (node (lf 1122439) (lf 139646433132555) (lf 7674728344649111994430) (lf 1122439)) (node (lf 1450033) (lf 1026926274868150324) (lf 1450033) (lf 1450033)) (node (lf 16040730831) (lf 1117021358502264916) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 936849886690279432) (lf 2056419) (lf 2056419))) (node (node (lf 1450129) (lf 9150503880653881835548) (lf 1450129) (lf 1450129)) (node (lf 106115691405487) (lf 1144019866924613686) (lf 106115691405487) (lf 106115691405487)) (node (lf 136904298930377) (lf 1130485979237498892) (lf 136904298930377) (lf 136904298930377)) (node (lf 69826371108926) (lf 792710506539778060) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 1286173) (lf 136352327729216) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 9371864826031473524794) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 1130514568150859812) (lf 15772442819) (lf 15772442819)) (node (lf 3162431) (lf 936849887629803542) (lf 3162431) (lf 3162431))) (node (node (lf 10773348923200854310916) (lf 1053936877918666796) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8560262138234951729288) (lf 1008916274136907848) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 61030076801099) (lf 1130531062570352702) (lf 61030076801099) (lf 61030076801099)) (node (lf 1026915279751708683) (lf 1044936279760633894) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 42334217707533) (lf 1117015860944044043) (lf 8781623064364780814404) (lf 42334217707533)) (node (lf 1466419) (lf 1008918473160097844) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 9150612004428334268512) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800631) (lf 891787499318853640) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 119858310889516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 532542) (lf 1117004865827602486) (lf 532542) (lf 532542)) (node (lf 1126020867820241050) (lf 1103509461450686476) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1157564758855778496) (lf 891789698342109196) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 4228112411) (lf 128656551526476) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 8265042170506912530496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 1103490771497566246) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244369) (lf 972859989193064470) (lf 3244369) (lf 3244369))) (node (node (lf 1035923583015338118) (lf 9150485875051465343020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129207314800843) (lf 9371954905720602493000) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 134703462727750) (lf 15906676909) (lf 15906676909)) (node (lf 109955995058183) (lf 7453340386469849055280) (lf 109955995058183) (lf 109955995058183)))))))
set_option maxRecDepth 524288 in
private def p31026 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c90752158c122cb2909c0bd017646c23adc7170eb5484605d86af0d664622038c05700e1483e0178068a41b1604315520ba3da35ba904c6271bc1481e3138d9882e300ac0168ce502e2341a902c05700620e9c03551a38d621abc8d1517fa1fe451e25f8dd4801b015c8bf87870eaa07c40068005228d45fe02b871b0e7a45fa894c459225145ce8b981f6a4071ac435686b316320b34561520181560b6c396878f0ec547fe8fc8cdea3fb1ac4357845108aa34a487f8d26a2ab367414c8d1ea2a3004405591510e09354e35786b322aa354a8f6c1c123d947ee05f848a8ed31e443b447738eca1dca8fcc6af0d6608bc10d51f784a2189a8fad13b015547ce024823323e307040f251ef81aa09ca8f6c6af0d6608b410e51eb80ae0314041806b23d31c5c39151e781d604628f2c4990a2a13ca8f1c5151901477605d91dca3c3092c10f51df8d5e1acc8e951dd815e09ea8edc0df04f54766032845d23af0c8c1be47258f0e1c928eac3bd0705072e33981caa2ef035411b9176a3a7071c129821e83fb09340fe51d1815644ae895806aa39f19cc34851cd877a121a8e5cd3b226634924a4c6af0d66252435689b923960b4c49c51cb8d5e1ac44cc86ad137219f429286dca3930a0c14851c780b61abc35991c5a31207c28e1c67d2383146c36e51bf8d5e1acc10e821b004202ec17851bd83124572899c18f226505c635886b301de05c40ad51bb850e0b4c15451b988be189a399c7330f2a1c52864d0c9194946de22f80c0a35b46b417b51a388aa11448d151b583220bda5b7c0d116dd46ce12e91b18d5a1abc31351af8d660bda8d6c0bd0c4d46ae141828ea33f1ac43578407233e10340158084a3531e443a851a78196031c64f47178f221c5a8d2c6b10d5e331487f8cc0a333016c8cc51a39b0a43fc6c051a1897e3642702c5870b2238128cfc6b10d5e43fc2038cf1084a37e28cec6af0d5a2f0c3058bc8a3371abc3568b310c162caa8ccc02d00d1465e6c285911be946563ca8720a3271ac43578d351a82164487f8d3ea323181c63d51778092026a8b9d1770ea144ee39387930e3d2dbe01f809a8ee31acc35786ad16e218245b7474d807e01040bc473188b644ea388c45308ae37d2386c77301561c4439847038e9a1d54381870d0e261dc48b9518f8e5602aa384c0ab0e4e1cac38187090e261dbc8b9d17300d946363c8876ea317016c02e8d80a31306dc10f513b8d621abc89d51878042087a8c2c255043d460e6d390ff1b45460687f8e00a2ff01a40018118a2fb010c871517b88b603028bad175015545e635786ad12ba18244b051778f221caa8bac72d21ea04623aec70d0eb945ce0038374a2e3033c0658cc88e6f1e4c39b516f80d245b6055912ba2561c4a8b5c25922d3018c0fe47458f1e1d128b3c25922cb1acc356818d05ed458e12a82f6a287450c3a65161a25a44a4717515f82fa04628aec16b2295456e3c9874ca2b31aec35b86b30d5e08ec12a9154a2af08ec8aac1c1043d454e20686b10d5e43fc21484251c1237c4711838922a638ba3b5c7930ed5454e224805d030202ac39387030efa145423951518f2a1ca28a7c18d229b1acc356824f06120bca8a5c6b30d6205628a4c6b30d5a0bda3a9c73b0f1e1d4a8a3c11900d2451639b91438f261c4a8a0c7950e6544fe20683eca27b1acc3578dcca277109420351398e1a1d5289bc75501561c3439751358d661ab417751338d661ac48974dcd84aa086a0f6d1331b99079e0f3801703d944ce35986ad22630c1c177512f81ea0572896c26d01561d64895c7930e4d44a635886af08aa1144893ce0921fe3862892c6b30d5a02d405b82f6a24702bc05882f6a24306fc0fe511f8d6e197c3278043008a15f288ec06506460e0288dc019004a07921e5c0450795446633d86da85e31acc358815c85df0bc405d82eea22f02f417941cb89b6171434741c98392072c33545bf8cea16fc34751158cfe1b72889c6ad0d0e1baa888c6b305760a2410c510f84aa085a886c253043112362fc850907f610e2241c48301661232885c6f30d49442626591078922129a882c01500460d8a881c2bb0382440612a8218846307041188216a1970cac86550ff88c20cac20550fda1fa3a0c1c98e7c8d571be435550fda1f23a1c1cb8e7a8ebf1e4c3af50fb85861b3a87cc3a907223a0287bc06506f943d63c7873a8b3b0194230837f0b2b16542ce866aa1e702e401341c58386071433550f180ca11841be50ef81e6128a876c6fb0d5543ae34486a8a1d3008c08850e78a2e14ca872c50d0885438e02f83d500e9438626f86aaa1bf19b435550dd8cda1a1c35350db84f6436605d81b4a1af1ab435786b316e9435602f80db00e9434e02f83cf00e9434606f831104f5433e343868b0ba143361288628a1971184201453f8a7e14e436750c9998a13b466850c3864a430a863c45d00ca0ecc191837e8797017c06e83cb00e9431602f845d077e0dfa861c41f08b6100a860c511058e1b3a85fc5110d9d42f61f484f08bd717ac85dc257043542e60e38216a16f0fa42f250b587d213da859c5a50409120623c8481018142c62d98690a15f19e434950ad8d26190c14750ab84ce18f2854c28705960a9a102c1c704a60812853c515214b126427850a384ce0892850c46d08e230b21d8c36f0761) (ReplayFast.packedGroup 6 0x1e4c38f86af0d62101c206813f054a02248cf8ce50b2248f2478c6b90d5a1adc35786b30886026491d86ad0d5e23c28c0c0571c1237c401891809adf357c8d891df1add080e0318202a363044c35786b30186032c06280cd043e0074060845b1b5647e467c4d6f8c560b243aa86570d5e1ac46af90ff0cbe16c4894818100f2015c35686b301561c9c3c9871f1ade1b5c10d821f004a102c204845b236248ee09f8b7596ea181c5b851d58056021a8d8c40d0442015c05587270f261c7c32b865f0b621ab4357808922a60264478c8f10c0e23b28a9ccf919ca33c41ca8591098135be03c86b10d5e1acc10d821f044200940e084091ade10348a9802f010e340a6afd1b1047a18ac2768e192252060403c805704aa477c1258dd71b0a369c36b80cb01561cb43c787631abe0b7414c923b23f9357e315912900f206048d8823d00ae13b41258da70196477c6c28e1904aa375c05f80b71abe13ac152923d0b02161c8cb91d51c2948f6055872b0f221d4416d81f7037a0a6c325523b8246370291cc0b304f546c627691b1019603146d391f919e9357e31584ed2472383470c824b0c62369a392c0570d5e1acc8ef821f1b0a007401281b70382091c6af80ab005e1c9c16d87930b021c948cb523989da383406691b18c5613b470c9129030201e402b86af0d66477c10f8d850382091c6af80ab005e1c9c3c9871300d118ae91282572362095c35686af0c56189a8a4c44700ae0c7c8a4523780ae45261ca83748c5718ac7088e1d246e376c0899148a46f18ac2328e01072a111c066807902fe48ca91ac5810c4548ce02b86af0d66477c10f8d91038209148958d688c57095c3154ce9819603146744709819611542c48708a4630e3c260462b8d5a1abc313862b09da044c35686b308c60bdc6eb462b8d5a1abc8dc862aa44f1abc359821f003a1aec35b86af0d66086c10f80c10382489a315c4ed030201e491286af0d66383422591df043e48440db862aa363117c8d8522f803e0302916c25d05ed48ae2318626a4530974313522781ae08ea912c6b30d5e095c10f80250d62118c205462b80ae1ab43578df51c1a361423280cd08960914315858105b5488e12b80c0a423015c35786b31c1a477c12b80cd2421488622f921f8d5a4876357921b84ae189a908c21f072a36140e082451abe44ae055802f2255482629d848aa40338bc25f8d30a3ff34946ed51fd9a5a13b469451e79c5e13b489351c7870e0df28e2c7910e0d449e35886af224d468e35886af1baa376c87f84ed1bad45568aa8d25897e34928cec40d08e546061c7806ca2ff02bc05d8276a2cb12fc6944113a3be044a8b0c2a50c9545560c68ddaa26f1c5c3bf51359a3e12fc6d847098736130602b8708897b03ac27685df028a0a9426084bd0c952af687f8e108e231c44704844f1c311d8639380aa8eab1d5412382491af11d566cc82451bc11cbe8c08e108e4b1c4c90f42fb843e06dc0f941138316044c0c4817b0176015c35786b31a3234746968079242247f410f8025242634c412382fb05b6032c06291ff1a3d0bee05e80b50b0216441c28d2685b744dc0f94113a3460bec08982990e5e1d5414c87250532091405d80570d5e1acc8e2817b0d621d443c8876105b6146c2928b3b033e2c3a392c6b31b8e36c41888b3b0e4a2af23aad1a305f6044c14c872f00ae032c90987551c5e01e4122817b017a02ec35886af0d66087c10d80250442102c89684531c211d5602b82450532032c909872f00f205ec05d87550dae116490047558d5e1acc8b291608e5f09140c4817b017a02ec35686af1a8e471c3a887910ec20b6c36b86271a99044e0c491351a76468c08980bb243a0bec8f38db922fe1cbc9098de08e5f062469d80792422044c0bd80bb00ae091c22c919d22aa48240f987550f0e1cbc05580c523f233b2904c6b10d5e16446ea90ff1bae13b44aa519d848e015c06580ab0e561e443a881f30c0e16048ce517f831234ec03c817b0176015c35786b306224554065823f2426378422c912d22cb088410d51358176459217dc1890176486c17d91651a750bee05d921b243a0be48d180bd0d5a1abc89a9209242203ac03c817b017a02ec05a80570d621ab435782fb1bb2033422580ab0e4e1ca439587930f2a1e4438987050e821ddc3a881f30b0218ac6f085911baa43fc6eb84ed0286057c8bf8319000e487e1bf838700d945fe057805700220fb4014802b081a027467642fba422015c90f81f30eaa1e1c8bf8dd708a20bea8bfc6b10d5e45fa90fc0bd017602d435686af0b0218ac6f085870b22377c8ea8dd485f701e40bd80570e5e02ac06582faa3cf48440bd8057243e07c43aa87870e7a479a90fc0bd01761ab43579209848e482290ed1651bb5486e8d1829924351c9603c82450176015c35786b3027e087c10d91f9036e088467e81f1018a00ac04187250ea9486e35686b3127a481e1668926a347062405d86b10d5e34d48b28d791b22468c90184ed1b0a43fc25f8d80a4071ac435686b324060b2c1678b68a34702ec05e86ad0d5e468c9034b3b8d621ab43598ad517620b4c59d5219862235da8d1cd91017645946bc86d70492468c0c48d3500f205ec05e80570d621ab435786b3043e086c0128221081636142768bb11aee0c446b980cb2259485e1918362a41f)) (q (ReplayFast.packedGroup 6 0x162e04486b10cbe195c35686af0b6246448d9858a8edb05fc1be807900ae1db43aa80ab0e4e1e4c3898b67247a11748f6920f1ac52d9e04486b10cbe195c356836d0b622d9c6c88d891b32363636b8c7709620dbc2c28d8d17ea0f446ca4b6782fe01e402b80ab0e561e443a880bf01121ac435686af0d66386c2c88b6718ee0b4c8c481f89c3705fc03c80570b1602aa3b6c0bf02fe0df403c805708c6117c2328e0d1c3a36246fc831f048a02ac39587910ede1db425f83751a560e640928e1a8edb1ab43579234897b1e543bb413d827a0fb21bec08900f2015c35886af0eda12f4392837d1bb637540c0806521fe375c6b7875501561c9c39487930f2a1c4c3bb91a30632471c09e47258d621abc22584470e5d0df625e876d011235bc3aa91910d5e1ac487f807902fe015c055872506fa1cb43c787850e521e543bb817f011201e4920858a86fb0e1c032831906f91c9691f86af0d6243fc396878f0f0a1ca43ca877702fe022403c858b233e1b5c294824b0e4a11bc1f651918d62197c32b86ad0d5e380470485b10dae464463b4ced80ae02ac39387930e2601b400282da897b1db4044807900ae1ac435780bf088a12f46ed8dd5030243fc2328dd70eaa02ac39387290f261e5438f87772346001c35786b3037a086c67682210822021a25ec4450eda022403c80570d621abc0bf92110eaa02ac394872d0f2a1e3c3bb8785247a43fc919858b097a490623486b90d621ab435b919f0dae14a42358c29037a10fa8cfce1107da06f42088cfc897b1db402b80892422111403c817f0eaa02ac91e87290f2a1d04396878f0f0a1abc35890ff097a48cc1c3872b0f221d4405c8319001e0e042c081f2897b05fc22280790d621ab43578d911b0a366436b8c7b0a5214b425e919ea4671abc35880890d5a162c91986d718f62fd41bd860718ed48ce0bf8445017e01e4919523f8e4e1e4c389813ca47b022435886ad1c02382491dc6d7133948460bf8445017e01e435786b308c611946fa8d81048a02ac39387290f261e5438f877724220fb400381bd043633c41108086a42310440de8cf0827b015c09e476d81121ac432f86570d5a1abc1b6876d1ade16c490892319af246cc27552118eda35bc3aa844900f2044c02b86b10d5e05fc05580df2422102c00f922f84960302908c72b0f221dbc39487950eee195c1b6865f0b6211240448079242248dc2c591970b220fb42088ce5837a3392908c6b10d5a0c7c1b88e111c32345e36b8c768edb0db404486b10cbe195c35686af1a2e35e43b691f989d647de2d891b38b2246c663b860918e91db605f8449011201e435686af08c6375c18f876d246a45223b6c76d0f2a1ddc8d1c3ed082246760de8cec9a2f0e54224807900ae05fc8ce875501561c9c39587930f221c4c3b791a3023e01ac003802d246e345c2c88d06a34701e40bf80bf0d5e1acc9009233043e12fc0db82971a3946760bf844900f2015c8ce80ab048a364425f84b1233f34740928d8ca33b118c05f84490d5a1abc39587910ede0a6c91a9236853705fc03c831f0535458e8d984eaa2a71ac4357840aa24b449406050d78c6236725adc243048e35ca5acc6b90d6e01f4208843f0d5a1abc3598b5b16be18345ac4e2d80c609340604cf9837a33e26f5c1bd1a0537861d084729adf1ab435791f68c571ab4357862a8ec702cc05f82768c57096c313429780ae0a5a2c5c7270f261c4c907920a89830a6400643e787ce37d422392211bf10f9e22784492442383217dc241048a35ca16ec0570d5e1acc6c0825705f50a6e9109210852f164416d413d800e01aa044c62b011238bc35786b1027a43fc700845700f2477c6c882470b220a6c0dd8ddb02fe0a5a14dc089027a032c8d8824b1b610a5e14b86af0d6243fc2608e00852f1abc35890ff1c020e3c1ca8deb2186387209ec089027a032c0628db119fa06f612591f8827b0224708813d1bb606ee08986ad0d66458a09ed1df011236443158e2f08a601e40bf8057049202ac396878f0ec613bc09e8db10c6218bc70e8e2d07ce02c405f81bb1c020ef4243840d037a162c16e90d705360a5c2c7c5df0c95162e22980ab0e521e543bb86090c160fbc00782da837b01e40bf8249054a48f42c7858b0c9506ee229807902fe0924055872b0f221d442c882db03ee06ec0de8d5f8d0a192a1f3c11300ae1abc359821f244e06dc22e82db0b22380209ec7290f2a1c1439387930e3e022403c80570d5e1acc12591f90436087c67e8221036e00ac8ea808307ce04f40084b75872a1ac43579237063214548ce840891e31ac4357845b01c623ae917840a8113477c315808909d6357c894818100f21ac435788eb017e08f412a824b0816468c6bc8d9d064a164406592311ba123ae315808909d6357c08986ad0d6646c447587550486091c1798d73060a35da475c6b10d5e1acc10f802508121034205845b0436088432b90ff0cbe16c4894818100f2015c05587270f261c7c8ea91530852026447886af0c12182c3b8813f11d513ae0f68de08113477c6af86b10d5e35bc05f840b004a08f4359824b043a022406580cd19d21cc46d54089844218ac32b86af0d62357c87f865f0b62102c192840709d644a40c0807900ae1ab435980ab0e4e1e4c38991810dae23c4234873116ea01e402b80ab0e4e) (ReplayFast.packedGroup 6 0x1e4c3c8877d0ede2dd2050c00302261ac4359825116ce1abc35682510c4e1e14001872501421db2392c46504a21c92050d1df0006118c437825102261ac435786b30e1a000c38484450f0a14a412886ad0d5e34d412280a096cf34ec0ae801b1676000c8e58465228e376a5adc15d00362cee06f80c090df3504708913322c921963b587128f0b117c6b747778006044c35886af0d661c3469d476d9a862d9c397d133097e34aa392c00302261ac435786b31a7e1c368c3815c8e13060c0c38d2d2266351a1bec6ad0d5e028691a808980ae01ec38691488007044c04480030186032c06680a106fa36ac392825d08be44921bed14f0143022400180cb01421ac4356837d1b3a36dc91d8db086fb000c062919d23be000c0628ce5019a02846f5811301121ac4356837d0e124644032923b1c351c26358865f0cae1ab41b685910b62219463b86d71c350df604480030196031406680a106fa197c32b845d0b6248f42c886b10d5a1abc8d840a18e12117c6b780030196044c06680a08e13000c294c0cd018a032c1beccf91b550b769018b3a8007000c16e91291c5e115c22986b10d5e1cba16ec0030537111490f40a19b56095c91340038112000c05081ed0d621ab4357899d0c122662050c6ad0006097408991ae8007477c001406d80ae01a2001c70901422af403c805705ba1d5405587270f261c4c1be808902261ac435780031bb237545b48d7900ca43fc9138dd701620a6c8638dd1006201b214dc0ab0e521e543bb865f0cae16042d482db077a21ba001c70901422af403c805705ba1d54055872d0f1e1e141be80890226000c6cc8d811b1211742948d9080071c2455e807900ae0b743aa829b01121ac4356876d0eb202dc05f85810006182c4ce4003853601e402b80ab0e4e1e4c38991271c12000c036c06d070e0e0a3acc0ab0e4e1e4c3ac86af0d660b6c0db9203043a0884136476da1ae0a6a384c65705ba197c1b685b101121ac435686af2462022405082dd16b6195c32f836d0b621ac435687091b3236346c8470981120df405082dd16b62af43aa81131a06489c05886570cbe0db42d880890d621ab435791b3011202845ad836d00f2015c05587290f2a1ddc39387930e260a6c35891811c5e430c3848e191c660c7c1e4876c9a070b7455e875522560a6a5adc6570cbe0db42d886b10d5a1abc6c491b31c4521be243800f227d0b7691082dc8edb0fb43a0c40d090d0b7614d80a10d5e1acc6c48dd9048a095c10d817f1b4d0a6e050837d0112044c6d5829b05ba1c963928da308ba09549134725a2ce35cc4378db685bb0a6c16480a106fa36ac302845f22c50a6e050837d1b5601e402b8d9d02fe0a6c6db824901561cb43c7878505ba368c8ef845d1b3a36dc0bf8089022636c4294c6d70a52489c29580b10d621ab43578c7b08ba197c32b848b0c0e0ef42d48c7685bb0df414d808923be1db214dc37d014248846d540a18e4a028209ec6b10d5e460a050c1bb23be2af416e813d1aa604f431882dd0eaa01e402b80ab0e4e1e4c389829b027a2d6c032914d224e000c03683870742475c6f8400380f2015c05587290f2a1ddc3a080890052001c001802b07da050c6ab8d03081a057c11080a0a29b477c55e82dd027a1d546a9912b817e435e35786b30436369e1108d5780f2015c044920322592d6e3188e08827b0df416e829b0d621abc6ce8da31b6e43fc6d38db102fe01e402b824901561cb43c787850e521e543bb87270f261c4c04486d70a5211c4237813c85bb044c35686b3245a477c356829b243a01e402b86ad0d5e02fc2328abd1b02375412280ab0e561e443a8923505b90a6e1be80890d62197c32b86ad0d5e0db414d8b5b22ce07b42d88631236635ca5add1df06fa0a6c03c80570eaa2d6c055817f21ae13aa5adc3950e4e1e4c38980708edb0db432b865f0b621ac43568d9d1ae636dc6d8862b8dae164463b429b96b61ab4357922916b618ac55e837d0eda0a6c17d823f1af10a6e5ad807900ae1ab435780ab244a095c906829a8edb0df46ce922504ae1db25add1df16b5354e31884ea96b70df46ab8b5b02fe13ac318912b1b392d6e1be8d571aa61d545ad81ec9aa71adc35d837d0d5e02fc35984691aae086c10f81c1047600941b6807900ae02ac39387930e26354c233836d0d621abc20484290c6246026a9cd731aa636dc0dc82969aaf02fc08986ad0d66355c17b8abc9aaf02fc08986ad0d660bdc6ab512b82261ab405f91ae9aaf118c05f839506fa01e402b86af0d66087c0e0876d1af236746ab823f22551db61be807900ae1ab435782fb0eda02aa1bed1df06f91c96224872496d3376422e8dd4897b02ac25e872896cf117c70e4b658d621ab43598b690a362d9255ec17f0302376a3b6d23505371cac3c8876f229248dc14d8dd68b1745cc055437d86fa044c8a6437d86fa162c6ec80e30112044c3b68d6f157a3754032922e957b13ac6bc886f8d62197c32b86ad0d5e0db48fb476d86fa162c6ec8d7901121ac432f86570d5a1abc22e845f23f237522c5c0890b161ac4357876d225238bc22b8453157a46423b6c4451add162e1be808902261ac4356876d1ade162c6c88d891b321b5c071886f245d162e0bf807900ae1db46b7875501562d9c2c54e1b9c3a358e071922e96cf019408980df245d))) (q (q (ReplayFast.packedGroup 6 0x1caa39ac0db003a005c1e280748e63036c1bd80748e571ac47118deb23ce104457a47258006114c662464f81c614a622e80c088a7000c66c8453195a016c29444818d6e1ae421f86ad053234ac66f8d2708222d642c882d3186d119e0de86ad0d5e0f4c2408ce508ce36221e9c6b10d5e0f4c58944818d5a1abc2c88df919e2119e2088afd0c1a2c021e9cb2b07d22bea152c0791a62388c6f5920b1c1203ac39240ed8cae0f9c089865f0b621ab40768d851a5238648cb877d1c2103b635986af0496087c00e8113052e036c32b865f0b62030423380a107ce005c32786b10d5a1ad431581f700ea12041e980ed0d460a941698c7b18ee31f462486750a961c36248864a8c57195c32f85b10d6218ac6cc8d811b2236542768585162518ae358862b162638149008e088c571ab435786b309da13bc7178e0516562b2459685df054a1b5432543e78d661abc125858b043d0a5e32b865f0b62000c35886ad195a336466090c90c563342089c6b30d5e092c10f8d6f08ca044c6a38d3f0b1612fc68c41139ade119435986af0496087c0898ddb1baa162c692411380f20a5c3c286af04961acc10d8221043e06f48f6918b07ce1c342c5872b022634a2395c6571ade02cc8c580790d6e1ae40de8785087e1acc357824b043e06dc00e8017043608848f686bb0d62197c356871101d61c9c276862300ea16b43958129079e0a640bc8d071afa33946c48161082a2372395c6b10d5a2c6425f84b50a3637f42708b0e8e4f38747008d6919fa1c9618f8035082203240438011238a1c8a388c6b70d7210fc35886ad0d6647f46958cdf08222d5c61482d315e91c3600185291989162e010801d023914a60018cad199232a464f8245006a1044064837da3ea021a14bcabd0e1234ea0fbc4ed23fa0a646c841bb997204c46dc417191620b3c45e413d8dae2c62089c7711be903b635886b315862d946c882991a5902861ea85d5223e01d2044c25104f501a63c78734800706ec00181130d621abc359808900d234ec6ce913302ba008c0768dd721fe102c6ea846308b6028427540ed80d203b48ef8d7881db000c03491cb01da06146ed40ed811201a46ce80031a761ac4359811302ba03bc686837d23321c4c3c98727047e01ec02b80ab08a2376a034d1df00d1028631880ec80d3000c384808905f61abc358806921fe0f9400180a1027a34fc6c080cb22661c32050c08900d21abc35881130d6602840ae802310de102a076cd2b097e3872050c2fb244a0f9400180571a9a34dc69a919308ae032c0509153064a34f41c78ced0e06002c0f940a18006353422b83e5232634d435786b121fe195c32f85b108b61cc46a1872510cd01a68ef80030e12022405082970eaa03b41be91330a5202843aa8089052e03b4034845108a638ba034d1bf00f61ac4359811302ba03941be913300ae02ac393872b0f261e44389873919f2162c0fb817100d107de03d805701561cac3c887510e4e1e4c38f8221129244b4303920305b607dc1f4800503720a640438d1b0466337a2c5c0571a3e2d9c6b940ed8006353469b8d411a7e34d403d84530e12032c001894900ae02ac39387930e2603b468c82990c0e162a076c0cb00061c4407691991a091c46032800300ae483c0348d33005200c40e08027064634f214bd1df00061c24050876d22660a5c05080890eaa1db4899877706fa0db43889135237e08843b7477780f62d6a3b8c4bf1c211dbe1b686570cbe16c402b88f1225a16443b882cb0b151db61b686570cbe16c40018d4d1a6a164400186ad1a8e1b5c4da47318006015c35786b3017e087c0db870905b50286050921e8e1b130469345299b0a1304694437d822645746744297a3423472050c08902261ac435786b3017e1c34001870908be14a42328445017e34dc6a08d431a7e09041be40898112092c3bb4089a3be0a5c00181130d621abc3598089014243fc2058d3f00460572050c0a10eaa0a5c089876d0006252402b8d4d1a6a350403d845323da06f46998ce10e1206e4062860705b5022632b80a10cbe0db42d88755052e000c08980570d621ab4357870901120f94205802306320c941788d3d1a9a351c8c9838f08ae1b5c1ba888d0ede1e4439580ab018a14a43988ce08113028414b811301121db44454b5ba2ca3842478d1332401222e32b865f06da16c400181130d5a350c6a68d351a8e038c36b85910496222c06040898142000c3848755052e044c044876d84961db2044c0cd06da1c440018d4d1a6a35042c880888edb1ac43598b5a852f477c001876d017e044c35886af0d660a5c386872f9a86117469f42978eda02fc0018113052e23c46a1872f1c390a5e001870901421d5405f81130d621abc359870d088a02fc00186af0d66353469a8d4100f606f410f8ce1036e031414b476da3be000c3b6870901421d5405f81130d621abc359870d16e933e602b8d3116ce36625bac0cd088a02fc00180570d621abc3598d3f21fe35048f681bd043601ec6998ce1044202ac01784112276021a3b6c0a110de1db25b3c299023121be35980bf0d5e1ac4089870c8efb1b5c14c8b2c8edb477c0018d4d06da1ac432f86570d5a16c469a85911a8e345c392c0031a9a34d42c8836d0cae197c2d88249019a11a422280570d5a1c242338d470dae223405587270e56) (ReplayFast.packedGroup 6 0x8e611c83ea99e30b840604ceb86520d9a674c5590b59339614182a699c302c405782ec99bf03748714cd99df216247844cd5805601b2668c02503d5333622e90f6999316641c24c9f8aea327a1f5c0d307d5331619190f6998312940854cbd82be0442654cca905d901a6034870a99730c8c1c24cb585460502658c71700d532b6232832306fd32a612e86e8994b0c6c1ba4ca388ba0e12650c4650181327e19183b706cd2dd62fc86ce96d31c5c0384b6781ae10c404f4b6586460d9a194c329064e19aa5adc1810ec12d6634f82a096af097437282f495871bcc86e494985020a3a478c71700d92376249833f094d22f635085d887d7122c1f5848691630064874437d80ee0df216dc05b05b51c0e02e87028b3b0cac2ce488d819a3782445c07723d521be2d990fc8f2b1acc881479381be436a327c0650c9d1e4622492368f1f01dc8ea478d875643e23c5c66d21c101be02b806e80d7015c035414180f205020f8c05b03e1021e03b8086828701e40a1414580f205121bac05d06e9020e03b808287df01ec1f741f580b607d20fcc05b03f107ce02d81f28233016408c43ed80f60fb2042c07701091e26237841687e301ec1f847078f221c1a3c3c7910f111d863c987608e031e4c38047818f261e323bac7930ee91d963b287808f071e1c3c5474b8f0e1d2a3b3c78f0f051c163ca87048e931e543b3470f8f2a1d22008c70f00211c2e38580108e0f1c1c00847058e0a0042380c7010021219e075805922bd07f603181fc8efb19b488546ab8cda1aaa3bdc66d21d51dde33690ec8af319bc2bc477180c642ca100c063040107fe03181fe8de31ab437846ef8d5a1bba375c6ad0dd50aee35982ba8dd31ab437446ed8d5a1bb2351c66d0d4513fe35884fe8a031ac428045038d62140a27ec6b109f90dfe032837e823b018408e45778cde15da2bfc66f0afd15ee337857a8afb19bc2be45f58d5e17d203ac05f00e91a9633686a48d5319b435446a78cda1a9a282c6b10a090e060328380870701941c1429b87ca0a6a3b7c00323491db619590f08eb3010c86a475181ba45f2102c06304091cfe0018cd88e77000c66847398006333239ac00319911cc60018cc48e5f000c660472d800632f2395c00319611ca60018cac8e4f000c65447258006328a390c003193d1c460018ca48e13000c66a462b8dea1b3a277c5fd0d9d1206218848688cf032c8cc43eb886614fa1e9c60108710036065800c870b01941c242fb81c2121a16ec6c10d9a0c5a006c18300190a6e8a780a0852f1d943bd40ab8f261cfa050c4811b8202842408db88143477c050813b226612044a486b507a61aec18b82dd07d6119c35886b303120574072915d00f60a5c14d82fb02661c2469181190e761e3c39680ab09de031c67544ef9b6212d46d744eb80ee031c1118035010512061e980a1000604c46628cb908cf01ec0c4914b02d2057c8ae9133000632c465191a7193e32841208059030600cc23380830e421e5439480ab08a23342233c221237d114e06a827a87cf008c1b443d381421ac4359818902ba008435786b323c10a6e14d8d22854b000c65a429b853235da14bc05900b634720fbc063224106ee0df825b22d106de0c580c08143477c0504113837e07aa050c0a11a72000c0988ca481430284089413d80be010c03a40ed89de192a050c0a100060a5a050c0a1000606ec0fb8cd081431ad405086bb062e03b40988123027905fe35d86b70d5e1acc8ab821a81db000c90982970d6e1aec05086af04ae1acc10d821f038208ec069801d05f605fc03c829b0182117c232918b036e03b412b86af00061ab465690c922e248d43ac4297998a04c46e040ed81da13b40fbc1311b8d06de0018cb1036e36c20dec72d015506ee27682dc836f13b4076c1310d761ad418b82dc8143000c07680a1194a351c0c581331a3212d46a240a18142044e00181ba8143028407680bb0006197c32b86af0d6606dc0898cc51c32087c01287350b523854862872a8227195c08981b7014203b40bd80bb0cbe1abc35991ed037a086c10f8221004a07dc09e87350b52431209ec0030d621ab46568ca319b243246688299027907de1b680790cbe195c22987350b520f4a0dbd21301d9028607680a11baa062c8aa40a18cae03b405e8d6f0cbe16c435686af054a195c08981b701da02f46b7865f0b6202bc05a8297014218ac0fb819b05b906de32b80ed017a35bc32f85b10d5a1abc0db82a59b0a38648cb818b1a520a6490a8b2a836f195c08980ed017a35bc32f85b1231601e405d86b90d6e1abc35991ed037a086c10f843f0e2208840db80eb054a1c9c23384ed0902486416e4113831603b600186b90d5a1adc35786b3037a092c10f8017003a044c0768d3b1a82329469a8d4d19c2036c06083e706da193c39a87310e5e351c21f8d4b08221b5c2c38c3687cf03b40898d4d1a6a34ec32f86570d5a16c469f859107ce346414c8b2d0dae351a076c1130d661abc125821f003a000c0768cb909d6036c060872506da1cd45b4862d1bbd1c960768dd507ce47fa076c07902261acc357824b043e007400b821b044206f48f6817f01da0db4327872501b60f9c06087310e6a0f4c70a8e190e5718b470643d38d6e1ae421f87110e560f4c14c8d890c5a36521e9c3d30c0e466a395cd990532)) (q (ReplayFast.packedGroup 6 0x133c2388387017202b4032926c8b5f3cec9348471070e02e405680650b5e49ac1d7812f24db122c843526b899e0194097908e8b5f0e641cd8f3b24d211c41c380b9015a04bc24590968b5716bc32c85aa9e7711c41c380b9015a0194935848b1e7549ae23883990a5d49a62388387017202b4934848b1e5549a60968471070e02e405684cf09164122931c38f206149262ba924891e323c439147978f2e1d82926c3fb0be9454630080990885422618f83ec9eff07642b74d4b8f8a39721b9c00f000a352a08ac11506e63df623887c08efb1a1c3be437386e613943dc4e4b806201ac1a68d538e921c523e2c395074240b23e1c5ff0d9d0dce931811500ca017c744908d072a11a4032805f0f720f841ed85cf0b9a16cc19b87c30f8a0dc62a2856883df0c6c6a9411780ca018c02f83910756392a08ad089053e49340329263211a018c7f580611efe425493080b7016a01543cb87b1022e045414c8f7d20d20bd434386f30d46494c2e683c9202e1f1483d823f019607bc1b98371006245427bed24d1ef9499e68e9016a4cb1d241a552638f8213243de526180ca018402f8e891c8a12e473f5089a49a49827bec06100ca02e4056848b212a3df425c9088a4c34144032903f00c2497e25c8f62a4bb40fc2c89058a4b719fc36c4d39817202dc03280630d1216b469c85aea4b30b2488a52578c161b6292ac2cf2229494e05b80ad04f509ce1168272a4a3142c367524d898e4932927c06500c6492a926c52f0f81492e2a885aca493004c00e81eaa48f02e4056848aa48b005c8b452438be217cc2d347038e0607ca920c2bf057548fe0dc824703e532c61ba80a903e51dfe2398cb10efd48f6232837ea47718542ac85a6a46f0c9420141c9839245a285fc2c1217d48d62768144a4670ccc3355231809e0da207cc0f9023948b60688074a44f1acc15e86cea4431a2c37450fb8dfa43ea651c3df19460f8a90fc647052548761a292198a8e15a290ac6410951484e2b5863f0d2148460c690eca41b480432285e08ce719cc347520b883a15bc111863ca38b15448e252058d821afc1fa843ea407151c2f052018a2e13c28ffc6070a9617828fec35506ba009a1f3c01507cd47e616782fea3ef0c5c12f8636a3eb39247e9838f1fa947b63028636a3d707448d551e78d12475e37d86a49a4b349403551d59ea23f3c14c8feca397138c35351c78d0e1bb28e2c5cb0aed46d6341854b0c9546ce33891b185921baa8d7c28705a60a9a8d3c46d0c6946962a2864aa3471ba430284710c694686237852ea33f1394353519d898e14c28cdc5070a01466608084aaa32f0d1c253519383b246aa8c8c511087d462626b91878cee1a4a8c1c107052146061408290a2fb04040bc51738a8e15aa8b8c5b30af135be2278d6ea2cf145c2795165805601ac8f4878ea28b48148a28118a2c7012c04f515f931225d41a08964a2bb1af435a9157839a073c3355155837e07fa8a7ce05058e02728a6c0af09111c0602d81b90e01346e1918d1aa29701ec2288760a28f09140c3918ea27f037c89dc18d018144d61888274a26740cc1d09048a25711941c15129849609da893c24b201144967f8902122430634127830905d9447e24984f28adb151c2b6510b8822103c74e510384ce0bf2008c297002143f607080d31d4543e627683eca1e305f40758140810747a40414cc180763302876c25501811cce1d284a500d61ccc08550eb81f60572874c323009610dc04f85ff06d1438e2ba81eaa1c3014401350dd8dea1ba286dc4570b0a0dd286bc18f21a703d408e436b88c20daa864c191056e095417650c5856e443a859c63f0db109f606a809e84eb09f405882749e13248c2e0891c9c67103c2974e2f89c61aaa711c491099212a270ec5450ad5386e37d86ce9c33182436d4e1584aa0bd2708c0d70911383637d8e09853e1a9a1b5c32b06fd0d861b0801906d5381606b809e9c030b341554dfd80ee36ba6fcc14f02f137d630485e49be3154c2fa4deb8a120fec27e4de18a16377e0a784fe9bb7155c0134dd98a2e13d26ebc07900f636326eac6490559374633986929b8f09541794dc18aae15540134db98cb613f26dbc6590af936c603d85e483530afc3674199835206640604daf84ce089a0b3c10702cd36ae26686929b4f0b2417f4da385060ab26cec1c10431365603d80771b29366603d8d909b2b11bc20c416580f201dc0b24d918a8e179a6c6c49309ed362612a82b72369361606980c09b0300540f24d7d8a12140a6bcc323076a43da6b9c04b013935be18f839b1a9535a633781ea9aaf15642fa4d5380620e3c6a5c3751a8f21940354d459a8a402c1d290049a8b0e3c1cc90089a8700fc04e4d3d831e03d40aa4d3b8c02110269cc5590c4d34de06d8d33808a434a698c18305320462696c0c9006e10540434d2b82aa056407e84fc9a5302fc2434d278e2601aa45ec3d11179168e07182768b4300bc035432f8b42168c335432d865e0cb43354d25a28607ca3a9c75302310c560bb8d25061f0c5418786ce9a4b05d429f827b04fa02fc04c84889a4711741bf4d1f892613c268ec0e304f533e606f8cf89a370edc1bf4d1980560e8420a806b1a2f47a40424d0d8c321ba2683c5530aed341612882729a07094413b41b780c206da67ec309049e476a67cc30904f5) (q (ReplayFast.packedGroup 6 0xfb22d7c599247914f60e3910c898703f427d815c890b064486944818bf2157c1fc85f488cf224c45081d9112910de0c982f483d3188405f8622825f012c04d406d899a134442940558502192a001c06d00060154097806100c612041cc8f4f07363e041c78f7324923d2c0dc838700be1c941ca8f7b03d23d5c11f8467086e1c4a240c06100be390c2588e44886f456c1b781f287d705ac04e430d8926129a001c00300db04d40364231855e08c2158c1e50af902163de879b020e1eb2001c05507d60e641ca8003097e4252001c437070e01541f58399071e49d4097800301ce01b429c8485010a0ac47d5830d090112161f58055071e0e6425f907a890312fc02a839b072a04bc0168399016e018c84e8feb1e26424c9338077063e119c389870124923f3221bc055097e49b402a83eb07320e6c261868e87d7015425c805500be12fc744406d80aa018402f806d1c7e12fc036805f1cc50ac605c80ad090107a67d5926b017202dc0568d1d090e122c13b842d21f501b602a839500c201b47af84bf209501b602a8399070e02e4056806100da48247b0406d870e01541cc80b9015a482402a84bf20a101561c380b9015a0194720806d03d201543e282b080ab07a4720806500da0e1c05c80ad00aa41041d682b1a41240ea02ac1e900ca01b472083870026007478f903b019a0154389920f21c63eea02ac06d1c8204bc03080651eba039c1c381e91e3e40ec06683eb207e06142258437059214f429b8dbd00be1cbc0568013015601547f8912506120a8c94286cf05620b0415f8f8f013643c40b08ee880ab01940318fd500aa08fc3cb443780c201947ae80631faa0154810824505321e648ba43eb80ca01b41c381e91e3e3df481d41e980c201940368f5d207a12d481f406d80ca0184929813500da05d68058f55022f12d4806406d826a0e1c2d7926b025e3904016806500be1cbc056801f002601b40f483eb022e119c38a870f24923d0c0dc8e3d086a10dc1b3856303be088404d81750d9e0c4e1898b5883d3019402f872f070e02e4056801324fe3cfc9418485229e14fa036c1e901960e1c032806300aa01b479f80850e6e0ebc7f39085047e119c3898e3b21211cde065806500c601547f29083047e119c3898e3b2119021600f8013083e0d8a036c1e9019600b41c3806500da045c23387130e2a1cdc8ca870f24923d0c0428efb07563bf2042c1b9003e004c0428223081a077c2b1836480db02e40568487083e1034065802d00da1c4c38a8737232a4924478823f1d660216032801d010a021c0b08f29044234c48628f829d67019402a8eff1df238ee0c2914a83d3032c016806500be1cbc1c38061002600747bb83ab075e3dd40368f790e2a46541f58eb31c7610340438221044607a47a443eba4d602e4056801307d610c48a74d3180ca01847a48fc701ce34c22d7ce4100ca04bc2d781352501351613383008b5f0e1c05c80b7015a00742d784870c0217e410c45af8b5e14e4032805f0e5e3dbc1868d449edf04d49304d45a4a6019402f872f070e02dc05a806300c2015409a8d45019649847b78f771fca039c233823f0e261cdc0558d3120c6491c29f82b1211a3e640c080790ec2148c17682a302893dbe1d2806500c23dbc25a906ea50f4a1c1d083a721154a1e83583ad20e14a1605b80ad003e004c13c86010bfe0d92941c38700ca3cfc7d59276a5034a041d583a520d54a0683683a1210d494e1889252a4ff3cfc2189276a4d305d43674e7f874e378a720c05f00ca018472092691cfd042e019816102150ac605a801b02da0ac40aa526980be019409a8e5c9cff39fc25a8e7c9e7b0e4c9344f298446021a71cc5510aed07a62ba81e8825f38e409a812e9e43182c2c94e399c720e1c0978f1f817202b49044e39825e38e40968f2a9c733c7c02f812f072a38e278fc12f00ca04b47944e39825a38e237ec6fd1cba0e9481646fd87320e2c72d412f80c21bf493f8f1f073204bc0958f20825f04bc25f8f1fa4fe01940308f3d02563c7a79ec12f24fe12d4032812b1e7949fe37e8065025e018493f903d097e3d8293fc065025e01841cc84b51eb91bf6097806500be1bf473e8061097e390a37ec6fd025d49f61cb83a31cdd1bf6032806100be12c425a8e40861b1bf418686cea4f70e548245279875640ea93bd27720da0ebc8385277874a0e9c84752619bf60e946f14fe3871e0e6c1cc907c9e8b0e641ca839b212d04be0978f4524c23f8c1cc812b20a149d69358de69fc749d40974fab817202b47f148f1819601940318fab1d9e00bc11188f10f1d49d6032812b207d499e9339094a4c33d1493052739d020e2c73b52718d0e1a8a935c01f002619bc1b34fe3885e121a7e4c29b0e613d16096812e8c87190c148411780ca018c7f281171fc53d0e7e583ab1f913cfe79f83ab075a423a79fd087075e422a71ec01f00260d8a097c065025e3cfa2d7c387248d04be09787c10b5e0e641ca8f450a763d0a71dc0b9015a121a2d7c05f1c7904be1c380b9015a017c29584710b5e04bc2458e3a825f14ac267812ea4d30e34738412f88e216bc1c380b9015a017c097848b1cbd04be09785af00be02e4056838708e2122c7414f3b8aa215e22d7cf3b0b5e04bc93445af8b5e16cc93583990d2a49b2937c245098149b608a87c8a4d7) (ReplayFast.packedGroup 6 0xa04114429383420302114c293045201f48be52d383b24b4a98fc4e50ef54c7615d82c923854c6e19b9106a633135418653178cee1a4298ac5c50c794c4e26d90aea1332f245d78b85224a4262988c4d50a694c3e37992a9a552471a986c6750d214c2e28d852ea6131324950530784ce18e2982c5b30af54aee28592cf25754c0e28d9146a603311497d8c5a8e6f1a2c39b52ff84460a5297ec32508114bee28b9146a58b1bcc96252f98b82171460152f7859e470a97ac1d912014bce50d92c1162d4bc628b9254a5df157433552ed83b22422880d10105754bae32e82baa5d30ea41d1839720d5315616782fc942331548b98a10a17342e410c52e783b22622972c1d911ed4b8e58090e3186d4b861a3834517ad42e62ab90b8a17f1acc85f52df8c1a19ee33d86d8a5bb0d1c25552db8b6645ce0ec91728137034c04d52d98dae0bf2550c64d0ca2169a439d2bd153221bc55048158d9621cc2318814a5af005c0fe52d585021a0c3254ddb8afe15e41af8ddaa5a7252458452d189a2312a3c3c787231d131633e84910a361312967c2c10a120fcc0a784ff0cd20aec12a82190342007490852cd8cce1e52965c1d10af14b2624884a8a58f2a9c3068aa0a58b1a1c37452c38c0a1782952c67525494b060ec8948a4670cc491952bf857a386a95ec54b0c1a178295dc8730582053c05f80bd2222068c17a52b98092027295bc281254d485626b9214a56b116c2a052b3899a485690a8692a5630d1c957c107255b0a4432484aaa55711a42a052a985920bf2953c1d1051d4a962db8690a547132463f523da47a2ae2950c51b0a614a7e195846108094a7624c864aa53719f436e4ee39e223b8c3198f1a83531acc0d4529988b6122a94bc6890b614a5628a8530a527102c22d8442a52302f417a528f8b82170c606528d8586386a945c6f3238d223e28d888e9eef19dc7bb52898042008c10f80bf0815498605d80bd24c14a1612a928383220bca940c02102b911f623e80c0a4e3007c938527f8cda1be436752778cfe0b3c36d5275832a0302938c0b9081549b637a9220a4d71bdc37447e188c6095c93045e78fc2179a933c1cf038215e2930c21f004a102a89fca89227e2a3a929c4d709b22fea924c3592389491e0c780f502ad48f61678a42a46b1924254522d81c2122a912cc9b10de31e289fd13f152548362e086948c87190c34852018c8a179a8a8c5c90aa244ca8a7c5450b6a15a271cc5c91c71452e2388534a28f19ec92b513f9c3a2a2a899c6890b4d44963058bc2a227182c62d50998a2e11c484c486f89264802262c4a7098a0e24297478d90de1e32886d1331cc143c600c81ea9c3719b470d50e3850246d2869c60718b942e60e0857ca13b0d1488450958b6216a42e690f6a12711c46075091820e388a846c47b09be1502842c5cd0b51420e0288442a0df11f4806c35b08853fae1af81e30af93f9e7938f310dae3cba7f2c60b22313f8e0c480c09f8f092c13d4fab820e12b27ccc5c324393e0e2678be09f0306240da4f7d88b20df27bcc4d509ae29da7bbc4d10d251dfe066877e9e4319ec7904f7580b6451a722c4691c89042e074810a9e5300d47944f3d87363cf27b7cfe324ed3876304920c9a9b060491a4d41849e44fa68cc0c91a31222e015888a8fb3142c3ec4621888e188269fc51122a134d612890d08f5716d470e478f818a1e3a3c5c6f90f15056e03c86af0d6201ec6a090ff1a7e477c69a92251a9a197c32b87aa82b31ac4359815b00461abc0ac80bd081606440504df18bee37c2118c2550461377e37992709b3300fc91648498de6444a3ddc253217110ae2f6842b046a1eec424809e90e7101c20280250662377c10e4849802e006410c80bf0809205636586bf0dd21bbc32d82b709fd0dce2c883728fc3191427b47d9829e14023eac0791b451eee05880b30432009420247ab8b2216c43e342ad8f5e0ab43ea87ab1b2a06c43dd47d58f560ab403d80770faa17ec40a841b068e215a3eac7d50f560ab403d80771bfa1f8420d83470fb11f563d5882b0bf617dc03b87d51eea20a23f0c8150fbe17dc3f048158bfe17ec44247bb80ee21e42fd85f70fba3dd443947ab855a1eac35f807b1b3217946fa91ff0c0a1f1c91087e30bfe221a3d5c07b0bca01ec03b82270c621062156c6bf00f601dc15685f70bfe17f442587d70bca37d48ff85e70c0a21343e386470d161bac11382c904ce20741538f6e855b1eac35f8077109218042fc87df110a089c133882900f201ec2f28df523fe179c30288870f8e191c34586eb055a0b8c40a47ab9eee1eac30087ba9eef01dc7bac1d904513dbe40782e310993d3e33e86d89e930b8c3754f45849a080a7a1c021002a07aa79fc1bf04013c7e2a985f70af13c4e06583728e07118c12b85f10c490dce1b987029df71bd43764eb3809a04422b6c3470ad9398e34086770cfa3262698c5c31a6132362e185bd0b8a3232722c395250d390e71d8c0b0c0e303a71dc60b0c12301a437ce3b10dd390606d827a9c7f08b43ca478d9c763a1c3c68e8a9c7b29c45f0810711a938ee7a28f3e9a8725ac698c5c513592d661a3834512c523c62da85c30b82302244acc050b7630023cdc1b9048a07c23ccc0d11a851e5e064844d06f91cde33583290e4b1574013462389ae1a3a310c31d081e))))) (q (q (q (ReplayFast.packedGroup 6 0xbac6c2434391120d0a2dfcc350aa2172c998457f89264d822a7c27f0502106c9998afe83970cdc249815f054630b443f887b14464e6c19d90bd0276060420d814104fe0a3c0e587428a9b12b42a6854f27324d74339454f985a4cd4645454d861a321c64d8c39244a145c71944ad98a2317c9ae8c1a8217042c25691891309136e35f857e89b307049ab44ad883230fa085c7370832042a24bc1d10af512562a8857a88370b049cf44198cee36aa19cc52509e5042e085897526ba263201cc94900720a0402a854f00d1042e0af82a310aa21445078c4f182a0fa458282810cf20a4414781d703a64804034d0bd0c9642d40c0854d01d21c2a019c73700663de40348a8514ee2a4446e8a9c80d300cc39b8f7900d2042c8578a40821701fc46e90af147501fe8578a3c80d300cc7bc90af147d00ce39b82a302be00cc034807f02160ce45f98c2709aa0d2623585348673057c19c937d09260a8c254830d020a042419f833b15de210441e89ff181a42f485a851902821d0c1a1c70703a6252219cc493141230e45ec8aff09aa0a0418691b5066e30d4345855121424d445cb894921560744982410b89ae042c19c90af09ae2b9419f84a70c821a4a19cc10b0926135c151830d215e0d2419f833b10061ffc57689d3095242d485e81050a3205043a190ad0397074c383410b89ae42bc4ea8ae10b7e2bec34584710b8a42ac9a88ad080ff4cec62984d924a642e45e88beb13ee20c441983e9050219e42498d8d05220a3c85e864b01d204240e981810a9a1c2a034c07f0066072c5858c4717ce317c42c8a1510ba306c140846b07d2105c20c834306720a4414781d30bce03a4034810a8397072c20d8b0326262f7220dc41b09b62b8c5f282810cf20fa4147869103a216cc24a83370af615448ff8c4c892b0fa420b852d240213c220dd0af15c6275c23585bf160e1a2c9a88ad304ce4c520e5caf326262f3203fcc1518a22c145ef8c3f189e19e41f4869326561a42019c1cb0066106c4378bf3162e31e4435886d1436309c63e84d5067e11ac14084a7095a107429784170c8a125424b810900fe1144290828f03a61c1c2f1860f231d21be9cc867310de304626a88dc90df30444378c0c8ce730e461e8aff1c3a19fc28b828101da177c36c441b89ae42bc20d8dd11631106e26b90af061a106c19f8af110de2bb220dcb0115c219cc28b839f0a5d00ce0e5815f0546318c58f8c2d17fa322c43f887b259e31ac643939b05020cfc33f90bd0c960fa420d90ef0302153c2a68033020a1c2e0a087450e15318e9c68c5309b2494c5e8933517d5314e8578af715ce237458741cb98a6318c6248bdd0396311a631cc63239e136c9c78be898c7317c60d934718c5473e8e790af16124d1c58651cfa71e3072629cc1518a22c146298bdf187e313c1f486790d26473c995c3a326554e7e9bf8795220215f400b86cb013d4e7653d8a89227f2a3c1f4913ea73730b49678c6b216a321a04fc17901a6027a9ccd1671b1a30f41f48c9aa67730b45fe8c87067e4cea9cbc49321694e5600b802506c54e4e5be833f17194e469bf87950af14e3e6e884db179a2f749a38be490df0fa4437538d97fe31b49c684d90619459e2499166a71b30bc19f8bfea6cf155c2aa9366a7170b049bf85fd0aee15e41ab81c126cd31365f184db18994e1e33f86daa70b14442fe8019012a0d7c9495301a60231829bfc6670aae44029b5c2c105760a249b552cf98d6124c62850ef895631427bccf7914ee133c5524f79a1de3de426d8a6aa1df29bc26c8a8aa1732c1426c8ae68e6f1cdc41fd2cf0fb11cde2fe866f0d6642e41ab835906be4e149bf90ef107e4d949b3802124ce1cdc2ec483fa6fa000c8c3883ea6ff4dfc99393850dee0a829bfd38521720d64273937f2703017c0308138a6ff0b041ab835f264e0d649be84e726ce00849c3868b0dc60e049bf8f6120a212fc81e537da7021324268937ca713499c9b5538583464e129c3c02109464d22108c01d042203029c0d387099a4e029b5d36b26cd4e1e62884d317bd4e1637f9326a707091414c800ca703132c5fe5271815a49c29bfd0d7023a02ec888537d899e2f9a85cc5fd056214442fe9293012a42e2938c0b924e2122c21c50b9a17202dc10893668563009400c855505614dee3f99366a6f32ae428b8a9aa6ef1a1c9a8537594864d745205373880e4dc623192c4a6df152c30385e2a02b271454d8a5b14da2a6413384710c0e40529b6c51b0a2a2a7a9b5c0b704314da69b282ba8c930a44324828126c14d9e1609365004e052c880533ba67631aa9b2c2890516009a9aac2bb0cba4d529b1c47121554d8658b8aff165e4d7e28a90bca6bb0fa48535293a52611029adc44126b3035c2455357849608629aac6f705c6444412b86eaa6a71afc37553518dee0b8c376534f961e42d457b534d8c12496a9a5c32508094d2633786b30512155c335533b985a4cec5fe534787d238729a2c5150a5d4d0e28d93418cfa4cfe30486d88c1b152c30685e2a67b1724354533b87d24ce62368416a66f14947a753358c1242da999c13b21692e3e5c7927715ed4cc6953857aa59b15dc966857ea65f16b42d4932d88ca43da995c3a9082d4ca693b8b02a49317f492453278cde17f485f53258b6618da991d2a70af94c860838294a2fb) (ReplayFast.packedGroup 6 0x4d745cc8d451415041634685630a3220943048db110620e1c40189e915aa2e34410867f269a11bc36d85210a3e18d431c82d504d20412418c60910062df49c984d5094e19142f14803a4ee27644018af4904b2e6c30493288a33146409d858285630ce408482b110621e1c4128493107a28c46a28bc4907b2144140883c90a346d441ec73716011e569bf91010f2a005c01283630af520c6418860d107921068fe8576907b2c4c5d688338c1249da418ce1d0a2e0fa496f8b9324aa2bea412cc2918ee28745d8880588de181c983480388de4c1a3ffce1d0a2e459c1f492df182d0ac611385fd270a1ffc1ac82b127111ffe32483570bfa4e149c44649a70a14442fe927126ce15da28cce1d22ce145c1f48b8b24aa2bca19cc2270212042c19c85191792351451a45198d121544324813b0a32160e16085170b061afc8ce86a28b074e442bc827f254d12ce2a885fd270a183a19cc4b326020ce45e48a351876325c63d8b3104ce11bc34184930c7a18e42c1805486730ce428ccbaf1a8a286219cc517067112ce2fe9385096604ec3ff8518896717f416084b28fff0d642bb9367111e045228cd3010ffe459c6078c970b7a14623ffcc75175e2fc450c85bd0d2519263249167175e4bdc58a4649988a2e8c9788b08844f042c32482270b92173c2d981090ffe2584349890a8fff182431a846f08e22de434989f08f0f30746248c5d0e6f0fa48ff4649907e1922385d3650da7385415d46498216173c08485b30b92089c32493850bfa0b049bf91f10afa0d5c9b5867384aa063417a464982761924339890b22ce23fa339c67312c21a4e13390ab0c6e11c472146738c1a459c4cb464991fa192462e8ba70c0e0992324c60d0c122e84132c2670c6d089e03f810b0b9e089c24185c90b66042428c826503d219241679098844f20fc1134339867219fc92a91250db10ce68a38b2a844f042408585c9264e1a7c11385fd0b9e16cc1609385067204ec9bf91f10afa0d5c9b582c904cb099450c89ed146a4bc44ef426584ca192433f86db224a4d8c71d4649962a4bec59545bf804200942514339867214661328a348673459c4cc4265a12642ac5e4422783d209d45d18a1318c2316c133860b1ff50426085810926ee042c084822704c31df409a8dde84570b2494542278de64c9c2d985cf0b92268c4bc854f0c7a18dc236860717f104264d382c102161464084822713461824115933500fe2c3c33f829f0db6475c16492ea8457042c08486fb264e268c60a8af7269a01fc60f833909da37d2113c10b0b9e16cc08486fb264e268c304863512f211b44b44109821208ac113807f0c122e3c99a8648837b099413081bc8a9b16cc03f86090c6e15345029335142d089e1158519021628846158bb704ce16fc03f8a21176e099c62782c126fe31a42498225044e074403e85790af61b2c19b919902f116fe2d985cf0c7a11b45fd422b8a32042c2df822b17762204512835f04ce16cc2e486370c0e3212115c83f058217f428c9385045612ce966835f06ae02d405b82f526d508ae9c2810b0a3216fc16085110bfa19cc993937f0b9247c4304857d09660cdc1ab849309564dac08082c902f244642148bb50456287a339c853141e2e741af86090b8b099c99245bf944221dc6448bb704ce0d7c2d985c91906182c31b435f8bfa0b04966835f2715153e480854d84ce255a28cc1a3029e04ec28c854f0b7e1534617939718d915362a68ba923f22c3a2a6c4931b1a42d4279934f171e1b4c2a645bf987e305424c90b48a9f313c6348c890673124c19c4519829e042c99389870a3216fc304854f0b8a19265d49277161d1716304814f0bfa4e1409d8d8d07ca171441293670c1f47c42bc45c58a2249dc40289db26ce08ae133822a8a9f04ec2598d8d07ca153a2dfc14f270a14442fe813b177622045128c6d04ce4d9c6c683e50456181c64290a30b924b2a2bfc6090a221834133822b0aa221d49b3454f8a2217f42d9863508d205ac21f454d8bbe015228cc511029e4e1409d8c69144221dc6448bb709264d9c13384f709e60f9496c822b8bfa18e431b84690b6610fc2bc807d03a208aa259ca171752099c2e4869f04ea07a47fd410b8066053c160810b03a7074c03f434388de14d219dc46f0a65074e171935482171cdc08581d306760d0c2568b9686871cdc08581d306760d0c256c46f0837132429a43439a8a282219dca151a8a2e920ebc2f52221074e0858a231a8a2ee2085c033021619dc39b814f0a160b0427f85010cd22054858939083970cfc884410b80fe00ca084cbbb1a8a289203fc14f0a164aec2804033806601fc54e8419151101fe019807f15221cdc5428aa509264d7c55b407f8e6e00cc084810b039601fc26b90af26e901fe26b807e83974d7453d410b951e135c8578a4282131064545406995464cd453f40338e6e00cc0858069133504163c385c680d312b42498105021201a44c083e9217a14b420b84a50c9101a625681050212124c0af82a3185a21fc43d8a23217a2c7c4a4828103ae074c14884b300d104262648c86820b12b4249830d0952040408281090a9a26dc0e5833b26ba282219dc493066e153c160815f054615fc8da85bf216a0cec85e813b00f2146420d81410cba1d0c1a185cb249e471435f86cb0dd21bb40bc861d0c3e)) (q (ReplayFast.packedGroup 6 0x47944cc429385fe47944f4917317550a2e2728ddf0b9a1a1c37986a70cda0a2c85f426184c204ec0a791e512310986379866d007242fc34384e504c21a9c2e6828b85260d7c379828b084e0ba48e3428b85160a249b8833506a60d6c879433588ea02e433386690a2210ec04a936506ee0cd2213c62525890d7e160835e8527144426a801d0cd235f41fb8423084e0e1409883da803b144426a82c122020aec00e825505d60a4a26ac3f30a0112ce3348de088fb11d423e446b80ca3282158c1d9051d00e62598039056200cc4b5897b08d63e0c29a44b3807212cc54792d3142512ce01c84d509660d0423592190b66377c263853489ab0ac401c8a6b04c24b6c4f944b394f62bcc9608a0286930fa420b4039856200cc33686f305821acc25980391862300c19f84d5061a19246374039896619b437982c102be1acc151803912d6192426a8349184100e62498039182225ea01cca7117a620e441a8ae907d20a041488039258a18fc96144b38cda1bcc16086b309661ddc32489988eef1ddc26a87868fd316cc6ef4787868a441a3bbc67b068e48642d98ddf0d27131c88346498a161922259c4b325c24c6457689fd258229d2259c4b3092619ec1a383e9217a0c3429684168cf727c4290cae1258229a2259c4d5068a0c32158d3770cda1bcc01982c10d6613946ef85b30b9a180c367850b056226642598a89141a45cc62044b3923219ec08589948563377c2d984b3131a14843498a11056219ea349ca7b1386201454644b39bbe16cc259869312fe11bc31e8777144e099c5df4777868e3dfc2b4854514591a4e5418aab13960d1c237920a8967124c3798ddf0b6612cc33d86931b4e471a349c10b15b2438c5de467b91f645cc4bd44b3922a244408584b31391192630186ce8b070d1c883457f8a8e153614084991abd14865cf8a5922e6279a1afc6b32202008401284a322ad042e1a3921880ff15dc02881e480d311bc5ca4033806620fc085803300fe1acc160850b0cde1bcc03486ce820b173c6ef40698a16053c40a8500806701a408293270de600ca082c069020a042c1af9377138e1bcc52e826725510d7e9bb835f1506272c2598a6286bf0d7c53e89c514b612ce237822686bf4d7448a422784ce4c1c17e860505922122084c26712a501a60828069154601a401981090b9e04149bc8777020a2ae45319255148501a60828069152a01a40828a9f0c12290428d925a83a7099c4aa4069821204140e98069270a00cc2fe83590b9e15dc2ab855526f501a60e9810500d22a9a0e9c109020a074c1ac93850bfa00cc2e7857726ce4db408a41d383a60414549810509262a1c9b690bc83a704149ce84930a2e42f49a68a3c821300cc08281090b92074c37d9327273a089c53f8aa3152a2a9c1f48872844f089c5418a7518222a6a113c919044e29e46088a86844f182428b8227182219ec5404227a68e29a20e9c1090b9216cc08281d3264e1a741138aa314ba271c9638264844f089c52c89c326c629aa113c27503d20d7c1138a6d14b62a6c4e284d50c12099c80d435f83d22ae44e78a7914ce2ad426a82670c0e406a113c27503d2145c11389cb14ea298c55884d504ce182c80d422783d2182411384d5213d089e4e0869314a9074e08485c90b6604140e98aa30a9a2a9a0e9c48304ea07a480a81d314ae12cc5414109820a089c08493850a422a9c5518a5d1516271c3f98a9506be04ec6c683e50afd148611381050a42270c5478a6b1526160c52c4521844e04243248337020a148454d8a9f138a29b452d858388e218249834521a63204143f48a7906be0ce628b813b223d0426084810514fe04240828a7d0212089c0828a8714ae145c92a8a3c821304140848aa715464cd454a4227820a1bec993822714de29fc5458a95067e132c186422782122a1c51e8a7d044e2a0a084c10903a7074c608913e83a729e49a38a7482132a240e58a6c820b0b0408281d3021604149bb85830216041419c81090f0e1ddc37d93270ffe04ec29047ff8ffe479462247ff8ffe459c6088c0e8fff31ec5f884c589aa13123c3c58302124d749a1899c8b07042c082833902124ddc37d93270f0e30ec60c8afd184a19fc140851709260b0432586dd0a860b248b3813b25d6160a3bbc4e5053e1dda3c3c6fb264e200c3ff813b10421e1c579851b269920864108609104a4c0c611482585824dfc28b85830ce21b62410cb01185230dc140849310a1200e344829f23ad1ffe401897709261ffc9714803983a1ffc60943398216041408482c10672074e0a781d286731bec99385cf0b9216cc9bb8339100611bc31a86090c0e26d2401d30108de18d49888e42867325fc19c84710c6a18243038c3686732f3c5ed8ae1044f145c9a641058216041413081090216041437993270b9e089c4a8846f0a6a13242678b7a844f042408581050de64c9c2e785c90b66089c19c84ad08de18f413388fc8f2b48d4148468d84ce4c3a31cc13b23c91486160937f0f2a09fc148828f020207442bc857b0d96027c28fc04b02f11466237934489670ce41f4846f23fe42ac482433991f6099c855863708e2181c5ea42b187d2152c2f082698c0a4b12113c95d044e11bc8558906844f281c9b18bd6820b01fc113810902160ce415885810aa21a242598105133a16042a88689020a) (ReplayFast.packedGroup 6 0x205616782cd15992026287927e81e703c4079866a900b139435148038b921a242d647ff834249d23f9c18d05e51e1e2888d3a8eef142c27e4725829a128427f4649859a243a301ca3905a629222efc25d0331163e24c84f68adb146c7a742df85be33c200fc013003e017c032836907b5156e24f84048a7b02c405782f48967118c475447fa5822b8a23bc6890df2137c1afc5cd0d450d6e37c84e31c110ce6167910285c30b04175814705750ac61a38345179d03b62a380548073069400e403388fe11dc060401d8562007401980ed007231fc2668c4a8563007401980ed0072461c63f40ed806600741af80ec83af156c392401d83ae03b400e828b89a2374200ec01d124a24f4960890a81db007401c80330516324c63f8c59191e03b4334827f164e19fc6f08c71092638742c784b281db0a2c01c8033003a324c63f8c8f058214f46388e1d0966177c076428b80720a2c5118aa503b2252458f428b80720a2c00e82b1146e2734519854705c219a44f08de11436124c26a42e1807228dc16082e11436145c19c835a89ab0a0433f864a86b70aec92c89e085c300e451b82c1029e27846f0848f0a360b82158c28b003a0d6c13f8669007213541588039156e29142a3867f1bc22a74249864a89ab09fc1588aba86b70a2c01c801d058213541ad856d18f2145c8b3813b05764964597456d80720d4c1ad44d58582053c28584d50a7b0b040a7931c89ab2aec29e8b3286b72aec9608b32851700e4145401d803a00cc26a835b0832312a26ac35b006600741afd18913110d6e00e8033007226b2174c4d7215a0c342b38694803b00740ebc03903ae106401c89a4845312442a3842683af0d6c628401d85d20d7c174801d099200e40eb929525e5075e26a8a9c803b0ba401c8603003a2cbc9608a32803b00e417486030a8e00740ec822913c1007601c814f0a160ba42b6894915fe202400e866903ae140a301ca4509922adc34284910a8e129c325834704fe0074542435f89ae4832174c03905d20a2a1adc5c1262d0ba6268920c803b053c00e428b942a2a440ec8949161501a61a3834517a100e603480390066267a034c03900d22a8c58e92c1144101a601c806905164ddc17486030a8e2a54587867d0502192c2488c3e85d30d7c512428b80720a2c03482e906b6289441989da86b70d6c1af86038c124cda1afcb2125822a9a1adca9525822c3a174cbbb17522b5c292934c851700e42a3806905160ba44e38a1713b6124c21342e980720a2c1ad84e51f320ba4537435b9bbe16cc8b9833514b90a2e5458a0f25822c120ebc50b029e0b041fb828b26c901a6285814f0cda00cc16081d70df601a20ebc14f05820d6c6f08669057609540ca81d686b7142c336803305821acc37986cf06be180a170c67f222a192c164835a8423076448540699bc2489c3348603057644040d382e100d2084231fc3470aff1324883453d83b245f226ac515099214c2213c2811abd08a614086850e19089e0ec87aa80d30fcc3ec40398346089c019822900d200e421384d50a7a146c2bf934724aa2c922bfc67d0dba0b3c57c453d98664d7464844d598e6146c33e86dd059e2c42213cbbf17822e449a38baa81db19f48e191e501da0b2409d835b84fe0aea034c2290072089c034835b084e145c26a83530cfa1b7416789de89ab109c28b826706a6495452181d90449109e2138a0b26ba28d2213c42726ba2ae40ec89491661109e54381d912922c021adc039044e08a4034835b084e146c31f4427884e182454d81d90a36252426a4427a4ee146c26a435b884e2872034c2c10afe146c1ad835300d219f48f286dd02760b2429791470db20aec2678bc30c0a1974333853d210a2e122bfcb9917624d745e444b38a2e42cc2f14427953e07644a48b188453109c0198227007208a409d84b323ca00cc28d934118dd12ce8f28c72884f08a409d8227084e15fc259463fa68228622bfd1e50a36495426ac67d0db2182458a44b38a3647941ad4427845204ec01c8227084e479450e4427884e479454f442783b225248f28b1886b74d045d74229806600e4114835b0a36109c33e93430dba0b3c59244278a364d045df435b9782351451542298072089c213835b0582144425982c9057609fc26a82cf04520d4c4ef44d58a3608a44e8934d13d912ce8e1842686b74db416084d505920aec14482190496095c2bf923d06b612ca2bfca63269a28e226ac67d26da1b72259d2551379109e16085110072089c21384b305920aec13f84d50453076411444d593c6287424c868500aa151c51a44b385fe2b7c5d8857f1791109e1608a67139e109c0bc807d1b5d109e0808e2315250d6e304826720390d4e2a386090bc50a2e087809502f1089e01c82c1029e378433481950da500e69bb80330072089c14589590d1a240a145c28b06a623e42e1847104d218d21a9c26705d211c42e1863c85d307644a4892a85170d6c17442278516297c53889c908e2089a145c28b084e12cc1a989c289670cd4213c5c312250d7e0a784b300390ba64f682e913cd0d6e0ec828f0c8e0a042b585c3159d0d4e4e589c1243a272219ac26722060b248f6884885d327947cc89ea8527095c424428b94aa298c52f8f9914b109862a385e2807300e4019826109ca0a2c0a7813b1bbe16cc94582c90526))) (q (q (ReplayFast.packedGroup 6 0x3aa2627c0d921fa38d46278c79805e316a638c02521ed31be87b80b300e931b61888e9898d718c47554c69897e3a9a631c6331d2d316e066806a98a704c474c4c4f872a0e4471a8c4d82663a92625d2d700e909ce059825504e531268648e90988f18bc7544bc1819e091c1ca83729547107c5514b718002002c69244c189823a3a5b6c1231d312cfe15782c7221d2cf61db85ae965b2cb4739839520e92cb61c4838f1d052ca6166894295b72b6c5b882cb16592b265948bc105962db2563cac715b20b4c59f4ac7859e0b34563487795b60b3c1668ac8902b205443b4ad795ae0b4c59e48398a1620e2620d10b1e6d30fe61f8f4108263a8a61fc415081e3a8261dccbb1736330a089c66f022530d60b98c34986f03148b24c35808e04425cdc04b0cde2e6a618c04f02212e6e1928b9a985f19b46178987099a2692617c66d099213444c74c2b931213344d64c2988ca0e12613c425253d309633682a11b912e160258b84974f138c35148819102100c146866a96c71abc159866a958b0b341678ac490db0b3c4364b0d961a2d8c1658ba6984724449728958984338f47114c1f872a0e2473b4c1d81b630660228074982f0e7c8434c15802e00941b34c13876615da2b2c5650c9530462878284981f18048604bdba2d216a25e5c5b307364a1a5e4c1f71e752c46345855916212f162fe8dda851b0094011828c978717f42bb4b318aa22cc2463c6ad0d164bba315c8cb1fca231a142c6ad0c55040e142810305212ef66698bbd1c3d2ede8f4878e95232edc5484bbf820e225a5dec3951c052aa62e085bb15512ede1a38a84976b03340658da8976338b42d441f5837207d25d7c05119a20d9a5d6d2f5133d2eae323828e975323f433792e6974b19bc33685da9743091c11f8db4973f06e45cec23f03e52e6e214836896cf0f7c1f08b67172b10c46b94b9387660ef46f64b8f819a27b25c6c8e9020e31425c5c04516c92e163378b6496ef041c44f4b6781ae03441f04b439fbe3d9414c902894f3181c53c91fe96830b2c17e4b3987ca355a598ca930b612c7630291b096332c242d84b158c0a18d2588c6130b4d2c2612c81c8960b17fc2bc4b038c264b123ecc3fb0fb1152634586130b510cf6283850f02ad003e44483250141001e111800f000e1d3c8ca870f13fa077c2a4833d0ad12bf612b89da95ef40842c48fd095b72f145a082d315b50dce22b837295eb03140354af384ae087a56fc45d07052b4e37b89d70dd90d061a08568959703842a04abb8b82486255cc62719d218a20a1c143135a16d44d94ab7935a4bb449141438b8216ec4d440eb81d6050a558d157042d2aae8ab910e8e2305643884aa787664762552c31f089e0dd2551c45b26950aa614382a883cb010c0f581e50bfe15da54fc2c70bf6202254dc0dd07aa122c6cc848308b6110254ac5510b9215e2549c1c704a645a2547c46106560e12308c4590c210a7602c805b05392a2e28384fe950f096c1014a83a56a13f2540c25b22a929fe35f8e3894fb1abc2fc8e1a94f70b248fb4a79881e18d2200c40109f929d62d283de94c7033c225912c94bb014446e4a59884a3842524c22b05fd291e030936901ea009a521c5910b0e4102520c23f1e2528fe1098207003928e60c480e122f528de0bb9268946b015c8e84a318b3e346a516c385004a0802515c21b042e073c2fa4733805a1cca185c30b06061b3a508c5f12435282e7ed82992049216e16486ec822b032c035406d8f9a04546e8806d022b1f043e68a0b0a36132408a885a94171f3495087c08a63284443e87c1141614c2512c65b1bc1282e5058a250f91282e50587c0944f40f42c48fda944b3ddc3e04a21a05616448104a1f85820aea50ec3e50be910162f88404943704fc8f24a19820e460250bc2830551284e2ee862494231f045058114941b0e3c83c4a0b8d0e146c3e64a079faa12fc7ee4a058506192a380c02f0e02349a401c55100ca018c401487d80da216c264887c94071434846478781321e1a4ffc6011fd51f862f887e093fb031c79449e78de6279a392c50b0e49273e2ff89ce887b01648ba431581ae0c5221dc43d0d9610ea4f6c3a1006201aa4f5d2ff060127a6138826f0181279e34386e904ba471a4f1c68b0c3e1baa4efc1072391276e07091b693b316ec34749d785ce0b9406049d58a2e44524e8c7bb0b6121ce7b78e7310e63a2a255c4930955102620480a0939f155c0f085789397499c10f49c9829a04340bc487790ee2f2a4e3c02702964da248ac91712260cfc48a49c58dae3eda029c10f00a5270e9408216937b407c81a86d7206d268e83d86d720fd26661658a4692ff092c10b460f8aa615e4307897780a215da4bac1c1043901fe33381c300fd25360c8815c91d700846c048dd864a009a447c4090aaa0c942be4889a2a60282440c331080521fe292851b18d521de5bb82cb166521d616682fe90e70e3473e47778942142c3bb84ff080a0534879486f893212446234839829213fa40ac815107121b61668abe90d70b345654859805a01aa429c93d129a0b2c4b0483d907a481c4944851816202bc17948339066412a307c5530c1d20fe0258b66907b0b3c169893e8f73000c3dc483996860b4c56e4835859a1b72419d04f0dae408a418c179032a0572412c0992321208659c82d315a5) (ReplayFast.packedGroup 6 0x17ec27c830b05d900160be8005060e3a62002c17d16da3a3c0c181190326030c0598c531c6a015c3b0918f22de1c4c8d4800500e207cc1c3836f0b020e0c74f418380f231220bec1930186314c71a8b6d1d1e3a6c0c1817d24de3a520becc531c6a05f4129c02f1d2606fc0c980b122d105f65b68e8f1d36060c6298e3500ae064c06182530ec21c4c14b8e9d016243f40fb817d1d250a5e0c98c531c6a2e3c87e425396da3a3c74d8a931d2a0a643d9417d98a638d40c980c3016601ac6278e9f075a05f20c9c19303fb2db4129419385b63a8c29481931d3e1d2c0fe8e95047e314c71a8db109823a7401883a1146a2dc403d8296898314a40c98e9f00ca1d2c0fe8e95047e314c71a8db100ae000419184c1231e01ec75084610182095c75587070b022dc41c3876c8e0f064c74f807b1d4211840fe8e951a361f1c2c38ea88983064c74f84c121ee0b6c75181931d3e1d2c2328c6a8983314c71a874b070e1c1a16dc1931d3e0194000845d2446064c74f845d0002019416d90ed0e790b6e2608ea100f60b6c0c98e9f0e8e160456f42db8a521d2c0fe8e95047e314c71a8db100ae0b6c002916e8e8f3aac0c98e9f0e960ef462344c183fa00043a58eab0e8e3a6c74a823f18a638d46d880a7023a13023a3c1931d3e0cac22e800119421e6c75445299d4e1d2c0fe8e95047e36c46298e3516da130474d81931d3e0194000844b08b211447518eab1d4209748bd425382323a3a0fec25303fa1d1c7518063000214a23a3c74b04be1d1c6318ea88e8f07f42cf87468e971d2c74b4b69890e0dac2458b3d8c0243ea3a5cc6d1f8d077e0dc802f18b6077c3a5871a9373181c4dc4b3b8b023d12235c25108d507d60fa8a31805e324a4f6c24b1a49219e224838919491d1e4338d808e0f36c45b444c19d1e060c260464f8aa615f22d1c0e108be349a21ec32316790fc6300827686d7121c286848a865f31a474f43058bf608ea157c39b21b509ce07185a2849b43246c486f72441029e05381fd9d3e064e5b68c691d1d029e5b68e8f014e04660c28ea6814f07f474a802316da3a3c08c82991d36029c1578581065e093471a825500023a641b58e97060a193c751819321923a4403c82db19da06e41c38e9304e643da1b5c24d1c6a0cbc1578581014e008c6d8836b08ca43dc1c38b7119d90dae755862f1d523aac01186310f363a8a0fec2af004216942cf81fd06d5093608c8b6d1d1e008421e8e9b05323a541f89169077e0934751443d87e20abc00d800106f60f1463f8ea9018209741278cd087e3008c00a8c6e865f0cbc6438ea2865f008c2228b6d1d1e43dc1dd8ea5096a3a9a157c023070a1174751819316da3a3c02c84451d4e061405384611d4201ec3b08713004612d41c08ea5076a0f0c74e89ed1c69046608c8ea716da3a3c222818508ba3a8c0c980e5014e1184750807b0879046601190f7070e046487a871918a638d41578e971b6201c20beca311d5104665b68e8f0046000466e8cdb07e23a6c08c817d1d2203ec07e83850e0e0cbc75190fd1d560ef46508ea88e0f0abc74b802319ba336c1c2832f18d504665b68e8f01ca04621f8cb6d1d1e03940c18118855f092c00d800116750a5e7508581151d08661518d4c814f08f4010916900363a54122823f1d363a5c6a08e95048a3a6c11e800104320bdc1238eab08c63a842328e9f063e3a9c00d8c911d4608fc74b82451d3602a405380a501ca008c00a82a326ca0adc1578e9109da35343a18747231a0a5c1f886210bba3a7471f8e9303721c1c0178e351a6e313463d4219848e3aac2318ea108ca3a7c18f8ea7047e3a5c1228e9b014e029411e80e50042186410c821f045a0a8c15b8e931d2206e46a687430e0e00bc6d34c91848e3aac000845f19211b9e37385ef0cd5325e37486590be9219e0128385151e30a41c08ea11d563a9c2228c97070e0f041e283b71d4a38d474e910b0a5a00c43bf479b877a3332226c44d0492463a39ece991d36060c0918e8e8b4709448db436b9d2e3aa43178eaa8003369c00085a31d461e6c74f80bd07560e847168ea48003168c7518c870b463a8c0c980011afa3a540bd8c530312063471a8e911d3601e41228cec832703346d340019b4e16043cd8e9f02f602f40c9800106fe0dac1918ea11d3a01ec39e41939afa38cc74a40018b021e6c74f80bd10ce3a946af8e9d1a363aa40c980011c11357e0188e0890cf1e6c74f817b076a3a740188a3500f637423cdcc691abd1cf60188a348b47369c6ed8d5f1afa3a5414c88670e7a44e46be8e95053205ec05d926f0f36032c7498e97045a168a719c2451bb538b66bc8e9c832735f474a8ea7075e01c438b8f751d36064c25a8e8e9c1335f474a805b02f645bc03c8e91031e06447044e15a2ae087a708c5590be216a2704c4c11d35376e0c68e9a9ba32a3c7504db18196369a6d5c0cb241d219e0c581891d1e219c7484da798a638d26c0c59f03fd35f605d81c722d1358e1dd876c9abf062c7474d2787a24822692c22d04ed328603280c1049e3282678c0cd146933a6223831d07dd33467558ca18c5e3a5a126c24d1d2e096c6354c978c5a3aa2649d14300d531fe06e8ea301b63a5c1e28c7e992308fc6b18e96991343f4643c44b1d4d320e19490e098ff18cc7544c4d8722313263dc3750b12)) (q (ReplayFast.packedGroup 6 0x18402f801b0272004c61a815f034a21f47308eef13d6222a135c4e11c461f02131ca0b1ec101960d2801280c71a2435340038f72000c2728ac280071f343d887b50006173405b80b505ea02e431480ad04f60e1c167806500c6017c7f6902b204239647e8826304d60dca001c78b016e02d43be82f50f6a000c69c877d00ca018c4008843106e0b3c4018f7515ee20ea69cc77d1a72000c400883b0b6a3dd23c5c78b0efa01b27bac06300c22d0a7b5c6070c693a063328dea9c8b3a9c7b5451f809e147a60fc66b05722ac2506cc1f1d0e28348454db184aa36c260fce45183e3a027b4c3591785136e2e784db0b9e3d4635186590af5283e26884cd141d1e3e208878e975b2eb448d4f4f827e368a7a0d2f9251e323a79bcd431b9131be63780171e6d350e7a085c11a853d0669889709e6f45a405f90f687730ee488e42f785da49ac17b4c17871a305a794d07d211e0e2484b4ec180ee01ec7604f138c1230f2755c26711253aa680084b91ff9045e25c81169d4f3a9c25f84b520c53a9e83284b920d13a9630589b89d433d7c7508f509d4712c47ae4e9f89423a7a750c6311ecd3a7e24f80269d3b41543188ff481ff199407f4e9b9212099c4af4d1d808607aa382cd1d017e1c12731c5cf1cc51d3e37a8efb0e9e1502681c04903d500060358af5005a0002202c46308092d6e03c8b5a99030e545204b6981c6340c22f8b690111230e0628372916702bc05e848a82e305c445988c294871494640421184222492517d05b14863f7a385c70b05dd28a651785b514513a6613a8ff28e0b038c24541dd8e0a077274bc4b1096a3da274ac65d0cce16a2097c43f025e10e2749c0990c024a4a2dcc2c711490d062dc854506813a4695584169d1f0fec0534e8d98ce16c2744cf1f06b2176273ec24b1a39398e1ac8d0696ab21b45aa4e3f8c26355a54dc3cb153538ee06c813c9c6b172c79d4e338aa20b6a179c25d05e5327e36686c308ba150245dc6090c69004e009801b00be22ea420c9cf1081304e1de8c129197014464f4171916605c245dc111027122ce45d88b3119538b68828c3091670b4c4594cd5818a3352529c38700d526664cc8a5281ff03fc0eb4e1585960aa245dc2cd059622ea704d0231fda18c48154ddb818e0df26e8c5f30cd52b265418486958f2b1c5644db18cba195433186691c29369e2088c3698fb0b4c88a4b338cfa1a14599487f90fe31f23a7c0e10e9d33b63488cec983f0e4c60f4a838a0e2a0a3bbc0210eed3626227908899d3103c6744c79875a31e244ac65111291d2e286874a9897036c6254d81a2b244f22a4c5590a912a7e3578a9e95eb00ac57a4a5988b62962508c4631421314e3688e6294071be450141698dea314a023c173008d03be0b480ee9a0f17dc683418f831e44ba6bec6af0d5a195c32f81e90b5a119435890ff245202825cac0d71729271e16089c69abf1a2484a4777802a1dda5fac0cb1add022e045906e97d72fd428d8bea9aa71db48ec843e9a9b17d423292228853034c6b943eb81a60faa1b2c04b064a10a41b24d4b832243b2596c2570be2367227ac4f5165a0e641c8838b1ce113d627a8d4b074a0e7473d4d4ba0d60eac73744f589ea41b26a0cd4b2075225632c86670cbe2252693c50d0bfa11ec1ac84389a4b0f541e78d3e84b309641014d1b899a441a4ecc67513b133b600e8601217d33ae32d935099bb158c2e94cdb8c1618d2668c6f70dd916de2db868e83771a248a8924b03763cea666c3e319720f8264dc5cd23cd326616991c2992b143414244f3827e13ca565c60103511f0e33787c28e9f117c0e344f589ea421a387c5cd263d121e56584870a81058e0838162876311c41d847058c12182c64a41dd9932181c64d41038a1217f41fb83570881001e0dc805b044600d403b874f000e4654387870509d6040c0ee4c97992e140427e81910cb61bc2654cca9192f1b2c3608c969953140427e8d2b0cb64d4486486f0994b18649354ca18c26355c2fd87ba992715642ae821e992317d4646c2570c5132262b985d4990f1a7436746918bf242fa33cc6790d2131fe16486f08c9f17dc3274c7b899223f25d5cbab0ad531b616691c298d70f442414c698b362a1a629c68b0c3a1ba25accb5918a625ea633c32d21ed318e0108025272a2f141b34c5b94e229a41a38a6a98a7457c5ac833f12d52d665ac915e989f012c675443b88861424205843a989b1a2c3764c4999521bb2623c2cb05a62e221a7c56700de354c1a7473381d21cca5b8c45121f12db605e914c967b0134024817891e315dc6838555252503be077818902ad011e0698047013922561968380904b21fc64547b38f6616d42de896a8f6725b42e189a8830732340c147718bf249323a5c64d0cae2cf23a3c46f0c691cf6511846f14111c1e23d90e48a53146c63344f99d123a3436b8e6c89eb2cb41d08e7c89831804243432f87d213d216dc5ff0af90a5e19b83e50f0d094e2fc8601003907f63008824838f097489d419388524bf20c1c8f1112905f606a822f225104661fa80a78bf2355a002c42922c500060c980df1d2e2db4747832f0002090c755823f0ee23a52000c193191207f40be80051d2a00040c980c318a638d402b825322dd00060c980b1014e000466e8cdb00f601e47508e91038e0adc86291d302ba) (q (ReplayFast.packedGroup 6 0x1bcc33680850d5a303c23f82a90de619b43568c0f0c020b0c64a86870926135c4568cd10592339226bc13f09e61454573447f8d5a19b43798c0f117e292c8c18281157d100e4b28333010a11fc4a0840312ce16cc6ef84c7061a159c8d5891288071ab433686f30806303c5c089f915d2123e165910288ff0ccc042894108fe123c26b89e514aa14860ec8baa89af0cd447c448f97020cd44fc447f8d5a19b43798c0f08fe0aa653689df11a104fe09f82a888ff1ab43798417027e4a2c1648a1705fe295220bc66d181e226a201ce3d14e2460457442a984560aa2199c9650557350c155897085d3151c13082a70c9618148d941019a863014080869485630a0c53442698c0a480a085c3e9240504062668c04810b258c4b38101021602141f4826924050216042896e82030214085894118062fb41f486f323fe0404600410b82162f6420c8bcc855719dc347410b810a042c5ee8be517c20fa46c8410b810a0aac08582b1068e0ba45f98abb17e10ba604282ab02160ac41a382e91e820fa4901862d082d0ba61a3921912dd0ac66018c0517da124c85a813f11aa0ac45fb84d706850ac6001868b24da05a42ef8efa82172d445a68b530b82042a155c2ab068e453c6038abb18110aae5f68c030e6e3002042c96312ca0ac45818085068e0ccc1588b030f9202141a382e905560ac4581813b08061fa45c14403868e453c70a8aea810b0aac1588b0302762fb404284c7061a363496287b30ac10ba61588b0308062d12158c2b103060ba40c187f508fe0d1c8a78bef1812124c26684a685570aac581896312ca0aac4b583470f9a0cca201cb4d0b6e2d1a155c2ab0563176c588854921963282155c18305d2060c3fa82ab091e14841a3914f094e133460442ab85561b2c15886750ab238fc86584028ceb258c4b2896b068e0ccc15887cd12d516de1a3914f169d0ac615586c70d821b2c35682b10d1615643098e3f0dd6432c58c42b183060ba40c182ab0fea17440c1836108fe0d1c7cb8333068e16dc09f914f05610cce8a78bee8563235c287848317f211bc83c42ab8d5a0aac158868726e20cca201c6ad0cda1a1c309929716122122199c403066619b444042b18556432c1588bd9179a2f4c2e0868f0cea20045ea42b18556432c15888018bb62c42158c2ab0562060c3fa83e50a420d1c3c4914f17f21bd418684c71d211f361a387cc8fd30c3426387e906e11f3604284c706191f2614f85d50ef9188e30c92c48b6f0d1c68d8b5285d32f649868bd485570aac94582ab0f920ba45ec8bcd17a62f5433a84cd0b6d0ba615582e90c461f26345861326a638fa311c1830a421fd41a3914f0ade27ec0ec8a728a4311fc5f042e985d21f343e482e98bf638fc2e8818305d22f3c5ec8b45179a2f4c4668bd509260b1c33a85450a4235248b08ddc8a430a143118bd085d317ec71f82e905632fb45ee8bef0562453a174c5fb1c7e17440c1836105d217ec71f85210feb2f9c9868be285d317440c18be1180a300446a8675058e0ba435e864d1c2637b43758561881e2c52174c2850c462fda155c6ad05920ba4155866d0d0e2aac2fd8e3f0ac21f365e78b451e9e29a22b0c56117da1f345ee45618ac21f345a38f4f14d51f361a3914f169e33945394561969a3d3c53842ab85d2095416482ab1006085c0e687f50ac21f323fac8c70d8a38fa2b0c255042e15840e683610d5a060c2e888370bea1b1455886710fea20045718b4717c22f8c1438545253920060c18800906f1ab43738d491c2613b4715480385920aac3e4c5fb1c7e1f243e6cbed17ba2fbc1a3914e8f931f243e68f4f168d1f36249810725ba11fe0c18c05180219d43e642ab979e2d1409f82aa85d3095435682e90d8a17ec55886710d161a1c867847e8a430d1c3fa447f88fe27c42908bd288ff060c23f8bed17ba2fbc158837088ff060c1b087c90fea20045f0847f13e520061a387cc8feb420483984ed1f2d1f36602868f899a1a3a3e4ca7714d6316c68d42e984aa0d8435682e9042e28ac0e686130dce19b43e442e985921ab410682e90cda1bcc3678b3f117e339445642e986c20ba432885f50c261f260c185d11c2635247158ded09da2fb41588bdc85d3083416486ad0f921bd43728d570f9a33945a68b4716922d2c1748b528f9b29dc7bc89d914e51f263678b3f0b72106446747c1849647ba3dec4c70de61a1c3518b030ba91ee616092508f6b2fdc57392c113ed10060018e9f0802009a3d8c2c11bf11eb6001874f21b91e2e13388f88a63184c91043738bf61b3a135c0031bc2082c74f41018d16313437482c90c0a0a9c32385e2817317f487240858baa377a00dc0df1f8d000e0428003053e006c00180850df61ee405c8531233d02e6042829f000502de12388c2810b000c0d187c9000606c43de87c1010a485205ad03d1fb6164482a40ad8c0a49aa036c4e90805019630389208007000c3dc401f9d4e3db2009c2c700c9000e0098003026a0694298806d0542000c05c80b7016a02b43368ddf0b9a173c34f92c5189218943488489003d019604c86010475018616385ff1011017e25f8f5680271ec404291810f59000e3de800300261fd48c487c100371ee4270801a80271ee4001801300be1f048c487c880bf040427093808037018403240138f6a000c3dc826b070e) (ReplayFast.packedGroup 6 0x233c5f5851517fd283651c8a0c95cf3dbc9394ae38e6a1cb41c4872e8f8b35043e292631cbd2b865708e5f07223972570c39924f12b6e25f904295a744ac96247cd8f9a40ca55fc5c923cd1f163e283891cb52aee2648c568f9b39841c7903c83fb004c69f81fd0382014419287cd0cea1c949444aab84fa4c5a541c96b230d1c1e2fe84e124920d64693847b0e0e2a3c5b783da94fb366469b823a94e7126496a4a718aea34fa537c01b002529b61e885da94d7478411d49fb9a7e18fc0fe49f588e23daa3dcc6b30f71105e28884168cef19dc599458393e2160a3d8c50b0f611dde011877693e315544fa49eb80f23b02478c2b31b61238602b916e869f00bc1a748a18df22e9a373c6ad0dcd06ee2e481ba908317f447847ff802e1ffa307c5f70c1d134626888e08b77196c4204419a0ea4024318907e84fb09f420c892e84fb29bc0d285ba846f08dc13e44f3893214942794109821223f22ddc9f1114227ac2dd88a3143224da450c8a10aa229ac2d989fb1292074424a8b05066e06c453692af11323aac1804a6d91fa35144a949fb914216cc44b89fb125d22862e089891142286449a4a6ba30e29b45358a6f92d642ba535c89714d624ba4fdd32113f64aba536c4d1123529ae08392b285ef117c17b4a6990ca2a9252ec6690cba072474a49d58a362752525c3e107c60de41b4487790ee2b6a521c4cd25a114a629285288927124c85e4a3b97320b2c5af4853907a214a51ccbcb1e7a39bc1cf8e7a942f0b3c4b94a0b8cde17f464a49fb83a20cdc24a49f9a20623ca3e1c2c70f8527de61486e893eb0d5c5e149f38aa2492c191932e93e3106448b47c9804a1f22401c5ff100527ae2dd898a8f93008c00c911b0bfe1f224f4c0b1017e12224f2c0e10911271e4e380a08f9316cc2b087c90aed25ae266896a91c3133447042f383220bca03fc66700fe15e24edc5151909276671d813893af02cc05e81b493ab290c63249d196ee261a4e3cfc91b01270627e86c70cd525ae268898691bb10e4627843e91b306bc0e347ad8a0e1eb230fc61f0c3a030246bc49111ab041c25448d38c121d1a468c2d313a9233e2928bea8acb15948d546178c2a185c060486d90da2b3c4368c471669233630a923b08c2355a436cb55059621b457841018202355a463d1570439230e06992b8917f02c469448b59cb230dc77248ad81624362454c6f706121bb2440c881115210442078ee6915340bc20a8eea91033bb4822841320611d3e343874f258921f616380991061210e1468c66908319943348e8c8007000c7f1483b80063a7a07fc00301fd1d3e001874e8e17000c385483780063532401c003108120060018d4a8fff000c63141d78006075a3fac00322f51fa60018c828f9b000c52e4273800609ca0e3c003038d1f260018dc08f7b000c56947b580062bf2348c00313d11a3e00189d68d1b000c4ed467b800628e233ac003138d192e00187fe8c7f000c46e42df80060b7a019c003006511f6001847c8bbf000c9b245b780064da22c1c0031789158600191fc89af000c908448d800648ba155c00321d908a60018d848333000c0cc40c180060302013c003004d06ce7998f39097e3c72034c96500d2226c4898107010b46044954069855619b403486f3034a33b44b582290cf6160c26b87b5010a4b040d9422992d6123411444d7899229ba114c92b12de08a4489448d841e01a223fc94903a2004c12f8300882f2b2c3488038836718fc4f841018eda16c2042cae10c7e2b9a034c965010a040403484170366135c35685090552250434386f30ac22b0c3be84c70b6616dc4b4848d0bbe1244711847f020e45cc46c448d994a4c6c2fc83fb0a124d6c24645df915242444e045b78202021403484170366135c6108bf68ac3040414f841689af068c20bc5611282105c46289df14a9105e08085b700d2250408084d70ac2177c35686f31c46192c08384168c9742a451d45df94de277c469456182021bcc3568069128215842ef866d181e27948c98a548bbf040435680690de619b460785b7a5160b2488188f88ac31bcc33686ad181e2e0434689f889af040404280690d0e1424199c4e30f5901a60348964856311bc264852e80d30ccc03481010d0e250470684c70b060ac457084910d0a192c8d2854717aa2c0c5eb433380d204041998bd317ee11bc9628605053e1df4201c5b30c690cce03482e702010ba6695850085cf1a1c1ad406992ca25ac042810105ce4b14302928b05920ba426387bd1bbe16cc31a806908de0bfc5bc406980d248645fd42e9810a040417382e916f20d0c5bf42e994920402173c6f309c60b9a080c94102020ccc2018aef050e1bdc5f384910d0a469460482e90a623032201cb8721522bba199c965099a483408042e78a0e1eb4243865b150504060808be08553180494641b380061424343928b03660b9c5699371233606ac695413f8ab22742042c0850d5a0ccc33686f30d0e100c09f8bdd168e2f84535829f06b61df45ef84990a2a16cc27988cf181e0aa44f9917317c90aa6162851114f904fe20183330552250409f8bed14da464c4fa413f8d0e0d6c70684c709ae068c09f447f94760a1c23f44d7a52a2fda23fc2e9124104fe343835b092611fc09f8b030f9111fe26b88b4827f0a1c379813f05d22362154c4030666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a02571cb9111712ace436801f803e391251cc10716bd22f62ed8f368c7f2acc556429b98a2273206ec1e7156e35aa007c019001e0a946a98019001e1ab435786b3004600948ef80dd03d235f451c859901421cbc31f872d15c60e2c2d1873881bb477c6a98019001e1ac432f86570d5e008c01280dd1f920a6c87f863f0ede16c4571872d071a22f206ec019001e477c6a986ad0d661cac06e873f0d62197c32b86af0032008c01283e521fe18fc3b785b115c61cb431788bd87161c2445e87389aa7006400791df0d5e1acc0128af3054a197c32b86ad0d5e1acc39f8e430b620cac06ed1310141003e35686b31b3201d405980dd2246003a6a6c2c50cde1ab437b84ee97131be48e54b7d8d124cf2564cb890a4a2df4283812f15911a9634486a49a9715442e48689265e07dc05f825b21ee45426a4c1d10b663c7a080c5fb15260402481c90312b134ce06c8d329797078c0f0802689a313445e54cdd9d5e0a647654769882a07c61c487230ed2463418d8867069a160466e40078372001c11f81f0973b06e40038b9c9a8308ec1258e409a7347742464d238b922c12619c051009629aa10dc01d04352f7e5558824816f3f4472c90211dca02dc81548738746348c4394975803a25d2097c5090bf22f7c09747ad9b721eb2130c60704c1178617780a087a718d41e985e0844b089413281d122e1210e42190f69723041c5854b558b3244aa310c447081e223215ac2b521d516fe3ba8620838b16fc0e24af998662be41678b9093ab27545aa4d2ba02e045e08b8f5909623d52694c18d25150cb619689f69a4f3aa47a9401f9d2e007a68dc0bf247119ce339924096a700545a94cf1849e2122668c94f1a8a23e2654c05700ba3972652c45908ae40fa650ccc52079325e22f86288d4b1724352490384ce240a64ac8fb11f2072c47e4c83803608ea43ec0230132040c43e46258c4a4b1247fce2d11fd320688489528b07273c01381e30b05155e2ff855703c215f2601c465180531de3588509055131ce22f8c908c7719b435686f3181d107620e82230c75319626588d493eb16f44fa4c638aa61dc2630c461106d13be28884ee98b718fc21f4c59820e263a628ca15020e22aa14bd219052e178250ec94f143a2542322c4a70c8a15a25c0cb810905313e49081d9120d0f4e23483e507a50fe61fc8786956716d455944418eda354c220456b83b215aa623c6170b51134e26684d2988318244904401841a100247fc8ff02710dce3578372987f3d0c75940958a2202548414c398a2202548064c35a3d22bd2200c50b0e4a10022b5d21f0ad52c762ac8b1c961b0de45864c219996222c67d4b1d8c2e17e42fa8a3f1639307e01290f0982f3b5c2c88f00981b2a4c2a44c09812e0d9a603c54525a92cde1ff8b36980b13344c84c038f3235cc1ed4c01a28e12c479046e18d7e1b8243ec51110f92da68df8c1e93831ac44e047858f0a2da25fec44919010d3e1d3834e97f70a04141892697f3176c6e44bf78b82240a146c28d24652fce1628b6a80a7024c0294a1da34e4ce43028a1c97e312445024bef817e445a5f6c57d079e15e25f5d1d315e616c2447c88f01412f961ae83550ce9134e269896497c7066c5f0c1ad13c52f7e1fd8509041e324405e82e89077083441d8dea976f2edc66a4247848e1e5a5eec6cd04752f6609c8bd78316047247fc0d91831074e0e988fe825f0fec3b88c9116ee117c0974bd5879a139a5e9c3e50c0a37c25e8ca0d07ba01a253ac59b14e90206452898101022422080c55902012c761fa80c080230c7c0088d8893c7186c30c80c0854f0a9c58e85e2846f012411b42e58dee0b944f140ff8cce03fa5e7d2a318b12f36744864e86e30d1c1b8496b92d62694264898e979723a426488e2850f0a1c8d24bc598a20d1c6164bc18a223a4a5ddc0b109152e9e3058264973348cc220462593ce18925c3d0bb1b9a1baa370c6590dc217d259bcc9719512c8678a8edd1c6e3c3477e8bc11da52b5e94184fe958b2c845628ad684f3038c13c41ff817e07fa568cf13187109e6125827895832b0416982cf166d2b0656082cd15a12e0e4eb922c97034a642204b7f817e4a4243fc87f0c12444a5b5c6b124a12c865b58bbb05962c825bbc0b1016618a243fd0d318c114a6294887e96532ddc9748b2920f20e448384b779e52305c83a839320d92ca61ce838b21152c361958377192120865868b2910412d2e8508b4a96eb1abc5ba4b55a3c631ca574c60b0db514a6294851518ed21fe2948c84904b209428a887e801f1ae435886b70d5e02840078ae896133d7c81182991fb10e8e5aa8b09075e0e8c1d48e7095cf154c2fb883690e721cc7b7927d15cd2dbe91b8c9096bf30fc6208f3496ab2c245aa83a5073a3a1a5aace77075641e25a9c02306cd2d46238846d12f12c6658c896896132c245a8839f07423a2a5a8ce83074e425a5a6c46524d52d2e5ec846f17f92d26288836096672b845994b478eda44ac6f84b198a3625ca3e6cb191c91018e37d80628dfb1bf43e64b4599e228d40628eec967f2cfc2c3858920852cfe7ea85851fc12cd600c8380966740f493d8e6096333f541ca8fd89623037c8944b09a0fa41d41d68e7295fb0d843e24af7a212262a578d0271ec60a647ee4ae98886101a26cc22d09b128e612e91ac919f) (ReplayFast.packedGroup 6 0x197c07585af1f09197e2b887428b5f036472484470b2a222a1facfdd030206141fa45958a7e199c32e8669016235d41108b688aa718cc7e7453f81c23f640598d751aee3f74277852d1fb6037c7e7853f1faa154c1e08b55070616ec2ca455381c23f643198fde8a7f03847ec8fdd08de14fc7eb80af016202cc0708fd904523b2c06f8fcf0b5e08841118fa9165a154a2d7c0af016202cc1148ecb01b239242238c368b070f342ea453f81c23f6406f8fcf015e02c405982291d960364724844b063e104429f878f0e3e1dd428a83ec8a7f03847ec8411088e02c411082231f5236742ee83ef0ae21de2277cfdd01a63b2c06c853f09de3f5a29fc0d91c9200ac29f80e11fb2112c223877f01c2155c7ec45718e2e2bd22abc40d082a10141928fd28a7f3f8429f80e10c623f622a9c6311fc114fe06f8fce89df392401580e11fb2112c22384110efd111e0708fd901660e1c2238fdb073a0e447e98cc51fa9111e0708fd90166111c2778fdf073e14fa277c447070e2d5422380b31fc213bc29fcd791fa513be0708fd90742392406d84bd8c623f3a223c0e101b21f32200c575175d0fe661b89fd04422cb47d443f59f0a435c7a643d39a2a344c36742978a8e0a5a12ec66d0de633b2123c683059e2ba207ac3fb0ee2199407a41e18d42402a0c9c557139e173c9ca417f8b5216b4232921a82b317ec163823b01261002081c6890d45033e28683d28023017403d801080b70eac3bf40378cbe27fc05085ff006e27c4582857706b2016c8bb84311b321cac39a86330e11016e02d8075183a02c40bf405b8d62197c32b86ad0d5e1c244e383e521fe107c205876f0e6a118c1c985a71c861cfa01bc6b90d621abc35980a1081a17fc11091d300b607841168575046646145798d3b08861d541f290ff0ea21dbc8c5872d0e221cac390873f08ae00dc55e8dda80b71acc35791d3014205640ad86bb0d62198c32f86570cc210342ff822104ba0d641ab8a7d0e221c9c394805b019e08ec3908fc9006a107c3f0873b0e6a1cfc0c08246819f1acc35791d30e52016c358840d032610c411787310e6a1cac22380cf047e18c439f85af0e5e1cec18f8b71030212f207ac51109f9028605080f5021a040c2a989ff041a009a081c35707f103d6050820f10fa0b1c288809902f2062405081030d5e154c4ff866f16ea083c0d180f50dfe20ec41890eb01fa19ac3708209051b0fd432541038142144433782c716ea1abc04c85ff0a7e4814104819881eb0b1c288809902f20284357866f16ea154c0d18e630e1629bc07a80fd01f638ec33586990d2e04e2050c1a30132144416385ff014234fc8c88357020605e45378bcb029605349444103814234fc1ab810d0e1502860d1810310da040c4e785830206210431d81950346026428882c70bfe19bc086817901ea052c07e814d01f629ac6e38bc1218602841ac857109de19ac146869713b1210608181a501321444163828d116a04a40bc8511034602642ff8a6f15360f2c5e5814d10810a360d285110346026416385ff025605e45378bcb051a05340a58bc106b248b405f89ca916b040c45a81a50a2202641638583021a05e40a680f5178204e41ac84e6916b068c081886d94de0a3604c8511058e15d45e589c91781040e0d08195034a068c04c8511058e10342ff82210cde008c4f883570aaa040c3c382db0fea116c3a888c309de2e0443683872492081c0d286ff07ca008c418812b051a1b8c55588b5136647fc462caab178e2cbc1658b7291871acc418812b054921b60d185cf245a29c4537470b83462f2c53742f18d66498417846d38c0211f461c89fa8d6f050c2b44597853e1c3a259c99f0966267c28d91a112f64d0c2b69303135618144d480a707ca0fec8528994896713244c4433d883e0d8216ed05915b63d9a12ec66f0afa1adc3354015802a0484259833d0df200542a086ab0df21a9c2cb8b77027a1964286850f0d960b7200ac33d118a2ccc19e86ab0df21a9c2cb84b30a821b34287850d0a0e231432e81e9002a081412e90cd16ee06c46828b7f041e2aca00ac18b248e04740d8801500464414369870b09ea21b481390210962409212ec33d0d561be435385970cb21504286850f0d96097416ec5d511fe15f212ec6f9067a1aac46285410a1a0b7427a825c85bb15d41b0425d89660cf435586f90d4e165c0f486590cb623142a0825d05ba007c461886d1a8a083c50082cf13a509760c6825d03620bd2461c50f05ba2b3c5648af09137244c49589651432226a19ec6f90a821b2c366850f0a1a12cc09888c5118606ec0f4833d1a6a095c0d88a170b66154c27a8337085215d411d8a1d1a8a325250bc4b30df2150436588c50262230c0dd81e9033a06c417a8123003e21b41078cd0867b154c37c85410d9606ec283850d0d9a1e343518d070cba44145b78123017a0cf40d88b7f0da62aca462c6f916aa1a8c344912a9187231417f88c2918b1be42a0850d06c213d4259854d11871be42a0850d06c213d40d8894e8a9b285c49544b38df215042868ddf16aa143c9458ac302620c1c16489e70a0e1b343658ac31a5206bc09588c509ea01a44f184b3118615f42a1891312ce153449548c59bbe2b0c69a833708520d842ba823b19a20bfc64048c391860bfc5bc8a5516f628e44624a818b36)) (q (ReplayFast.packedGroup 6 0x2e3c207831d1c961c4c2b387751f5233a431985dd09b23f3a043c08701363f72043c0ab1fb205ec0438fd30316392402783a524123f6a04dc0ab1fb205140bd90f70032111c792818b1c92013c6ba8d7701d2216457a80cb1d963f3c07783150472026a074c03b1fae1144074814502f643dc01180871fa60c742238f250316392401687130e2a1dd43a4834d07da2dc42b184e91f0a01a40c48157034a233a074c0ab1fb2051402780e8815700ec7eb80871fa6062c0558e4882f7021c7e9818b1c92051401d8fd708ba3f64055cfdd171e155c38985150b7d021e0c58e49028a0c8c55390f7265a3f6405f84451fc23f740438fdb075614b40bd86310346476c7e74087828a0c8c87b932d223a021c0928145154e3f647f084bd1fba3d340c2818b1c9203347f080bd017e015c01d8fd700f605f43898717015611347e88309049a0bb410c8f8482fb3f747a681850316392406684471e4a00b402b8859033e3f44124846d0ec605f411087971d95067e05f8cf8831704cc0e1417b80763f5c2238f25005a03342ab806b1fa61c743b28473081a10442148eca828b051409281b682ab0adc8c24145940e3d32078c27d135903be21984c11c0903a622e8740819303a47c240598be242ea01dc0ef009e00ec765805908b6109413d405982aa3f4c077804f1fb201647248057019a2e3c38980ab010e03247ea846106561db41e08fdf024a3d3407880c1000605ec0c68fdd1f0a45147e8844b16b609241688fe10be20514274840a81e303bc0648fd508c21db41e080bb009e12347ef85531fb103262d780ee810f111c79280e7010d016609980ee80770554077813300760e1c3b691f48077111c07781551e4a01647c28161026639247e9803b0ae210341b1405981de04947a68fdd00b203c46b180ee80b303bc0928f4d1fba06142238f2500b201dc0aa8fd30076013c7ec80c9097e112c7ea84610eda000c1c383c3047a45b429f415587e203be0e18fdd033e3b2c7ed83e502aa08dc7ec818b01dd0c3e55584dc846f39240668154833f0f940e1819f1fb9070e7ed8121038506de7ea83f51fb5067e72480c502a9062e7ed84471e4a1094613876d07660ef41df8fd31fbe341c72484a501963f3c11b8fa90ace26220aacfdb1fae111c7928e49005a015c02781b71fb20eac296844b00d61c4c38e87810eca12d42398f4d081a0d441878fd3094a12c47ea929f02aa2a3c2ee83e30b0216640c58fe1018208f43088527033e21543b043519fae1184077430f9fb606dc16c876d01dd0b667ed8fd9096a3d340c580ef08d613ba0dbcfdb1c92013c22d81b70912116c2238f25005a013c6ba8d77081a1094210841f08463b2c7e983a500d615c4389871502be05843af91951f0a12d40018f811e9a08f417c830f061634f47e78fd105460fe40c382d90dae3f820dbc4691fb6111c7928e49005a14ac0db840d08f6109420f8ecb1fa60e94252806b186e1c5438c81b10e921d9c5bd835109ba099c2e0863c836f116c7ed804f096a3d342588fd5253e432c1958a8f0ab2435c0db819d0c2d0fc61f88fd50b5f3f7425f808687e30ed43b64363888e3c947c281611c9203140278fd31a321ccc7ec8fdb08b609ee29d8488836f2a2c1c2879b0cb616a20cfc19f06463f640db90f7017a09ec2358fde84f7067c7ec8323036e1db47eb85af265a3f8488e90f702d202f405f804f1aea35dc3188fcf04f60d8c1b08ae71556172456843638a1a0fc4220427b8646012c87483630a1a0c3c13d45af881a10441b1804b1d9506de7ec83b7076a3f7c0db846b809e18cc3168fcf08d63f820dbcfdb1fba12d40c58f4c833f14ac7ec8fd3036e16bc0998e490aae3f5c3b683c11fbe3f64319819f1f9d16be0db8fd30a563f647ee844b0b5e04cc72445af809e2e3c2ab871d1fae1d943b68a8f111a0f042068fdf0b5e4a7a2abcb8f226e18820dbc1b70aad16be31686171fc106de0908fd31fb214ac0278e49171e055438e83e30eca18847eb8461151e06dc2cc8fe10c62092c7e7419f833e47722cac45d239915c657a80c51a2d155e7ed81c383863d3229fc06f1c9113be1db8fde888f04b47ee8fdb023e12d47a643f589623f720e1c4b51fb905565c7871d0eca18843b68fd681f72e3c207831d24ca1c52078c4bf1fa903be2588fd4810f04947a6404f9fba14fc05980af016208a476580ef1e4a03c43a1804f044216547c28181039a085c0b080e91969013e0788723015e02c405982291d960364724802b009e03847ec80c31a5a1e3c0438fd31fae103491b40f1815e02c405982291d96036472484470ae103be0278fdd01de3e140c0853f01e2070c05780b1016608a4765807701b2392401580df1f9e03847ec8fdd0896111c57a8b450e2a090412191951fa23f8447882b3042e17c4110878f1fad03c605780b1016608a4765807701b2392401580df1f9e03847ec8fdd0896111c0618fa915ea2d141118715048646547f0878f010e155c7eb40eba3d234b2027c53f0cd203847ec84e901d603ec7c284ff0d961b3428480d31d96058479280df1f9e03c4026804f1f5208ec7e98223082a23ea078c53f09d203ac07d8f8501a63b2c0b08f2501e232f207dc53f01d6057c07d80af05720552075c0e11fb23f7422380d31d96036472484ef0a5a3f6c1fa81251e9a) (ReplayFast.packedGroup 6 0x8462698063158626844da89371932018c26989a1158626d4482851b126e251c107934d1361021610884bd0df6437c2d98063010a173c48283371efe26a2042c4d300c6268425e8169010a098e0318ac3086626d2108c2c309a61bec353865700c619b4260821109b2137c91882a9181e180421a811f18623d0c11d83091342262c49b84c904c5137e0d188b089b3084437d90df1a6613641f38bd889b3134c0b48063158631dc26c42118df6437c03183370b9e084226ec471056113662948f2e89a706ac25e81690df6437c03184d30b9e13642489181116e319457544d3897a05a403184d309b3460458344d3897a05a437d90df0b661a9c03184d30356228c958856b12fa1d2c48244d3897a05a40319181164512f625e8063151912f60318ac3156a06c4984891a82d312f4031891f097a018c0d184d3036205a2269cac300c612f40d184d311da041c62e416982d2239a269c51b09a6132482844d380c6262c25ec4bd1586264430584bd036215b44c344c184b23d1418b44bd8982041c25e8ac30346229a260c4bd1586249225ec1b1097a4c0c48d44bd820e068c981889e84934c0c4c340b7849202da24bc00f111112568e48944891f17044d9448184a233c2239c7c5056111ae2e7877c88cf23ec133895088c32b4c3e242e9a3562512145caab13c104be28d833b26860a2c09784f326123112145c51b0cfa1b64304812f05160ba49848c5e85d30ba428d867d0db2182436e82cd025e119c4909309174631dc62791aa85d304bc230934318ae2aec24888d5124104be981846702be0ba423986d1025d0ba6636846705d23a3c302856c85d311ac1748a1b0b9a1a2495084c70d461bec64c8ad485d311ac174848f0d12119c08c8559054615b430284811abe04043dd448fa60611ce279930918850ba6235846708c2057c15186d10a560ba4097ce81025d0ba61fd85090cda17e435786891bd619a446e88b305d111ae2339303051626cc28d867d08d613cc4cd446b9d1e181436c446188ce1184239848f260615b427486d12492398c0f48609193211aa247c46108e6119c73192490a3619f4981848f11a24cdc3048b2a891f4cfc63a447388ce1184924828b260626ca235cb1318c62caa230c51b08c2119c8e182d30a3619f436c93430c0a2bb46318a1b15c9119e233851b08d64c0c2398c7d0b2e2bea239c2a30a3619f456086dc88d7057c219889a88cf0a2c9848c1a88c311c4267852e8867133c219444d90b60bf21afc68906bd112e163837282af055c21143ed8aa20fb2223c50f0f85041626f8104886711c498544298d7e320a205c65308150bc635882f085ef02f417b44258f92307a211c5511a450ad635992be8323064415a41198c2a0462210c32b08c2454c2ce440b8cc216ea1fcc55f16190bde05f82f686b737c407443518b921252158c35b12d2259426482b100d24a844b942b186b60ac44a0889b06a225cc58c867d034620d44a7435191360fe41ad896912ca132444d83510a22142c4b1851912cd0d4617c840b0de61ab4158894111361f0c1a88b4112550d6e15889411136102c37c850f084225cc356868700d21f0c47c835b1256123c4a744218562250444d81ab10ea253a158c89b034a0ac44b9842116324a6a210c2b1113615341fcc1a3129d0ac649580691226102c1fc896d056225bc2a5868505021c344b242b1881619b444d86f3082e258c03482c10d6617dc3dc880912ce25a44b285150561102635786b1001e1022205c97104fa134c34a43f98b921a240ab8a950d7e1a8c26385fd12c622841a1896882af17246a589f102ae446a1fad2ad066e125c14a426184c224821f8c27520150fb634485c913e615ea1e1d2030c6a103c2b4436384ce25821a8c78b129d0d3e04389b8869b39343508e5682d3041c4c3416382c605a437a8c4d11b249b21a5cc171e350c7666981d99c060e3c6f6408389c61d3a000c0c5010600020b1c1b10dea141c18e87ad0a0213f429d813b0312196c24f8c4913ee053c55584e309c204d40998163066e0764452431d83621bd438190dd0dde196c8648a8a82c71f145f38a7702c6236a18ac1af033a278a176d181163d0b6616183728207172408142d18a1a2b2a14bc9770af109ee265903c849b2b8c5224249a04a40841cc8e58847b22542be42398aaa15f211bc9c51f81086659f8a2e84232bdc4b641d992e2248c4c78ae11f55070e48688f503b224d20dbc211135d067e55b8fc2812f0afc11d80970317082c0134185840e1b4a0bec609052d05ee554863e82af17fc71c8a950376014490b40fb876e4472077c267122103a607780fb01d2484c06440ef8192055c5d68c2301de099c07488fd11e6190c08381a508cd055e61180ef04ce03242958a0f230d05160258b6481f70a8448181e704ea3eb4077c301184503a606485c112b2240c18040c984ea3a6c0f38ab705423eb2055c6f71e91026e232845f07b1021e30586091361013e0588251176100ee7ee803b1fa6051404383b301360b6201dc087070e111c792818b1c9200b401d871500dd00ee2238f2501363f6c252818b1c9200ec7eb831d028a021c016838701f63f641de8fdf069e3ea4027874922820d2c20684131d964ae40af816b0192330204dc087070e062c724814500763f5c1dd83c1076a3f647ef8fd3019a))) (q (q (ReplayFast.packedGroup 6 0x28c05285810b4a3b4414c875303f1057607a809502b208cc4f580bf017a0574010821f0c4601dc03d80bf13d6063c75a8f0725063bcc1298465097e3be2129c07b00ee3c1c0aa8f0a8467025407a815900ee1f8496282330d120bbc3e38a8f040a09ac28c818f04a508ce04a80f50fc24b1433682331b8e09ac87584c309e61abc6e8426ba58a03d40ac807900ee3b1476481551d7908ce04a80f50fc24b140ac807900ee0bbc0c48ec51d923af436b823284a7082c03b8155045f3c0c25f8eb6841701dc77b8ef1097e3ac20aac6d711061454438409582b203d4117825d058e0554288807900ee02547628179041e43fc75f811f097902561058a3f0296056411782c70cda33b4129826b13f60254214426b84ba19ec0aac0a104a601ec03b919113d6083c105820702aa46e47798f0b1e0e1b5c135422f896601ec03b81590416083c4f5815525163bcc07a832f045e209c16788068967083c25944bd897e3ab2259c0f526e612f426940f582b203d40a787b1041e27ac105820709661ddc325810f07fa43ca259c3f30c9508ce40d87d50ff103d6119863b01420564259814901ea130413540f58c020fec07a87b523211306260854d80f2205c6d18920898301ec6fa44b380f201dc4f583fb14220bbc7648ebd04d61b5c36a8609102e20d4415426b80f6221c6c8889084670b1c3368233046b1bcc259423382b201e403b858f046a08cc1778ebd1b2a1672119c58f046608d603c8553110508ce25e8233016602c4325423382b205242fd8dc70cda142c22582330cca13ec41b85f50c2e1f1c102807700f63bcc260869d158a20842648f048467142c2fd8233046a17d410483ff0c9508d628585f309f908ce50884fc82b30b1c33681590de612cc1198079046a375c4098da30fe108d603c88111b461fba119c099041e08cc11a84230f8e4dbc4258d9510f108d6135820f00f201ec11a88630bce2212135c09304d508d6107807900f6364442b8d8d10d1056604c807902b20cbc11a854d0aa6209a197c8831b2a213211ac159013208d4430820f0a4a0cba11ac20f045f01ec6ca88451c3a212a0acc16b0a1615c42cb850b0126026403c807b04d6163c11a85af1f3a3e4c119822f04aa371c56b80bd02b2156a2d7c07908de2134700880e846b026411a846f0b3b2134166880e846b0b1c336807900f63e7411a822f14222dac7c48fa50c5e3e4434f8fa28b2f2964280458f80f220342bdcda30fcd15c603d88830ad6083c6fa88788ad7220c41380790aa738044a2454d80f214fc41188711c02204a29fc07900f6376427b8dd510350cbe03c884710f20cbc43044bd9b2a12f2293ca0d0561134e03d88791bea220a25ec07b109a37d442542f189a62a7c17882c70979146676a8f190b223bfa279d26125120572178c07b00ee1acc358815b09e60bc467a44f3a37a056a269c4d3237e056a269c16709a513be3e3807900ee27ac3dd87031d723b242c885871d7e0ef476344e18dae1f8c133882c89bf01dc3ef8daf1051134e26984bc89b3040c48144d38582134c3f38dfd0fa1134e03b87d50fa636bc40642f1a5120bc20b3c1670f9613162718040897b0ab4404416782ce12f43e584d30fe213149bb87d510251316020884f09ca20bc262887089a701ec85344bd82ce01e403d858f10c10ad624c807900f613da0b3c07900ee12f43e5866d0df60ad448d8987055a2fcc0b387a6856b134c02086fb0cda136415682b517e6142426f87a309ca072c3d044df8a161e9226cc041098e0ab415a850909b2137c950885e89bf01e403b816689b301043f787ed09ca072c3f544d38df619b426988110fca01e403b8167055a2fcc3cf44d38faa1eba1a5c7c700ee0d2c2698ecf0e06161476c434b8f8e130403b87030695134e03b85870b1217c478144c180f601dc66c8ed0897b12f43fb84c10faa2062260cceb098237843d444c18fee01e403b816710b912f63d784bd0f3a01e403b93770faa059c40844bd8cda1bdc16284b3855a2daa24ac591173911c624a891a87631acc2f042ed85da246a1a7c099170234fa16dc1c104750b4e148828312950aa674d82fd12bd09ee6848d0b0d9d098e3b48d2c849306fc6814169897e3dca04dc0b123f5010614f8040810b1e3488e83a280c7026c646404180c62b0c4928041228e018c28d81b11235018e131808500821bec03190df02d206c415485cf125644741b7827b04910aa604281b104c60cdc020914f2606267a131c085066e010437d90df1586098c2e7914f135d098e0d88ac304c60aa413181b105a6132c4c342d3899e098a154cbff09922fa2131c1b1010a0cdc02086fb21be16cc56182b10762269a042cac302d224f437d90df04c6173c042426382d224d40b4804104c60b0c0e187aa84c7010430586fb21be16cc353867114f61b6a108c2c3045a0c5a0ffc4b3135d05a60b4918082530e041c1802503fd02165618063008204a415881691c760212094c2b10dfa2b7c8958b47221a0d3c81b839d209d0216327834f03d240dc7989055074a04a4733404180c6134c4d082630df62b0c86f806302d2134c04282110b9e0104353865915d6470c16482d3169e0af418b824b01be09dc4f682da8083321460584cf08e241247968adf0dfa010466f42118df612f40b4806321be08442d9856b1351) (ReplayFast.packedGroup 6 0x1a2c4d980fd029206b424888d5114a05344a582530a96072a0a6c687144a0b044cd8515029a0a8474d82751fed053615186870cba0b8c0a641ad80ee17fc0a480790d0e1a2c4d980fd0cb209642ee84910359096634381cb927626dc0e98980835b129c19b857d0aee07442d98949165e29e457f414980ee1a1c3458149179a07440bbc9491275052603c80770d0e1a2c4d980fd0292124446a88a5003a353415488c50a964b5449d414980ee02840a440798d0e263a03bc0770d0e26b203bc68712760a04343868b13661514338898f0922089c50291b51212252c10789b680d301a4555807880d301dc0d6817702ce4a2c183877d008204cc96285a308c201a20bbd2c500ee01c4312846525160c1c23581ad0efa01040998176835b4a2c183877d008201dc18184c70d5a0f342c185731c3614dc158914b12f2072c4c3419f96a20ac20bbc5a308e501de69486f705ca4b14945861d060e03043be8c9b0d4a0364070859915fa01a2038c6f70a622aac0d68299054e0ab40a1819f044206b414c82a7055a050c03b82e32242096415a8aab13661bdc17c8dc905b226044d687ab03a20c140bb8799068201c203bc2b50dee0c5c03b88a8856b2aac161819f83ce067a156c299035a174a153c3070dee2f8c37742999a522f8496241ad835a2f8c0d885f70cde1bdc14c8bf3166e1a3c37742998bee19bc37b86ad0dde0c2c0d1851284f3117c17d426b86522e6212ac2710f79094e3408bf0849b10dc5234235915a275c001867283131bcc0c44233853e1df2002c00511c108be0028a34843b0014531421b800a1c020dec0050379085e0028760841740c42ba8fbc83f30d8c48541e18012074485141d3a56e002201bc5ff0d5e00dc44741cf8b9e0d645e186590d51071e35286bf1529064661f823a82db06444ca81c7133a1bcc0b6838709c6040c56981e103a6265c1b781cf07e107864988919133a1ab43798447113a28644c241cf899626120e6c1e1201d071e173899c8323261484e816c831f0a0c15341898d0e20120b9c267044905b64ce816d02df2aac4cd416d94920ac44aa816789ca01020b2c34d1ca905761c882b082b30e2c158415585b63472038c03b1ff208fc7fc8e65019609b43ad8070829b479409d82bb12950526343893b1246229450c898e81fb1a1c4b540f585d2246a052c949049a0a52051cc591245025612682d280ef06c403b407b955624ea03bc68700ee01e649d8923131e28640d188a480ef3ddc499891b1eee261c8c081070346227a02cd0570b1240fa005c33709550026237864f1e3e0cdc2d9878917a618d2002caab02ca1e743e5816705e2001415a87be800b0014160866d046a0014004801d0fb21edc00588830fba0ce4403400b9bfa36543eb4005800a002c004807b00ee0bbc04a80590fa6206c3fd82cf1de6099c3e08ffe80b3002c04a807900b23854405409580f2203441691bb0ff9016602c80790cfa20d42bd405980160292002c095001600243368077237e1eec02c92850146086c27980bb029a13ec4638689023a2a3c3e380050a3208bc07a8ecd0b223bc207ac6d7105a206c165880a800b002410d821d039e02c44ba807b085600142be84df1b221532051c09502d6002402c80a301ea01dc78c8f0f0c6209d476f40f5814617cc0048059012a116c52c80771e3200243dd814904f23b7c3178f1701fa120c07a848a81fb01dc0ad83bd0a321f1a051c5f3001201643dd80950016028c07e8159029209e40aa4149801615ac0a488b302b61f1c305853f10e1056e344908482ab116c2f980590f7646fc33684c302aa1a242d485cd17762ac20aac5f3250a01640ad8771031e0554547820a82b71f1c26185f3250a1eec336807713d2085c5b48021023a2a3c305834b105a1f8c4058c6b0d36099c66e8d2682b303f405185ed0012025413a8009001615ac94291bf0cda01dc0ac815b0c6218b4770816f02da321a0adc07702b214b43188edc82b301dc76d84e11de903f60b580948147028c04a40f581621dc44e140a38012002c2b585ed02d6028c234851b105a4c1c3f140a380b246fc33680771e2214b478a816f02da062436784c30d3a1a5c8ae897f1dc50256004805900121eec0058079012a086c10e80bf004a073c6af87c7151e028c052c56b0a361f3a051cfa71f0e16447cd4095801201e403b80951d8a3e9c52c8fa10f8218c47c540958012025413c80a314b201e403b8ec91d8e18bc75d40a38012116c52c922d0b9a13ba04ac5ed02b60024336807900ee02547618fa501461f047c4862f1f46034c0b98a37000a3c8c34e8f951f3e129463d8267103d028e005856a812b17cc004800b0ad611bc04a8dfd105a207428b8771104502563eb87e30ee2145c3ed400b80164dc494592c519c2071a005c0a30012095400582ad1455002e00486f300161ab433680948147002400586f30d5a19b442480958bd628da005d28b0de61a1c03b807b170e27ac356866d221e07347838b03065a121477c84bf1d690026336815901ea025411989eb00124a2c96289e7129a064401080fd0dce087a004c15d02b208cc4f5807700f602540048ef310a22002004c07b046601dc0ac80091e1603d40aa8f068013056403b807b046602544f582f31de6057407a818f1d6a3c1c25f8ef9191a01dc03d800b0012)) (q (ReplayFast.packedGroup 6 0x72e33781ca833716040a141838306066c02783bd0776389c09182339a5e12d4715419b809e066c11981231a5d08ce70184bf1c55066e337866d0ba6013c54986510c9a19b42d882a103361ed20f7cccb03b312c4667418385622e94137866f08ba307c87b41378cde0c9420f8368809f013c6dd812d80a2011433786c90d8a079c60f8d6906d210c416d404f83a2011433786510c9a19b460f8d9b1966013c6e485db0ba60ef41e883870b0236f46e2812d007616c4520844f1b7e25ac23d8404825b01146cd80cb1502372c033c45703dd013e336866f1e1219b413e8176808b04b4027866f0cda176c027804500ce312c669404580ce013c328864d008a08cc9978cd300324352022c13700ce013c337864d0cda44ac2eb8e0319a636643ac804504e6117c8ee917f04aa433209bc067009e0ac4337866d03b2175c0c18cd301b6307403a8ded00320e04701838b1c4e04dc6e441d98466019c027866f0ca2193433685a9154207646a18cd283b3036c03a801918dd019e0ec804f00ce2e9433682b1154e09ec13b821b8a76139a033c04f03b21db436386c500ce08dc22040678466013c0ec876d00ce0ac4337866d06c20e8c273852b1a86384c70f85571bd907660278ba500ce086c02782b10cde07641b0840d04b22ef42188bb719fd0966337804f06c2103410d82b1075a0e6c6fb8431176e33ba0ecc06704b2076213dc3af074a37b213bcde7074e389a138c031005e3562129c253107e09be18e825984b239fc65f4259871a0e6c65d425399fe33bc1cd8c9c846f2e1421c421b843608ce0278ba484370884096821195560372096c04f01cf19bc3368d42808b0ac4363866f0d8a387c66983891bda0d845a987ff008a316a071ca43179d013e027801a81932aac40a404f8622013c06a80c91965035609083c507ae34846de84b91b89032618483110cde1af40648d550422079a064c1b10622013c1c386c70d921af433686c5185e37145ea83c107a204b40928dbb1b7a370c13d8d210636112406680e7043607bc59d803a809f0e1c0278aab0192036c07183e107ba131c06a866f0ca2193433682a9184908c62d6814281ab0cdc06a80e301b602cc057866f0cda09c41198ab701ba329c6718d5b1ac2263c0a18af508921604389876b06ea126c25340c9849609dc11b86c504623f1c337864d0cda050c46680c8846f08c47e38aab009e193435e82591c56094c0d88d0d046d096670186510496193413782590cda26cc10190cd1b261644718426f8c9a1af434786ec84633f1c55582ad01ba032455580dd04de013c363866d0ca608c41018aa10c3a118c0d884fd104a38aa118caab009e194432685ad115208c2156c04f0cde1944326866d0553050c12cca930b5903260cd8690809f092c8ed81b115561b14027866f0c9a19b412c80c9028623341548c0d162219b4348820f129619b43378f09050619dc32982b5055a37ac43782830ac90ab61568c2f23410ad6336866f131e3c2432982371072460c14342a9955619b433789ac84b319b44d240c986223722027caab0192013c337864d0cda0dec5a68258809f032406f804f04de066c06042878cda2292027c66f0ca21934336917f0ec609dc06e804f028503261c3866f0cda1b1468d828701b6038c06a81af05524a7c195840d08760cdc6bc80c9056a08846698c3719fd0ad6336866f01923c244c78221255e25ac61042a98d8e1b1421f866d0cde032411082a91e12263c15682b5198e382c67b8413255e222a15ac66d08de2692156c66d13010aa66698e1f1c260a9e6d38cfe850f346c8ee866f0ca2193435e866d0182093c128804f0dd609660a1823084a7194432686550ca60ffc4e042378cda2f7a119c66f0d22079a06ec66f0cda0372118c66d03d2077471841cb8cda050a0a4ce1f19a60524158417b95562ada0a4cbbd195a0e846f640fd8a8e0f0a067c2371f8900268f58008814b031c111826c812b059c15886870df608cc2d991a3130d01e628885f90296085415c826b004d01de48d8ce512890156555868712462aac343807900aa01dc2fb868b0dea196435680950bb23c7c14b81d123e2111c052409580aa01dc03c868703961bd4067864f1e3e0f341e485410a1e0252067c07900aa033c03c864d00aa01dc2fb8c1103a21a1c05240cf8dea0c5411886ee80ab01e40d88054812b229450c893a80cb2aac49140559556025403c81630d0e21bc34589b30dea19c43268055148a2ab454e892114ca01940bd8265139a033c2868601035203f2067c10b1509015655589b30292033c02a8b26819f2aac4d98149019e0a048d240cf8b6a058c5558939162e2b7430382650e6e453c4f08aff066e033a04ac68704a60964143892300f2282c343816310de1a2c4d986f50d5a438c4f08447057e0252143c687136d096612980790d0e072c37a86ad04b224e44908a330502111c8c188ee84b31a1c03c816310de1a2c4d986711246152c02a8163162e1cdc57f42538d0e248c03c81630d0e1a2c4d9865904a624e458b86070e6e2bfc505825915ba09942d985bd1ed22bba12cc6871a9a0af445c8f4f1599094e14086870d1626cc03c816310de46d44db41cb8d0e06b6555898e829b143c2254079955601e20a4c5450a96323a07ec28714a101e634389230d0e269403c80770d0e) (q (ReplayFast.packedGroup 6 0xe5415883db1736369418f805c80d701146d98da9009e354433786c90cda1b1403e80c2809f0114337866d00ae044c12481e71b3e00a4673822104c500d60228035195e00ac6d483ad056216cc3168db50b4a0f8409a80451b3600d62d98581005600d431786331c4216946fb839b05620f74027805780a2044a027c045176a19bc364866d0d8a35840178d6f1c162e6c67b823b04462fdc55b4035805618cc663402b809e00d4093802b00ae332c0ec806a80af049c01a802b009e011402b8dad1aa2367c2b3806b8cde19b46154057806a039c015804f007a0e1c337866d019601ac389915b00ae01bc0a1858112d611ec55589ad131e26041a38d59173e35ea037c0e7070e013c015803d019600d4035871b0f06049c063858114ea18bc6b68def0ace2aac2e340638b6a123a02bc04f024e359401a802b1bce159c337866d01e100ae0738127006a013c1d9802b00c6015c7074063808a36b46b286c90d8a2e6c551823b19f62aac0ee405781ce049c0158ccb008a36b40278d65005e0ecc6fd803517ea1604063402b805600d42d980e70766049c5b381a5185d00ae02b808100c6013c01a80e70766094c03781371ab6338c01580e2826f1b1402286c9047619bc1f383870cda00bc08a8715232a038c677822309d6057c6188aab0536343a071c66f0cda066c5fa406f809e00d4022866f0cda36846a8802f033635ba02bc08100c6013c01a80e70766015c0e58387008a19bc336840d08f611d4218825300de36846a8802f1ade16d4071406f80de00bc08a87130e2a1dd48ca89fd19de2fd4227831f0b0216141f78a131a01020603180e7070e013c0228081081a107c2188d5d1b4a0954679408180c6013c01a80e70766015c0e58387024e16cc022866f0102035c5b38b9b009637cc6ae8da506d200bc08a83190e261dac1578e1708be0662040c063009e00d407383b300ae072c1c38137009e2aac36280450d9208ec337866d01022adc6714081955619b404041dd8b6619bc326866d0446490c514413784a601140af81371aba369467985a123d213aa09bc6c70d9204dc33d851e839716cc328864d04b6169c0e5419983321222031c0e70766049c03140e781ce00d2093c0350cde19b40938d4283b3329c2b38cba824f0eec5498056818f072c01a4057806a16cc33786510c9a19b4118403580ae00d41dd83d11c0638ac25f8d2f024e372201ac057006a11e461780350c9a1954329865108b6270402b847908ba1b1422f85f50d7a1ba4336866f009e35940638e291c4a14a40ee92a513a9061e5558a22830719bc336817a80df01bc6ad4035806a038426b412d9ad6011433786c90cda1b14061c23b02f5018e0f78cbe80af013c337866d025a176c6698d6b1c4e018c1194035806a015c66983d11749015e01a80570b0201140618183070e0eec1e383d11c0637b46d9831b01961684389876b06ea11547154183806a2e9409a8dc8825b19b410d40c3806a013c337866d14da35aa01ac04f025a00d46ad8d6500df12c46b3403580de00d402b812d197e0764063406f806a0e1c09680570b020114017806f1b42380c6e980cb048201ac389915b173e35fc2cd8e07018637fa037c02f00ae04b401a80c7008a01bc1e48db31bba032c12081831c5501be0178057025a00d4063804507be01bc6e78d9f0482032c6f48183830e060a037c31b045e017601783870b02011403787130ed6456c1ba805d08ae35c42cd8db480df0e1c037422f863600bc1c385810c9a1af433680cb00d61c4c3b5915b09620dd422b84b70db201746c7859b0dd630144dd40c7870e16040228e27199636b46fd83c9005e032c6f3806b06361c4c3b5915b06ea115c714859b1b1601760dc8cb0806b04b4027866f0cda0ac411780350bb6389a01ac2b1008a19bc1198caf196e32fc120805d071632ec1b0841f086210346618c9d089e00d4063822306fa061c66742338562011433783a50732378c6d08361086210346778223176d08be6538d5b07323592096c04f025a19bc33683bd0bb504b66698e2700c62e4c6178d6b005e01146d980cb070e01ac38c87670d8e1b2435e86c50a5604b41e984a5061d04b608f823280c711741588cc504f5015e027804500ae04b46698db31ad6377471580cb048200bc0c3806308f60ac429d8e27030609ec8638e0280c7015c29d804f0d7a19343768057025a38ac6ee818719a635ac01780451b66090406586c71c4e060c701845d218e121c13d806304b1060e1cc8455045d015e35e864d0dda013c02b848313d20e1c64b812d04b1015e35e864d0dda013c022866f0d9219b436280570476035c2188a59030608dc158848b0ba2117418e42378d7a193437681e9009e19bc336826e80af103435e864d0dda013c337866d046e323402b826f870e174c12cc04519a636cc6b58ddd1c5638c4065802f0482030e0c38459045d015e02780450cde19b424585d10186035c6698db31ad637747158cff1c62015c0178241030e088c7be4255986a27f2129c045019603146734237881a013c022866f0cda111422e8475056217441298cd31b6635ac6ee8e2b0056031c11180570482061c1be412d8cde19b42e9403d84e232ec01e8ca6809f04b402741838ca21b1463985f4809f060c02781d10cde19b478482a1034609f44c79321050d) (ReplayFast.packedGroup 6 0x2d7210ecaab16c1086e55588c884232aac46041f59556252a0f9caab130107c655589cc83df2aac48441df9556257a0eecaab1171076655588e283972aac4db41c98bfa0d5c11c41c58e4a00f20aacd990eb205520dcc873056106c65fd828e8353083c49041858c0210fc60484388297051c0a58099058e180416d8184833318c47fb412d858a1444096416d89fa00f20b1cac11475041619f82b08053132c158401589c6005411580291bbe069437c835f0b9e041402091030105041647988f51126286447e41038a8a29ca041cc2312b21eac4ad401581060052014c4e30052020e29c874e8053058c27180831bbe040c60f80292589040e37c8103020a2b4a0b1c4e30332066c041805109c6377c2ba81eb02c61a1c356816c833713d41ed82b08333138c0988ac28107020c3438cfd1df5020e343808303060cca041c1990106143c28685391a52034c0cd92c5180600520cdc0c105560a4a0ccc5370105060e3658bdc802b0054962417d82c600f2000c00104d501e60008078829b00040a6417b800210820b7c001089505b600081c482930004421414380020dca09bc001246504b60008b74824f0004608411580022972089c001082d03ce000878481e3000467640eb80022b2a073c00118cd038e00087e881bb00045b140d580020a12066c001181d031e00080f28187000485f40a9800206a2052c0010391028e00086ce812b110422e935880af142401ec05712aa068c01e40818b7a0ac203ec2cd19c901be16b82d5043901ae1508e9880bb11b4158403d9556266c498803d23f205b402e4067868a0ac201ec03d12a901764c9889d007a015c52d909112a5015e498816f05fe0b24167928b1339013e00082d0807b00f40b7404580aa4d4201ec04109c6059c158829f007a0114544909d152e2afc54c89f50866248414c899c808b059c158803d008a010426388d71139011604a8433133900f648d88e5161e28644c3403587c20f8c666837706d100be0be8038800300bc0988000805f0004337802f1b8600d4158803d073e0e4c6dd8b8b1b7900f601a866f0cda2fe201ac001006a03546e44035808a366c01786331b8500be000866f0ca21934336802f07aa0efc1548dc8805f19bc33688bc80570e74158402988ca3322000c02f23e600ac0e08d6900a20134014866f03ce088401e80350cda013c0008cc7193a32ec31986311a5a10546698cd703e2166465f40018d8a1b1c221866f0cda015c67b8de51a222d641c3800100b72aac05140578b0218cc31880571bda35ec6f78bfd0b32378a02bc581171e1c4c38a876b232a219c6968cff1a021664677404f808a36a46578ce71b3e03ac5c7402f807a160401a802b008a19bc328864d0d9219b4362805d1b5232bc6a88d71005e06e402b85ad009e36cc110823b1a8634c463c81df06f21c4c2e0856722b6263c6cf81f300960ed405483691b5a1034264805a80af011402e8d51006a35c40dc8caf00562ed46d4866d007a160433785b30bb6015c1c382210b42077c389876b22b607cc5d085991b42219c3c883210ad101763368035007a160401580450cde1b24362805d00ce331c65586330c622e7c6698cd70eae176c02b85990ee60e1c11d8cbf154a219c61d4067807a19b401a805d0b0200ac022866f0d921b145da80671b0e18cc3188d931b2e176c02b8599070e08ec6bf85a10e261dac8a488671b062e6c6bd4067807a19b402e802f0b0200ac3378b9f22b61c4c08a83871a6201bc2ed8e1f025a2e3c5c28dec80bb160401a802b194e353c6b08bfd0c6618c46ad8d6b0b3235b202bc03d0b0219bc33685db070e015c2d980350056011402e8caf1aa235c45da81f50cf22ada02ec5810c62060c6538d4f1ada2ff42cc8d5a80af00d40158045198e361c02b8da8809f00f42c0803500560114337866d042234c40278633198e361c02bcd61176a28c45cf404f8cda19bc022817b1aa100f601a802b008a19bc33685d30286334c6d98e1f1b262ed411f86311c6205241c387031c2600f46b585a10e3630943ae82f904da088406e81b1150500f633781e723e608841534035840a013c01a802b00ba00d4035806f00ae013c0158067007901be015866f0cda0e1c2ed8bbc80cf019c2cd821080cf0ac4336866f01d20be40f385810ca219342d383cd00ce18c46b68e29156e13345d4891680cf38846fb8d61048600bc08a87130e361dac3ae8aa5014a382c5cd8cf6807b19bc035805703ce013c01a8581005601bc2cd803d00ce37da037cbbd07ba0ac201ec03d0b0219bc328864d0cda169c2ed83870c62381c03e8dee80d7013c01a802b0b3e169470f86311c61015e02780350056015c02eccd3198e166c3188cd680af013c01a802b00ae37dc701859b0c62381a02bc04f006a160401580450d921b14035859b1c3e2ef415883dd00ae08ec6b58b9b005e045402e8e1280d7013c2c0802b0cde1944326866d0b4e176c1c3806b00ce01bc6f7803100fb219c3b9871d022901be318804e80cf01145da8e2100ce3792035c0450d921b1402b823b173601ac6b08e0b005e29a408a406b8c6235b470b802f022a01764329148809f011401580351b66167c6d08da900d6339c0278d51008a32bc017802b1b5236841ca82b1019a160402e83cd1b3e351c433405d805601146d48caf1b42))))) (q (q (q (ReplayFast.packedGroup 6 0x143c04680770a660922046c50f061201dc03f808d1a3e0f9424981cb081e1b2c71f808f0c3602aa047c6cb0bea37c42a186b705950236237898680ff14440f940798dba314c36e864100f101de03b807e811704140d340778d82015437682c90a1e0c2436580190a2a01da03fc50f04560c2203cc6cb217a13c436f86051672072a01cc019000201b42fb80388033068c0ef807b00020a9c62a8019048101b60d180e480d700042fc803880a7446c0e4401980020b04093801d00320c8418b8a3f0c95006602980e50582049c00c806b0002007433380550cd20374144827f00fe17640328be52645006600c80538dee030c034401980020b04093801d00320f9424c806b00f20aec04586050dca17bc061809f00a601b40ef8173011a07c2045c2b51be20b2c045807b180e35140f8408b8466089c13140798582049c000801d042a0b8400c83e500aa1acc86286f10dda18644f186c10132023c03c9191011648b204cc0010582049c00e8055042a431424c86f10bde1814035809f0c7201b60c38173051d014e14580530461006600084990582049c02a801d26a213dc09d806d0132008c00c855f0bea1814072810b223607242bc82a90805042e10a856123e2193a072c00101d1026600084990582049c27b813b00da28fc00e80990cce17d4055c6190c95026600084990582049c27b813b00da01549a8806b056a007417082bb059202640618b570bea150c055825525aa098a055c2b5220601ec96a81f081330b040938001093213dc09d82bb05c213c4036818100aa4d4400e821500d6057c35982a301321b0437486050bde027c055802701ca05043a2810b0a2a148c1498187037a0892085d0a7051d02ae14b85b3015609941cb40ab853218d204fc2b505960ab4603807a8133028c5ab835a80db015403580010582049c00e8215147e1acc38185f30de21ba415986c1026e0a340368375072a026459e874d0a3e193c2e98bd0813343cc063809e80d700041608127003a02ac07480010582049c00e8a3f0c2638fc0558055166202640358bc90a910266924876c811b074c13e405384aa0784142400182ee0adc02982c10a2202640bc817702161acc06686e30c020434087818b05660002029c1a5021605dc17182c905e202341608197029e0c2401e81c5061e062c59e874d0a3e014a0cbc2cb032e07ca0d3c4c90619065e1f48197051e254c1a38788832f0fa4901819705560bf43179218832f0fa4169878882ef042c0bb80550de105de04682cb05e2151c30285e282170694085819701e205dc37f419782160c84117810b029e08e410381a7041e072c12083e5253e48ac95e82df056a0c540cb81c50cb619940c592450b6108be0858309029e0b04117423982160c240a782c1047208be11782ba8473042c0a782b30ce508be334803c8217042c07881a30dfd042e120808d0596083c0e58609045e042c139422f83964d1c1794197861200f20bbc197040e069c060831b06410236198808d041e072c05081770c1202341204177a16e08ba0a3c3e92579023602282a102ee0b042ff820f0396023405980bd1a3608ec049814726de0ad20a3c0a10bfe1a2c719861f1c6a485c598408d82ee0b042ff8c830bfe0cc40bb8399041e028419282c1024e024c04684890182051c17585b704720d54154838d20890e661608127147d05de0e8817700c90cc6184814f05820c840e2803d0cca0cc42ff818b1796147c2be4321829e0c241904397851e1d1c13b422fa66e08ba1cac0bd016631821c9c02925910e4608284a6835706ac262838f80b609c21c6d04b09da3e421c5c53d16fe122a1c4c9370b6a24d21c3c081126d0df61b1904c86f33d1c2768f6286eb116c036422b8a4a1454115437380ae0c6419042b187260ac21b7c38f05610d8e1ca82b086bf0e64158435987420ac21abc3ad05610d361cd82b086970e94158434587520ac21a0c39705610cfe1cf82b086730e9c158433387560ac2197c3af05610cb61b782b08657133c158432989d2128a192c4e9080d00f627f803c8643140401e431f8a0600f218ec50500790c6e1f9803c86330fec01e431787fe00f20a8c15100790c561fe803c86230fdc01e415382a600f20a7c14f00790c3e24f803c8617128401e43098a1600f2183c50700790c0e00b8c32806f1ac401b425d802a097217dc6ad076104563318114855b0ad416582ad229d02ae309868b015501ae2e5848305520a9c03542bd857a0b4448d42f9a3020a12179c22f26860bc610781ca85db170c15842e98cfa1b6a173c92f127a4c2449942e587b22ca415842d9923625145d691aa810b021415841b9994606e216bc2ff12a50b5603d81df23f2090201aca4b00690b4e1a381ac85a32aac5c642cb955626b20bbcaab02ed0b1655582d2857b2aac17642b995562b8a15acaab13650abe5558c50855b2aac54842ab95562f12154caab16950a9e5558e9a85372aac2dc429995561cf2149caab10f50a3e5558bb8850f2aac60d428595562bfa13ecaab141109ee5558a8484ef2aac5cb4273955630b2138caab114909be55588de84db2aac474426b955622aa131caab14c909665558a4484ab2aac56e425395562c2a124caab1349090655589ba846f2aac50a4233955627ba118caab163d08be5558c3c84572aac64542239556) (ReplayFast.packedGroup 6 0x447481840998082079c0db81f904ea026408140e993222494076810701d2388c4d340ed914e03a44d38491099203b400089af094e465c033898309ca040c0208961124a11fc49e41038082079c0db81f904ea3eca076c041114e25840768983014207e418040ed800203a44d38925099212442538337020a139426d92b7127903a64c88925034a24f450c88a68023014c008804112a6261c97b892e802324bc48b800100a626440748987031216cc2e785cd1312010434289531316151411387ab2152040c47e81d503b6250c107898d01da181c9018593093a12bc1a1801081d3014c4c3832b01ab137429a4053800200544c880458082254c8fc892e8083000414f800102ce011402084c701d2042c00080e902ce01140d180530082131c711909101aa4c2c45340e9824e014c0749180824f000426289330346014c4979091112d042e055899081d306ac0d189d100a503560d5805309ba2742056c0010d0e0bdc9454045815a0004022816709b902b6000877d0b66000434380ac808b000400a8045128a014c0d1898713be227a061c5170612030a05ac36116b240c2029c00102ce000402989170d260102029c915034603540938001021602d4074891d0bfa2a540298d4a81d3042c05a812d155e04bc48d80e9268606a2097c4c5000104b60ab80008217245c08581278002005414f877d0b66246c34384dd0159042e0008041098e249448f8491260612a40d5891a8157146c05540e9915e04bc52640b5816a03560b38000815b02b431a40b585da02d40338916816b245c0008041098e1912055c4dd0a5d02960008203014a1994899408b81160d5c19f8e7481173a1419c907680ff053c50f407b92a613244ab407980021a242e486a513e629fa03bc203040202ec2c5407192661324497406d9ece416425a905480d700ec05a925d096a3a8a034c515099221fc82c406580ca01a4735834b20c501a60ac836f1cd901968308e6906be4172031c0871d4a26d202dce59204a0d7c1a59021223a407a027c1e907f230a201cd1811635006600086a30d120212005ce6120660dbc81e4009804e054c01e400180ca06b400484910002092426488d504e1002600481ab230201ea000c0090016000402a86f71a9a04b416581cb0a8e063c0058001003207d2005c039058a090400481ab035a4c24124400980ca016c00586470011002e0d6849100b6002c21382b880170b5402d84a9098e00047118393009e002c37a850d08f61502027c05b05aa0e4c71182bd0002013c38380e8803301ac00c405b8072077c0fa90a900f5013e16a86f5009d002e168847080130e3c1484001800207cc25681ac8003002c00482490396000416581f300f205f2000c6f500021ab4223805b04f602ac8e4405b82fa00040e5805b056a01942a885ff23d615f471a833700ba0d2202dc73702f9002e004805b04920004031800b23920694157400b80c605f437a81cb00023394164800b216e351413b406384c605f40e5827b07d207c437a85e522060b24005c6050c0e01dc375400984920194005805b00120a6c0008f4f02f9002637a82210012050a02dc00100ca016c124400b80e2002a02dc1ab2391002e000800b03e2098c1338b4104b1002e12481df01d207bc00091ab03a23c7c03f85c4800300040fa81f300d2016c005801900da042c35f81cb02fa0fa40ef82fd059247fc62682b480170194005807a80b701a41534001824e07d4034800100ca018c06a800102fa0af4045805b000213441a1408b80ca388c8c0825280c7019400081cb00c6022c1f480d48117000403281410596035409b8001057a057c02a86f105920b5c85b808b02c20cdc1a4852d061905862ff91c50c0e0ad20afc33b0579050602a85632406181463f819680c7000403281cb00c617fc16580d500f30fa403c40d581560be203cc26900f1018e15f81cb01aa018c03c81378c0a42da031c0630509049e10781f4821701b4000801c81cb13b47c740dd8d421ce42e485cd0e5e057439a833d05f5003e06e8c1501ca003c16382c30d121a9c10f80b10176138c0da400f86c218040518303001e0d9a072cb5306c218043448c150d860c0c0eb8bea81bb0d843b68aa70646061204ac0950905032629289da818303041a682b11cbd03061be8e64812f0bb40ff409180ae0afc11d80970122054c18580c106360c7a061c14f007902ae143810704dd027e7768f9102c23caa04ccfb10666391a047c3331cb902368188e5f06de40ea03fc60500f31bd402a86e880ef1a2c15a406d80da17dc00c406380ca01dc005c38f2301002600482cb00ee002c137828704fa277c1078222801701dc005826b256208da005c07700160ad4031914f06e20aac0ec83071e9e083c10e400b8d8214c2004c1df00ca002c004805505161b04133844c801701dc005800900f21b0402a86e90c0a01fc1338a19046d01fe31b8d49129101e613681d304dd0026005807700fe0a0c004918300f101fe10780770016084410e90911289002e0ef806500fe0c1c04680770016083c10881070439002e14a81d1041e193c005821c811b019402a86c10dda0b24881807704d608dc50c828a80ff019403b807f043642a40ee407f9e9e0c1a004c26d001209ba03cc98700120a1a03bc30900ee01fc04686cb0032032403c8240811b)) (q (ReplayFast.packedGroup 6 0x13c81e408f81be036407d808f2079037e06f802b0666396a06fd03306b2398206cc15d06c63982058c0b11cba0d2c81640b182b20d7c72d40af81b206a40e481271a6604f46db40a781d2021c1744055802a240413881408097012c4cc8156804300a4195898680330064010816506de0732012c16304462c02010c1590696394200cce4f200a0d7c8044017804a02cc87b80a701c203640cd8055016602c400c86bf002e18a40dd8c14802f008400b808503ae076a053c0e101b2066c02a80d301be02cc05780b1004216cc0d59395081a18a40d781ef0406047407480110052029c59084f9134205045d38bb6840b145429289a680b7090402d41ab81c20364102819a80ab038406c81d300aa054c0d58c15033506ae0598c7080ab038406c80b3004a0dfc0cd81d30baa15cc057939500aa06aa053c4dd014d06ae07080d30166015c21f8319047101560d58055004a00841058329269108960be8225003d08160a98c1480f707d403382048083010403d40dd80820e2a000c04101ba000200ac0150001020e020808282c701040b1424d80820932138c335000108d6020823482cb0594000415b82b600020e3c1c70001073e0e78000839b0734000410980820422137c0410a9d09b6020846684d72924000426980822e0a131c3ed000107e602081f884bb2284000425b86a20002077c04101dd096612e800084af108c00041938326000212ac0411a71094e5c4800084a30104481424f8082346a124c63b000109060208852847b010457c42398c4a000211bc04123b908ce020867284632df4000422f9ea20002116c0410e0908ae0208a6e844f01045bf422580822b12111c0411581087e02089d6843b0104456401b8082006a030c0610001086e26d8000842b010441e4211808239f20b8c04102e106ee0dd800084170104624420580822b1a100c04110ed0226020808883ff010461141f5808220820f9c0410c5507c6561800083df010429e41e1900a00020efc47700010776962800083b744cc00041d9940600020eac77d0001074e6ef8000839701048bc41c98d5600020e2c77b000106fe0208792837b139400041b789c600020dad0df000106b6351800083571bcc00041a98df200020d3c6890001068e0208928832f01044ac418f8082254a0c4c04112a1061e0208a56830b010444c417d80820bba0bbc041036905ce0208bb282cf010417a4161808229820afc04114bd055e0208a6682ab01044ae41538b9200020a7c5cd0001050e0208ad8828301044ab41378082256a097c5cf000104b6350800082531aa400041278d4e0002085c041137d03b602088f6818b1a7400040c1808224fa05ac94900e102ae000804109b1029e83390111fd23a0c9c18f7a813f01cc17f804c812f000437c808d8a1a1502039c90d059e013602089108097010432486028093019c253400f860e1502003c00f21ae000400384e52092412c25a8f5e801f0004020800709ca1c3c561800f209a01242128f3f0076012c7f9862f01d2413c614903b0b12256c93b893680970104024822d04e90126000800709ca003c86f86bf0d521964717904d15861c3c2bc8389008203a40ff85b523f2256a007c0010082001c2728ac30e1e16cc2e7800f1f7a012413a81b718463fcc1338cdb120901260008041000e1394561870f0096413c0f48c8d041e2fbc024404b80020104025800709ca2b0c074870f010e182c107895b128e0b343f990228097000400384e5158603a4387820904ae021c827404990a6408a007c001000e173c60f8f43001e0704013400f8002001c27290491f2201cc0288049009a397c8188eed013e3cac0628732800f00040208007001e40ec23292c516fe049a007c00f000e02cc09e8e5f03a20db4060836f011a082c5d74007812e003c0038079070640ec025808d0aea0302003c00f000e2ebc60f90f7026611ca04bc001001e06fc8b4916b04b62124093400f8002003c0e380a70bfe001c27184c7012e261c4d0832d220e40ec19b823c812f029c00384c7012e247c4c590910922228c050839112f9029e0008041000e138c13a8ff30a9e025c482826712b5025e0008007098e0cb4055903b15a603a2007c0011f7a001c271800f175a0004825851b01d21a1c379877d0dd216cc58a400f9f7a001c110810b1fe6003c77680ed0266397a007cd991cbe36ac38980b522b604a42c08097001e2e7c01d400f8002001c34e86010b36167c0468365086a029c054800e812f000400384e30efa025c82641298baa1ecc826410b82163bb4020800108a612041278251024f20cc074410b8442012c72f80ed816a10345db404b8266001e0008041000e1a245be86a70d7e1b0c0258d9900ea3504000800716fa012c34486a70d7e1b0c03a8fbd171241241958bac80eb05540f3404b8002001c3bd90491cbe0d7c81d859f00760d2c818843d209e2df42c088cb16ca3ef4025923f1dda456c3898cd4800f4124085800701da397a003c0010082042c5618129007601d47de800707060e0405e8b7f00460474584407582160e0c059813c800f00046cc8eed158601d406d8b771fe6413c317800680eb042c59a80748217412481d835f1cbe3664000904906820d7c72f8159158640c47768c19209a40c469b8ff316ee1754827820b092a081401d40ed8696) (ReplayFast.packedGroup 6 0x3640028163006a00c40e7800a806b04a432c81b50d7e01d400780d9001200140b18c130015003e0078094802f0014588400f800a2c4406c800f002e0cb4016c90504ce04da00bc0d71fe9003e00480d915be40fc81e81a9024e196c0b184b50a4a3d7429c90d70079002606c80050012001c04a8b1100ba003c7fa809704d9003e0038009001e01740428095039236640158d33000a2c4405c826d1fdd003e0038009010a02540028017001e058c0f881c303fe0b3c04b8b5906c2407c819822702ba0e0c8164017827a446c4758043002e009a007cfbf02ba00ac7dd911d1f7100260b180050012072409780830cfa003c92b9255126d003e0d48525001d00260038009000a07c403a802d025e06d409483e10d7e19645f681d11526183c0f48219016a247a016c075000a002c0b14009800a058c0048cb9070a446c10d80750017020c8fc8070801311940f88227017e0014004812f0c1e06d409486bf0cb236742bc400980ea00140b181e7019e070c0ff8bad059e14b48134005952607c401d80090016435c01a803f017a1114127811f023a03dc92082411cb23e347f68f27047e032c01680050302409a01fc03f006a002c00480d9152607c46468bd70046046c1c280df0482082411480b6807f00d400590d701b2058c0f882bf057619741078c8d04a601d4043807100820b3c815403583e20092005c1f10016009611381ef09ad002e00581f101b207a42fd804f041e02ba005c00901b200fc01a8385001604e40d288b08017006c01f80d9006a0e1465c8a8f0012002c09c88b10f0e192c4f28ccd040e009201ac03f0012002c05980bd049e11741bb805702ee04e4086810f004e062c10681fd0326043c004800b006a009600581f101b22a3c1db8d3f008e009202bc45d049e06a40e481d9193e150409786cb0a1e04e40238190807f036401f820f02c6021c0364009801208dc12780db091900fe0f880ae8013002c02b81d900ae06a400580c907aa002401f81830a8100fe068803f034a027202bc00b01920f1402d8057011e00c4034803f07d604841f28075063a12e41bc40698016032402b83c507aa0024090803101b207c40348b7703d2323418280bd058e05da034c07509723a8202bc00b0192349402d807507aa0f3c1e280091526036409080c701ca081c107805700d201ac4d0406983e201a202bc60100ae00f421c815106220242072c00703e201d4112852d24be40fa063c0d903e206aa02dc00b01920f541e7800903e2196c3308665024e1afc36086c30476034401f80e50872349450880f3018e07c40be807500b6058a063c0c7022103ce334823481cb002432d81270d7e1b0c11d803f0cd2002c0f880c907aa0f1454980d901ca0fac11940e5811e0f9432d81270d7e199403a800703e205f40728c91017a03e4112852d15e201c2072c1f102fa07a406f40c982c6072403a807123f20102004c0e50252196400483cb01e5002606c80e501f60ee40e4800700ea010c0e8800b152600ec0f881c103d60d54004817d01ea14b402c8201204d00260e481b50d8604a432d86c101b22a4c0f8820f040e00240f4824d043203240cc82dc81f704a432c80f383820792072c043001604bc0e081ea80b7016c4de40af848240940579020804b220401240af89723d6a02dcfe7094a0042012c17d004a3822005c0d9001602540e485d50bfe02ba005c0d9010a001c10880d9010a001c56f800b012a0a940d480e50baa111c5ca8575191207c411d82bf02fa016a072c1c901290216234808481bf058c0f88087048240aa058c91f13521484482400b8162002a06cc1a7038a053c09381a90129035e0ae815906be001c7f783cb1c99023e04780d913d22db406b904681b3023c06c81f120b2284482340d9800e0664047c031096201d2018c0951fe2023c00389e916da00c481c80d781c21fd2018c0df03e227a464b904301b207c481f80df01ae27a464b9043048632941ea83c91952397481680cb0a3a00c206fc14f0389035e4bc89e903e2325c821824301ae0366317904081af11445b683d5079232a472e902d0196104c77480d7006206047c7816b02ed00c601882170e26294a047cff1012a01d40f886330c624104821814f16ee40fc2968979142240e41f28411081e3ba48168d7302d6039418490390822103c774902d22c6024c0b5831f0cb60c9c094812f06d102160478084812b008403a4089833e120c003407583e203ec0d38231038a049c0a786bf0d821b0c03a80891fea3a740038483153602540059051086203a40d78baf0475022607d81c5029e093c11680070112036c12a408981b2328406f407581f607140a78599207a01d40798089000e036c06c407581f607142cc903d0b3600ec0d381270d861afc0a785b3046216047fa807501b2001c22f922c80eb366403a8eef173a3efa07dd05103e203ec074851b134103ee0f8815703d2040c07d903d009f013c89540fb81f6414c0ab8c690076058c2c684bb0a36246c26a8932835f146c13741ab843e32320b2c8d5113d040e0f886bf0d9617dc2fd85e9024e040c32d852502d9058e0f880e882af41540f8860b01d103ee07d815720aa16142c3903d145a00ea0abc5b3036a1afc04081f1150e013c51340fb8b6606d435f808103e202fc12782031fea00ec317858920aa))) (q (q (ReplayFast.packedGroup 6 0x24080400d80fa249a005c6090016050c592820f0386428c4ee400b8c1200341768a93001500663058936801b243400681c31755003610789388017182c30289370c12056c2ac8938801317ec0d3814f152638446ab4005826a0012001c313000900060028001001a000c0a7813102a60d8400580190012006c12590d08037393c1999006801300140058003029e04c4006815300020d84004801b1ce218c473c401b800a00640058003029e00340a9800106c20ccc0918f71096a41da00cc005000604b40a78131001a054c0008361001200b40028003029e00040a98361001604b412f912721a1002e0018153029e2d64000c005001a000c0a7813102a604b400586610cc61ce439a8001005605ec3968145138d002e00c8003029e054c00d80110042007c48d8107001600e2010c89f003f137420d401b800a000c0068313025a023200cc00500060c4c08980050032000c18980cd034a053c0a984dd05b10066002800306260334002800d0006053c0988153062604b40d381a5032a03c41058099008a106c16c400d800a000c0a9812d029e0384006859502620d842418015117e048c00d806500a600ec08280670479003600280e10006053c18981a7001a166422e81dd06d60064075817d092e052200cc003003211a42d9863c8033003408480050006053c189812d0156019c2cc81dd03f2038422e836b0b3e00645538029006900663b6840b02d900360028003029e054c189812d0b6600cc09180190802007c89a803d01560424006802903fe3f2c7e684bf1e950036010800c807b05d4695811700bd008619b8f7f2432241a00fc005003210b40018313029e04c4000842f014604b409182c701d609a400a817d0482007a00cc0050256048c001814f0262054c189812d004209a400a850d003203ac0be806500f605c402581f5020e06ca00cc0050006053c0988313025a16cc89a801901560424033803b805241b40b4907a80430014001814f026200040708153062604b42d981a7034a0654066848b045a03c4105845f044e006403281f900f600844d140358a4a41ea000c005029e04b439c80010e5a0564397403381c2000c0a78119245a06740d380330c2e0824109813e803706340b34003800a04d40d381d3035a06a4001801b043e087401d820f0c4e00d400281a7035a06a40018a930076006c10e821f037e1b0c35f81310d6a074c31381150b5216ac11a855d01a6038411d8f4301c60f8c073403b834e06b40d4801b043a324c01d4035834e00d201dc03b03a6069c54985a90c0a0ba40744035939e15445ed401b80362a4c01a403b83a6090201ac0050256000c091803b02d6024c0ca81a1006a069c07f81d302fd00ee0ca81a70342074c549803502fe154400281a7035a1b0c00186bf152608ec16d8195026206a40f5805100760b941ef85ab01361a3201dc005034e06b436186bf000608ec16d81eb00a206a4360812b03a205e4098803b07c60dec23489e5029603d40e9803e807700140d381ad0d861afc001823b05b607ac02881d315261b0409581a1032a00d40bf866502f204ec09881a9069e2e0494f81d302da47944c38979040a04140459080806b069c2ac8c468007069c0d681a9000609bc180814080070014098803b00060f8c19b803d00222c4426490170a3600d201ec57f021100d60e980e8800700ec0d381ad0352074c23480e1000602ec10e89e92492011c58e801c8007038401d81a7035a06a401a837b13ca000c23e818d152600f2023c2d9007f14cc28d80e8807b069c0d686bf006a2a9c8e2846903521b0c36081d301d200fc0ad81150cca0aec01e90e705b100fe30291b9266e0dca01ac1d3034e2a4c01a403b834e06b40d486b5007648b404d845f08ba02942d5403b834e00140d681a9162204c401d803f09ba09ba01fc1d3162200ec0fc8045083609ba01dc03b007e404c1978e52807f0ccc1a28e56807739548088357203100b61b08b59083100260a7859904f20022013c26711e9005e2d98387034e0972006c26711e50026002819b025a149a003c897059e0612002c005024a00140de8007001a005c004891b126605040448027133e47e44d392c104922402013c55102a6071c2fe80a113e200b403c829711d607ec01340358b562ae430a91b8805b071c0fb8078800f001c00284c701a9001e003800d029e075407492f7261224ba003c18f001a002400284c7005a124400381530092065a003c4dd000e08b40ea80e90a3615b47fb862f20ad00c62378a3c801b0034016c1bd0009003600480890012005c00689331342020401680e904920152016c24702810036004801700620a94002803509ba001c11680dd15be026c1018c970076003406280f1019a0904510802d1fd90036004822d006200ec01f90291eca39947fc8b43048a003201fc01701021ecc1c380a1005a475201ac01704b2002426e8007015a48b2018c1330009005e00281bd0022002400284c70922005c0b2891a802f002426e8269000d003e5df890c8017019c9564009836e001600581c9001216cc234863501b20024234800502c6182c016863c80170014007800b025e00242d980d908d2058c66d80b0801701d4005836d096200c401d801701b2001402c802d1fed00c603a800b096212e406c80771ec5002e03a800f002e) (ReplayFast.packedGroup 5 0x67c241909b12920e1a00ec01f0022005c00381d1003a003a010c01f0042083c3074021803e001c10781e6803f005c00381d1036100460d28007002e0744007c011052a25240074017813e0082002c1c1001a010c0288001000a06e2006c0250ce9001e0068017000e008417685b5003e158c8fc800905d1007e0d181370cfe077c8e08140802f005c00f8f1f004200340058063270e002c78f80630042003488c8936803f005c010800d1fca26a200bc017003e00848fc8934803f069c79d86bf03c22a4c1314017802e00b400b81a704ba0084006814302e619fc8e04017832e3c7c010800d0016068c0319386801b001c010800b0592003400b818f005600bc0138f1f042a068c00f8063050202048c181bd04360d741aa81850bbe4cdc03f402f8042005c0158027005b069c12e818f04b60cdc2bf81408057005c00385b5000204da00bc0070042002c16780170ac60e240d3825d05cd005e01082cf000e003410a802700563c7c49c8609005a0e1c00b855104ae007400783f4805b00ac10a82cf059206f410d835d06aa0cdc2ef9337255e01fc44b400d80e60082003c007001a09740d38021003701cc009cfe5123d001e006825d0cba069c010801300360b2410a801f0c16009c0158491266e01fc01688d5000d00b62a28c008057063c167892e804f065c1678934803f24dc16781368037004c006825d034a002c33881a70042004436d8009143247e40f94013801a09740d3800b1e3e029c00681a9036e08bc19b802100260b3c0d28011255e225a009c18f066e4abc0d28184801b003400d801f044200848fc802702aa083c00940278cfe0a0414e91f9117600ac99f806f1c31006e013801f0042003433f800b0db6182c3048921041e006a013c027003e0034016800b0042012c167820f02be2484304802f01fa061a013c91b003e0084006867f005a002c78f8b051882199436d86d90186012a00fc021001a19fc016800b1622009c00f8f1f003a24840258e18803f00c4167801e806307fc08580ef1f69009e006802d004247e44a481ff1e3e0074009d1af01810036013800d1622070c7da825117562432006c021004e00240168013045618d41078031001a068a009c021004e0024016863704be004c01940318062246a013c02d00423c7c01380a1006724cc49c88d31259009e00e81a3001605f45888021004e00ac4359002805b00b4499889f130e286448d402d80224c24010402b8c1218da010c00b01d1007e4fc804c8037000455a816110ea293a005c00503a50026005860b0c0a182449c893703461b4400481c31622079c0be824111ea099c7d74009834e)) (q (ReplayFast.packedGroup 4 0x6145748215264e0624082805d0839003607481a30cfe0a040c7800503a2000400681972306004436d800101d2065c0088185031e000c3058609039604dc0aa800f019a053c107816f029a0d1c5a4805d02fa120c82f4011842a083c1a98154801b068c140818f0006054c2ff8137001a0b2410a80370152083c0aa9183030a003c0a38308801b182c9c34009801a03a400489371fca351410a88f501d2083c306893880130004002800d125e03a40e885b3029e054c00489350386019c957889705fe0854107822b127203f4496400da3f203a2002c0051292001400880e9002e0b3c00085b3122e004c48e8fe50019004e002801101d2005c167800102a6004a00bc04d12920012008c00504d6252402640078b6609c2002c0010b66001400381a304e223d2003c0e9000a00042d981a3121a23d4003826502a60062007c185019a0622002c005121900362b7891f029e019a002c0010b66001407480151266001c005c12f09ba2c540ee4005800216cc0028007975624d2002c6d1000a003c0008153025e000c050814d00c207a403181ed081100160008153025e16cc00780a1033e336c49b40018002007c00b800703a2002c007800d183e0012006c00703a2005c0088021001e007c00e800b00c607a44e781e30142003401185551006) (q (ReplayFast.packedGroup 3 0xc48b800711e6002407480151236002c48e812f02a6132448f9107002a246c26e83370c9e3dac490400b921a245c026800b00ce053c48f90a9121e083c130400b802a246c48b84c9122e16cc32240098002000c48b85b30012247400d814f00ce191400189170002006c0a780288013000c00081530035001e001804d000203bc00380e918aa2432003c0070099000e001826b0011000e00480150d5a0004001818f0016003400781410b661d1a007c00f020e01043ca400b802a050400280010b66002c0ff400d8c0a0772004c0050002000c2d980e90012063c0d182810cfe00340ff80ed025e054c09b91830c16) (ReplayFast.packedGroup 0 0x140e880010b66)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31026 : (runProg 6 (evenMask 217) (s31026,get4 s31026 0) p31026).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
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
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h43 h46 h54 h56 h58 h61 h64 h76 h80 h84 h85 h90 h91 h106 h107 h111 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u21 := (R u85 Z1023 85)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31026 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4322 u91 91),Z7701,(R u1 Z4 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5257,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1914,Z5693,Z1914,Z1914⟩,⟨(R u126 Z2818 126),(R Z6644 u111 111),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,Z4670,(R Z7815 u111 111),Z267⟩,⟨(R u57 Z1239 57),(R Z5368 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2074,Z5842,Z2074,Z2074⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6867,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨Z440,(R (R Z5066 u20 20) u84 84),Z440,Z440⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5463 u91 91),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2345 u111 111),Z6098,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3317,Z7020,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5146 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),Z5592,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2613,Z6424,Z2613,Z2613⟩,⟨Z3696,Z7288,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4437,(R Z7734 u28 28),(R u65 Z31 65)⟩,⟨Z1076,Z5294,Z1076,Z1076⟩,⟨Z1952,Z5726,Z1952,Z1952⟩,⟨(R Z2872 u120 120),Z6686,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4915 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5398 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2128 121),Z5960,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3117,Z6895,Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R (R Z5084 u20 20) u84 84) u90 90),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u1 Z1675 1),(R Z5493 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2411,(R Z6194 u28 28),Z2411,Z2411⟩,⟨Z3373,Z7049,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R (R Z5173 u20 20) u84 84),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨Z1831,(R Z5612 u106 106),Z1831,Z1831⟩,⟨Z2651,Z6506,Z2651,Z2651⟩,⟨Z4075,(R Z7389 u111 111),Z4075,Z4075⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4507,(R Z7752 u28 28),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R (R Z5319 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1975,(R Z5762 u106 106),Z1975,Z1975⟩,⟨(R u57 Z2940 57),Z6757,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4977,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u126 Z1536 126),(R Z5420 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u43 Z2208 43),Z6004,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨(R u126 Z3202 126),Z6926,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z620,(R (R Z5103 u20 20) u84 84),Z620,Z620⟩,⟨Z1724,Z5516,Z1724,Z1724⟩,⟨(R Z2501 u111 111),Z6272,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3443,Z7158,Z3443,Z3443⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5196 u90 90),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1852,Z5642,Z1852,Z1852⟩,⟨(R u56 Z2677 56),(R Z6548 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨(R (R Z4162 u20 20) u84 84),(R (R Z7528 u28 28) u111 111),(R (R Z4162 u20 20) u84 84),(R (R Z4162 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4623,Z7772,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1184,(R Z5347 u90 90),Z1184,Z1184⟩,⟨(R u71 Z2016 71),(R Z5785 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),(R Z6844 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5014 u106 106),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1582,(R Z5443 u91 91),Z1582,Z1582⟩,⟨(R u76 Z2286 76),Z6040,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3242,Z6990,Z3242,Z3242⟩⟩,⟨⟨Z657,(R (R Z5126 u20 20) u84 84),Z657,Z657⟩,⟨(R Z1759 u106 106),(R Z5549 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2551 121),Z6382,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3609,(R Z7253 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z897,(R Z5220 u91 91),Z897,Z897⟩,⟨Z1869,(R Z5666 u106 106),Z1869,Z1869⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6600,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4239,(R Z7596 u28 28),Z4239,Z4239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4362 u91 91),Z7708,(R u1 Z12 1)⟩,⟨(R u85 Z1053 85),Z5266,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R Z1922 u69 69),Z5700,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u56 Z2827 56),Z6652,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨Z271,Z4701,(R Z7824 u111 111),Z271⟩,⟨(R u121 Z1279 121),(R (R Z5374 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2080 u120 120),Z5849,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3046 121),(R Z6878 u111 111),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,(R (R Z5071 u20 20) u84 84),Z460,Z460⟩,⟨(R u80 Z1640 80),(R (R Z5469 u91 91) u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u126 Z2382 126),(R Z6130 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3322,Z7025,Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1819,Z5597,Z1819,Z1819⟩,⟨Z2623,Z6432,Z2623,Z2623⟩,⟨Z3795,Z7348,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z35,Z4447,(R Z7739 u28 28),Z35⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5301,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1957,Z5731,Z1957,Z1957⟩,⟨(R Z2876 u120 120),Z6698,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u7 Z316 7),Z4925,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5403 u90 90),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5976,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3121,Z6899,Z3121,Z3121⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R (R (R Z5089 u20 20) u84 84) u91 91),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R u65 Z1695 65),(R Z5498 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2425,Z6212,Z2425,Z2425⟩,⟨Z3384,(R Z7130 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5178 u20 20) u84 84),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1835,Z5625,Z1835,Z1835⟩,⟨Z2661,Z6514,Z2661,Z2661⟩,⟨Z4115,(R Z7491 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R Z7759 u28 28),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5327 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R Z5767 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R Z6808 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4989,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,(R Z5426 u91 91),Z1553,Z1553⟩,⟨(R u43 Z2243 43),Z6012,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3206 126),Z6931,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z629,(R (R Z5111 u20 20) u84 84),Z629,Z629⟩,⟨Z1730,Z5524,Z1730,Z1730⟩,⟨(R u57 Z2515 57),Z6286,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3489,Z7208,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z851 65),(R Z5202 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1856,Z5649,Z1856,Z1856⟩,⟨Z2694,(R Z6562 u28 28),Z2694,Z2694⟩,⟨(R (R Z4182 u20 20) u84 84),Z7547,(R (R Z4182 u20 20) u84 84),(R (R Z4182 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4635,(R Z7791 u111 111),(R (R Z162 u12 12) u20 20)⟩,⟨(R u56 Z1198 56),(R Z5352 u90 90),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2030,Z5819,Z2030,Z2030⟩,⟨(R u121 Z2963 121),Z6848,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5040,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1594,(R Z5448 u91 91),Z1594,Z1594⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨(R Z3258 u111 111),(R Z6994 u28 28),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z5131 u20 20) u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1763 u106 106),Z5565,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6392 u111 111),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3635,Z7258,Z3635,Z3635⟩⟩,⟨⟨(R Z913 u84 84),Z5239,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R Z5671 u106 106),Z1879,Z1879⟩,⟨Z2748,(R Z6618 u111 111),Z2748,Z2748⟩,⟨(R Z4266 u90 90),Z7623,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4383 u106 106),Z7723,(R u1 Z18 1)⟩,⟨(R u85 Z1060 85),(R Z5272 u106 106),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1928,Z5707,Z1928,Z1928⟩,⟨Z2851,(R Z6664 u111 111),Z2851,Z2851⟩⟩,⟨⟨Z289,Z4719,(R Z7830 u111 111),Z289⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5380 u90 90) u106 106),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5859,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6885,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5075 u20 20) u84 84) u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u80 Z1649 80),(R Z5482 u91 91),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u126 Z2394 126),Z6150,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3328,Z7030,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,Z5602,Z1823,Z1823⟩,⟨Z2632,(R Z6440 u111 111),Z2632,Z2632⟩,⟨Z3854,(R Z7357 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4485,(R Z7743 u28 28),(R u1 Z39 1)⟩,⟨(R u85 Z1107 85),Z5306,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1963,Z5739,Z1963,Z1963⟩,⟨(R u56 Z2888 56),Z6710,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4952 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1476,(R Z5408 u90 90),Z1476,Z1476⟩,⟨(R u43 Z2194 43),Z5988,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6908,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R (R (R Z5094 u20 20) u84 84) u91 91),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u65 Z1703 65),(R Z5505 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z6232,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3390,(R Z7136 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5183 u20 20) u84 84),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R Z1839 u164 164),Z5631,(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨Z2665,(R Z6524 u111 111),Z2665,Z2665⟩,⟨(R (R (R Z4130 u20 20) u84 84) u91 91),Z7517,(R (R (R Z4130 u20 20) u84 84) u91 91),(R (R (R Z4130 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4561 u106 106),(R (R Z7763 u28 28) u111 111),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R Z5338 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1992 7),(R Z5772 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6832,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4994,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1564,(R Z5432 u91 91),Z1564,Z1564⟩,⟨(R u43 Z2248 43),(R Z6020 u111 111),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3211,Z6965,Z3211,Z3211⟩⟩,⟨⟨Z641,(R (R Z5116 u20 20) u84 84),Z641,Z641⟩,⟨Z1738,Z5528,Z1738,Z1738⟩,⟨(R u121 Z2535 121),Z6358,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3501,(R Z7238 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z864,(R Z5209 u91 91),Z864,Z864⟩,⟨Z1861,Z5656,Z1861,Z1861⟩,⟨(R Z2713 u120 120),Z6572,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨(R Z4191 u90 90),(R Z7588 u28 28),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4647,Z7801,(R (R Z166 u12 12) u20 20)⟩,⟨Z1222,(R Z5357 u90 90),Z1222,Z1222⟩,⟨(R u56 Z2047 56),Z5826,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3018,Z6858,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z421 65),Z5053,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1602 u91 91),(R Z5453 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6076,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨(R Z3263 u111 111),Z7002,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z683,(R (R Z5136 u20 20) u84 84),Z683,Z683⟩,⟨(R u43 Z1779 43),Z5580,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2596,Z6406,Z2596,Z2596⟩,⟨Z3649,Z7267,Z3649,Z3649⟩⟩,⟨⟨(R Z938 u20 20),Z5247,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5683,Z1897,Z1897⟩,⟨(R u85 Z2761 85),Z6628,(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨(R Z4283 u90 90),(R Z7690 u28 28),(R Z4283 u90 90),(R Z4283 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4415,Z7728,(R u65 Z23 65)⟩,⟨(R u85 (R Z1072 u69 69) 85),Z5288,(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5713 u106 106),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2865,Z6672,Z2865,Z2865⟩⟩,⟨⟨Z293,(R (R Z4908 u20 20) u84 84),(R Z7847 u111 111),Z293⟩,⟨Z1358,(R Z5392 u90 90),Z1358,Z1358⟩,⟨(R u57 (R u43 Z2095 43) 57),Z5868,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3104,(R Z6891 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5080 u20 20) u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1659,(R Z5487 u91 91),Z1659,Z1659⟩,⟨Z2405,Z6172,Z2405,Z2405⟩,⟨Z3355,(R Z7035 u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5168 u20 20) u84 84),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1827,Z5607,Z1827,Z1827⟩,⟨Z2645,Z6448,Z2645,Z2645⟩,⟨(R Z3915 u91 91),Z7379,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4491,(R Z7748 u28 28),(R u1 Z43 1)⟩,⟨Z1116,(R (R Z5314 u90 90) u91 91),Z1116,Z1116⟩,⟨Z1971,Z5748,Z1971,Z1971⟩,⟨(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R Z6738 u28 28),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2902 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4964 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u85 Z1490 85),(R Z5414 u90 90),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u43 Z2198 43),Z5996,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u126 Z3198 126),Z6919,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5098 u20 20) u84 84) u91 91),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1713,(R Z5511 u106 106),Z1713,Z1713⟩,⟨(R u80 Z2495 80),(R Z6256 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3425,(R Z7149 u111 111),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5189 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,Z5636,Z1848,Z1848⟩,⟨Z2669,(R Z6536 u28 28),Z2669,Z2669⟩,⟨(R (R Z4142 u20 20) u84 84),(R Z7523 u28 28),(R (R Z4142 u20 20) u84 84),(R (R Z4142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4581 u106 106),(R (R Z7767 u28 28) u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z5777 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6839 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4998,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1577,(R Z5437 u91 91),Z1577,Z1577⟩,⟨Z2256,Z6028,Z2256,Z2256⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z6970,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z5121 u20 20) u84 84),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1750,Z5537,Z1750,Z1750⟩,⟨(R u121 Z2544 121),Z6370,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,(R Z7245 u111 111),Z3545,Z3545⟩⟩,⟨⟨Z882,(R Z5214 u91 91),Z882,Z882⟩,⟨Z1865,Z5661,Z1865,Z1865⟩,⟨(R (R Z2717 u84 84) u120 120),Z6584,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨(R Z4215 u106 106),(R Z7592 u28 28),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4659,Z7810,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1232 u120 120),(R Z5362 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2061,Z5833,Z2061,Z2061⟩,⟨(R u57 Z3022 57),Z6862,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5061 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R Z5458 u91 91),Z1606,Z1606⟩,⟨Z2330,Z6084,Z2330,Z2330⟩,⟨(R u126 Z3302 126),Z7016,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z703,(R (R Z5141 u20 20) u84 84),Z703,Z703⟩,⟨Z1794,Z5587,Z1794,Z1794⟩,⟨Z2608,Z6416,Z2608,Z2608⟩,⟨Z3665,Z7276,Z3665,Z3665⟩⟩,⟨⟨Z943,Z5252,Z943,Z943⟩,⟨Z1903,Z5688,Z1903,Z1903⟩,⟨(R u126 Z2806 126),Z6636,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4311 u90 90),(R Z7695 u28 28),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4323 u91 91),Z7703,(R u1 Z5 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5258 u106 106),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z1919 u69 69),Z5694,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2821 u120 120),Z6646,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z268,Z4671,Z7819,Z268⟩,⟨(R u57 Z1242 57),(R Z5369 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2077 u120 120),Z5843,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3033 57),Z6874,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z446,(R (R Z5067 u20 20) u84 84),Z446,Z446⟩,⟨(R u80 Z1635 80),(R (R Z5465 u91 91) u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2346,Z6100,Z2346,Z2346⟩,⟨Z3318,Z7021,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5147 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),Z5593,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2614,Z6426,Z2614,Z2614⟩,⟨Z3729,Z7313,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4439,(R Z7736 u28 28),(R u65 Z32 65)⟩,⟨Z1088,Z5296,Z1088,Z1088⟩,⟨Z1953,Z5727,Z1953,Z1953⟩,⟨(R Z2873 u120 120),Z6688,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4916 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1447,(R Z5399 u90 90),Z1447,Z1447⟩,⟨(R (R Z2131 u106 106) u107 107),Z5964,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3118,Z6896,Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u65 Z1689 65),(R Z5494 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u43 Z2412 43),(R Z6196 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3375,Z7063,Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5174 u20 20) u84 84),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1832,(R Z5613 u106 106),Z1832,Z1832⟩,⟨Z2656,Z6508,Z2656,Z2656⟩,⟨Z4079,Z7390,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4510,(R Z7753 u28 28),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R (R Z5323 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1976,(R Z5763 u106 106),Z1976,Z1976⟩,⟨(R u57 Z2941 57),Z6760,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z334,Z4978,Z334,Z334⟩,⟨(R u126 Z1541 126),(R Z5423 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u43 Z2209 43),Z6006,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R u126 Z3203 126),Z6927,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z621,(R (R (R Z5105 u20 20) u84 84) u106 106),Z621,Z621⟩,⟨Z1725,Z5519,Z1725,Z1725⟩,⟨Z2507,Z6276,Z2507,Z2507⟩,⟨Z3445,(R Z7164 u111 111),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5198 u90 90) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1853,Z5643,Z1853,Z1853⟩,⟨(R u56 Z2678 56),(R Z6550 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨(R (R Z4166 u20 20) u84 84),(R Z7529 u28 28),(R (R Z4166 u20 20) u84 84),(R (R Z4166 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4627,Z7778,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u56 Z1191 56),(R Z5348 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u71 Z2019 71),(R Z5788 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5019 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1583,(R (R Z5444 u91 91) u106 106),Z1583,Z1583⟩,⟨(R u76 Z2287 76),Z6046,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3244,Z6991,Z3244,Z3244⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R Z5127 u20 20) u84 84),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1760 u106 106),(R Z5550 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2560,Z6384,Z2560,Z2560⟩,⟨Z3610,(R (R Z7254 u28 28) u111 111),Z3610,Z3610⟩⟩,⟨⟨Z909,(R Z5221 u91 91),Z909,Z909⟩,⟨Z1870,(R Z5667 u106 106),Z1870,Z1870⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z6602,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,⟨Z4251,Z7613,Z4251,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4367 u91 91),Z7714,(R u1 Z13 1)⟩,⟨(R u85 Z1054 85),Z5267,(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1923 u69 69),Z5701,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u56 Z2830 56),Z6654,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z286,Z4706,Z7825,Z286⟩,⟨(R u121 Z1280 121),(R (R Z5375 u90 90) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2081 u120 120),Z5852,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3055 121),Z6879,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5072 u20 20) u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u80 Z1642 80),(R (R Z5471 u91 91) u106 106),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u126 Z2384 126),(R Z6132 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3323,Z7026,Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1820,(R Z5598 u106 106),Z1820,Z1820⟩,⟨Z2626,Z6434,Z2626,Z2626⟩,⟨Z3799,(R Z7350 u111 111),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4455,(R Z7740 u28 28),(R u1 Z36 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5302,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1960,Z5734,Z1960,Z1960⟩,⟨Z2877,(R Z6702 u111 111),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z317 7),Z4935,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R Z5404 u90 90),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5978,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3123,Z6900,Z3123,Z3123⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R u65 Z1698 65),(R Z5499 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6216,Z2454,Z2454⟩,⟨Z3385,(R Z7132 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z5179 u20 20) u84 84),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1836,Z5626,Z1836,Z1836⟩,⟨Z2662,Z6516,Z2662,Z2662⟩,⟨(R (R Z4123 u20 20) u84 84),Z7494,(R (R Z4123 u20 20) u84 84),(R (R Z4123 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4539,(R (R Z7760 u28 28) u111 111),(R u65 Z68 65)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5328 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u7 Z1986 7),(R Z5768 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6811,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z340 7),Z4990,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1554,(R Z5427 u91 91),Z1554,Z1554⟩,⟨(R u43 Z2244 43),Z6014,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z631,(R (R Z5113 u20 20) u84 84),Z631,Z631⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨(R u57 Z2518 57),Z6288,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3495,Z7211,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z853 65),(R Z5204 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1857,Z5652,Z1857,Z1857⟩,⟨Z2695,(R Z6566 u28 28),Z2695,Z2695⟩,⟨(R (R Z4183 u20 20) u84 84),Z7548,(R (R Z4183 u20 20) u84 84),(R (R Z4183 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4641,Z7798,(R Z163 u12 12)⟩,⟨(R u56 Z1202 56),(R (R Z5353 u90 90) u106 106),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2041,Z5821,Z2041,Z2041⟩,⟨(R u121 Z2964 121),Z6849,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u1 Z398 1),Z5047,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1595,(R Z5449 u91 91),Z1595,Z1595⟩,⟨Z2308,(R Z6064 u28 28),Z2308,Z2308⟩,⟨Z3259,(R Z6995 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5132 u20 20) u84 84),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1764 u106 106),Z5571,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6394,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3642,Z7261,Z3642,Z3642⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5241,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1885,Z5680,Z1885,Z1885⟩,⟨(R u85 Z2749 85),(R Z6620 u111 111),(R u85 Z2749 85),(R u85 Z2749 85)⟩,⟨(R Z4267 u90 90),(R Z7627 u111 111),(R Z4267 u90 90),(R Z4267 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4391,Z7725,(R u65 Z19 65)⟩,⟨(R u85 Z1064 85),(R Z5273 u106 106),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨Z1931,(R Z5709 u106 106),Z1931,Z1931⟩,⟨Z2862,Z6666,Z2862,Z2862⟩⟩,⟨⟨Z290,(R (R Z4904 u20 20) u84 84),(R Z7837 u111 111),Z290⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5381 u90 90) u106 106),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u57 Z2089 57),Z5862,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6887,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R (R (R Z5076 u20 20) u84 84) u90 90),Z493,Z493⟩,⟨(R u80 Z1651 80),(R Z5483 u91 91),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2396 u106 106),Z6162,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3351,(R Z7031 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5165 u20 20) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,Z5603,Z1824,Z1824⟩,⟨(R Z2634 u179 179),Z6442,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨Z3866,Z7365,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4487,(R Z7744 u28 28),(R u1 Z40 1)⟩,⟨(R u85 Z1108 85),Z5308,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1966,Z5742,Z1966,Z1966⟩,⟨(R u56 Z2897 56),Z6712,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4953 u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u85 Z1484 85),(R Z5410 u90 90),(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u43 Z2195 43),(R Z5990 u28 28),(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6910,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R (R (R Z5095 u20 20) u84 84) u91 91),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u65 Z1704 65),(R Z5508 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6240,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3413,Z7145,Z3413,Z3413⟩⟩,⟨⟨(R u80 Z804 80),(R (R Z5185 u20 20) u84 84),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1845,Z5632,Z1845,Z1845⟩,⟨Z2666,Z6526,Z2666,Z2666⟩,⟨(R (R (R Z4131 u20 20) u84 84) u91 91),Z7518,(R (R (R Z4131 u20 20) u84 84) u91 91),(R (R (R Z4131 u20 20) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨Z87,(R Z4562 u106 106),(R Z7764 u28 28),Z87⟩,⟨(R u85 (R u71 Z1167 71) 85),(R Z5339 u90 90),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u7 Z1993 7),(R Z5773 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6834,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4995,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1566,(R (R Z5433 u91 91) u106 106),Z1566,Z1566⟩,⟨(R u43 Z2250 43),Z6022,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3228,Z6967,Z3228,Z3228⟩⟩,⟨⟨Z644,(R (R (R Z5117 u20 20) u84 84) u106 106),Z644,Z644⟩,⟨Z1739,Z5530,Z1739,Z1739⟩,⟨(R u121 Z2538 121),Z6360,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3503,Z7239,Z3503,Z3503⟩⟩,⟨⟨Z869,(R Z5210 u91 91),Z869,Z869⟩,⟨Z1862,Z5657,Z1862,Z1862⟩,⟨(R (R Z2714 u84 84) u120 120),Z6574,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4199,(R Z7589 u28 28),Z4199,Z4199⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4651,Z7806,(R u76 Z182 76)⟩,⟨(R Z1229 u84 84),(R Z5358 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2052,Z5827,Z2052,Z2052⟩,⟨(R u57 Z3019 57),Z6859,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1603,(R (R Z5454 u91 91) u106 106),Z1603,Z1603⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6078,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨(R u126 Z3291 126),Z7003,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5137 u20 20) u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u43 Z1782 43),Z5582,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨Z2598,Z6408,Z2598,Z2598⟩,⟨Z3651,Z7268,Z3651,Z3651⟩⟩,⟨⟨(R Z940 u20 20),(R Z5248 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,Z5685,Z1899,Z1899⟩,⟨(R u85 Z2764 85),Z6630,(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨(R Z4286 u90 90),(R Z7692 u28 28),(R Z4286 u90 90),(R Z4286 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4419,Z7729,(R u65 Z25 65)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5290,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5715 u106 106),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2866,Z6676,Z2866,Z2866⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4909 u20 20) u84 84),Z7848,(R Z294 u69 69)⟩,⟨Z1359,(R Z5393 u90 90),Z1359,Z1359⟩,⟨(R u57 (R u43 Z2097 43) 57),Z5871,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3106,Z6892,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u1 Z1663 1),(R Z5488 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u43 Z2407 43),Z6180,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3357,Z7036,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R (R Z5170 u20 20) u84 84),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1828,(R Z5609 u106 106),Z1828,Z1828⟩,⟨Z2646,(R Z6494 u28 28),Z2646,Z2646⟩,⟨(R (R Z4050 u20 20) u84 84),(R Z7380 u111 111),(R (R Z4050 u20 20) u84 84),(R (R Z4050 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4494,(R Z7749 u28 28),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z5315 u90 90) u91 91),Z1128,Z1128⟩,⟨Z1972,Z5749,Z1972,Z1972⟩,⟨(R (R (R u56 Z2903 56) u64 64) u184 184),Z6743,(R (R (R u56 Z2903 56) u64 64) u184 184),(R (R (R u56 Z2903 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4965 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1496,(R Z5417 u90 90),Z1496,Z1496⟩,⟨(R u43 Z2200 43),Z5998,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u126 Z3199 126),Z6921,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z599,(R (R (R Z5100 u20 20) u84 84) u91 91),Z599,Z599⟩,⟨Z1717,Z5513,Z1717,Z1717⟩,⟨(R u80 Z2498 80),Z6260,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3427,Z7153,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5192 u20 20) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1849,Z5637,Z1849,Z1849⟩,⟨(R u56 Z2671 56),(R Z6538 u28 28),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨(R (R Z4147 u20 20) u84 84),(R Z7524 u28 28),(R (R Z4147 u20 20) u84 84),(R (R Z4147 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4582 u106 106),(R Z7768 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5344 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),(R Z5779 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),(R Z6840 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),Z5000,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1578,(R Z5438 u91 91),Z1578,Z1578⟩,⟨Z2259,Z6030,Z2259,Z2259⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6987,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5122 u20 20) u84 84),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1751,Z5538,Z1751,Z1751⟩,⟨(R u121 Z2547 121),Z6374,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3547,(R Z7248 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z884,(R Z5215 u91 91),Z884,Z884⟩,⟨Z1866,Z5662,Z1866,Z1866⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6592 u111 111),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z4223,(R Z7593 u28 28),Z4223,Z4223⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4665,(R Z7812 u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5363 u90 90) u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2067,Z5834,Z2067,Z2067⟩,⟨(R u57 Z3029 57),Z6864,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5062 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R Z5459 u91 91),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨Z2339,Z6086,Z2339,Z2339⟩,⟨(R u126 Z3303 126),Z7017,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z705,(R (R Z5142 u20 20) u84 84),Z705,Z705⟩,⟨Z1797,(R Z5588 u106 106),Z1797,Z1797⟩,⟨Z2610,Z6418,Z2610,Z2610⟩,⟨Z3670,Z7283,Z3670,Z3670⟩⟩,⟨⟨Z956,Z5253,Z956,Z956⟩,⟨Z1905,Z5689,Z1905,Z1905⟩,⟨(R u126 Z2807 126),Z6638,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4315 u91 91),(R Z7696 u28 28),(R Z4315 u91 91),(R Z4315 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4342 u91 91),Z7705,(R u1 Z6 1)⟩,⟨(R Z969 u91 91),Z5261,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1920 u69 69),Z5696,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2825,Z6648,Z2825,Z2825⟩⟩,⟨⟨Z269,Z4679,Z7821,Z269⟩,⟨(R u57 Z1245 57),(R Z5371 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2078,Z5846,Z2078,Z2078⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6875 u111 111),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z450,(R (R Z5068 u20 20) u84 84),Z450,Z450⟩,⟨Z1637,(R (R Z5466 u91 91) u106 106),Z1637,Z1637⟩,⟨(R Z2347 u111 111),Z6108,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3319,Z7023,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5149 u20 20) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z5594,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2619,Z6428,Z2619,Z2619⟩,⟨Z3754,(R Z7322 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4442,(R Z7737 u28 28),(R u65 Z33 65)⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),Z5297,(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1954,Z5728,Z1954,Z1954⟩,⟨(R Z2874 u120 120),(R Z6690 u111 111),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4919 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1459,(R Z5401 u90 90),Z1459,Z1459⟩,⟨Z2151,Z5968,Z2151,Z2151⟩,⟨Z3119,Z6897,Z3119,Z3119⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R (R Z5087 u20 20) u84 84) u90 90),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u65 Z1692 65),(R Z5495 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u43 Z2413 43),Z6200,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3378,(R Z7097 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5176 u20 20) u84 84),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1833,(R Z5615 u106 106),Z1833,Z1833⟩,⟨Z2658,Z6510,Z2658,Z2658⟩,⟨(R Z4083 u106 106),Z7391,(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4523,(R Z7754 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,(R Z5764 u106 106),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z6761 u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4979,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1542 126),(R Z5424 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R u43 Z2210 43) u171 171),Z6008,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨(R u126 Z3204 126),(R Z6929 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z625,(R (R Z5108 u20 20) u84 84),Z625,Z625⟩,⟨Z1726,Z5521,Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6280,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3446,(R Z7167 u111 111),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z847 65),(R Z5200 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1854,Z5646,Z1854,Z1854⟩,⟨(R u56 Z2683 56),(R Z6554 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨(R (R Z4170 u20 20) u84 84),(R Z7530 u28 28),(R (R Z4170 u20 20) u84 84),(R (R Z4170 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4630,(R Z7779 u111 111),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1196,(R Z5350 u90 90),Z1196,Z1196⟩,⟨(R u71 Z2022 71),Z5817,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z6846 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z387,Z5029,Z387,Z387⟩,⟨Z1588,(R Z5446 u91 91),Z1588,Z1588⟩,⟨(R u76 Z2288 76),Z6052,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3246,(R Z6992 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1761,Z5559,Z1761,Z1761⟩,⟨Z2564,Z6386,Z2564,Z2564⟩,⟨Z3613,(R Z7255 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5235,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,(R Z5668 u106 106),Z1871,Z1871⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6610,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R Z4259 u90 90),Z7614,(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4371,(R Z7715 u111 111),(R u1 Z15 1)⟩,⟨(R u85 Z1056 85),(R Z5269 u106 106),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z1924,Z5703,Z1924,Z1924⟩,⟨Z2836,Z6656,Z2836,Z2836⟩⟩,⟨⟨Z287,Z4707,(R Z7827 u111 111),Z287⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5377 u90 90) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2082 u120 120),Z5855,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3071,Z6880,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u80 Z1644 80),(R (R Z5472 u91 91) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u126 Z2388 126),Z6136,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3326,Z7027,Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5153 u20 20) u84 84) u106 106),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1821,Z5600,Z1821,Z1821⟩,⟨Z2629,Z6436,Z2629,Z2629⟩,⟨Z3818,(R Z7353 u28 28),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4467,(R Z7741 u28 28),(R u1 Z37 1)⟩,⟨(R u85 Z1103 85),Z5303,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1961,Z5736,Z1961,Z1961⟩,⟨(R u56 Z2884 56),(R Z6704 u111 111),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4940 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R Z5406 u90 90),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5980,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6901,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R u65 Z1700 65),(R Z5502 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z6224 u111 111),Z2459,Z2459⟩,⟨Z3386,(R Z7133 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5181 u20 20) u84 84),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1837,Z5627,Z1837,Z1837⟩,⟨Z2663,Z6518,Z2663,Z2663⟩,⟨(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7512 u28 28),(R (R (R Z4126 u20 20) u84 84) u90 90),(R (R (R Z4126 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4551,(R Z7761 u28 28),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5334 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),(R Z5769 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z6829 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4991,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1557,(R Z5429 u91 91),Z1557,Z1557⟩,⟨(R u43 Z2245 43),Z6016,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3209 126),Z6962,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z632,(R (R Z5114 u20 20) u84 84),Z632,Z632⟩,⟨Z1735,Z5526,Z1735,Z1735⟩,⟨(R u57 Z2524 57),Z6292,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3498,(R Z7217 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5206 u90 90),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1858,(R Z5653 u106 106),Z1858,Z1858⟩,⟨Z2700,(R Z6568 u28 28),Z2700,Z2700⟩,⟨(R (R Z4186 u20 20) u84 84),(R Z7561 u111 111),(R (R Z4186 u20 20) u84 84),(R (R Z4186 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4643,Z7799,(R Z164 u20 20)⟩,⟨(R Z1203 u20 20),(R Z5355 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 Z2042 56),Z5822,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6852,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5050,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1600 u91 91),(R Z5450 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2310,Z6068,Z2310,Z2310⟩,⟨(R Z3260 u111 111),(R Z6996 u28 28),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u80 Z681 80),(R (R Z5133 u20 20) u84 84),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6398,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3644,(R Z7262 u111 111),Z3644,Z3644⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5243,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1893,Z5681,Z1893,Z1893⟩,⟨(R u85 Z2755 85),Z6622,(R u85 Z2755 85),(R u85 Z2755 85)⟩,⟨(R Z4271 u90 90),(R Z7688 u28 28),(R Z4271 u90 90),(R Z4271 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4399,Z7726,(R u65 Z21 65)⟩,⟨(R u85 Z1067 85),(R Z5275 u106 106),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨Z1937,(R Z5710 u106 106),Z1937,Z1937⟩,⟨Z2863,Z6668,Z2863,Z2863⟩⟩,⟨⟨Z291,(R (R (R Z4905 u20 20) u84 84) u90 90),(R Z7843 u111 111),Z291⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5390 u90 90),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u57 Z2091 57),Z5864,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6888,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u43 Z509 43),(R (R (R Z5077 u20 20) u84 84) u90 90),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u80 Z1652 80),(R Z5484 u91 91),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u43 Z2402 43),Z6164,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3352,Z7033,Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5166 u20 20) u84 84),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1825,Z5604,Z1825,Z1825⟩,⟨Z2642,Z6444,Z2642,Z2642⟩,⟨Z3868,Z7372,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4489,(R (R Z7745 u28 28) u111 111),(R u1 Z41 1)⟩,⟨(R u85 Z1112 85),Z5309,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1968,Z5745,Z1968,Z1968⟩,⟨(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),Z6713,(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2899 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4954 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1485,(R Z5411 u90 90),Z1485,Z1485⟩,⟨(R u43 Z2196 43),(R Z5992 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3195 126),Z6911,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨Z1706,Z5509,Z1706,Z1706⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6244,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,⟨Z3417,Z7146,Z3417,Z3417⟩⟩,⟨⟨(R u80 Z808 80),(R (R Z5186 u20 20) u84 84),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1846,Z5633,Z1846,Z1846⟩,⟨(R u56 Z2667 56),Z6530,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨(R (R Z4138 u20 20) u84 84),Z7520,(R (R Z4138 u20 20) u84 84),(R (R Z4138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4563 u106 106),(R Z7765 u28 28),Z88⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5340 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u7 Z1995 7),(R Z5774 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z6835,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4996,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1571,(R Z5435 u91 91),Z1571,Z1571⟩,⟨Z2253,Z6024,Z2253,Z2253⟩,⟨Z3229,(R Z6968 u111 111),Z3229,Z3229⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5119 u20 20) u84 84),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1741,Z5531,Z1741,Z1741⟩,⟨(R u121 Z2541 121),(R Z6362 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3505,Z7241,Z3505,Z3505⟩⟩,⟨⟨Z873,(R Z5211 u91 91),Z873,Z873⟩,⟨Z1863,Z5658,Z1863,Z1863⟩,⟨(R (R Z2715 u84 84) u120 120),Z6576,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4203,(R Z7590 u28 28),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4654,Z7808,(R Z190 u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5359 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2057,Z5828,Z2057,Z2057⟩,⟨(R u57 Z3020 57),(R Z6860 u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5058 u20 20) u84 84) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1604 u91 91),(R Z5456 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6080,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨(R u126 Z3293 126),Z7004,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1788,Z5583,Z1788,Z1788⟩,⟨Z2602,(R Z6410 u28 28),Z2602,Z2602⟩,⟨Z3661,Z7273,Z3661,Z3661⟩⟩,⟨⟨(R Z941 u20 20),Z5250,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1900,Z5686,Z1900,Z1900⟩,⟨Z2766,Z6632,Z2766,Z2766⟩,⟨(R Z4306 u90 90),(R Z7693 u28 28),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4427,(R Z7731 u111 111),(R u65 Z26 65)⟩,⟨(R u85 (R Z1074 u69 69) 85),Z5291,(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z5716 u106 106),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2868,(R Z6680 u111 111),Z2868,Z2868⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4913 u20 20) u84 84),(R Z7849 u111 111),(R Z295 u69 69)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5395 u90 90),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z5954,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨Z3114,Z6893,Z3114,Z3114⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R (R Z5082 u20 20) u84 84) u90 90),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u1 Z1666 1),(R Z5490 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u43 Z2408 43),Z6184,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3359,Z7045,Z3359,Z3359⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R (R Z5171 u20 20) u84 84),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1829,(R Z5610 u106 106),Z1829,Z1829⟩,⟨Z2647,Z6500,Z2647,Z2647⟩,⟨(R (R Z4051 u20 20) u84 84),Z7383,(R (R Z4051 u20 20) u84 84),(R (R Z4051 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4505,(R Z7750 u28 28),(R u1 Z45 1)⟩,⟨Z1129,(R (R Z5316 u90 90) u91 91),Z1129,Z1129⟩,⟨Z1973,Z5752,Z1973,Z1973⟩,⟨(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R Z6745 u111 111),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2904 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),Z4966,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1530 126),(R Z5418 u91 91),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u43 Z2202 43),Z6000,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨(R u126 Z3200 126),Z6923,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z606,(R (R (R Z5101 u20 20) u84 84) u91 91),Z606,Z606⟩,⟨Z1718,Z5514,Z1718,Z1718⟩,⟨(R u80 Z2499 80),Z6264,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3428,Z7154,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5193 u90 90) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1850,Z5638,Z1850,Z1850⟩,⟨(R u56 Z2672 56),(R Z6542 u28 28),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7526 u28 28),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R (R Z4150 u20 20) u84 84) u106 106)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4583 u106 106),Z7769,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5345 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),(R Z5782 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),(R Z6841 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),Z5004,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1579,(R Z5441 u91 91),Z1579,Z1579⟩,⟨(R Z2268 u12 12),Z6032,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z6988,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5123 u20 20) u84 84),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1754,Z5540,Z1754,Z1754⟩,⟨(R u121 Z2548 121),Z6378,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7250 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z885 u20 20),(R Z5216 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1867,(R Z5664 u106 106),Z1867,Z1867⟩,⟨Z2719,Z6594,Z2719,Z2719⟩,⟨Z4227,(R (R Z7594 u28 28) u111 111),Z4227,Z4227⟩⟩⟩,⟨⟨⟨Z247,Z4666,Z7813,Z247⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5365 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2069,Z5837,Z2069,Z2069⟩,⟨(R u57 (R u43 Z3030 43) 57),Z6865,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5460 u91 91),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2342 u111 111),(R Z6092 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u126 Z3306 126),Z7018,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5143 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),Z5590,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2611,Z6420,Z2611,Z2611⟩,⟨Z3689,(R Z7284 u111 111),Z3689,Z3689⟩⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z5254,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1908,Z5691,Z1908,Z1908⟩,⟨(R u126 Z2815 126),Z6640,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4319 u91 91),Z7698,(R Z4319 u91 91),(R Z4319 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4343 u91 91),Z7707,(R u1 Z7 1)⟩,⟨(R u85 Z1051 85),Z5264,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R Z1921 u69 69),Z5698,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u56 Z2826 56),Z6650,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z270,Z4691,Z7823,Z270⟩,⟨(R u57 Z1248 57),(R Z5372 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z5848,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3045 121),Z6876,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z459,(R (R Z5069 u20 20) u84 84),Z459,Z459⟩,⟨(R u80 Z1638 80),(R (R Z5468 u91 91) u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u126 Z2377 126),Z6120,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3321,(R Z7024 u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5150 u20 20) u84 84) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5596,Z1818,Z1818⟩,⟨Z2620,Z6430,Z2620,Z2620⟩,⟨Z3756,(R Z7329 u111 111),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4443,(R (R Z7738 u28 28) u111 111),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),Z5299,(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1956,Z5730,Z1956,Z1956⟩,⟨(R Z2875 u120 120),Z6694,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4920 u20 20) u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R Z5402 u90 90),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5974,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3120,(R Z6898 u111 111),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z582 76),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1694 65),(R Z5497 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u43 Z2420 43),Z6208,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3382,(R Z7128 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5177 u20 20) u84 84),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1834,(R Z5616 u106 106),Z1834,Z1834⟩,⟨Z2660,Z6512,Z2660,Z2660⟩,⟨Z4095,(R Z7396 u111 111),Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4527,(R (R Z7756 u28 28) u111 111),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),(R Z5766 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z6795,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4986,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1546 126),(R Z5425 u91 91),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2242,Z6010,Z2242,Z2242⟩,⟨(R u126 Z3205 126),Z6930,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z628,(R (R Z5110 u20 20) u84 84),Z628,Z628⟩,⟨Z1729,(R Z5522 u106 106),Z1729,Z1729⟩,⟨(R u57 Z2512 57),(R Z6284 u111 111),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3449,(R Z7178 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5201 u90 90),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1855,Z5648,Z1855,Z1855⟩,⟨(R Z2690 u20 20),(R (R Z6560 u28 28) u111 111),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨(R (R Z4171 u20 20) u84 84),Z7532,(R (R Z4171 u20 20) u84 84),(R (R Z4171 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨Z141,Z4631,Z7787,Z141⟩,⟨(R u56 Z1197 56),(R Z5351 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2024 u111 111),Z5818,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2962 121),(R Z6847 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z389 1),Z5037,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1589,(R Z5447 u91 91),Z1589,Z1589⟩,⟨(R (R Z2289 u106 106) u107 107),Z6058,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3255,(R Z6993 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5130 u20 20) u84 84),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1762 u106 106),Z5561,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2576,(R Z6390 u111 111),Z2576,Z2576⟩,⟨Z3633,(R Z7256 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5237 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1876,(R Z5670 u106 106),Z1876,Z1876⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6614,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,⟨(R Z4263 u90 90),Z7616,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4379,Z7716,(R u1 Z17 1)⟩,⟨(R u85 Z1058 85),(R Z5270 u106 106),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1925,Z5704,Z1925,Z1925⟩,⟨Z2840,Z6658,Z2840,Z2840⟩⟩,⟨⟨Z288,Z4718,Z7828,Z288⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5378 u90 90) u106 106),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2083,Z5858,Z2083,Z2083⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6884,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u80 Z1646 80),(R Z5481 u91 91),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u126 Z2390 126),Z6142,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3327,(R Z7028 u111 111),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z5601,Z1822,Z1822⟩,⟨Z2631,(R Z6438 u111 111),Z2631,Z2631⟩,⟨Z3823,(R Z7355 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4483,(R Z7742 u28 28),(R u1 Z38 1)⟩,⟨(R u85 Z1105 85),Z5305,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z1962,Z5737,Z1962,Z1962⟩,⟨(R u56 Z2885 56),(R Z6708 u111 111),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4946 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u85 Z1475 85),(R Z5407 u90 90),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u43 Z2191 43),Z5986,(R u43 Z2191 43),(R u43 Z2191 43)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6907 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u76 Z588 76),(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1701 65),(R Z5504 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6226,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3388,(R (R Z7134 u28 28) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),(R (R Z5182 u20 20) u84 84),(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1838,Z5628,Z1838,Z1838⟩,⟨Z2664,Z6520,Z2664,Z2664⟩,⟨(R (R (R Z4127 u20 20) u84 84) u90 90),Z7513,(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R (R Z4127 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4559 u106 106),(R Z7762 u28 28),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R Z5335 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1990 7),(R Z5770 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),Z6831,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4992 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1560,(R Z5431 u91 91),Z1560,Z1560⟩,⟨(R u43 Z2247 43),(R Z6018 u111 111),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3210 126),Z6964,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z635,(R (R Z5115 u20 20) u84 84),Z635,Z635⟩,⟨Z1736,Z5527,Z1736,Z1736⟩,⟨(R u57 Z2525 57),Z6350,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3500,Z7223,Z3500,Z3500⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5207 u90 90),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1860,Z5655,Z1860,Z1860⟩,⟨Z2706,Z6570,Z2706,Z2706⟩,⟨(R (R Z4187 u20 20) u84 84),(R Z7578 u28 28),(R (R Z4187 u20 20) u84 84),(R (R Z4187 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4646,(R Z7800 u111 111),(R (R Z165 u12 12) u20 20)⟩,⟨Z1210,(R Z5356 u90 90),Z1210,Z1210⟩,⟨(R u56 Z2044 56),Z5824,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6856,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z5052,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1601 u91 91),(R Z5452 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2313,Z6074,Z2313,Z2313⟩,⟨(R Z3261 u111 111),(R Z6997 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z5134 u20 20) u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u43 Z1773 43),Z5577,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6400,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3645,Z7265,Z3645,Z3645⟩⟩,⟨⟨Z932,Z5245,Z932,Z932⟩,⟨Z1894,Z5682,Z1894,Z1894⟩,⟨(R u85 Z2758 85),Z6626,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨(R (R Z4275 u90 90) u106 106),(R Z7689 u28 28),(R (R Z4275 u90 90) u106 106),(R (R Z4275 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4407,(R Z7727 u111 111),(R u65 Z22 65)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5285,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5712 u106 106),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2864,Z6670,Z2864,Z2864⟩⟩,⟨⟨Z292,(R (R (R Z4906 u20 20) u84 84) u91 91),Z7844,Z292⟩,⟨Z1352,(R Z5391 u90 90),Z1352,Z1352⟩,⟨(R u57 Z2093 57),Z5865,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3103,Z6890,Z3103,Z3103⟩⟩,⟨⟨(R u43 Z512 43),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1654,(R Z5486 u91 91),Z1654,Z1654⟩,⟨Z2404,Z6168,Z2404,Z2404⟩,⟨Z3353,(R Z7034 u111 111),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z5167 u20 20) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1826,Z5606,Z1826,Z1826⟩,⟨Z2644,Z6446,Z2644,Z2644⟩,⟨(R (R Z3903 u20 20) u84 84),Z7375,(R (R Z3903 u20 20) u84 84),(R (R Z3903 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4490,(R Z7747 u28 28),(R u1 Z42 1)⟩,⟨Z1114,Z5312,Z1114,Z1114⟩,⟨Z1969,Z5746,Z1969,Z1969⟩,⟨(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),Z6727,(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184),(R (R (R u56 (R Z2900 u54 54) 56) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4961 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u85 Z1487 85),(R Z5413 u90 90),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u43 Z2197 43),Z5994,(R u43 Z2197 43),(R u43 Z2197 43)⟩,⟨(R u126 Z3197 126),Z6916,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5097 u20 20) u84 84) u91 91),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1712,Z5510,Z1712,Z1712⟩,⟨(R u80 Z2493 80),Z6252,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3422,Z7147,Z3422,Z3422⟩⟩,⟨⟨Z811,(R (R Z5188 u20 20) u84 84),Z811,Z811⟩,⟨Z1847,Z5634,Z1847,Z1847⟩,⟨Z2668,Z6532,Z2668,Z2668⟩,⟨(R (R Z4139 u20 20) u84 84),(R Z7522 u28 28),(R (R Z4139 u20 20) u84 84),(R (R Z4139 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u106 106),(R (R Z7766 u28 28) u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5341 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u7 Z1996 7),(R Z5775 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),Z6837,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4997,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1572,(R Z5436 u91 91),Z1572,Z1572⟩,⟨Z2254,Z6026,Z2254,Z2254⟩,⟨Z3231,Z6969,Z3231,Z3231⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z5120 u20 20) u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1744,Z5534,Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6368,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3506,Z7244,Z3506,Z3506⟩⟩,⟨⟨Z881,(R (R Z5212 u91 91) u106 106),Z881,Z881⟩,⟨Z1864,Z5659,Z1864,Z1864⟩,⟨(R Z2716 u84 84),Z6580,(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4211,(R Z7591 u28 28),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4658,(R Z7809 u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5361 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2058,Z5831,Z2058,Z2058⟩,⟨(R u57 (R u43 Z3021 43) 57),Z6861,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5060 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1605 u91 91),(R Z5457 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6082,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨(R u126 Z3294 126),(R Z7006 u111 111),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u80 Z693 80),(R (R Z5140 u20 20) u84 84),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1792,Z5586,Z1792,Z1792⟩,⟨Z2607,(R Z6412 u28 28),Z2607,Z2607⟩,⟨Z3663,Z7274,Z3663,Z3663⟩⟩,⟨⟨(R Z942 u20 20),Z5251,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,Z5687,Z1902,Z1902⟩,⟨(R u126 Z2803 126),Z6634,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4307 u90 90),(R (R Z7694 u28 28) u111 111),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4431 u106 106),(R Z7733 u28 28),(R u65 Z27 65)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5293,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1951,Z5725,Z1951,Z1951⟩,⟨Z2869,Z6682,Z2869,Z2869⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4914 u20 20) u84 84),(R Z7850 u111 111),(R Z296 u69 69)⟩,⟨(R u76 Z1439 76),(R Z5396 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2126 121),Z5956,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3115,Z6894,Z3115,Z3115⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u1 Z1672 1),(R Z5492 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2409,Z6192,Z2409,Z2409⟩,⟨Z3372,Z7046,Z3372,Z3372⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z5172 u20 20) u84 84),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1830,(R Z5611 u106 106),Z1830,Z1830⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z4067,Z7388,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4506,(R (R Z7751 u28 28) u111 111),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1974,(R Z5761 u106 106),Z1974,Z1974⟩,⟨(R u57 Z2939 57),(R Z6754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4967,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1535 126),(R Z5419 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2207 43),Z6002,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u126 Z3201 126),Z6925,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,(R (R Z5102 u20 20) u84 84),Z609,Z609⟩,⟨Z1723,Z5515,Z1723,Z1723⟩,⟨(R u80 Z2500 80),Z6268,(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3441,(R Z7155 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),(R Z5195 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z5639,Z1851,Z1851⟩,⟨Z2674,(R Z6546 u28 28),Z2674,Z2674⟩,⟨(R (R Z4159 u20 20) u84 84),(R Z7527 u28 28),(R (R Z4159 u20 20) u84 84),(R (R Z4159 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4587 u106 106),Z7771,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,(R Z5346 u90 90),Z1182,Z1182⟩,⟨(R u71 Z2013 71),(R Z5784 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),(R Z6843 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5010,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1581,(R Z5442 u91 91),Z1581,Z1581⟩,⟨Z2285,Z6036,Z2285,Z2285⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z6989 u111 111),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨Z652,(R (R Z5125 u20 20) u84 84),Z652,Z652⟩,⟨Z1757,Z5541,Z1757,Z1757⟩,⟨(R u121 Z2550 121),Z6380,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3606,(R Z7252 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R Z887 u20 20),(R Z5218 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1868,(R Z5665 u106 106),Z1868,Z1868⟩,⟨Z2731,Z6596,Z2731,Z2731⟩,⟨Z4231,(R Z7595 u28 28),Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z263,Z4667,Z7814,Z263⟩,⟨Z1235,(R Z5366 u90 90),Z1235,Z1235⟩,⟨Z2071,Z5841,Z2071,Z2071⟩,⟨(R u57 Z3031 57),(R Z6866 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z436,(R (R Z5065 u20 20) u84 84),Z436,Z436⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5462 u91 91),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2344 u111 111),Z6094,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R Z3315 u120 120),(R Z7019 u111 111),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5144 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,Z5591,Z1814,Z1814⟩,⟨Z2612,Z6422,Z2612,Z2612⟩,⟨Z3691,(R Z7287 u111 111),Z3691,Z3691⟩⟩,⟨⟨(R Z966 u84 84),Z5256,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1911,Z5692,Z1911,Z1911⟩,⟨(R u126 Z2816 126),(R Z6642 u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4321 u91 91),Z7699,(R Z4321 u91 91),(R Z4321 u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31026 ok31026)
