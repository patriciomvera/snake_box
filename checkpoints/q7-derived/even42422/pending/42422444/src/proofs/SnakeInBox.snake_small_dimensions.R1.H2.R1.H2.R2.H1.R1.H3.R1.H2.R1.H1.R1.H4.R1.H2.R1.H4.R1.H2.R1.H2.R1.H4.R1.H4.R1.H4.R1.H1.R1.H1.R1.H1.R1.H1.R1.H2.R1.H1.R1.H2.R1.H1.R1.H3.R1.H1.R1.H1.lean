import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29372 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424597) (lf 7969876242132420296752) (lf 155653)) (node (lf 125355869642914) (lf 16644104312) (lf 125355869642914) (lf 125355869642914)) (node (lf 128107668906181) (lf 918844280784126024) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407277777063) (lf 104463671476246) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 1035947767908483096) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1117015860944044116) (lf 16040730831) (lf 16040730831)) (node (lf 131407076245678) (lf 14899675230) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10134634630) (lf 85771235967004) (lf 10134634630) (lf 10134634630)) (node (lf 11585104751532957909034) (lf 102266124582956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 66526426865737) (lf 2007224) (lf 66526426865737) (lf 66526426865737)) (node (lf 141303956185273) (lf 5682272796012252938260) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375612447) (lf 109960223178824) (lf 6375612447) (lf 6375612447)) (node (lf 13624713411) (lf 112157300195380) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 1130507971483648042) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244315) (lf 1044936278686892054) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3342687) (lf 999913478834339920) (lf 1597579)) (node (lf 7046832165) (lf 94563637493784) (lf 7046832165) (lf 7046832165)) (node (lf 927853687049044106) (lf 981894677043822664) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7047274569) (lf 96767761055776) (lf 7047274569) (lf 7047274569))) (node (node (lf 1695903) (lf 102258473893899) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 8043555121041219354652) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 1117015860944044118) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007715) (lf 118760544075846) (lf 1007715) (lf 1007715))) (node (node (lf 85232590831888008332066826) (lf 94567328989228) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953559213) (lf 8265060173910305767468) (lf 12953559213) (lf 12953559213)) (node (lf 50033349713947) (lf 16846274670) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105595) (lf 7969714097152671875092) (lf 2105595) (lf 2105595))) (node (node (lf 14966841503) (lf 5772050443) (lf 14966841503) (lf 14966841503)) (node (lf 97926090784102505085681668) (lf 136347495612468) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 127555697860712) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 7674755346455666966554) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3359083) (lf 8781695132953935151192) (lf 13221666949)) (node (lf 1417261) (lf 102261695397912) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 112157300260940) (lf 114912724082829) (lf 114912724082829)) (node (lf 136355080093924) (lf 118758262374436) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1543675923) (lf 119852807421963) (lf 1543675923) (lf 1543675923)) (node (lf 105564995961004) (lf 918820091528314908) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 5534689831825006821388) (lf 2056403) (lf 2056403))) (node (node (lf 15944730714125) (lf 5771788299) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 981879283881033772) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130534358420930582) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 7969786154746709934100) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454621) (lf 123154362794070) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 16643981364) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280612) (lf 96766418878476) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 7010528450110397169700) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1400971) (lf 3539315) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 1035940071326973976) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854107422429315212) (lf 1035940071595622476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893029) (lf 108863060230186) (lf 893029) (lf 893029))) (node (node (lf 46732801155093) (lf 85765396856843) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387172460461588500) (lf 837764092583641132) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 103367511432038939215151174) (lf 16643981418) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798679) (lf 6125039685380314759180) (lf 7986798679) (lf 7986798679))) (node (node (lf 103914654638229) (lf 102263641784378) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115288670369) (lf 1035930175722176564) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 1130525562998865952) (lf 1843297) (lf 1843297)) (node (lf 3326221) (lf 6272631657866327261206) (lf 3326221) (lf 3326221))) (node (node (lf 11476983971) (lf 14630469643) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745223) (lf 119859250413626) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 104463537258516) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490121) (lf 1071957877524906022) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 8781623053369664536624) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 837755296490422296) (lf 125355869642884) (lf 125355869642884)) (node (lf 1044953874296258756) (lf 112163608428616) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 127008828350631) (lf 114359276273686) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 9060122635) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 1035951066443415576) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 126450951569492) (lf 14966972615) (lf 14966972615)) (node (lf 7315529777) (lf 108864402407486) (lf 7315529777) (lf 7315529777))) (node (node (lf 48929945346069) (lf 94567328546860) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399583387) (lf 864785693569187884) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287234073) (lf 13288513606) (lf 53332287234073) (lf 53332287234073)) (node (lf 9445854497302812360888) (lf 6272568606372032331796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228112407) (lf 1117002667811340360) (lf 4228112407) (lf 4228112407)) (node (lf 14161600707) (lf 119852807913524) (lf 14161600707) (lf 14161600707)) (node (lf 141302345441489) (lf 1130525563669954602) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440925) (lf 8781623039076013375510) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 7969930296323065118788) (lf 7158066364012550996100)) (node (lf 1400875) (lf 94565113888792) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 9150593976835685220424) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 114359947362336) (lf 7047258185) (lf 7047258185))) (node (node (lf 3288473613) (lf 109960223064088) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 85767678754844) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709085524113) (lf 15301640278) (lf 123709085524113) (lf 123709085524113)) (node (lf 811059) (lf 114362765934666) (lf 811059) (lf 811059))) (node (node (lf 120407060603027) (lf 102263641554996) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592315) (lf 9150503889449974857772) (lf 4362592315) (lf 4362592315)) (node (lf 122610245066907) (lf 1130514566540247052) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105581) (lf 6493992585651732906004) (lf 2105581) (lf 2105581))) (node (node (lf 53328528777241) (lf 123154362794068) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840344261) (lf 1117012562409111604) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 8560036935707285307424) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3539307) (lf 319495) (lf 319495)) (node (lf 59926403964965) (lf 109956800512024) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871693) (lf 1026932871938097228) (lf 130305886871693) (lf 130305886871693)) (node (lf 61030211084363) (lf 96768163708966) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10403094675) (lf 123154631229464) (lf 10403094675) (lf 10403094675)) (node (lf 105564995944592) (lf 1035913683047972892) (lf 105564995944592) (lf 105564995944592)) (node (lf 12544308436063486623812) (lf 1035951066711900256) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 7305577262904345001996) (lf 1728691) (lf 1728691))) (node (node (lf 1279039888305635348) (lf 119856096297012) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1441187619047604256) (lf 1008900881645305900) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690034775) (lf 765696606900404250) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 7969876226739257507860) (lf 3252619) (lf 3252619))) (node (node (lf 8265006124671624773776) (lf 125351037157387) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 98531217821735768159698950) (lf 864793390150582330) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108474425541) (lf 111060070252556) (lf 128108474425541) (lf 128108474425541)) (node (lf 3375425) (lf 999900283352629284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 123151745450008) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 136353133035596) (lf 5436465223) (lf 5436465223)) (node (lf 7315693613) (lf 108863462883376) (lf 7315693613) (lf 7315693613))) (node (node (lf 85771907383428) (lf 918820090991050763) (lf 85771907383428) (lf 85771907383428)) (node (lf 7986470935) (lf 94563771777068) (lf 7986470935) (lf 7986470935)) (node (lf 48934106603593) (lf 9933119508) (lf 48934106603593) (lf 48934106603593)) (node (lf 16645021926) (lf 828752500785184780) (lf 16645021926) (lf 16645021926))) (node (node (lf 103914386137229) (lf 12482723851) (lf 103914386137229) (lf 103914386137229)) (node (lf 7121298999747529801888) (lf 12885426228) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 53332287299617) (lf 1130517866685792292) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260687) (lf 7231871356900223533078) (lf 3260687) (lf 3260687))) (node (node (lf 15235113123) (lf 123154631311456) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 12483117114) (lf 57730333810761) (lf 57730333810761)) (node (lf 61029942616103) (lf 114359142055956) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260747) (lf 8560226090190170095654) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1071961177267748926) (lf 1335429)) (node (lf 95668720124038) (lf 1008892084880637976) (lf 95668720124038) (lf 95668720124038)) (node (lf 58829979623499) (lf 109958277005384) (lf 58829979623499) (lf 58829979623499)) (node (lf 8781695141208057757862) (lf 130851950936086) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1695889) (lf 85770966892568) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 125351439925272) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 16643981396) (lf 1712209) (lf 1712209)) (node (lf 1657385143260282928) (lf 111063828348996) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10330573015638421454868) (lf 94567328809004) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 9224227824150620029098) (lf 900814489246040108) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136354476007624) (lf 16845979722) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056315) (lf 7969669061156398088212) (lf 2056315) (lf 2056315))) (node (node (lf 10805829783) (lf 112159246434380) (lf 10805829783) (lf 10805829783)) (node (lf 8338874188302428700867) (lf 7114227764) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005191888) (lf 1130512369932877872) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3211553) (lf 6272631660065350516762) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 8781623064364780814404) (lf 4630618117)) (node (lf 102816082665643) (lf 5771788312) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388872717) (lf 1035937872572366920) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258185) (lf 93469494558756) (lf 7047258185) (lf 7047258185))) (node (node (lf 5436219409) (lf 5637341191) (lf 5436219409) (lf 5436219409)) (node (lf 401453) (lf 1116978477548339228) (lf 401453) (lf 401453)) (node (lf 1008921229322190992) (lf 16643981398) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056437) (lf 122059750096976) (lf 2056437) (lf 2056437))) (node (node (lf 6862900449933387776138) (lf 105557411659787) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 1026915279752036396) (lf 106115691405487) (lf 106115691405487)) (node (lf 9224371956933029675162) (lf 1130488178931875862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1941725) (lf 7453223277486374420500) (lf 1941725) (lf 1941725))) (node (node (lf 87046200935750735069642768) (lf 136348502523988) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026932878649893058) (lf 1117015860944044084) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (node (lf 3506485) (lf 999900283084193824) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 1035937872303685656) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301325) (lf 119860458373196) (lf 121510062301325) (lf 121510062301325)) (node (lf 109412288176133265261609002) (lf 114360350015526) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 12013723795) (lf 136348502523928) (lf 12013723795) (lf 12013723795)) (node (lf 483379) (lf 981870486714236956) (lf 483379) (lf 483379)) (node (lf 12544308436063486509076) (lf 1035953265735155812) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958549) (lf 5682272791614206427148) (lf 958549) (lf 958549))) (node (node (lf 88521223397525) (lf 9329000500) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 1035922479409578028) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025195727) (lf 1130514567479771162) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326211) (lf 7969930269934786052116) (lf 3326211) (lf 3326211))) (node (node (lf 2885984291) (lf 1106006) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177416278150) (lf 918836584202731578) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130307766132933) (lf 82473304375316) (lf 130307766132933) (lf 130307766132933)) (node (lf 3522881) (lf 7969930278730879074340) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 136347495596056) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 7114244180) (lf 6375989323) (lf 6375989323)) (node (lf 15906480301) (lf 127555160834096) (lf 15906480301) (lf 15906480301))) (node (node (lf 10470203524) (lf 85770967367708) (lf 10470203524) (lf 10470203524)) (node (lf 1573049) (lf 11543150636) (lf 1573049) (lf 1573049)) (node (lf 66526963769431) (lf 10067337238) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988264583256) (lf 8191120057635816423436) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8117414157133615939732) (lf 981890280943468608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933327044768) (lf 981894675969933364) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401054597152) (lf 1130496976098770982) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211543) (lf 8560036930209727168534) (lf 3211543) (lf 3211543))) (node (node (lf 6778363941) (lf 15033524320) (lf 6778363941) (lf 6778363941)) (node (lf 114912455614661) (lf 12885590080) (lf 114912455614661) (lf 114912455614661)) (node (lf 108203214782563847118798918) (lf 130851816718356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457357) (lf 828759099868315690) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 1044943977549987910) (lf 1335431)) (node (lf 1035923583015338118) (lf 1116978477548142616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 1008916274136924232) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 108861986488346) (lf 1908841) (lf 1908841))) (node (node (lf 1302663) (lf 94567328481304) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 868376) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 14630469718) (lf 6510223433) (lf 6510223433)) (node (lf 958547) (lf 127556503011396) (lf 958547) (lf 958547))) (node (node (lf 50031738724379) (lf 981879286095626284) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 109962706092076) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354476007624) (lf 16846143582) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056411) (lf 7969687075554907602964) (lf 2056411) (lf 2056411))) (node (node (lf 12819095707) (lf 112157300195339) (lf 12819095707) (lf 12819095707)) (node (lf 55530505183301) (lf 123151745466420) (lf 55530505183301) (lf 55530505183301)) (node (lf 9445746397715736690848) (lf 972874284790382640) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3408169) (lf 7674638252865355120666) (lf 3408169) (lf 3408169)))) (node (node (node (lf 10000375941) (lf 3359079) (lf 8560289158177139441734) (lf 10000375941)) (node (lf 783720904639398026) (lf 136347495333912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124497688531337228) (lf 112155958083660) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 136904835916005) (lf 107763145932836) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 9060401176) (lf 11879587985) (lf 11879587985)) (node (lf 401425) (lf 105563585773596) (lf 401425) (lf 401425)) (node (lf 5839167571) (lf 126458467762266) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 127557845188696) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 9060384820) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105565935583390) (lf 1026915279752052780) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101305051) (lf 1130496975025029142) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 7969741118750436147220) (lf 17249018081) (lf 17249018081))) (node (node (lf 123705863954589) (lf 1138772) (lf 123705863954589) (lf 123705863954589)) (node (lf 1026932878649892996) (lf 15301640244) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 55531981545509) (lf 87970325725196) (lf 55531981545509) (lf 55531981545509)) (node (lf 3473719) (lf 8191237162221244547104) (lf 3473719) (lf 3473719)))) (node (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 112155823800344) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 123158993305676) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893035) (lf 130853024677926) (lf 893035) (lf 893035))) (node (node (lf 7748434236364146507923) (lf 1138712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102266595197074) (lf 119857237147676) (lf 102266595197074) (lf 102266595197074)) (node (lf 48934106488855) (lf 15301689444) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7305604284502109274124) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 425995) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197744801) (lf 136350985551916) (lf 141300197744801) (lf 141300197744801)) (node (lf 123160269373598) (lf 1130496975696117792) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195149) (lf 8191048005539336503318) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 1008926172627337306) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 1035930175722405946) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041039229124) (lf 91269397528596) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211591) (lf 8781442903887011250214) (lf 3211591) (lf 3211591)))) (node (node (node (lf 112711552835717) (lf 3391869) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707655931444491223180) (lf 125351037157400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 119853881704532) (lf 7449862223) (lf 7449862223)) (node (lf 16040902830) (lf 13289062470) (lf 16040902830) (lf 16040902830))) (node (node (lf 5838725143) (lf 1008892087498440732) (lf 5838725143) (lf 5838725143)) (node (lf 16644571321) (lf 837764094462738476) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882073) (lf 16845668388) (lf 66526426882073) (lf 66526426882073)) (node (lf 136905775456473) (lf 936849886958714892) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1302559) (lf 12885426187) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 13422362676) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 1130512369261789222) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490073) (lf 855785094336987158) (lf 3490073) (lf 3490073))) (node (node (lf 55528357404677) (lf 15435874315) (lf 55528357404677) (lf 55528357404677)) (node (lf 128107132035271) (lf 125357211287616) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608643271) (lf 91269531746326) (lf 128108608643271) (lf 128108608643271)) (node (lf 3244369) (lf 855785096081817648) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3473749) (lf 7969930285327948841008) (lf 286725)) (node (lf 1026915284114751620) (lf 16643981323) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668971721) (lf 918844280918343752) (lf 128107668971721) (lf 128107668971721)) (node (lf 135805324288199) (lf 107762206408726) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 7527046286980976582794) (lf 3539325) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 119853881704472) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 15033172052) (lf 13893198023) (lf 13893198023)) (node (lf 7449944145) (lf 15570763880) (lf 7449944145) (lf 7449944145))) (node (node (lf 10604437638) (lf 10470088732) (lf 10604437638) (lf 10604437638)) (node (lf 11585104751532957909018) (lf 7379562415175108132908) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 48933972287513) (lf 2056376) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303956054201) (lf 5903633724897170210836) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2080595991) (lf 109960491614280) (lf 2080595991) (lf 2080595991)) (node (lf 14161584323) (lf 1117004865827602484) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961617) (lf 1130512369530224682) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277083) (lf 1071957876451164182) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3375457) (lf 1044957171689521246) (lf 1335443)) (node (lf 1333122667527847972) (lf 94563771711512) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 981897982156300426) (lf 119860189937736) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 860263) (lf 12349341728) (lf 860263) (lf 860263))) (node (node (lf 1695919) (lf 102263909990424) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8412490002516081475612) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556937) (lf 15033172054) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007699) (lf 122059079008326) (lf 1007699) (lf 1007699))) (node (node (lf 87421711769747) (lf 1116987274648551468) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953559197) (lf 8412634126500250615852) (lf 12953559197) (lf 12953559197)) (node (lf 12765696389844703002698) (lf 1130493675819008012) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2056429) (lf 8191075026037589147668) (lf 2056429) (lf 2056429))) (node (node (lf 8191210140627843104918) (lf 9328836692) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 704564) (lf 112713432342723) (lf 112713432342723)) (node (lf 7181492323) (lf 1130514569895690302) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 8560226083593100328986) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221798021) (lf 3391851) (lf 8781695136252470034526) (lf 13221798021)) (node (lf 26941055131685) (lf 12482723864) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 1117004865827668044) (lf 121509793849541) (lf 121509793849541)) (node (lf 128108541542600) (lf 122056797306916) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1812111379) (lf 119856096296984) (lf 1812111379) (lf 1812111379)) (node (lf 97318457409680) (lf 85767679016988) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698569875) (lf 1026943867457142880) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371))) (node (node (lf 18143888187405) (lf 9328836660) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 9150566939844758159404) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832738461) (lf 1130491477735243802) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 936849887495585812) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 123151745466379) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 7379562422871689527354) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678058756990325784612) (lf 12349177868) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3506491) (lf 828759099465662500) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1663115) (lf 3252619) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 112157300195352) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898083468) (lf 126457528238156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 893005) (lf 118758665027626) (lf 893005) (lf 893005))) (node (node (lf 46732801187861) (lf 85771235524636) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228276247) (lf 900814488306352172) (lf 4228276247) (lf 4228276247)) (node (lf 103367511432038939215151126) (lf 137999850315814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974951) (lf 828750301761896460) (lf 974951) (lf 974951))) (node (node (lf 121506840682645) (lf 102263910219834) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197695665) (lf 12482723892) (lf 141300197695665) (lf 141300197695665)) (node (lf 53332690018385) (lf 1130496975964553252) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162383) (lf 6493992586751244533782) (lf 3162383) (lf 3162383))) (node (node (lf 12013854883) (lf 14630871130) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 125356808634426) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892455) (lf 107762072190996) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 7969885243834116915238) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 891817192172601406) (lf 1106053)) (node (lf 1368103) (lf 900805692213133336) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045382) (lf 109956934828104) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 131407143297191) (lf 118757322850326) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 112159246352395) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 123152416636952) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 15435874388) (lf 16040714439) (lf 16040714439)) (node (lf 7047094321) (lf 118760007204926) (lf 7047094321) (lf 7047094321))) (node (node (lf 48930482233367) (lf 864785690750451723) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911276699) (lf 105564659515436) (lf 105015911276699) (lf 105015911276699)) (node (lf 66526963769369) (lf 16443293766) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445854497302812229816) (lf 6493929535256949604372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6375596055) (lf 13422878792) (lf 6375596055) (lf 6375596055)) (node (lf 15235342531) (lf 123151745450036) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 1130534359763107882) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 6125039693076896153626) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3514795) (lf 8191291225207982391364) (lf 1089541)) (node (lf 58827831877675) (lf 11543085080) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 123158724870216) (lf 44535388921925) (lf 44535388921925)) (node (lf 860261) (lf 118757993938976) (lf 860261) (lf 860261))) (node (node (lf 5435957261) (lf 112159246352408) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1026906483658752028) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 15435874390) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 679987) (lf 118760812511306) (lf 679987) (lf 679987))) (node (node (lf 120409073885339) (lf 102258474123275) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592303) (lf 112161729380396) (lf 4362592303) (lf 4362592303)) (node (lf 122610245001371) (lf 675621316220600340) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105565) (lf 828752501322055700) (lf 2105565) (lf 2105565))) (node (node (lf 53330676293661) (lf 123154631229524) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342661) (lf 14630469684) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 936856482887630916) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 882806692772347936) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 109956934729752) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 1035940071327055948) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076801099) (lf 12349390886) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013707411) (lf 126452897726488) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 85769021194268) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 126458870415456) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056518695862450) (lf 7453151215494289850380) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1279039888305635340) (lf 123154631229492) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 175926222913568) (lf 123156845821996) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690001999) (lf 1130496975293464602) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260675) (lf 7969885233938512265236) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453079184) (lf 126452897726550) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 927851487757353094) (lf 105565599039546) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 128108474425509) (lf 114358605185036) (lf 128108474425509) (lf 128108474425509)) (node (lf 3408193) (lf 7969849213937586257956) (lf 3408193) (lf 3408193)))) (node (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 125351037141016) (lf 130304007577765) (lf 130304007577765)) (node (lf 6376005711) (lf 123151745466452) (lf 6376005711) (lf 6376005711)) (node (lf 7315497005) (lf 111062486171696) (lf 7315497005) (lf 7315497005))) (node (node (lf 10470203538) (lf 85770967351324) (lf 10470203538) (lf 10470203538)) (node (lf 1396180759832051750) (lf 981879282806980652) (lf 1396180759832051750) (lf 1396180759832051750)) (node (lf 66526426882133) (lf 16845537300) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929))) (node (node (lf 121506572181645) (lf 12483387450) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545776) (lf 918844280247222324) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457315920) (lf 972867687720615972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293455) (lf 7305658333195195957270) (lf 3293455) (lf 3293455))) (node (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098123534404) (lf 136351925076026) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 57731273252903) (lf 118757188632596) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293515) (lf 8560262118987189125158) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 909834889216999492) (lf 1597573)) (node (lf 1035923583015338118) (lf 1026906483658555416) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99739700883462732043010058) (lf 1117002666804412488) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9076843046387410583718) (lf 87971265249306) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1302667) (lf 85763786211339) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 15301640216) (lf 7449600047) (lf 7449600047)) (node (lf 53331750395977) (lf 1008926169741606998) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385142991847472) (lf 114362363281476) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1261056275853262868) (lf 94567060389932) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 9224227824150620029082) (lf 8412616112101741101100) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15034163400) (lf 16846028880) (lf 15034163400) (lf 15034163400)) (node (lf 1007723) (lf 8191029990041315360788) (lf 1007723) (lf 1007723))) (node (node (lf 12819112095) (lf 112155958018059) (lf 12819112095) (lf 12819112095)) (node (lf 1613893) (lf 136347495596084) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 1130514568956166192) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244321) (lf 6493992588950267789338) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 8191264204709729747014) (lf 2483200005)) (node (lf 102815948431523) (lf 125351036878872) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124497688531386436) (lf 126457259802696) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121032777) (lf 96768029491236) (lf 8121032777) (lf 8121032777))) (node (node (lf 10805715085) (lf 9060384792) (lf 10805715085) (lf 10805715085)) (node (lf 4362477613) (lf 10469408796) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 1008926170412744794) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007267) (lf 127557308317776) (lf 2007267) (lf 2007267))) (node (node (lf 8043492070650799079562) (lf 109960223064116) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 94565114216492) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956933029609626) (lf 1130491477466808342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1941693) (lf 7969732111551181389844) (lf 1941693) (lf 1941693))) (node (node (lf 87046201075363972919820304) (lf 136347495596043) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 918844288368394372) (lf 15033172020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1035953273856082082) (lf 81373255860236) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522869) (lf 7674701306558673305632) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786292748) (lf 109958276907032) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130306155323533) (lf 8412724216084984234060) (lf 130306155323533) (lf 130306155323533)) (node (lf 109412288176133265261412394) (lf 118758396592166) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14161207443) (lf 136347495104523) (lf 14161207443) (lf 14161207443)) (node (lf 417811) (lf 1026906483659030556) (lf 417811) (lf 417811)) (node (lf 48934106587159) (lf 9150621013826612281444) (lf 48934106587159) (lf 48934106587159)) (node (lf 958517) (lf 6124994649384040972300) (lf 958517) (lf 958517))) (node (node (lf 88521223397517) (lf 136347495333899) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691389089) (lf 126455380754476) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025195679) (lf 1130534358689366042) (lf 123710025195679) (lf 123710025195679)) (node (lf 3482023) (lf 8191291198819703324692) (lf 3482023) (lf 3482023))) (node (node (lf 2886000675) (lf 704523) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177349128326) (lf 102261695610938) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130307766132901) (lf 84672327663636) (lf 130307766132901) (lf 130307766132901)) (node (lf 3547567) (lf 8560226089090658467876) (lf 3547567) (lf 3547567)))) (node (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 130303739076749) (lf 688152) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 136347495612500) (lf 7449731147) (lf 7449731147)) (node (lf 130307430383788) (lf 130853695766576) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1237015) (lf 85767678558219) (lf 1237015) (lf 1237015)) (node (lf 16644571321) (lf 7379535393577343860780) (lf 16644571321) (lf 16644571321)) (node (lf 53332287348761) (lf 16845553686) (lf 53332287348761) (lf 53332287348761)) (node (lf 1693419988130267224) (lf 828759097855049740) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 8117414157133615939724) (lf 1026926277217255488) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602263833815416992) (lf 1026930672914726964) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025212121) (lf 1130500274633703462) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227927) (lf 828755799991205910) (lf 3227927) (lf 3227927))) (node (node (lf 6778429477) (lf 15301927012) (lf 6778429477) (lf 6778429477)) (node (lf 119310502125765) (lf 12885606464) (lf 119310502125765) (lf 119310502125765)) (node (lf 108203214782563847118798886) (lf 84672461881366) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490125) (lf 7453277332776530870314) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 1071965575314260038) (lf 1597575)) (node (lf 3288653861) (lf 10469212184) (lf 3288653861) (lf 3288653861)) (node (lf 120410282221763) (lf 109958277021768) (lf 120410282221763) (lf 120410282221763)) (node (lf 7047274597) (lf 118757591285786) (lf 7047274597) (lf 7047274597))) (node (node (lf 1433735) (lf 9060122648) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 16643981336) (lf 16040468655) (lf 16040468655)) (node (lf 101553310987325458780586000) (lf 1026943867054456918) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1007735) (lf 130855037943876) (lf 1007735) (lf 1007735))) (node (node (lf 50031738740763) (lf 1008900883591462956) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 918828887621337132) (lf 12953559227) (lf 12953559227)) (node (lf 136354476007624) (lf 15570215016) (lf 136354476007624) (lf 136354476007624)) (node (lf 2056379) (lf 6125039689778361270292) (lf 2056379) (lf 2056379))) (node (node (lf 14966579355) (lf 112159515033676) (lf 14966579355) (lf 14966579355)) (node (lf 55531042054213) (lf 125351037157428) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746396616225063072) (lf 1130525564072607792) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3457321) (lf 936849887898239002) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074117765) (lf 3408231) (lf 8781650087062056714310) (lf 11074117765)) (node (lf 837765199746654346) (lf 426008) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 114912724082885) (lf 1008918473160163404) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608659657) (lf 108862657576996) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14027071633) (lf 5771558923) (lf 14027071633) (lf 14027071633)) (node (lf 106114751783085) (lf 7527172387765978988572) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1117012562409242714) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 130856380121176) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 5637570571) (lf 1286173) (lf 1286173)) (node (lf 864796144299262110) (lf 1035922479141011500) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832853197) (lf 1130500273559961622) (lf 14832853197) (lf 14832853197)) (node (lf 17249018049) (lf 8560036929110215540756) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454623) (lf 119855827861590) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 15435874356) (lf 1630279) (lf 1630279)) (node (lf 57731139018789) (lf 90169349013516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359035) (lf 6272640672762163413028) (lf 3359035) (lf 3359035)))) (node (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 112155958018072) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 1026932872340865100) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742821) (lf 96768432144426) (lf 7315742821) (lf 7315742821))) (node (node (lf 1220629) (lf 774704900767711243) (lf 1220629) (lf 1220629)) (node (lf 1387172460461703204) (lf 123155772080156) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232641470487) (lf 136354743648356) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 7453178237092054122508) (lf 8121147495) (lf 8121147495))) (node (node (lf 103914386186381) (lf 864793392096739386) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557171377) (lf 900822184887795764) (lf 106115557171377) (lf 106115557171377)) (node (lf 1008928926708908190) (lf 1130500274231050272) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244301) (lf 828750302432985110) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 119856096428122) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 12482953274) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041039229092) (lf 93468420816916) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227975) (lf 891813892429758502) (lf 3227975) (lf 3227975)))) (node (node (node (lf 112711552966797) (lf 3416479) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 126450683002904) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 14630469716) (lf 14027448523) (lf 14027448523)) (node (lf 131407076245678) (lf 13557497930) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 84023517438318590189256710) (lf 1008892084880637963) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644571321) (lf 8043618180232095678508) (lf 16644571321) (lf 16644571321)) (node (lf 53332287332425) (lf 16845684774) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456441) (lf 972878683977744396) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214846491) (lf 918844284206678088) (lf 2214846491) (lf 2214846491)) (node (lf 6644342851) (lf 112155823800372) (lf 6644342851) (lf 6644342851)) (node (lf 141302345490649) (lf 1130517866820010022) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522841) (lf 936849887629803542) (lf 3522841) (lf 3522841))) (node (node (lf 125905692565667) (lf 1106026) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107668906183) (lf 126456722931776) (lf 128107668906183) (lf 128107668906183)) (node (lf 128108608643239) (lf 93468555034646) (lf 128108608643239) (lf 128108608643239)) (node (lf 3342673) (lf 891813893100847152) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 548871) (lf 3490133) (lf 8781587024572645507120) (lf 548871)) (node (lf 125355399856260) (lf 16644137080) (lf 125355399856260) (lf 125355399856260)) (node (lf 972891882211819716) (lf 8486421118188385828936) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805324288167) (lf 108861718052886) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 14630469656) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1117018059967332436) (lf 14966972619) (lf 14966972619)) (node (lf 7449944113) (lf 15973417070) (lf 7449944113) (lf 7449944113))) (node (node (lf 86871553228934) (lf 10469212171) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104749883086422042) (lf 864785692227010604) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426865689) (lf 16845881406) (lf 66526426865689) (lf 66526426865689)) (node (lf 136904835801273) (lf 6051207677487115059220) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 4228112411) (lf 1008916276754251848) (lf 4228112411) (lf 4228112411)) (node (lf 15235326147) (lf 13690830900) (lf 15235326147) (lf 15235326147)) (node (lf 123709890961569) (lf 1130514568553513002) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293467) (lf 7969876227838769135638) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3408225) (lf 1071978769453793374) (lf 1597587)) (node (lf 162734700544036) (lf 1008900880973791256) (lf 162734700544036) (lf 162734700544036)) (node (lf 981896882577490058) (lf 8486511190180933402696) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7047274569) (lf 107762877497376) (lf 7047274569) (lf 7047274569))) (node (node (lf 7600842271574581133446) (lf 105562176487448) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 900805692213329948) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 1035953265466703958) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007667) (lf 127556637229126) (lf 1007667) (lf 1007667))) (node (node (lf 102815008792731) (lf 11543085067) (lf 102815008792731) (lf 102815008792731)) (node (lf 12684992669) (lf 8486421102795223040044) (lf 12684992669) (lf 12684992669)) (node (lf 12765696389844703002650) (lf 1130496974353940492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056413) (lf 6125057704176870785044) (lf 2056413) (lf 2056413))) (node (node (lf 1318945) (lf 119852807913483) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 1035947767908483124) (lf 125907571876035) (lf 125907571876035)) (node (lf 7181459523) (lf 1130517868430622782) (lf 7181459523) (lf 7181459523)) (node (lf 3457325) (lf 8781587012478017601562) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3441003) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 12885426200) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 13690896460) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355080093896) (lf 127554355527716) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1812127763) (lf 123154362794008) (lf 1812127763) (lf 1812127763)) (node (lf 864788446912544912) (lf 981870486714220572) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 119860928987282) (lf 9150612004428334268512) (lf 119860928987282) (lf 119860928987282)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 10477894764999764770828) (lf 119855827861556) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028272) (lf 119858310889516) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008927827197264028) (lf 1130493676758532122) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3219847) (lf 7453367392674450538516) (lf 3219847) (lf 3219847))) (node (node (lf 864779649745649808) (lf 123154631229526) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 98531217785703672605851654) (lf 8043645209526441345082) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076771388835266596) (lf 107761535320076) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522875) (lf 7305703376888051138596) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 13690830872) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1117004865827848268) (lf 1695823) (lf 1695823)) (node (lf 892973) (lf 127554758180906) (lf 892973) (lf 892973))) (node (node (lf 83418980732527781374738436) (lf 864776899422322716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3422871575) (lf 918828887084269612) (lf 3422871575) (lf 3422871575)) (node (lf 1777753) (lf 16845471756) (lf 1777753) (lf 1777753)) (node (lf 974935) (lf 7305631306099873546252) (lf 974935) (lf 974935))) (node (node (lf 103914654638221) (lf 1008908580441292858) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197695649) (lf 918839882200645684) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690018337) (lf 1130500274499485732) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211535) (lf 7969732112650693017622) (lf 3211535) (lf 3211535))) (node (node (lf 15235080355) (lf 1035951068658057312) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 1035930175990972474) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616163) (lf 108861583835156) (lf 61029942616163) (lf 61029942616163)) (node (lf 3195211) (lf 8191246172719034187814) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 999903583229689918) (lf 1138821)) (node (lf 385063) (lf 918820090991050776) (lf 385063) (lf 385063)) (node (lf 1044953874766045380) (lf 1008916274136907848) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 9076870068535266394310) (lf 122055857782806) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1302673) (lf 9060401163) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 15033171992) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 136347495776340) (lf 16040845519) (lf 16040845519)) (node (lf 1657385143260479568) (lf 127556100358206) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 48930482233365) (lf 918828891312324652) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911211163) (lf 7527172396562072010796) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426767385) (lf 13288562758) (lf 66526426767385) (lf 66526426767385)) (node (lf 9187586568371679461560) (lf 828744804740546580) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 6375858207) (lf 13422362635) (lf 6375858207) (lf 6375858207)) (node (lf 14161633475) (lf 125351037141044) (lf 14161633475) (lf 14161633475)) (node (lf 141302345441441) (lf 1130507971886301232) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522845) (lf 7305631313796454940698) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 8191327254005001420868) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 109955995041816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 9150611991234194735176) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738633) (lf 127554087092256) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288604689) (lf 112155286503435) (lf 3288604689) (lf 3288604689)) (node (lf 4362477615) (lf 1035913683047710748) (lf 4362477615) (lf 4362477615)) (node (lf 8265082710607389065360) (lf 136347495776342) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 111830139851395718072385586) (lf 127556905664586) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102815008776339) (lf 102263909990452) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341807) (lf 94563772039212) (lf 4228341807) (lf 4228341807)) (node (lf 120410684874907) (lf 1130494775867523092) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105533) (lf 7010501419716539875348) (lf 2105533) (lf 2105533))) (node (node (lf 53330676293657) (lf 126452897726548) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907571875973) (lf 1026943867054456884) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369789603) (lf 1130534361642156102) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 891813892027105312) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 59926403915789) (lf 1008916274136809496) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 13690912844) (lf 130306155323589) (lf 130306155323589)) (node (lf 61030076604459) (lf 107763280150566) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 9060565016) (lf 14161191059) (lf 14161191059)) (node (lf 434227) (lf 1116978477548601372) (lf 434227) (lf 434227)) (node (lf 102762974708232082422267924) (lf 15033253984) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 991349) (lf 7674512144379207122956) (lf 991349) (lf 991349))) (node (node (lf 1279038238836817932) (lf 125353654517812) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691421881) (lf 1026915280154820652) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690001951) (lf 1130500273828397082) (lf 53332690001951) (lf 53332690001951)) (node (lf 3285391) (lf 8191246162823429537812) (lf 3285391) (lf 3285391))) (node (node (lf 1335331) (lf 9329000534) (lf 1335331) (lf 1335331)) (node (lf 8486430125394151096454) (lf 7527172404258653405242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130307497681093) (lf 118756651761676) (lf 130307497681093) (lf 130307497681093)) (node (lf 3440961) (lf 7969876235535350530084) (lf 3440961) (lf 3440961)))) (node (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 126450682986520) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449747535) (lf 125351037157460) (lf 7449747535) (lf 7449747535)) (node (lf 15906676941) (lf 114361021104176) (lf 15906676941) (lf 15906676941))) (node (node (lf 10000416900) (lf 85767544340491) (lf 10000416900) (lf 10000416900)) (node (lf 1396180759832051734) (lf 1026915279751774252) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 48934106603545) (lf 10067288086) (lf 48934106603545) (lf 48934106603545)) (node (lf 13872496543863466164312) (lf 7453250294686092181516) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6936696433977169445004) (lf 105562176651328) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 109956800512052) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1585320401457315872) (lf 1130525563267301412) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326223) (lf 7674593214670058078230) (lf 3326223) (lf 3326223))) (node (node (lf 1351717) (lf 15033491552) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593321030) (lf 109964048269376) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 56631493189671) (lf 122055723565076) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342667) (lf 8560289140584953397286) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 936856486981271620) (lf 1138823)) (node (lf 126455045701766) (lf 1035913683047514136) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291179273090748661770) (lf 13422461000) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266164902) (lf 91269800181786) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1433739) (lf 85771235328024) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 126450951569432) (lf 11879702699) (lf 11879702699)) (node (lf 5436448841) (lf 1035947767908483158) (lf 5436448841) (lf 5436448841)) (node (lf 1657384043480219696) (lf 118760409858116) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1261056276323049492) (lf 94563771711499) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 9224227824150619963546) (lf 8486403088396713525292) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16644833497) (lf 16443441240) (lf 16644833497) (lf 16644833497)) (node (lf 1007707) (lf 6125012668180596998164) (lf 1007707) (lf 1007707))) (node (node (lf 14966595743) (lf 112159514869836) (lf 14966595743) (lf 14966595743)) (node (lf 55531042021443) (lf 688180) (lf 55531042021443) (lf 55531042021443)) (node (lf 9445746397716005191840) (lf 936845487771353136) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277089) (lf 828755800259641370) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 8781560015069509140550) (lf 4630683653)) (node (lf 102816082649251) (lf 126450682724376) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124497688531386380) (lf 13422641224) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 991337) (lf 12349374500) (lf 991337) (lf 991337))) (node (node (lf 11879456909) (lf 5637341195) (lf 11879456909) (lf 11879456909)) (node (lf 4362477585) (lf 837755298235498524) (lf 4362477585) (lf 4362477585)) (node (lf 1008921229187940496) (lf 123159932829786) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007219) (lf 130855843250256) (lf 2007219) (lf 2007219))) (node (node (lf 8043618172539944263818) (lf 112159246352436) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 11543412780) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9224362949183415074970) (lf 1130493676490096662) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1810621) (lf 8191093040436098662420) (lf 1810621) (lf 1810621))) (node (node (lf 87046201075363972919787536) (lf 1106004) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1026930679425286276) (lf 1035953265466703924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876069) (lf 82472767504396) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 7674728328156437577760) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 11068532857727317475340) (lf 1117002666804314136) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 8486511192379956658252) (lf 121509793800333) (lf 121509793800333)) (node (lf 109412288167125515646877738) (lf 122056931524646) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 12013756563) (lf 196615) (lf 12013756563) (lf 12013756563)) (node (lf 12550824099) (lf 1035913683047989276) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 126459138850916) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 6051225687487578062860) (lf 2040053) (lf 2040053))) (node (node (lf 103914654638235) (lf 425991) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197744825) (lf 1116987273641803820) (lf 141300197744825) (lf 141300197744825)) (node (lf 123160269373646) (lf 1130493677161185312) (lf 123160269373646) (lf 123160269373646)) (node (lf 3514795) (lf 8191327227616722354196) (lf 3514795) (lf 3514795))) (node (node (lf 3422871587) (lf 1138774) (lf 3422871587) (lf 3422871587)) (node (lf 1646665) (lf 12482936890) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 87970862596116) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195205) (lf 8191327236412815376420) (lf 3195205) (lf 3195205)))) (node (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936768500368374268044) (lf 119852807929880) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 704596) (lf 6375989319) (lf 6375989319)) (node (lf 7449960551) (lf 12752191550) (lf 7449960551) (lf 7449960551))) (node (node (lf 2080579607) (lf 85771235803164) (lf 2080579607) (lf 2080579607)) (node (lf 16644571321) (lf 7527109346167288709164) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882121) (lf 16845586458) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956300009) (lf 882806691430170636) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8117414155484147122316) (lf 1116998269764829248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1597507) (lf 1035937872303685684) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 1130507971215212582) (lf 123710025212113) (lf 123710025212113)) (node (lf 3326231) (lf 8191120063133374562326) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338053) (lf 15301640203) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 119859653066816) (lf 128106595147973) (lf 128106595147973)) (node (lf 108203214755541699262988326) (lf 87970996813846) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178833) (lf 7674638261661448142890) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204363) (lf 3244383) (lf 936859785516154954) (lf 1204363)) (node (lf 7046750245) (lf 94561490010136) (lf 7046750245) (lf 7046750245)) (node (lf 120410416439491) (lf 1117002666804428872) (lf 120410416439491) (lf 120410416439491)) (node (lf 7047274597) (lf 90170691190816) (lf 7047274597) (lf 7047274597))) (node (node (lf 1695879) (lf 9328558104) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 774704901304713244) (lf 11745452199) (lf 11745452199)) (node (lf 114912858317001) (lf 1035951066443415638) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 111063962566726) (lf 974931) (lf 974931))) (node (node (lf 50031738707987) (lf 1008900883859898412) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685107373) (lf 918828887755554860) (lf 12685107373) (lf 12685107373)) (node (lf 1794139) (lf 15570264168) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 7305631310497920057364) (lf 1007725) (lf 1007725))) (node (node (lf 12819095703) (lf 13690830859) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 126450683002932) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859683) (lf 1130534360165761072) (lf 1859683) (lf 1859683)) (node (lf 3522857) (lf 972878684917268506) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221601413) (lf 3424615) (lf 8560262142076933308496) (lf 13221601413)) (node (lf 837764100167843978) (lf 102260219002904) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301387) (lf 1026932871938080844) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835915977) (lf 111061680865316) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027202705) (lf 9328836632) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 900805693018800156) (lf 106114751766673) (lf 106114751766673)) (node (lf 5704933443) (lf 14630600794) (lf 5704933443) (lf 5704933443)) (node (lf 2023603) (lf 127558247841886) (lf 2023603) (lf 2023603))) (node (node (lf 18143888236565) (lf 9328820276) (lf 18143888236565) (lf 18143888236565)) (node (lf 105565935485086) (lf 94565114232876) (lf 105565935485086) (lf 105565935485086)) (node (lf 14832853149) (lf 1130514567211335702) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 6494019607249497178132) (lf 17248821441) (lf 17248821441))) (node (node (lf 106113677893777) (lf 119852807929867) (lf 106113677893777) (lf 106113677893777)) (node (lf 56629748359235) (lf 136347495776308) (lf 56629748359235) (lf 56629748359235)) (node (lf 59930162274341) (lf 91268860657676) (lf 59930162274341) (lf 59930162274341)) (node (lf 3391803) (lf 7969741127546529169444) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1155211) (lf 3473779) (lf 1155211) (lf 1155211)) (node (lf 130304007577771) (lf 1008918473160097816) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 9150611993433217990732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742797) (lf 12349423658) (lf 7315742797) (lf 7315742797))) (node (node (lf 29139004497941) (lf 774704907143184412) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387172460461703188) (lf 125354795368476) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232641372183) (lf 15435907174) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 7969687071156861091852) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506572230797) (lf 102260219002891) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115557171361) (lf 102260353220660) (lf 106115557171361) (lf 106115557171361)) (node (lf 123160269275294) (lf 1130507970812559392) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260685) (lf 7969714098252183502870) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 1117012562409111563) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 8265123232001670463546) (lf 48933703852103) (lf 48933703852103)) (node (lf 9003056068993060733092) (lf 96766955749396) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3342663) (lf 999900283486847014) (lf 3342663) (lf 3342663)))) (node (node (node (lf 6346382602072256233604) (lf 3441021) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707709974640019669132) (lf 7114244120) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 1026943867054456916) (lf 14027448519) (lf 14027448519)) (node (lf 16040706222) (lf 13960151120) (lf 16040706222) (lf 16040706222))) (node (node (lf 86871553228934) (lf 1008892087766876188) (lf 86871553228934) (lf 86871553228934)) (node (lf 1531963) (lf 8412553061706957799468) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 16845717546) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905775325369) (lf 7674728317161321299980) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2214846487) (lf 109960223162440) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 112155958018100) (lf 5033746499) (lf 5033746499)) (node (lf 123710025179297) (lf 1130534359494672422) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162395) (lf 972878684648833046) (lf 3162395) (lf 3162395))) (node (node (lf 125905692565637) (lf 868363) (lf 125905692565637) (lf 125905692565637)) (node (lf 119311039013061) (lf 12885770304) (lf 119311039013061) (lf 119311039013061)) (node (lf 135805726957799) (lf 96767089967126) (lf 135805726957799) (lf 135805726957799)) (node (lf 3375445) (lf 972878686393663536) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286739) (lf 3539285) (lf 8560262124484747264048) (lf 286739)) (node (lf 1026915284114751620) (lf 774704900767711256) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044949476249747652) (lf 9150503904843137646664) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108608413863) (lf 111060741341206) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723245044590002182) (lf 9059893259) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1026943867054456856) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 15301640276) (lf 16040714443) (lf 16040714443)) (node (lf 7449747505) (lf 107764890763326) (lf 7449747505) (lf 7449747505))) (node (node (lf 18143619768341) (lf 94561490010123) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559963) (lf 8412580083304722071596) (lf 105016045559963) (lf 105016045559963)) (node (lf 66526963769417) (lf 16845930564) (lf 66526963769417) (lf 66526963769417)) (node (lf 9445854497302812360920) (lf 6124994653782087483412) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 6375596059) (lf 1035937874518523976) (lf 6375596059) (lf 6375596059)) (node (lf 13624729795) (lf 5772050484) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 1130517867088445482) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391773) (lf 7969930271034297679894) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597603) (lf 3440993) (lf 1071984267011932264) (lf 1597603)) (node (lf 162734700625956) (lf 1026915279751708696) (lf 162734700625956) (lf 162734700625956)) (node (lf 981897982089117834) (lf 1008916274808094792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032805) (lf 108862389141536) (lf 8121032805) (lf 8121032805))) (node (node (lf 2214731789) (lf 105557411430411) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 85767544537116) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 125351439925334) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 130855172161606) (lf 811091) (lf 811091))) (node (node (lf 102814874558611) (lf 11543863340) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 918828889097732140) (lf 1564735) (lf 1564735)) (node (lf 12765696388194831515674) (lf 1130500272888872972) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2056381) (lf 6272631656766815633428) (lf 2056381) (lf 2056381))) (node (node (lf 35736342732825) (lf 119856096297044) (lf 35736342732825) (lf 35736342732825)) (node (lf 125907840311491) (lf 119853881704500) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181459491) (lf 1130525565012131902) (lf 7181459491) (lf 7181459491)) (node (lf 3522861) (lf 7969732118148251156512) (lf 3522861) (lf 3522861)))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 918844280247222296) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 1008918473160179788) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080077512) (lf 130852890460196) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10134659219) (lf 123151744958475) (lf 10134659219) (lf 10134659219)) (node (lf 105564995960976) (lf 1026906483659014172) (lf 105564995960976) (lf 105564995960976)) (node (lf 48933972254741) (lf 125359358771296) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 7231790286609372577804) (lf 1859763) (lf 1859763))) (node (node (lf 10477894764999764770828) (lf 119852807651339) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028256) (lf 8412724198492798189612) (lf 175926223028256) (lf 175926223028256)) (node (lf 1826911) (lf 1130494776270176282) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 7674728321559367811092) (lf 3227907) (lf 3227907))) (node (node (lf 1008894837821505680) (lf 125353386082390) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 8265006138411358617658) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 107598678076773038304034852) (lf 108861046964236) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3350935) (lf 7969786163542802956324) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740957921293) (lf 3408249) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915728511141) (lf 5772050456) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465227) (lf 13691076684) (lf 5436465227) (lf 5436465227)) (node (lf 7315693645) (lf 12349472816) (lf 7315693645) (lf 7315693645))) (node (node (lf 85771907383428) (lf 900805696441352220) (lf 85771907383428) (lf 85771907383428)) (node (lf 4228177943) (lf 94563637559340) (lf 4228177943) (lf 4228177943)) (node (lf 53332287348821) (lf 16442884116) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7969714092754625363980) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506840682637) (lf 12483354682) (lf 121506840682637) (lf 121506840682637)) (node (lf 141300197630113) (lf 981890277923356724) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332689952801) (lf 1130514568150859812) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244303) (lf 8560027923010472411158) (lf 3244303) (lf 3244303))) (node (node (lf 12013887651) (lf 123154362876000) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 126456320278586) (lf 57730333745221) (lf 57730333745221)) (node (lf 61029942616135) (lf 111060607123476) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 7969930279830390702118) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 1044939579503476798) (lf 1204357)) (node (lf 843815) (lf 85767678558232) (lf 843815) (lf 843815)) (node (lf 1663051) (lf 1035937872303784008) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 127553416003606) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1433745) (lf 85763786211335) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 1035953265466703896) (lf 4228243495) (lf 4228243495)) (node (lf 8781650092566125297862) (lf 868436) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1657385143260479536) (lf 108864805060676) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1261025489527685140) (lf 94563637493771) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 102816351084699) (lf 900814489111822380) (lf 102816351084699) (lf 102816351084699)) (node (lf 136904298930377) (lf 16845946950) (lf 136904298930377) (lf 136904298930377)) (node (lf 9445854496202495295672) (lf 7305586274501646270484) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10805829787) (lf 112159514853452) (lf 10805829787) (lf 10805829787)) (node (lf 15235375299) (lf 126450682986548) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 1130511270421233712) (lf 141302345375905) (lf 141302345375905)) (node (lf 3178785) (lf 7969714100451206758426) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 8560262135479863541828) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 5637570584) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 125357748158536) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121032805) (lf 91270471270436) (lf 8121032805) (lf 8121032805))) (node (node (lf 5436088337) (lf 112159514787864) (lf 5436088337) (lf 5436088337)) (node (lf 4362477613) (lf 85769020932124) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 868438) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023669) (lf 118761215164496) (lf 2023669) (lf 2023669))) (node (node (lf 120409073868947) (lf 105562176487476) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341791) (lf 981879282807242796) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675210) (lf 101165002874900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2007229) (lf 7305649324896429572116) (lf 2007229) (lf 2007229))) (node (node (lf 87045020344130017658339344) (lf 9329000532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 125907840311429) (lf 123152416636980) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007363) (lf 1130534361910591562) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 936849888300892192) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 11068262641749675245580) (lf 1026930672914726936) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912724033677) (lf 9150566957436944203852) (lf 114912724033677) (lf 114912724033677)) (node (lf 109412288176133265261609034) (lf 108862791794726) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10403111059) (lf 9329000472) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 10469670940) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 136354475212896) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 958565) (lf 7969660049559096819724) (lf 958565) (lf 958565))) (node (node (lf 1279039888305586188) (lf 126452897726516) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 106115691421857) (lf 125355869110316) (lf 106115691421857) (lf 106115691421857)) (node (lf 105784551419033653416149022) (lf 1130512368456482842) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3293443) (lf 7674755343157132083220) (lf 3293443) (lf 3293443))) (node (node (lf 2617548835) (lf 136348502523990) (lf 2617548835) (lf 2617548835)) (node (lf 1035937878814244998) (lf 109963645616186) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130307497681061) (lf 127552744914956) (lf 130307497681061) (lf 130307497681061)) (node (lf 3506497) (lf 7969885242734605287460) (lf 3506497) (lf 3506497)))) (node (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 7114227736) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 126450683002964) (lf 5302214727) (lf 5302214727)) (node (lf 15906676909) (lf 118759067680816) (lf 15906676909) (lf 15906676909))) (node (node (lf 85771907383428) (lf 85771235786780) (lf 85771907383428) (lf 85771907383428)) (node (lf 1396180759026647062) (lf 94565113954348) (lf 1396180759026647062) (lf 1396180759026647062)) (node (lf 53332287348809) (lf 16442900502) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583272) (lf 7674611223571009454092) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8117288054694580748428) (lf 105562176667712) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9445602264933595480224) (lf 109956934729780) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401457250336) (lf 1130534359360454692) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3227925) (lf 7969741119849947774998) (lf 3227925) (lf 3227925))) (node (node (lf 3557138469) (lf 15033171979) (lf 3557138469) (lf 3557138469)) (node (lf 12101532535098593321028) (lf 112163071557696) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 61029808136231) (lf 127553281785876) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375437) (lf 8781650069469870669862) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 972885284000301124) (lf 1204359)) (node (lf 126455515504774) (lf 85769020735512) (lf 126455515504774) (lf 126455515504774)) (node (lf 99740291233317385855918090) (lf 981894675970048072) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 12349292570) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695883) (lf 94560952975371) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 15435874328) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 1117012562409111638) (lf 6510223437) (lf 6510223437)) (node (lf 958563) (lf 122058944790596) (lf 958563) (lf 958563))) (node (node (lf 1269787) (lf 94567328825388) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 900814490588217388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16644776136) (lf 16846094424) (lf 16644776136) (lf 16644776136)) (node (lf 1007675) (lf 7305604288900155785236) (lf 1007675) (lf 1007675))) (node (node (lf 10671579287) (lf 1008918476045942860) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 119852807929908) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 1130517867491098672) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326241) (lf 7674611231267590848538) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 7969930297422576746566) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 7113965592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 136352864600136) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 860233) (lf 104464611000356) (lf 860233) (lf 860233))) (node (node (lf 14026940557) (lf 9328820248) (lf 14026940557) (lf 14026940557)) (node (lf 532529) (lf 8043618171436002656284) (lf 532529) (lf 532529)) (node (lf 1728595) (lf 125358956118106) (lf 1728595) (lf 1728595)) (node (lf 2056439) (lf 122060286967896) (lf 2056439) (lf 2056439))) (node (node (lf 8043618171440365453450) (lf 112159514787892) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105565935583406) (lf 1008900880974135340) (lf 105565935583406) (lf 105565935583406)) (node (lf 9224371956382669815962) (lf 1130494776001740822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445858999802391134396) (lf 7453232284685629177876) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 106113677910173) (lf 688139) (lf 106113677910173) (lf 106113677910173)) (node (lf 1026932878448541828) (lf 125351439925300) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731139264581) (lf 84671790792716) (lf 57731139264581) (lf 57731139264581)) (node (lf 3408183) (lf 7969876233336327274528) (lf 3408183) (lf 3408183)))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 11068532859376786243596) (lf 13422362648) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 130305886822541) (lf 1008918473831350348) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 127554489745446) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 1105944) (lf 14161240211) (lf 14161240211)) (node (lf 12550824083) (lf 10469687324) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1117018059967381604) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 6125012663782550487052) (lf 2007269) (lf 2007269))) (node (node (lf 121506840682651) (lf 1105972) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691323553) (lf 11543593004) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708908190) (lf 1130494776672829472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178765) (lf 8560262109091584475156) (lf 3178765) (lf 3178765))) (node (node (lf 6644097059) (lf 1008926172358901850) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453701) (lf 1008908577555529786) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497435301) (lf 90169885884436) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162439) (lf 828759099599880230) (lf 3162439) (lf 3162439)))) (node (node (node (lf 112710479093893) (lf 3375485) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709976289488486564) (lf 123151745466392) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 1008926169741606996) (lf 7449731143) (lf 7449731143)) (node (lf 16040902862) (lf 13154844740) (lf 16040902862) (lf 16040902862))) (node (node (lf 5838675991) (lf 981870486713761803) (lf 5838675991) (lf 5838675991)) (node (lf 2031801) (lf 837764094328520748) (lf 2031801) (lf 2031801)) (node (lf 48934106505241) (lf 16845635616) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303956299993) (lf 909828289194442764) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 8117414157133615890572) (lf 12886007872) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4765294659) (lf 109958276907060) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 882796794684669990) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408153) (lf 828759098526138390) (lf 3408153) (lf 3408153))) (node (node (lf 55528894341157) (lf 15436144742) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311039013063) (lf 123158187999296) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407277777123) (lf 90170020102166) (lf 131407277777123) (lf 131407277777123)) (node (lf 3211601) (lf 909828291207708714) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335435) (lf 3318163) (lf 972891881070067792) (lf 1335435)) (node (lf 7046832167) (lf 900814488306286616) (lf 7046832167) (lf 7046832167)) (node (lf 8043708269824413548682) (lf 13422477384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032807) (lf 91270202834976) (lf 8121032807) (lf 8121032807))) (node (node (lf 1433759) (lf 102263641554968) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 774704903452196892) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 123152416637014) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 114362497499206) (lf 974899) (lf 974899))) (node (node (lf 85231410240267290920763402) (lf 94565113888779) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685107357) (lf 8043699245025388494892) (lf 12685107357) (lf 12685107357)) (node (lf 52232909840411) (lf 16846225512) (lf 52232909840411) (lf 52232909840411)) (node (lf 208915397509228) (lf 7674566191972782178324) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14966579351) (lf 9060401236) (lf 14966579351) (lf 14966579351)) (node (lf 55531042021381) (lf 7114244148) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913040483) (lf 114361558327376) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 999900282681540634) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 3457383) (lf 8781623070961850581072) (lf 11074183301)) (node (lf 837765199679471754) (lf 1008908577555300376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323595) (lf 1035940071327039564) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835899593) (lf 114360215797796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 936845490254913676) (lf 119855827861528) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 864788446912544912) (lf 109961632350236) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6107619411) (lf 136354072559706) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 130857453863016) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 9060401204) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015844126878) (lf 11543429164) (lf 105015844126878) (lf 105015844126878)) (node (lf 15101305037) (lf 1130525562327777302) (lf 15101305037) (lf 15101305037)) (node (lf 141303889002688) (lf 828755799856988180) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 123705863938193) (lf 119856096297046) (lf 123705863938193) (lf 123705863938193)) (node (lf 47834058006599) (lf 868404) (lf 47834058006599) (lf 47834058006599)) (node (lf 107598678076773038304280644) (lf 93467883945996) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 828755800930730020) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1269899) (lf 3506547) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 1026932871938015256) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 125358016593996) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742765) (lf 107763548586026) (lf 7315742765) (lf 7315742765))) (node (node (lf 46731190542357) (lf 85770967089180) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363716796102272647188) (lf 10469851164) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 65427317907479) (lf 136354877866086) (lf 65427317907479) (lf 65427317907479)) (node (lf 991351) (lf 8191048000041778364428) (lf 991351) (lf 991351))) (node (node (lf 88521223348365) (lf 102263910203450) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115557105825) (lf 1008908577555300404) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610177917086) (lf 1130514567882424352) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293453) (lf 8191075027137100775446) (lf 3293453) (lf 3293453))) (node (node (lf 15235063971) (lf 14630838362) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 981886980462428218) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074083391570215076) (lf 12349243412) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 1044936279760633894) (lf 3457353) (lf 3457353)))) (node (node (node (lf 7526974222789667537028) (lf 3473789) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488437388) (lf 704536) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 123152416637012) (lf 14966989007) (lf 14966989007)) (node (lf 131407076245678) (lf 14497022040) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86871553228934) (lf 85769020735499) (lf 86871553228934) (lf 86871553228934)) (node (lf 34638576050203) (lf 837764095804915756) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332377) (lf 16845766704) (lf 53332287332377) (lf 53332287332377)) (node (lf 141303956185305) (lf 8191264172823892541452) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228128799) (lf 109960491597896) (lf 4228128799) (lf 4228128799)) (node (lf 13356277955) (lf 1026932871938015284) (lf 13356277955) (lf 13356277955)) (node (lf 123710025113761) (lf 1130500274902138922) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195163) (lf 999900282413105174) (lf 3195163) (lf 3195163))) (node (node (lf 94569074278532) (lf 1138794) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 136352327729216) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407277777095) (lf 12349259798) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391829) (lf 1071957878195994672) (lf 3391829) (lf 3391829)))))))
set_option maxRecDepth 524288 in
private def p29372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43846b08d3121aa008c00781ff222d34c66a18d3102f634ca6b0c74521c205e438c871b04120cfc0518cf5030e05ec2af8d608e8b0aac3a2511f845e021c3a6879ea23b0284051833ea23706842af47459a421d14239847722211d16690910f223602b40248287000a447467e8059010e1d943a2879f223e0a1c15881d300b21c6435f86b7045e19346889111213e17bc30b8b52a23f074c02c828704821f5c117864d1a22349c880511d8e36018414f823b0fae097c88b4d838e32361484f8d82a237438467b51198152339288bc21b19f1355610d8d54a22b0674889c04d0205444638c8d11213e343a887c00519f535ee3438d7aa21b02c4043510b85b6432418147bb910a1eea884c0a921fe349c6725107815a33da6a1c17d0306350a882c8750eb1416e356871f20b6215a875c5c121cf1ab4873882ca1cb00ec03e50df90ea1e7a6bcc1c106e52a862448aa09adb05ec09f8d67810e01b46b2c76310e61d5a6b1c71b17cd349e23d8d268ecf1d9c0434d45810e0f143b387db90c61f6a69ec049009635e2693c05d0e324392691c37d09ba0f22550c7190abd082602f90de800b348400290eb0fae0824151804f0e4e1c9438d871921da0cfc1088093014205e40d08199004e07340ec8173084e34f46918d5b1a9a349c6b28d7f1b36364c09f851f048e2a82691c0471ac6359c6a28243048a348a6b3c0471ada359a6b1c7270e4a05cc38c8d251ac6352c6ac8d851b12092c09f851f154134f60ce8093041234f469c40058546013c4298004a1d71c9c390871b21d6064c1b983368ee7218c3b951038ee6218c3b351018d0e344a87fc0b11a2536be02e815f1b5d00160028d3f8546105e0278210800b1c9c39182a300ba43fc13b8d210e320044011802721d243ac04680a102f206840c9808100fa109c214813b000a06748804005804643a40e687270e460a8c87f827700b20a3469f8047000a35b46a68d9b1b26031423c851f0c9a105c87981208f07212c3c14d6d848634446a2c28d00b21c64239864d168208bc3cf87450eca021c0568d430a3e3582002cd651a8a35546b68d67018a02b400250eb854643aa69fc7270e460a8c87f82770e360cfc69ec02321d2009c38c80a1034206742138d3b1a6a34c469e8d3f0486193428f8b40a20334e46ac8d7f1a9636246c280ad050e015c062800588f2147c00250ff8e36078411f47498e921e3a87ec71b06a20cda87dc15321dd43e643a877e8faf1c9c391871b04f609fc030829f0fad43de13f87d783b608fa3a4c8730fad1d06234804b030e021c3b187670e821d243fa87db093615241e147e98efe1d3643a8764800b04843bf87830e8a1d343b287e9010e001420950f583261c6c14c8357067543ce3c1884b0fd143c605681af010e437686e878ea1df1c6c38c813580be04d2876c71b03260d4c19d50eb8e360cfa874c19921a9439e442885684131c6c0308208a1cb1104211484390f6210a871c299016a0b0a86fc71b0e32437a104c29f0475080610080110411438638d8353066d437e0678138a1bb21cc3b14daf807201f26d6c71908ea11c46d6909f1b5d436e02782a310a7076410847538ea6214a86cc05106fe0f3a86bc013004e07fa43bc8770e3d435638d87190673017c09c43378672027c19b50c9a1921eea869c1e303ca1b2a856c3230a8642b2868c0f70eab083c7b746f189962014378875510dd1eae43d87aaa19f1b4425c84caa19b1c7c2b790cd10f11f263e487b5910a1ed2866c87b1049432e0d58346a19322143d4508985ba1eb638f90890f59431e36686f0a18b03dc176485b90b61ab2861c789100321ac40050c181760dca3bcc7550ef142fe27b8e0aa17b1ff4408c885102142ee0e0859aa1731ff4404c885101142de38d8313062a0b5411c50b58f1242ce43587aca163008c01285b2a15f150c03981bf02e542b60de807302e5418e37284f301ee138a359c6bf0d66418a855c3230e6d42a614e8238896b21a44358826895712ac04884b4a14f1b4427484b90991429600780250765428e0ee81db062d4286189831700c2076c14f8238a13f018c2418387084d427684e8eaf07be3a82387c7390e1d42768498eb307c23a7a84dc0e70046081218bc71b062d426604680910aad425e1908736a12b024405081c6a1270fa41ee8ea4a12301441e54105833e0412847c097013a00a2846c6610d9e171c845c71f10624226435887ca10f07740ef86caa10b014424183caa107018c68c8485084d420602887070dce0f4a83fc7050a3541f624680a49e9b14fc22f4f139eaa3c4c26c8f4ca0f706542ab50798dce1c3283bc02501dd41d629f84628393022c04c81c8a0e71b5438750718e362fa2837c0b906c20b1a836c29b0cfd163e2c785870e6d41ae688851f1a3115de0ca81c5038e1cf42bb87368ab311f402883f106fe0f322aac559014215522adc1950afe11fc2ad50698e3e0d1443c887b0f95419e36f850b0de141962a183250e6d418e19190618a861cda82fc71508221974291905d8e3e204482dc88510ed416636686ef0b82415e433882f90f620ba82ac71f0f4a215443f50538a7e1cda828c7150822149a827c4a109520292826c6cd0dbe1bc2825c66505661a5210cc1e1053a0862824c7150a9212fc29150478cc610ca822c2b30cca0942376c6cd0dd9) (ReplayFast.packedGroup 6 0x344c6878d1f0516119c025837d07be3512325cd0522ea3442324c47108e636c2305c48b0c15040e67a81031a090b8e8808cfe8477156c880422d99fa449c8c9410397ca08b467d8cff020645cc88b4103a1ee026c04f8103239508b6116823b03222f7a116c22d154233f211dcd111ad2027c04987210e4e2f941b7822d0e362f740cf8d33047643dc12f82e31aae35546ad42e3a30e14843888d41068644cc6b7864b0c9234d467182e31a6d34d610d82e71a6935be6b78d7c9a8346046b94d338e421c9c1b78d7f1a82355c1738d329a830d0c8998d41238e19341738d7097bb1c843938be506de46445ee4d699a222f94116916d19fe46448c687191ad2157c6be847f1af535a638c91a70abe018438d80a308fe08ec12f8687043635a28d3c7190abe018438d80a30476097c6b7c21b1add4646390872717ca0dbc38c8cf7224e0d0c5fa518d8e3246b487bc0610e4e1c8c38d90f7047545b6390872717ca0dbc1168d7f17931c6c6908cfd19ee193417f8bc89aff1c6c6bf916d17d108b65f2822d19fe1c6c1508061047e076c886d11719f508b66c18d11045a443467e87190ab6464468c51898e321c6c893918919c9443611684810e32157c88647698ed2021a886c7210e4e2f941b78af497bb366c28f918695eb1c6438d8cfd19fe33dc89382ff238508b65f2822c8f3f119c886477f88222bd2116d1a9030a015c67d8d1319fa33fc02480b108ce0bfc0e980870eca21d43bf879f045a0904122824319ca33e402e803b17ba36bc0598ceb00fa030c09d811e97bb0bfc38c91a717b92f9667a8d051a22472c5f28191033e45d63938725224e346467b919319fa45d40b9918d19c92f7639087250b2e1c6438d91271a32344c67b856717b936a605e847f01491d6e0048da90eb535966b2806ea39733ec8e4c2e719e52f968898bdf99f633cc1738d0495431c6435f86b70e3633ec6828d111a420bfc3268bdf224e2a8430b8be51a1d464628f87190e364644682518b99ee02bc6894d9d890e46ba6a0d1c91a8135fe6c98d7f0c9a36726c6cd8d231635fa8e4c64d1a71471e1738d7ca38b04e40118210a3870d0c5e25189848a2bea8c3d189230d470602783f90c0e0f426aec18502f635746d351b7a36e34823f2c0870fca1d928dfc7190e362f828dec04101d1369e0c281871b4d463609f918c8fcb21d43f251bb80c20a54052442380c6108a881c0b501493696043910301f5357638c8da50ab635728dcc719084f018c21351b7850e0a446b951b5809e0a5c052460b854a182a5e4c343179146ce04880a3058546c624691af854a19f28d6c0a30abd46ae23f855ea3530a141478d72a34f12342af4be58bde2f928bac29522e94696372905aa33f467c21351a38a922f6a10bc04f042d468604882c6a33f006c052519d890e19f28cdc71b00c20a8411f80270e32121c2135199854219f28cbc58b096546562238406a3271c6438d919185fe2f823b6c76d010d2f2e17f871b179536a643187469b17362c6c0828d1b51463e046809f0585463638c851f15b1362e1458d8a979719345f442e985fe2f2a171c2e905c6416a3b1c763010d462e6c682851b012f1e17f8567178d35d68c58291052635d28c5cd7d051e36a242cc87b10b21ab28c4c7190e360ca45f051878e322fd28c2c0f717b5361e1bf83b29b07028404f867c9ab30ca452149c38e4a1c8402c805500b635646928d851b06349c26e85971b0e159c4e14d8d85160a046c6460b8c161a026c5c2931b1536b623c8daca1bb021c86e81b4a307090415f51819b1a0b9c69d517f8532448240fc7730f011d3600480870e9a1d0a3d0c81f0f4104160268104a2fb01340639178a2f7031c07e4101809a04028bcc19101fd1f763e387dca2ef0d44163517580ba1c6c12d823a9acb359404351738076097c8b8c1db03fd45be3b280868fd30bfc04387e9023d45b66bf82ff1b194536030914c8f9b1f341a5516ba27e345a8b4c2ff0459459e25f85490a4945962a48cc6a2b3027c8ac516380b208b28b0d0d5019205da8afc2af0695457602f87270e4a1c6438d800f007e00ec09b8139031e05da8adc295047d453638d914c8f7b21ec3de5159811a0b1a8abc70505f5455605c82c6a2a71fec3e387608797014423e837f0795454601f80ec8ebf1e8440f875ea29f02d413482bea1cb017405a826921c91f3643487cca29b078414e823e955f285c51b8b9101be2aba50bca1701ba03845654a1794de038c50b474f8f42002440f874ea29708246794211852e08428a4c6ef228f1c7c433887b10f145163d7879b90aa1e6a8a1c3611a05450667a8209153233cc07b8caea27f33cc0858cf6a27b01340638100a2770a6c89446f18d9a12ec28286f0896b12d42b6481390f6204a89cc3f9095d21a643588688ed71dac0435137a1ea1f5a3ffc87b0ffd44d636982cf05b944ce38d8bc906522ff2898c2cf05b544be02f871b047a08ec011809f21a944b60c790fa8413065c104415980be1c6438d80c902b204da6d7c0b31b5d44ae1539129890219f26a1cd431a05449e8358cf4a24b123433e512389020292890c199067d443e153867ca21703248744d438556350c885910e9ac31b4c6b04d439a86442e153871b21c30cfc15390e081fb01340ce80fca1c3028433e4d61859e442a6a1c74502f2)) (q (ReplayFast.packedGroup 6 0x27c07f438b87160e2436547e980b20a2c3f4517585320d448b6435f86ce0d7c39b517388fa0f3213cc26f04f145b605e82c6a2d301340ce80a4a2cf0d6c39b515b817a12ba1abc357053245528a0c1a1066944ce87c8791035d44c619980a49b530a640d08da8a0fb068483e512586ee0f0a88cc0ff004a424288bc1b100da43ee8828790a1df12241e9507d854e41f2854c48907a142862449090a13b008c076509b859e0c02842c43100d9420e0138204a10311f4848434585b61eac3e5834484e709cc1388736a0f30d5439b50778f7621da838c37f2121411e38285169b630a9c33f4da38342155a6c9c37f07a5360600c81fe9aff0dfc1e64d7d8ea21ea26bdc47d07a509e6229808084eb09e439982748feb1fd424d4d71807602cc1388d6f82ca01f2359c3a90cda1acc2ec4d6d8baa0ed2407c80f10b935a601180ee9acb02dc22780809ac302ec0e34385870a0e0c3654d5f807609cc22b80809aaf0a9c19e4d558f6a1ea26a0c87d105215aa691c7f310f9270e38286448e83015c3a04885802641da441c0551ac922060538d6c90ff01648b4487b8a8e270a43cc4711a4521d636a908090e7186484e486b807e426a431c71b2141216e38b8d6090ab00fc0ff484b8e32420a329c7130ca5195638986548ca31c4c328464f8e26193a291c7150a45170e36785c28b8b1b3c2e2411f80ae047a037c05500dd08be02c822e8243015c09043c580960f12035c05500d5105602d84148787012c1e143c980960f221e3c04b078d03ee02380fa8827016c209406d80aa01b2423c497208d0b7e36982de85bb1b4c16e42e18da60b82266c6d10999134636884d0899f1b4426744cb8da2132a16dc6d305b51bbe36686ee86031c5c18045278e2a149a292c7150a490c1638b830486071c5c18146f38d9a1bca264c6d10991171e36785c68b7f1b3c2df45c18d9e170241ec86b10b520c6435883c901b21ac406482b90d620c23f1c87b10f11e1e43d87868e8f218c3a3476f90c61dba3b1c8730ec51f4e43987e28fa31f4c3e847c58fa61f123d9c7d30f651e9e3e987a68f3b1f4c3ce478d8fa61e323bdc7d30ef520a64158828903320ac40c480f9056203a402c82b10091fce41587f28fc320ac3f0478b90561e2a420c855108d20fe42a883e8fe321543f847df90aa1f7a419c85510651d464428750907322144204821910a20e23e3c7c710411fee3e387fa8f2b212c3ca474390ea1d0a3eac8750fa91c7e441871e90fb220438f487990f21c7a430c87f0e3d217e43e871e8d5b2184356485d90be1ab242bc85d0d591d4642b86ac80131d44004474b8e9600223a3c74700111d0e3a180089a6f00fc0734afb82f62bea69ac47d2381084602782109a671b4c8984ce38e2a459a5f2c06121511c3e36a870e97bf1b5483c441f80c6107a042c05d0109020602e80808bb71b5c2ed442180c61082212c0630849085602782148427013c109423f80c208fa11bc061046d08e60308238847b018411e43138e360c4a383c6d50e0d14c638c85308a671c6429945358e3214d2297c7190a5d0f3602883cc80ff017403f407d80ba01f2041c05d010503fe02680fe8bb31b5c2ec45e18dae17822eec6d70bb9177e36b85de8e131b54384470d8daa1c32385c6d50e150c6638d8318862b1c6c18a43118e360c42099c05f026504c602f8130826f017c09b45378e3214da1e7c051079d0f4602883d097bb103c3ac42e980c20ba25e4c387210908660278218978b19b439b4afb80ae030c09e811e95bf113c2574aa18f5e1e9642a87a490a70d9439b866d04051fb6338832104ed1e7e0c8911282df01348bc416d82de1cd40b6477f8ce209da3bec15f007203c21e9c05107a51d962be8371832a15721b4c3710e5a0da2388c71122811d6604390fd1a051c4638c8cbd20e2046456f46818f8e1fb211dc757027321cc3be4087810e340a081c0550152092c017806a810f04e4081823b1a22341402d818f21de054409d90fb04121c6467f8cf3223233946758285008e0624016868100d61d6443a87650f3e021c68984710ab63462340c241048a192e8978cfc84771c84393813906de0bc209cc23b009e040c02f87190e3604e40c791c4827308ec08181391b46045c027914d1b024504108864d0046348486a80a1235d04e60818117228208ec8a681031a2233f409c864d1a41182e01283b6827333dc0bf805b052e4534027805f0e321c6c305913b0c961c442f1868104260284011813885d31c6c8ad423b9a0a08ec08142af808e012469b423b8412472a116c04f10a5040e67a8d0517920bfc55082e90206453439387190e461c6c67f822d04761dfc5e282af15f609dc5e5c1d915fd1dfe8d891268477040c57f80110efd08b667f87191a4208ec116477fa29a1dfc059805d19fe013c39387190e461c6c1528aff03b233e413b824300fa2bec0db907d224d2bfe15284168eff33fc68887270e4a1c64391871b04f633948c482450ab62bfc57d845f0efd2f26081914d19f92a86174810301720a5c8a182c68c970a5c300867885d3341439087270c960dbc081914d0e362a846c98d5f1b0a0d0c1744aa18e421c9c325836f1542040a57ac08d0122157a550d14d19fe2bd48d88bc88c973414688864b020645346908bcb19f9192e3258103052e4492388ccfd2316) (ReplayFast.packedGroup 6 0x257e16680dd05b9254616682dc925b0c8c02e805f12591eb63d68d32927b238c36f81ef1a661ecc438893c929b07bc0f8894c821f043c17b494b8b4217024a4c0950126018c19f8086927b18d4377493793b62402496c541038205ca464c6cd09fa21f442f880523f922de36688b71356451c83348c38cbe266a087d277012a018c02e800d00c2007c36a873b082e24f41918f9106c20d4c0e08087021e24b446481ff1212230c0f8894d12a208ac4a587370a8614f449b894908223bb41258ff29297252c04b808900c219b449b84b1092e0ac47fa48c380c2230a464c35306c20c8c03088c92465043e1918f9106a607041b0810e9193003400f92790cde0812461ced511860bfc71b48c39f823d841738fba914718ac2e0410f9f22069402e801d001a018400f805f01da05d439885430a7a09ec0ff810f134e230c48c80e103de3c1479282e71e59043e166810f1146257c4b288af81c20b747c98ec0821f0b3476187b1115e1de446489ab01c2043a761d13505b63b0c07081ef11313b0e0f78910915f1c5436987b31d8622bc070898f1e062442457c7b30e2a22bc44c8f038cd61c7a291c4110a453b0e3d8880500c6017478188b7115e226425d81ef099e3cc42178ec29e071ec440287a90f6a018402f894313463b0627f89638976132a4a1c2d112c524f64a1889d9d8224f444e80e3116d24f606f80dd12793b0644a88e301c223ba4a1c943003a0034073927700c2017c45b895f127a0b4416e87a90f6a268c4b1c6e501ee3c241764943803a00340739277128622546e880f711e9250e00e800d01ce025400f841724ee250c451892d059a0b743d8877912c606941a9810f821e37841738dd892c7017402f8ec101ee258a4a1c01d001a039c04a801f082e49dc94089429e0306a47904ec19e023b0409f8f0292874a1c168806100be250c16e87a925123c2407b82e7137e046478a4f099e120bfc780494380be25244a1811901ee3c02944c2d10f6a1eec1818119137e431637290c4a50f0b4402f889d11860b7408c87a91e023c543dd82e706054a06031805f250214cc29a8547096e236493f89d4917b13fc45e5285919249fc4e2528185a2007400680e70126022429c81c7250223244a582dd0f6220144e29283897213b4265528185a24a0416e87b10ef2201491688bd09fe06a408a5281913a06a46ea527f8dca03dc27680df09c642e4265527d899649ee16e8f938f66201a7c8c05d003a003402f80ed02d93b5602e806100be3b547c882451f2549e6191805d00c2017c13a827d06c21cc40b952778126007407f52758a8e14922fbc5f70d9541de43087530d19352638b806100be0c146a49076a4e7003400f8204a4e321843a9869093b704644ed526f8e2e1f8a936c6590cca2482931c71724c549ae437904ca4d312cc22f5201a402217a933d21709913b9e0a08ee6a4cb00f404052638cbe08ac43b87bb0601079e0f381e90d951dae02c82810ed5498690f832500fd497e2ae925d811a12c292dc0bd096149660628da49d6315942b48eb09f7300e492c4fb79f6e158c2b48fb89f6f40b42b38fb6a4b302d412d8080a4af06641868130a4ab02e4929c1930149494629f84450e6d493e330922ea49b12ec292524b8b421712763c42d08563b1a924d1472099491e178870aa48b147c209475f848a01ac3af9162a487193420a52418306031408f523f905221f291ec061053e029206ac0d506713846708864d1c0d36960238da4903f060c08f881f01f548ee02185d5040948e6048808f0cf948de2ef866d0cde02120cbc197019e03fa91ac26f059302d404042c18592023c160523384ee09ec0b3815304e633d467e82ff1a0948c62a1807b02ed36a66d48372a3bb0c9c8ee4da99b52166a917c59f0b8148b625c84e7099548ae410882ca1d7167c87540f18e761cda075c0f1001e03aa914c29f0679489e05b84b0a44b16fc4158844a4470b7c35485c487731b4c43043b18762004c1dc522190c21d4c34a521f816e020290ec03d088e0e041d9521b8e0e1ae42ed5219859a1ecc16d5217900a21f290ac65b23c5484e09581748ca7197c43b88390ca5484639e8590a41f2004264520d90c2210432a43838d8a176c2ec804307060eca3dfc7bf216644d2905c1c106d9481e29e9206a41320942b55207825614c2902c5ad0051480e02b805b23b212ec40a92019002132a3fbc7d50fed47fe43390c6a3fb21a4265869d218d47ee24b8663086947e62d685ab005147de18e8736a3eb06fc0dc80a4a3e712440d28596a3e30acc12951ef81c605328f6c4eb23c147ae42088608d371c7c34d90c6a3d3451c37651e78fe2205a8f2c2cf0609478e02d805923b547868a390c6a3bf015c02a814b8356052a8eec1a506d9476e2d08654a3b312ec2935121853e0c3489051d7801e07fa8eac53b0a69474e1bf83f3212147462f98857907e215a87dc1af21f601aa8e7c03d00fd47362118427070241d28e5c03f0409471e88287d8a38b1b5c10251c38a8205da8e0c5390a7e04cc007807e8cf70a6c240867a8b3319c423045938b321cac2c951b185320b0a8d7c06b21f606c28d6c0ab006210c403751a98586469e05184aea32700e407651918b1a1cda4e1c4031385463628e8556a31311fc2ae45b38b661b2a8c3c299067946061368736a2f3))) (q (q (ReplayFast.packedGroup 6 0xadc1a5506187ba393a821c04f1ca12616821898509d22702821c4e709f626026becd7d05b540e610d8e6e9fef493c7fac96505b53fce6eb81091bed3fbe6fe81091bb93fb6027804d1bf2013c0848dd89fcb013c7174fd79fae3f944e0850913013f9627984f713093f5e46288a909de22e27e0c20f13593eee15b896e9f3f13644c04f95841e272a7bac09d013215727b9ce7f021637fa7b0ce231bbe01347acc1071bfd3cfe00b800b01d93cc604c808b03960c8c0e34f2f813202742ae804d1c1a026404e855d11ae005c00580ed01ee37b4795c99f01c224fa784cf091fda3f942f38fee9e133c2481c85e920753c262f585ef20853c0e10d8e709dfb0c949184eef8a7a04ac0b84eeb8f560b72411c82320c53b564ff83b49d87083c4654e378e6e150c1d94d7b9c3e087c7104d498136022c1634d4186360dba44dc8eb1135348e29e8736958f3e4c89a4a05919622a41e088b893ff014402789e98b52184a4f1c0511cf1276600580190409208e404882293ab027404584b2939b12e44e290b920c52716070922c937f1f241a349b9863a0c4a4d5c37707b20f0a3c2c48b07991d7e050809103951d762238381083d001e29483388007434c20b400185fe0914001811f0002001c3af40038f0a1e0c3d0875d10fe000c03549a380fa02044cbc31f20c11d7e140875e932b0d4c1ae8310871f0e3c365498f80820eda15cc05b0c9a074c158822f21be0ae48b74983a3ea24624bfc841102d25ae08b8302927324e44b58a1301c22b1a4b5c0dd01c629aa49cca331556037c5c6489b912222cc071889a91d724e446f80e111d524e606f80dd127125367978f3309b23c124a4c71b06361cda4a1c73d212d24f62048d7b081924de1cd8937099a1a9c35585c512ca0b7249bc803100e20cc3d99222924f1aa416f4921873624762d085be8d3b1a7434f927c923315042cb4917832648f2488cd21054e19e2484c66103e60b7c3d787b1106620142e086a709952406399873102e605c401c8080913b16a444e48f58fe620d2423cd23108d193e33a85a30c9d23be192867100f609ea1d6c3a5075a00a2305c00f0c15237601e80848f5b1b4c3d648d9841e392a467c6e7117b1cec384489590be42cc16d41199eee3f5c1738ff8804325ac0108927021e24b493b811911ea24041158061112a03dc7b94119821e22f408c88cf045627fa467c06100be3e5245ec9e30a72018c02f85330a6a27544dc8547096e49fc46c406781be4a0a010c0670042281244ec63b0bb115be37185a320b50cb61258eea812b07c42e340218e7615bc04a802106461b5438b8949122e27144d1832d117a1b4402e805f113a15b425d81a5137e14f40b9432d8cae4184196489d8da2017402f856d10fa0694402816d1133036c26540218ade23d404a856f021e008404b809300be26fc2ab88988043043c39d805d00420034467891713461c24385889d130623744ca8069072e0ecc77a48dd8a76242204ac56f021e025c044806300ba0084006805f0a8e02544678533121a245c4e288f5134614ec44e83b3095a26544c18069072e124c77e40958ade043c04a89cd137e245c030805f045623d408c8f94812b0c8c39d810f012a024c044833f05860daa2b7c56f11ba151c477890d80c6017c29e853291c70a243b148dd821e49dc04b809501260cfc2ae806100be3e7c80682ff11b203dc7ba489982323e7a2b7c10f0ade226446e80970126155c47188ef91de27c247ec393241d23be2a489e291c749dc47788e31fb923be030805f1eb23dd4115893691c7025404982e7067e403246ec095003e105a44cc0970126155c02f891d11ba246408c85491f3d15be39d8717021e018c02f88cf0e121c2c272856f0a6614d42a384b71212226448e8911121a1b4449084971a81226639d87090e16242404b808900ba018444e84ad113223bc4d5898f12fe01a424988e31ddd2266484832d0e2e226447e489d8e761c2400e800d003e18fc10180e9113a2534795490980c6017448484030802116a484c0970112018c02e8021001a242404b808900c60174336926891fb4a1447e490989660ed422d456f821e1cd439d8095012602240e3856e91331b4490b889891c708ac4d748cf812e024c031805f0d76157429b4899913a48b22b6d23f0ad915be161837280cf2264033810f0ade24f4467822b0cbe0b4402e801d001a01846a48eeb028203a479f48cf935e1c5c36f86cd24da1f8c43390c70a0a233a461c4a30b3515be496806300c215bc2a1853d132e27644f4822b08223fda42ec85d116f2014264456f86460cbe02e801d001a017c124c0ed02e9019e44c80670492158438b8f910ade13f4197456f916e197c4d7432f834a1b3438b806300ba49ac41485710922413443387e30cae19ac461824d8a86117a124c10f0dbe1b3438b805d00c223bc27e88e3218e219c3d587e31a6609341248eea865b19ac46140679132043c93b86df0d9a1c5c031805d00a6018402f866510fa1f8c414886720ce431c27889cd05a208ac9318f951ee63bac7fb832f065a019c09f925908ce11c42b74899a4ee242444c82d1003a0034030805f122203b407082dd0f521ed44a1891693b70b743d98871218d248632e89209193036c46449a780ba018413d82750cde49ca4cdc6270dbe41624b2c8330f5d) (ReplayFast.packedGroup 6 0x9c41ea804d1e7e378c6e883db09ba37bc0748990a537005c00585830a82039c673529383ae26ec0b083ef04e2271c39b858925724a360268e0307ae3822935c3df2535339e9358de89377151c04e8099009a006c00b871919e646e486a84dd224e26ea4e3c017001603b467349918e521cc4950859681d3005c00586d50e0a1ce46f78e991a3e267c074839b072e15044e38bc51321244e1ea804d19e633bc70183d707b6382470785830b121c149514271809a244c1388dd11c1e4af4382928c92270f6c79f8de284e3137404d8019122609c49498def1b9e4af496892bb063e39c411b92c2a5271cd439787270e66002c00c870503fe250c17942718016006413881fe9227137439983d525261ccc6f78e450bc24aec489893f03ee271a955c04f1e7e3762951d2a10e6d46469679190a5271c1494952a1813a022c955529f8b1627526f3c5a90bb121e626e88b887df0f5400d800b0766005c00580ed07dd14360268181031637d21f7c1d7253e058495192a125ae0fbc0c58475013a026c02780451bd2376496a8def0876113c2c585eb1bce36cc6ea8879014e1f6c3b382910cfa37c21f7c1d7253e058428692a325ae13741c984e50c321c141f787df10da1bcc4e75291a522459a96bc04d1ba14a8695183d525414a961ea907ea2cf35241b1c36322cd4a8604e808b25414a8e94f850d07be37bc95285d52546375a96ac05500b636cc2238de6a547013c6ec804d1ba2086c1738ddd25463782952d29f0a1a0f7c6f781610e0a4a92964c705255f0f5428b52a386a2352294fcf3f253d4a5604c8017067247f618f81329d631ecc17046158a66147c4dd450d9e7e377a0b0c16107aa006c00b800b0a1a14fc2a083b30c2a03bc6f549858dba431a30ac017001603bc0288de507b2378a286c3d50a1a3f5c6f5450d82c20f54286809d01164a54256450d82c2075c951850d0c2a3ac4286861507aa4b5c4c284d5133d185604c808b02c6071a286c01700161504073416183ae013c00c92af02c24b2c95192c925aa14347378eaf1ca60f5c74a861523f9143696492d50a8e0f5426a850d1fad4b2602888730a8e013474f8ea11c0a3a942b184d7138214362c88701139e143445c4fbb8136026439e833c82c30f54028804d25b63eec6818e791bfe39fc68083d91cee4acc3ae92c9002e002c0b0858e9f771d740eb8051009a3eec7508e0b257313744e84fbb83ae4b6c9578fbaa56f0f841f38e8ea1db027404d801b237243b40434fbb8a8e4b741ea809d0136022c028804d0016006425792df1a1e342c7348e0509ae3eec39b85950ce2114c48992b704724ae46e352df89aa27427ddc73d1f754ae642992b8a5bb1cb49678594a5b74abc0eb854707aa01440268ceb1bba37946ef8ce71ba237ac26e83d91bc64acc7dd809d011612cc96cc73d0e6e0d742ca52af87aa027404d808b00a24abc79f92a31bca339c6f583d91bc645b495984b312860b0a951c0512546379296ac05110e64b541ee8eb2a5af01347158eaf1c16159c26e89c09d63151c028804d1c4e3a847588e0509ae270296ac05110e63ae295dc01700164aea969c9650b8d4b461338854a567027404592b292eb0acc4ba52cf802e002c0b0c16101cd4b3600d800b0a7e0eca965c0511cf239fc1ee8e7ca5934aa471152c79c324b1618e8130a58739941228912a5833a941ec8e98a57f086c73452bd802e002c07352bb864a03ba95cc245049638c295bc96f0566244a95ac01b00161b5c1da52b3889a12ba958c031048a220a72fc469008a4ac472f805905121d8c3ab8647013a022c00d800b0cda19bc2e98081084238e46e28e91048e10b403752b18136006411c866f0c8d4abe04e801b23721d62754cea9085e372a0ebcf3f03ad4ab600d800b076a19b41d952ab895e19b4323491b864a246a952c3d50c8d075e0eb929f80a2379293cc3d522ef006c00583b29ba713a4459475d87aa27520ebcded253e3cbc0268dd11bbe027402292a51baa4aa46f585791bd249ac93c8469015e1c144e8917703ae015402d80571b66379c6e9852b0eb945de0278dd90136022c14782831bc245dc6ee41d782fa1da43ca817d01ee0be41a081b483ab075c0ea8750a553042c953c4d911714a962be857f254737ac1ee8de8a54312cc6f4529f8ac23cba94ec7af0f36089294dc3db1d254a662d0865b0b814a5e2d485daa52b005c005854301dd3c0e7818e568fc31f8443752938c8e19142d485dea523026c04586470cde0b0a947c05711014a3619182fa8c2b17548e546118c2a1ae4308528b8132022c0e54d6d8036002c6b652898baa27627c6c5d504d2080a772d2891f1a05047725289828604f476c518188aa4602136c26d057d4a1e338807b08c50cee18f833a9c27219c6dcc7ab05b536de6db8dd51b6604fc6e94db79b6e36e40a08e129b6f050c09e8db69b4b026404581cb1ec1222e02a805b1116370c2238e7a911b22346d2528581da3d82940c0511cf20f7c741527980a237bc1ef8de4a4ef01440268e0f07be3812936c0511c5a0f7c7134eef863e3bba04ac669012949ae0288de507ae378a931c0f71bfd4966330856ca467014431b8ea4a4630f7c75e5223840a485e3378736a41f038426851fd843639028fac2e71d15437e15b8e6ea17312e42644345859a0d1284bc7cb20cf)) (q (ReplayFast.packedGroup 6 0x39ec055806d06fa1d6a3b8c3d51ada4a022c2c04f041a03a47258d0101b63d846818f310b0a1cda3a1c04f041a03a47258d0101b63d8468183d50132022c01680350066370c73b8e350ede35c46af87370b1a072c2c2c35905ce39d2106c0e501d2013400580191bfe03043c08e7d07ae11a49408e770f8e062c26e87dd1cce083401680331b863e3471a420d90da10a43f083d501d201346ff80c10f0239f4072846907ae39dc3e3818b09ba1f7473385850ee244141069281009e392c6808d030136022c02292ad1ada38d40e7874306fa39ec221844706be370c055918300dd21b61ea87811cfa03941eb91771ced1f8607287811cfa0f5c73b83d5111610a48bb47dd809a37fc0278e4b050602c444647c7841a1e0473e87c72595161610680e50f0239f496580e9009a37fc06085850f8f3a042be849913d908363c08e7d01ca11a40268dff009e392c04d8099008a388c443817d015e12641738e75041a1da43ca8791836a0d0419e420d809e0834725478187aa027404584b30f0203942c5857f1cfe3a0426a88b88f0301346ff80e51c464aa445c8e7f09ba15e47404775813a022c56f476f8036002c22a83b28ec34acc95a809d0136022c8b684af09660b0c22589428b0b062c26e80fa8af7006c005843b0765146604c808b001607140e3807d00fe161422b894289bf070444d43ef86c23522183c09901164a2c0e285850b1a059439b426d8036002c29d83b283ab126447c415b8132022c00b800b02b64b1403e41b1801636020b0c363057d03960288d0f01d20f5404d808b009a342c73c8e05018203940ea8ea1060e389c083817d01f61dcc3c9816107de3a7c2c181b1014e02b46e38e6925424a4c1b1826c8363160c2b08051009a38140be81071a16343c0d8876102864a846e343ef8ac201440268e0502fa030408380fb0ee61e4c3ba87c71a16343c04c808b002e002c05781b10ec204ec0a1813d1b8e386403f807d02664704338851d0e6e15ec751846b0a9d0fae0a180a700d90c1e1f5928b00a201347028353060e3a221f5c05103aa3a842c5804d1c0a15f4751818b07d60fbc0e082fa87df013c0288e4f009a381404c808b038a0d4c3b741d580a201347028109117103960748051009a38140278e4f1cf20f540b083ef1d3e07547508109212613d427483e31d1e4b3426f859b0a3203943b7c2e71d110c1e02782e71c9d03961ae8051013602641838e19066a1ccc028804d1c0a03046858d0f0116002c17e831d1346371c0168141248203943b78780860f026400b8155060e04c228cd2cd00a2342c687876c89bf1c0446841d580a2013470280f703a90fae0288e9f0afa3a8c235858d0b0a013c7278d0b1a1e0f5404d80990116011400d800b00321c1413892ad07661cdc214835d038a04ec0b2831f064a371c11b8055005a02ac0368e6106f7238c3ab41d589ca01441f78e9f02c201347028e7907aa006c00585190afa3a8c0c584df09b611ac0ea87050dfa3a9413883b513fe188446541d583aa2342172c35d05f5075644383eb00a23a7c074804d1c0a03040278e4f1a1a342473c809b008a00d41f286ed20de219473481d5050602c43b3874705ca0dec3a8451980a20fbc74f81610ac239e40748e27015e1d8428c477d892a22aa28cc0511a16343c1ea85170a321c1439c853f04e21db695687368ec301440268e0502fa013c727809b01321d840d8879121f20b9c744834d066a0bf41838afb1c311d8602881431b8e02640458051002e002c09d813d258e01f2319c143222d0fbe1f792328a3322cc1ea80510036002c45583b3072e3a3a1f7c0e900a20134702816107de389c08385191ba63a8228cc61901d201442488e7907aa13941f687df10da1bcc02885791d461c142c4808b013a12bc29f804d1c0a05f40278e4f1a16343c1738e8922ea39a4056851925421cdc6e3802d1d39146604d8099069a0cd44ba831d12450fbe028804d1c0a15fc2c58ea309ae3a820b0c05102c239e21f5c6330dda1f841f5416180a20f547eb8ea10a321c1491940e987aa027404580e909660fbc0288161079339e473b83d71cf905861f7816104e301440ebc1691d1e3a7c1f28ea482d349ac74c83d71d6505860b092a501d30fbc0b081d701360144026804500324aac0b4827101d23a3c7138e051bca162c0c58e9f0efa11ac6e38031015610c48378e690506220c120824504723982074d29b138e0f5402689bb0792378c7018e25031613742c59191259e49ac749877d01d23a646e280ab1cbe00bc71c85d30c8d0f261e4858b1e7e37521e4c37707ae11d404e809b008a339c9468e29031613743be8dcb20de39b43b087dd0792178c2f7867f1d691d8602a828301521db2138c16907de05840288e791cee388c1eb858b1cf905a695583ef02c2075c1ea8051030209c46818d011bbe39e473b847507ae0ddc73e858325461d846e192a102d24af23b0c761013a022c022801700aa029c018876d051e0a242578e751cba10a4036813b027e495c70b52a380a239e40268dff09ba11d404e809b0fba0f242f185ef0cfe3a12138c05104e23cfc6f252a18b124a4c39b4e9d813a026c0458051008a006425784290ce210fc11c8e9d1cc211c41448883048a0b0c7345293813a022c4c8c453095d09c60eb8547034a05841f7929b2526) (ReplayFast.packedGroup 6 0x380c70787611bfa4a24090c21b1bed03a60268009041a0f5409080e91bea4a7c704907f24ed03a6090800901ca0f5404e808b0036002c07484ad07664a32074c0e9001201340aa8db50286069409c812101b60f5404e808b02b607542598e0882b7150c0bb4155801201346768cf119de04842728cf3041a03941ea875d251a38243b783df24ee1264382929113d637f437988670d121f8a09cc121001203941ea809d011604e41c984b3251904e60908f31009a002407280e907aa027404d808b009e011400c8df91bea05a470181551c1212b43ba8429087636d4703802d028611bc1be83eb0eae04e43e984130a3a4a546f980c302f6220408f828905fa08fc6fd4155801201340278df9041a0394074846924ee126405792891bee00cc0e781551bfa0a0c0b08db502b605946f98325027a23e20b0c49901d2050c125891b03a9055639a872f0e6601346799166824305542bc858b009a0024679820d01ca03a41ea8cef1bea3834286826309be04840b08db4824311d4026808b00161dd4930815b1c0610a42208df306ee381c061813d0a3e104c879812082c301340048cf302aa33bc072820d04c6137c2c585791c1a14346fa85830ac203a401680a702860584120832511d646ba0b0c009009a013c6fc8cef19e6083404d808b036237dc10d81611bf9098e1ea87332566244a0b2c16901160134022800b02b6020403e8df3088e05940618e071bea0df40bd874c82d3026c026801900b2015402b8dfb1b6a37cc1318309046d055602680091c120834072928d24ee0f5496692b5009a33cc9568d6d1bee05548b38dfc82ab013402780fb843637e2004c00902aa03a410680e501f6041c95783d50e0a05a4248929f060e0f6c71240fb81ca0b940048155041a039407d88d10e0a05a445c857909ba3a5c1ed8ebc81f705541ea86eb0a2d00260aa820d25920022036c4bb0991002600483d502aa083407280e901f601b400d800b076a10544ff86fd0a2d10560278307082a17ac728929f1c3d10564d680e1129d0c1e759929f1c590b9643c8f2e81f703a4083806d82aa083407283d50036002c03686fd1daa2812036c3d50a2e0552004c0e900da041c3be83d501d201b40838499118a4b3444380af02fa03941ef92b5041a026c0278429060e0b9468f8dcf1cae111c22b8ead01f639c400483630066453c72240fb820e0a0c07d400981ca0df41ef8d1d1a36013c72b80e9020e05f40578499060e373c68f888708d20304106809b008a39c41b1914f114a39140e780090d021054173865920d10c1e016863285cb0554964820c836b19842e3406d87aa0554106806d05ca06d483f926c836b0264045801b00164a2c0e38f31036a0ecc1b090ed256a013c00580190a861cdc22b86711b7a3704429858485cb01b407283df07aa4ad40aa820d259a110c876858d24f20b946e7851908ae070418342e5a56a1c1417285d10c8d0b9638290ed05ca1cda221c3d5208e49b2036c0e502aa03a4036820c836b0d94945406d805a0f5482383d5256a4ab400d809d00ca06d48dc800b0766110c28d8429015601541ef846901360264045804f008a00649368e570b1a15f4928923106ba062c0e2813b064a0c7c03682370eae238c732451b87aa146c382870324da3cc439b41b587aa4ab400d800b0766124404c808b036a3d342a1851b038e1c1493641b58036002c1d992ad08bd03ee057817d0182011407d82b70369162691f85708b0b086c6dd44df8b06137a2bdc1ff0bbd137e2c48736877f458c3d0876a81f71e4c3c787730ec60efc07d43ef814e43ea1bdc143027a3b720aac0e902aa039408492a682ab03940aa837b077e22e21bdc15506f6221c715804f1ca608341ea82e71d160fbc07283d51d5e0f5c24c8e95118a4b347dd859a87df05f40278e53013a022c02291751cde0a0c05687690f2a12cc04d80990ac21e421bdc37b1d5e083426f804f1ca602641738e8b1aae0fbc2bd8e6e87df0fbc106457b8d0e3aea26fc04f1ca60d4c8fa437b82aa03941ea809d011612cc2bf88791d6d055607280e907aa026404581071c56055474a83d71d5e0dec0e5857f1d6e1374795437b89be27520aac0e9020e38ac68a8d17041a0f5404c808b0036002c0aa81c703963cc41b28e3707aa4ab20aac3d501d208340838e2b1a2a345c966815506ca0d743b6415587aa4b3407280e9041a041c715837b1d5e026404581c502aa4ab40728d151a2e1cdc2c092b91d6d055609d84690182026c04c8045003205940aa8325063e373470d82370156060c73187e9066a3a2a1bdcd151a2e0264045857b25663aac4ea92cd0afe163c75b92d909ba07140aa86151c350836074820d06f616140848e7e8b0b01346ff437b809a37fc07480db041a3d84072858506f61374740857d1e5d161607480db041a3d8407283d51cee0f5c94f8e7c86f71d0c10680e91a02036c7b08d0301ca0f5404c808b253e39f423485851b4a0714966858d0afa3a040c591770852222c3b6813b009e392c04d804500320594192831f1b8608dc055806d06f639722c2c04f041a03a472583d501b63d8494f8e7d0ee238d40e787430036002c3ad858507651d6e10680e901b63d840e088f101ba24fa2c2c20d01d210a444580c101b63d840728099011601140e3813b0a86161422b84451b86)))) (q (q (q (ReplayFast.packedGroup 6 0x2cfc07b8a2aa0b307dc74b504781be28ea815c2291a353fde93d84d09d773aec41a44378e2610da7ebc2cd0dc61d4248bc5e10bb60ebc902424992ca0b82097c31f0a7604bc20c812b071e14c436286c910c60c4c2ef829f088e0ebc11c81730492006448b4fbb8d8e218a7dbc1ed0bb53ed6275850118313e3e36892669ea71b447a9887c941703845054f8d83ee39b6736904c9c270b3470990c6849301cc1244f53900a19da3fbd27b0ced1f4e07b88070ef60442316c62d0fa51fce0fb876b859a0b6a256c4c70f0910de1ce865d0da221f442f87f70fe620ac21b824709590e3e29e831f0ed50e361c6838e9d633ac438f4f4d863603c2591c4eb09fa326a572c65b16451dce32f865d15c91dc63b887730eba0c7c09582489e57486438f4f238f660b7a78fc1f705c1316e62d86690cce2c9a62dcb4d0cd6316a591c65f0cba2c8a3b8c023004a1dc234ec4fd01c61a72773c03b00fd3b764b282de9a9f20d441b87b3100a3b7416f469d8d3a353a76ec6ab099d3b5605b807e9d772014268412f898604bc2984eb583e648ba756c47b08413aae3d887b3100a1c7c35184ce9d471b4c8f04e9d870e120c2104e978e26168432d8e71a1161702736c2cd1c2539ae07192029ccb1c6c8fb4e6188f612ca72fc6e70c2d395e213847b08c538de0d485889c33028419e4e0d804a109a703c32101e1380e004898a931300244c447e98dba1fa26f3c295047d374e0118025047e028c2134d5f813e02846af4dc79026482268ac6611a2936d6012801301d9368e25c883c9b03126431b868c894b12940524d7181c20b724bfc01b12fd35be36a87390e6d1f363e690c69adb13c463646f181c21bc268dc65b23b525fe04e842691d71c4c2d186db10b2346a3b7c80510691a6624382a11abd1a5e3b786970d3219544bf85268edf21dc47588110edd07a60f481db0bb5357e11f8027084d354e2758c9e9aa30ea444e4d4fa18e219c3d587ff103d352e272927c9a8f07b41c985de9a3b02ec2594d1b90ce1bba68ac6270ad1343631c85a919d9223644684ca9a1718e46f34d098e0a388a678c5a10c6533be65e8c8f195e2a642a489cc99db1b9c3064ce7a1660b8260ecca318562a345f2c0f7217d21ce07180e11435212627f8848874321cc1d04adf8976476485e84c89547004c1024a118d5e1cda502c18f06dd27e63139058938f006404d823e81e31b5407849c1859a15ba4ddd1e5219234ca4d6c675191526ae0ed85de93470e6c8534999893230d24bac4a30a1e16424a7c04308c524ce27d84e71835248e1d5846292430ebc0fe85de923f1b343688b9292371aa41824913875e118a47cc0e101c62842475c7132419239e004893291c70adc91048c5852a0b1a455c0e31145229600488e691471344446cf9305c1222e004897c910f1b3c3fb48818c521f4a0a4c1ab029121fe2778c7090db100c436487983c20a7411f486d87ee1842429c4fb09fa139c60e484989f6139c5254443888629c42788a668fef1c4c32d87f6903f132c35582dc8fef16849064569a28e1bca2b1c4e50fee158c2b48fb7098e3c8a3fbc7f7205615947da47f98e262efa3fbc4c71ea6159478f47e989e247823f0c4fd09fe28e23eec61b1fed000614280008fb31c6c4d147d588fe497a319c6610c6512b632d84ac8fa7196c49047c7815642123cac29924a91e4e25c927e818b031440f428b851621fa3b6c53d0ed91e460f182148f1f150c94347858cb6492a327c6590c9d1e0630d924e84f302dc13c474380ae1c6402d8d51213e353c02c8d4b229a351c8cd8d530d7e1adc3a1477d8e321c6c09b8025026a02842138199010d1dd604c80511a1e1c6404e89bb0abe3462003c19b000d1d763ae80810ee7004400987718472028c210476f8d4e149a3b6c12b0a651dae09587698a621b2418b476180ae01648f2475d811e024411c802708411d6e71e821b1cd51d0e2f7861713f11cbe24491d28e0742d416e425384a62562344c4970ad519e6369871710c1094e12989fc8ca707dc12a443583822462129c6570cf2094c21a91e3124a19bc4fa44358cae1c4c36991ea84a71c4c369805b00b2194c02d805500b24154129868710c21fc421a46798cf219b44ce4681a0aa094a33cc9f50cae1a2434086710cf22662344c65700b201540fb82550f4642cc3d386d305b61a9438f46818cae247c33cd1e30b42211441586328cef0384941463383e6228a30ac8490f4e094a2dfc61d03e219a4917458d852e085a2c2c225245e20bc3cc45838046003c102451b816635ba28cc1d90429143605b808289bf12346d144ad873a492a237c66516650dee1bd8ee71f1d110e6ff810b1c45105605e80b90b250fae330924f0b82168463043e1986619d461a43a19d66424c75c43858c6e18d4616400781ae001a184c0ab08da220a183c6cb070a16c401442e5867e0cf418d831684c717fc3c2420d83c22f920eac0cf01f906c60d88a9d03e62a8a0d8c1ef03e22aaa0b4c19d0679059633b80a30cf105861f18431006202ac234837702c226ac3ec87db0faa1fe41d084ff093505861f18431006202ac27684f307421fdc24d415589da13cc27c8c808273199c2df40e981d226a4278899e81d313f427589c081cb0b3482d400981d20024072804d19e60f540278e0b1bf20f741ec83e11c12) (ReplayFast.packedGroup 6 0x320464940c382aa124c3a580c2818b16a42ee40c3983a2d2438a86d310d2320436f8b370da61c54640887d103212ec828805710be42cc43b87b502760bf437880c5059a416c16d908905de169c0fa80490185320636e91ec90d31b4c5a4871510d130765a48d5323c921a642f90b3241a2c822d2c31f23060044369885f10d21bbc844861901b6320460e449399661c543698b35023f217c859920c81871c5482f883d20a2061c2d280c3023d10ce25d8397092610cc03684110ffe4acc9044d4789f610ce1cb8493099210cc3f888028f071c4c751474b89fa1c543c186570dbe1d2a3c1c71509fa3a8a3a5c4bb0da60b3486388670f561ffc42c82db00da16746a3411f823e1e0c3a54cb3996619ac32e8b329967310432f8b1a994341749264c818e6231e23b9c77325462bba63cc17102ea02cc0404c738976414262bc011004e0eca614c7150e2632ca60ec23910c6176a5b5c71324951a7e34d87b305b61a9434f91e096932d2432e865f16412d2662b866b1691279e35282da93cb16b42d5929493af0c7c11c866d0bb2176c1d390a3252911be32c846e93571c543898c789227150c3368077122525fe2a1866d002601dc1d78e5690a70ac41284645a2e207fc16a831084731b1c2d69182802b0c7c1898315002a0b5411c460381360cf2283c0ed2549055618f8155025604bc28885430cda157404b809d08321224246850723aa0e9c1d483af0d761b1436484c300520c5c10681e90c2e1912288c09324bd141e23f841908b104be336812f0ed9110e02e80630112025c934435589723e3a183c00911510556221830702a9005602f801525410c1e1d7831f060e0d548c1812701d90d5616b80ec860f0ebc84e41558cda110c1d383af063e150c946830709ea26ac92b815506aa0c4436382d503fe176a27ac1e904710c1e18f8543251a26ac2aa8443075e0ea41d392570b921754283836506aa05c40bb84f5024a01cc90e844f060e1af437485fd0c060c4424781eb04710c1e2e483070c89141e0aa8442860f141c94a8017098a0c1a283c023098a49e227ac04f041a08d6948831082ab0ea40aa851083d700640f5823501490c1e36b9279060e423c0278051013619f430b415589ea214c2838a7102aa31ca27ac4f51f6a25fa11cc239252913d66358c8109ea30324d5c73f24ad26a602f801f2305187e27e9248888719b4221857b1aa2187c3748957135525fe61484e9194123ae045897e8c3f150c336831f088635442bd8e5716d601dc28a86e9135649e400b80510c3e03b4202849105ee07fc2ef86c72306045c0a98f61117222fc45984e71b8d187e36989eb1352275c4f389e509760b3430f88ea9357150c3368e5716d6017403b92792529110e221866d0af5110e60e92570e7e150c336831f1cae017403b8073135625fc94a929100460c44080835506b240144298442a00b19b42a18e5700ba01dc039897f13560c7c94892570e7e0c441aa85118a2239fa60ec66d0af614442a1866d1cae017403b807312fe307494a497f813a25fc2598458983b008c0808c1c935726ac04d823525292dae18f86c50d9213142ef812710c515ee01380130b5615ea413c49709322daa406c54924ee15ac2088827101a40126e3cce30a92371a802cb9f146e4acc5d2c4bf20c52d9e38a8713174d2bae5758ba716ce2dc45d282b3093219d48024ba18a922e82959cba70a922e7a957c4850ab94aae5d5854917454a9e028808b013a4a9a11cc09b04714aa618f918302e205d400881bd01014a9e2588406a54b0c7c9448313032605c22b4c6cd0ad14a8e3358b80a5430c4c18a806125214a7e16690889497017c03083148a0f142c278850714954a6e044809303963e4294ac31f252200a4949c12723054a4616a82d700514a3602f805d02e942263699088a51729f42088a5aa51305c40ba80b3039532ee38a871319754a1e2a4905ea503104493b469b90e21a6a72bce5708c149fe05b84b2a3cb1b4c8f28cb2a4fb0e0421052798dae1c6c16a85ad0d9547a632c91e8a4ef15246e39048965349dc32e865f165149de5aa866b18c949b631c870c964f1964593526b837a0dba7ddc5d91f761782933c1ef05b54986309860f0916424292fc09f034242da6a8c66d1aa1495e36b866d132d49560f6876aa2c708a48b14ce799ce1e8a1a4c327034a0d22927c7af106618ca925c715197948fe0328174a467036c0d28170a463038454c521983ee42cc3b54eab9d562542906c1ef0ed53a8e36f8ea2a1271c5484952058fc61f2c1a551ff85661a428fbc0e312a147ae29e838f0ee219b409751e98cca2d5a8f2c71524910c1e38d802905aa0c1a8f1c815101a418a8edc38108492c9e3318665164d47064068814a35f1b747514f2b83ee3caa8cdcb570cd23362493d0b3124d46468248cb0a3070c5c189829f047145de3669248a2eb1b348f046db8db61b7465551678d9a47a28b1c3270629453e25a90c68e070b3406e87030299451e06d8950a22f07bc5a550fb8da63caa87cc6d3190e416459a49ab935608e2879c4bf18e524768248b868b7f20cc2df48b7923a22dc41a415d82ba09f2845d08b123943b64e08c62a193038426549ab8b5a26aa85fc39d1f1d265e38d8996a17b010c1da50a78cbe21f2849c4bb1f1d4216166885923fd41fe2a48ca8a0d3)) (q (ReplayFast.packedGroup 6 0x4aa43aec011213913d629e812b063e1b2416b8535090a1084009849381da31e211cc49319de2dac11c84930da6197443b871f10221ecc27a84112092483459f423985aa00543ae82390925179624c8c0084731cec92b8c670e76495c3b48b6b0da61cec92b8b2710be200438f87b310ee20243738707047213942f284bb09960384532476996d62c9c369871f0f66311411c86d3097643b23aec155002a1cec92b84930da60c7c38d86190c7e18e425587690a7a03c42e887e1164e211c38987e3109e125c3ae89ad0d19211e5938497108e36ac61a8397191d211e3ae922105622cca3f0c6d3164e319c3898c450eba1264604475d8fc6213c3ae868d09f60f823b4c73b24ae18fc31c8619164e1b4c5b587e3109e1da43f084970d2a1a3433a82b116a51f863698b6b10be20043f1884f191e125c34683e109f60e5c84984d101c22a0a3b4cc6718121264346867518c51916095853d063e1f822f2cc3914b20d2e25f854920c508e69068b1e81cb1c4c3f1884f01ca08e4586891f164908e6159904b0d1e126433a8c0481cb125c4714015863e21a400a853d0256187c11c85470a223cbc1d7891d0d920b5c29a84850842004c1c0876918f100565b5886909261b4c07280150bca2c9c38f87b3069613d69068b44869716a43698b6b164e21f440c871f0f661f8c3e5831f06961044423839324aa17721a5cbef16560acc1a581170c8900560728b6b10d2124c3698015164e1f8c43b884f1072266427a86d3164e21f440c871f0f661f8c3e5831f0976180c6318b5317f631cc159811704720d2a301c6d3138115ee1d685d889eb314465c8b4517ea125c33a91fe802b0394434831f0cda25fc00a805f024a23ac1d4857b0bb213d436389e50c060c42475cb6b12fe005432c805f109a0e9c09381250cda27c436388eb0bb527c65b5866d12fe13d418f8311067a026c48b88eb83da43ea426c97f0a8619b447589e50bb119166718c4d18e631d2072cb6b10d2124c36980e50bca2c9c38f87b3241a2d5a2f2c1550dce27fc2d4831f0cda150c4bf8d51075e176c2ec8443024a0e9c94a864503b2355c30740e596d61b4c4268b270fc6213c6478bfd16ae319c66e8cbd0566125c37184bb0d2a1a442f280e4909b19b44bf801523d2017c4f8884c802b19b418f801493e30ea42ec89fb13c921365b587e3109e30d466e86211099275e48e86c913574abc29a4999988a31ec64584110c9d247618b9229062521a60aa863f0926186431c88690cb21c4c36987e3109e247458c891f16a5247638986d30fc6213c48e8bed17f6247e33a8d80923b0acc825868f09320f82434c155058218fc30c84930da6247459384ab10d226645fe8b5705663652283c0110046141a48ec155058218fc24986d324ae1bfc3808c8f123e24743328b09162e13ec15b8ffc923f2ff45ab8c35056613ec6cc491d8c7e186443448c98046009c26248698fc6213c426cb571332412c5fe47f781c21fda08fc6d3023d1f8636484c3230600442834769a2a21772249c6d302aa124c39d925716923334389871f0f660b3488b82da8b4b20844264493863e124c11c86d302aa16945a48bf718b233345a587130fc61c7c3e5884f0f660acc3b4834b859a1dac1a582dd03da069406d85db0e6205c23b4c6190c7e412c24a8c2a8b4b124c3698155199a1c4c32c87e3109e2fdc4f68b4b075e0acc30c86390d1e140633a8cca802b3eec1d783a70132026c19e8014875f150c336831f1f760ea41d7844313ad124e0aa8117025630a4249873b24ae2d246668501022e1b4c43e88190b491406369887d10321402249c12b1852045c3698493169221f440c8ccd0a02169662c8c731969140663b8c3b20a212fc6354493825630a436981551906333432c87e30e3e21f442787a7103204ac4bf85430cda045c02f8bf713da2d2c65a82b313ca476420784930cea193466590450c723eda249c6650cda1a4434784910c32117c2ed806503da095a0aac15501862c9c16a891f09262e0c5c98bb1177a125c38987e10eb9124e249831f018604ac0aa82d5123e14f430f85470ff22c9c5ca87690ff22e5427e856c8927055416a8baf0e262e2c48f8b2709250b560aa80c305aa333c3a586d3164e324463484970eba139c65842d58186187c2a3815505aa0c7c09586d3164e14f428084fd0b4a1c4c2b68769834a23240b845a589fa1b7c166923113b514063698c45191e1c4c24b82cd0ed2433216ac31f018604ac0aa8b2719061b4c11c8ccd0e261f8c42f8867216627b44f882cd0dbe3a8c2d286ef05b6140416a82d70c3207b461583ad0bb91da691990888ebb1f8c412812b0a7a0c7c2c4856b034a151c0b987690eba14ca3c1c33d216d1d2e3898ce08de31214210461f825614f48f5853281870554061891f0ee6187c5d48b8916ce32045cb461f8186187c5c9815517062ec448f84bb177a2e8482f461f82aa030c48f86f116ce187c3a584fd0ee62d9c924474b8ee62dec208887d1032247230fc77316ce187c5c846f197161dcc5b3849399022e620fac0e11d81030e0aa80c3165207d43698cbb023e2d0a0fac6d319762ca443e881919c2333c63484112321030e0aa80c3164e07d424984fd0f062c9c3698b41059a1a6c3d992668b4f1ca42f04493964e1b4c4d5811f165d07d66148c770da6) (ReplayFast.packedGroup 6 0x131e3c284c705c1191636f87130c891f9e3678d148e8f415c4a546458d9e4782106c6e50419155e7c984ce841b03dc2ab852483d708340f5801518fa08340f58015168e330c32f87130da2217c859920d175910de3678894841b07ac666820d0b421c4c0f584368c07493c16d44378d9e32d421b8b4a8adb0c7c0119292886f328c5d981f7059a12fc209c6e51af90e56283885e85a7018c8cf420d8a7a04ac2d0865b0e261b3c0f586d5002a0c7c322873b12922d9433984b70d8a1b2485689a906260c5c8c18333066208a41068019014a10643b6848d0912397c2808b7719462ecc283884484730b346b841eb886e005409d82fd047207ac5b58341195232dc66c8b4f177212fc2a4865f0da61f8c43b880b1022418c671856d190d07ae11c84370e761b5400a831f025614f45b28949096e1b143648b490ce626a41898863062e460c8568333041a07ac20c876d091a122472f8cd9177233543898602847308e421b801505a60bf45b586cf068204ec5a4887710be20444008395197a32bc6478ce30a9227142b643958d9e1f8c405885f0b420e54209839e8adb217c40087e3104a139c916856d0ad62bec0bd80af2265104e4008413097607d453f8507859a1b9441e441398ea2e9453943958d9e217c4008394873f326463d82cd0dca368a1cac3950a9229fc0fa8c74872b326463d89c515090b4e11c8437002a2d9435d86c909860c7c095918300320c5c18983330daa1cec29e89490ce642b491e84190eda151c1698caf191e273454c42d38d9e1c4c36a873b1292195c18f8507075e1c2c0d284e50ad908e636787f917462efc32d82d3175612fc3f1880b04710b4e5d186e5177e168432d895912aa1fe4367831f0a3a04ac5b284b70d920c5c8c18b95045207342738f8f110e21dc82d839d072a0e7c41c82d316ee1d1c23987e7082524263158908971342b41614b2b83e62bc2283c31f0626460c1a98023075d10de32280150a0e10dc65b8c5f19b232a45dc84bf0a921b4c82f49998736311221bc0150a0e24043228b6b17121b3c21b8b2b16ae266459f44378d9e1c7c3d98b8b086e1fcc5df44378d9e21dc4088411209210dc63a4b8b8fe62e125c4c0150c8a141c4808a7794ee2d1256fc4970b11141e00a8b490a0d1f8620782b30d9e1c7c3d3825700ca411443088330f0a19341c98adf0fc129de3678b6b1e562eaa283ca77002a19145b58507022e32a465b8ce3103221f45c0c6d3177129de3678507022e19145b58b81167e29dc5a24b818d9e2dac42f8877216620443f98bab19c62e8a283c015169200545c486450a0e150c5c08bb8971300545a18b8897034a6c5c080db05962dac8444b898a86141c94d8b8101b60b2c3228b6b211228ec5d184f317112e0618f817117024a225c4c6cf25562da451d81ad24b12e0604f8193216d141e2a1850696ef1684328425583ee339c12a4b6783e62c7a594c1f704aa1dc6594894a8c8b1914095831f16ca1b2418b87710a2224723b8c53d02561dc42994b658a7a04ac18f92070a6a14449574b498cb2466a5a1c65b23352cbe389908a96531e9c41b468185661a02322c64502560c7c8ea9207083214442ae4b25889205ca58fc76b12ca252a586c7150e262d02584c2cd15d707dc572cff512952b7e248845a95071eac3bb4a77a0ba338a51bc5a30dc619d42f9c20f0be527fe40c88228a0f0c7c28391828aaf470427144a5890a155a24ec49d094927ee0fb889493e32c5c7958b7693cb0e6c849493798422a0c5a080e103ee24da4ebc0e1253d01b6208839d00da2b7c4018117108240ac18b49c183e60b343ee4355873a0d524ccc4bf250d247e367905892032b9462d48eb897e23aa089c0f70225213638d9183062e008c42648eb8a92478c671486987160f4a426c027098a079a423c6cf1d2d1da61ce806d0dff1dbc2e3461f873a22da249c0110046124a27ac0e124f50ebe0b8919302e508e65d18a3b2556418a061c2cd115d005606180151729055627a8c0b09e62922061c01501862eca097c769183213b452640c3818604ac00a81550c3e495c097873b0a8e3cbc1d786390dfe18fc11c461f81860c7c095853d0c3e14444eb861f02aa14f438d831f01e21cec09585110aba025c0518091090a42dc480853506a61aec384870b0c7e144a411c713214d203606981008ee7208c2b544fb89323aba072d1c12091030e00a84fb175e039400a80c309f600545d3801517022e4424b8a37173e13fc40644fb89f600545d544fb89f600545d944fb81ca005427d80c3875225fc33680c3063e18fc7dd85d900be27949558f2e89f700545ca80150da212ec5c292ab20bd10ce242842281cb039406142d588f6108a072c01508660b5431c801501ca495c37f8bb3172a08e61608165177e2bc45bc8b69177613ec15986752011039616a86390c3200545d984ab164e0b040b28aeb04722d945bd8b810da2039216ac015176600545ca82d50cda150c221884d072600543b98baa8fc30acc93847738ee613ec8f490928ee700545bc42d585aa00545c242d5802a0b523b4c4e90a0629da27ac4ef0a12299a16acbb3175608e65ca84290ee60b5411c8b7688671cec92b8bb3170a1dcc5d58b79172a0b5627d84328473104425d8d4716f1005618f82d5002a1cec92b8239025614f430f84f52306))) (q (q (ReplayFast.packedGroup 6 0x8ec33984ad0e6d154e322806c84771bac11d45518d9e19a492445278fe62e9a1cfcb911f1a2cca055c0ab00da2dac3f340ab863e0054036812b062e08a41cf80650a4e04ec2b08b490aa202ac36786f28157189c38980ab167e1b748b3455197fa189c5b48b291615149e5a48c8f0c4e2e545948b348a0f1c4c6474355892605ca04ac39d108901b6036809506a912b600a873d0d92150418f812b240e14d42a985510b02018c21081730f06004c04780808927150439b84531231112618f812b164a14d221bc12b075d0d5625682c58e961b3c42f90b30d022d6211dc2d70d6a1b2400a8541063e04ec38d82fd0256481c29a855300c6106c07f878301364a4417a83af005601dc2c0857d0afe3bec928901f1efa3e7480b87c70476490204ac747002a1ce418f85410e3635bc32b82d7058a0d540e0884d11860c2c095819706da080421b8bbf012a24da21bcc7116662e44537862b03ee03dc7b287051ecd0d561628015063e150438d8d6f0cae1af41ca8c8f09262dac65e84bb06a90b1600a831f0a821c6c6b7865705ae0b2c16281c1109a230c0958437089207cc2d08602889315b425d8b0d16f110de5ca862f16690b1600a831f0a821c6c6b786570d7a0b2c2938449058a0e5430a850703ee1c4c1658436872b1ce42879246858b2eac16283951689141e25d85a10e261b3c849885f0736141c58846158976168438986cf13ca46945b7439583ee0e5458f8629182d15b62d087130d9e2e5c5b884b90dca439c4404527802a0c7c2a0871b1ade195c35e8493166a31ec5ca873916121864383850f0c5216843898c0b082712fc2094493802a112639c831f0a821c6c6b786bd0d9204ac9038535089205cc2be9246873f15b400a8541063e460c0ba801101d90d563678f8f073627c2106c0150a820c7c249918280db083448087470e960c7c648839f06aa1a7c3a58c6900da20aa1cfc31f0256460c00a8541092508361cf820c86930c7c0928510841b33841a489a9002a1cf40e084ad0a820c7c6588c91197e12e45868c37094610d42a38a9b09721b9407b820d09c6045c40581710ffe22621a4cce11962324425c8b5917fe1d2c25686cf002a15041598615197e208c3f1880510321f2c26580db0692045c29387e103ee2f0230ac0150a820c7c0958313062e08a414f89550aa606e43b68173081e019430a8d1a858b2d145fa82b30e7215042878975118606540df855f0146123416290090cea32e4292c6e714ed0e7e00a839f0a4a1fe404ac5410382230c6478b57186a12ec1cd86290992200c41980948ff300541cf85250382150446187f8909b00540e0831f0a820eba3fcc71516921fe425d8b0d183e295c7a98b788ff3305431490f9172914961cf8b490ff20054647852513ca30d23fccb490ff20e7a292c4bb0a3a1ce42a0831f094625d44618547032a24742af811702a61214292845b11fa20523fcc9fb09761c5400a856d161a1fe437381650e7215044268b1916a6143c4ba88c30cea065407f90691f11213636781f918662fec46182b3034a48123fcc9fb0976147436a80150a820c7c4268117024a225425d8b0d0ff22c6244ac7390a82143c251897511861c1c2af81530c32121444a88b68ff312ec58687390d9e2bec4ba85470ff12c361cd8629116d2bee25d87150d9e2fb441188190a4e1f840fb8b7894ef1ce428789ff8c7a1c1a4fdc71513f61b9c59a81f9191527ee28e80150daa150418f884d022e1c543678b3517e231d441184bf1032149c0f887e0873f2d241cf89a914ed230e39c850f118526a618f812b06260cc41998954873f252c5a48cbd0b42252c5b586cf17560e7c42f4955863e26a400a812b230642bc00c80a5083215443b6494b8ada00542a0831f025624740dc83ae88271b3c20948458736301a41ec39b0c620252415cc8d217e31923fcc9ff0a490d5664b8355189d1d1e18f80150a821c6c3398d6e86930c7c189834902e11a7e25d90f283f3186c33a874683d7129c24f80a4802b1fe40fc80150d3e07ac6628b2318f91fe60fc80150d3e330c3898b470cbe07ac6628bad235e326a34fc1f903d6005434f8cd70ff213c465347f9802a07ac0fc869f19ae2d345db81ef1cd91a7e00a81f90d3e1fe43898b4922ed1fe65918d6c8fd31b343f446458cb619123f9cf8d16811a6e367869b0f660b6c0fb8b0d1d4518be38986cf13f507e631781f91999131e0fb885f216620ac26341f98c5e1fcc34f865b0e261b3c6418b4b10be42cc41581f88fe718bc5d947719fea1e12209c1f7059a104a317c69f002a1fcc5a1862f16d613f43fc462f802a2d0c34f87f309fa1b3431786f38ee22d5a317cb65096e00545a1869f09fa1c4c2d0862f0de61b344228af08de707c4379462f8c5e1a7a3f9c69f002a323c5ca862f21f11dc641e8bbe8d3f07ac00a8cdb03d62d640f584ad0d9e1d2c38f87b30d031fcc5e0462d8562089a256c6690cb62d520fcc6cf0cd207dc78f84ad0d3d02ae44386690b421b3c43b88390ca211cc42f882b0c5a1f8c427862705661dc43408b2f0d2a07e405587c7073a454c24d47718c4e1dc482248958726116a3a3c6690d9e1f8c43b8e97109e20e4347824316ed1bce3a386f290c7074c1dfc281077d211636f9084907b07dc34f47f98d9e49221cac4b90b42196c38986cf0729) (ReplayFast.packedGroup 6 0x5241948302829703a40d786bb0a8e01bc4f681ad03561bac04d809905ea22449038335113e0ca4136414991e2481c4b0406f8db2431c43887d120cd00b60d7854713da1b6435d804511124134433886f10e21e1c3de88290fa224fc2a685490a9625141e2832706560ca4494920711be06ac2b887cd016245bc88284b5022e052c0a4802d09b610a48af806e89b7125c49a44b58d7a1aec298873506250f161e292070a7a24a429882d112d50f1686588de84db01440268f7909ba402a0d7c0e913da1b644bb88d7218e06b425a40f980122602074c26d01d2136c4ab89ed04da1bac1a086d913a226d425c86e91c06178c1ea89cd218e13f4433886510de1ffc4048829245a42e427184e10ad6038c1bb80f908d202bc0d7874907890c0e167830289b7274435784db13da09b427889570d9a1b6435c898510ce1eac3ff864512ce1c5c1678d3310b207b44da90b919020e4c2dc86570bbe27ca322c26d13da13c44c288670ffe19142a389570d76481c481874b245a26d23a5c0e313691abe4ab89ed04da1bac36c89d109e200244c2898b10ca1ed437482cd05de384c02681f3043a27cc31d8e0e888b261443387ff138a26d2138c4b909c109b64ab826d139e25d44d8804d002e002c46880ed0a2a03dc0708f1084db1aec4f687750132022c00d8017001600647978f750e762bbc37c86fd0c8a09b407688d71ec23cc40e3853d094e03c413884450e9509c60288407087e4a9a136c6450d5e1aec4c5826d0a62295c4ea92ad04e109b613689d504e12bbe373804f002e002c577899f1f2a03b445c84ff01c23ce2577c04f009a29dc317875513ed29de028804f09ba135c4fb820f1fc5295e3ba8099002e252439b8323026113f627e914e93f7041c71649eb9c9617bc73c44c78b52014402784c692eb03a44d884e713d524de29f8974895b01ec25648c38a7e230a1cfc53d073d10d639e8434924319c449044138a7a104a3ecc66f126d15be38d87d888bb1c4c2b7445b88ba1cc422d42bd857a0aec05244f58cee0b3c27a45af8b5e42424fcd0a50aa50ece02083b293e309fc13e82bb047d279602e806308c11e0e74a87831d71277e6578ccd0a9232f206cc6bb0d7a0362000c0a9000126a60838dfc933743d40434955864607048e1494b884a021a49bc5ad03f6176a0f4c1e9047d063e0c78338923b05dc0b98901819245423c2c78517fd23f60508423010d22de01481272541094611582509133388c7ac8dde912b350c67f48818e2e1c4c5f4484d8e2a1c5c5f0484980be018418b48458e5a05da196cff1065a3efa3fcc0630ff120ae67f8d43010d14ce8c48532882704a420948238e6e45840b9481983320ce2409c02323ad202e3ba817302ee017c3ec80c92216010404387f9870200a23f9c4250b560e042ef47e79bd6382c3f0c1071c550a7e14f823e8fb3009c0118719067243a405087c7a372021a11dc6c90d8e08ea091c12302e2064406c478586522faa3c1c3db1d411db629e84c302521d2c37885348e9714f42538531084204a4847474783de26ea340c6811c69088e0f782228de707bc699469f81a61b2a34dc03d1ac91a063408e6685730a4415c46818436392a322c9ed13be15244e8462f936a139c4e8462780f609320aac84902a91856542856d8a9229fa2a9c04101d915462a08d6e8197032c06686ca8a230bc438444c78c721b9c30943498692399a256c5430b31129e29e852e892701c40b94413898614c21a4c21f1c950836198913082a708340a9850309d229fa106cc7514e613dc60a4153983e13b452b406d80da054c00a854109ca1cf40e085950692166c24f84a7063e157c095820d02e61ad403b84530fb10e56244840a858b12b4249415382a601b45a482c5072a13ac2828a22872b2cb427c8a20858b0e5416285a118e213e453742c5858a2e1c0fb899a872b13ac2828a7d1462189c58442c58dba13e451781f713f1054e5a4815305890b4e21f873682a7054c0368b4905a62ccc3678b3d098e13a458b42d388260b4c2888b3485a7005439c86d50a820e544ba86bd0a8e0b4c08b8b350e261b3c6508b448827005439c84e512961af438383950c3214442a84153969201b4367841302a612b4263c0150e72150436a8b49072a25d435e854705a6252c08b8b6b194232f20a9c41302a61c4c36784c716f2141e27485031461054e00a8739063e150436a84a3072a230c4ba86bd0dce06e42a382d31296045c0a9855f0146121419e845b06220e4c114850703ee1e14416883710721e9c5bb8251056619d45fd45078e261b3c6508baa8827005439c84e5191e104c16586bd0e0e18645758b948827141c647894b18f62e542d0841318e915465b38ae6895b12b453e84e914a5149e092855e8a23144451184e9143d144628184ed162112b628184ed1835124e6388a6f09ee3042224d2d305b50e7e095853486ab023c046833c85a700542a0831f0e36247428881b906a908ee1c892908157121c169406d9692154c00a80ab0e7a07040368541063e1c6c1cf86df0c4e1bb443387ff1026124c36486b50e6e19cc22485270976132c06d823a89271b7c313820d16d6459a11dc73d038215040b88177022e49d4249420d825626a410640ab80da02ac2a982cb169208ec293869b0e2a1544577423b8d6a00542a0831f0e36)) (q (ReplayFast.packedGroup 6 0x9141964bff805e00c471c4bfd871642425fac0111ad12ae6011802718ae245c1da4a3595722fd406f80e314692fd653680dd171d020e059808292931cf44a44bed86522fb25f7c47124892fae050925c97d305cc01c817097cf00fc01d817497c300e476a4bbd807201fa541c0dd02222a0c4a8496583e625941704bb79c3a388410d8e1e8407008c0078202976347e42ee468d892e1a3252bcebf14ae3962500cbb11402387472185671c7d2806500821d1caa159c7284bb19d6638b42b38ebc82730e7409c496592ca170a5d7d1fd06212eb606f9200888311ec220842297531ca4399836a974f128c83a4ba58cc2331a5d0ce7f1bfe04246ef4b9f8e7a0c8c9054b99964a3a825cbc671095d2e467b98e22849f093c5c5caa105b52e0e33785de862f0c94093831704be05b25bbc4b9073a132206cc1b702ae444c06c4b718ce20052313c6710c4d2dbe1539252888f111c8ed4b6786460dba422c72b10892d961bc924296af116c338909f0a76118a5aac4af16aa12cc338894296530a545944b2f817612045974b55895e14fc2594b45817a2d125a9c427084214ec2984b4d87f242025a2c29b22452d0e1eb91249683079c11f4b3d8c0e084a597c403232d2ca612c82c2857311cc15c469f81a21a7a2fec17f050a1d8a2dcc43b0b710c0e3df83028bef17f42fb4b259d2a0f5c7574b2397f60ca45f34b0196160ca45804b1f9ab22912588cddb021237ea54fc71721112a764398a72940f281c5888a9f01c22a72588c0dd01be2b9a503ca21140e038c50e4b0d9d8e3d1a584cb091e9e10bc7664b09886210ac7654afd802201fa57dc043076d2bbe24583d2959b3a0c725821d1c692ae650a8ac901c22ab2558cdcf1b82087c6de434986923a0a53bcd7b1c5921ce43990471565295e10e8e4694633874500c21d1c3d27de6ee8def043e376245fc8bf140227dc5008e32945f2f6c1948bf2940322fc110821d1c9127de10f8e2e93e70c8c0754445876a009c22243f187e217623a5c4970ae1132e25c84eb09950dee1bd874a93db091c1228f2893cf19c4832402186420c6c01044438cda110c1d489e493b7050477049d58e2619643d647499dca1d224e3c9c713aa36ec1218dc093ab09141238e3293a338446fd49cd86360c524e3cdbf1c62092c72d49178cda245a4e2d29d05bd26d6013802505b126c633685d89353196c5b3498b84fa09fc4e391ba92eb02d403f49738e2619648ba497197260e745c146a99b721aa42e1496f8086420c1da496783e607bc5a348f583e6259a21cc667087223d42e3496d8d520b6a4b5c6d505ee34024b3c66112c3171c41b87b313ce4232322c441016e19124adc1c10b2924be204840b125e255e22791ce928b19843318c48926b2b340708ab0925f02dc20549299462283c0718a668c2b1854546430584560c122f9c6e30be5088e8a2822292070a8c00148e58e2a217a46fc66f0bb522fe7818e449167060c0bd81871ebd227e393872304ee20aa140c28d05120a047ec4889808e012c70241b38ace06ca438c7310e6605ca432c027003e0064008831f046904ce29c854102652166398873504f5215e01d921e8fd32bf40f98ae08fa31f1c1c080868f9b1b443698a2e8f7b19b42f0413d828604f476b42a1854208fa3c3c47d07a11d263a48ec88eab1bac762474b9d9e3c6409f8f208e933c7409f8f168dd73c5409f8f1a8dd318d4315862319a51ad66fe810b1cdd1abe720810b1bed1a761918172846f079c11b464588f612ba317c77d19e90a3e14787628be30fc41e545ed8cca198458945bd811a028425745b988f649f22a6c19b0261152e0cf91128a2b26a46ee450b8cde176211dc23b06210a762d486390bb507860f0829d082d034e0d7821701a645e227ec6e709e3085c04f911289c7120c1c383d289c313845fb8a4503522ae2270c4e115b6069c54644e1835a06ac50d446d88f211b42b544db854a085a25ac0e11dd511160218206878b1ca4685436590ae17c21a7c0430ff10cd62209226819f013495080cf00510cae2f785e920310bd618f83130d6a0c5403089970ce242da136c2310029072633882c0835f434c10a414b87a6009c10a40ef86b20d3c39b40e9a26a3e4c916406f81da1f9a016c06f005a1bac28a402d93a2255c79f88d700de00b44f68051009e013436986e5059a03dc50089b5097203844e28f0d1a563c3c78387fd0e0a1d442ce85ed0c2627da037c02d13da3cfc03780e901de235c0a4c4f31cfd03be4e788b90e161cec6d240e981d222e42858e7e81d313c473f406f9e7e00b44ab89d113da0264045804d11ae13cc3f381cb06ca01bc2228a0080df00244c589d11e5e1c1c31e80ee805b00b431789ec805b2744037802d140101be074806f12ed03be4fb804f009a29dc3aa406f93da0264045804d0396235c0d680f71eb61bf47ae402d81d200b449781af0a8e27b436c86b90d7601bc4b78e6d03da431c43387ff059a39b44ed896d01c642e44728393240e256c38b87e90cae16f42ef897280df27b44b8854912dd00b601681af13da01bc45f8549117101be4f686eb01d2026404581ad03960bd4711402d805a1bac07489ed009a005c005806f0a7a03bc0e481490a2a1f9a0a4c8910d3a22ca037c6d913da00b486388670f7a06bc2a386bb0a62045c03781ab0296) (q (ReplayFast.packedGroup 6 0x26e17b809a830747d470540f581be3c1a04dc04d0136060c0e280f524c6273a0e2c017001615f494240f589ca41341ea804d24c621bc3bc88670ffe01344cf81cb01ea07144f140f581ea3dfc0c081108397011402680db01be22640e088f0838b158474084750979060e04d88d10dbe13944b988cc8137235c022800b009a2e8400b809b172104667e08119133d04860278fed1e710466027804d01ee37e204dc1c101cd011608c81cb22ae0bec0228e411b46352473740458136153c17d9155009e01340228dfd020704846fc40458136153c04c82fb0d6a455404581c502be054409d802d12ee01440278045057e39247278e151b7a3f9415a82ad00ae060c08187570ec611a46d5857f20850afe04d854f22aa0afc0e5811900a2207410d8e6909b2083c17c863d1395207604d854f05f645544bb82b71c651ad646b809b009a3fb48aa86b504363fca35ac04d1fdd0bee00c82bf001608140e582fb0231153e15f81cb11ae046402680190d6a153c54e8da88d6b352446b804f009a03ee5db86b5021603ec357454fa3960bee31f82fa857f3524004897700a2013415f82b71bfa3e7c73442bfa1be25da0e5c0190016072c027808b01360afc6ca4515946238b20a1ca7702862ac20e5c04f0136022c16388d7023225dc02682b70a9e0bec0e58a771e7e14520e5c7750132022c0e58d810389153e027809b01160b1c4ec88be899b147420f44bd92c6153c40e87db224a0f0c25e84cc9b5701440278e5508ea393a6d4c04d1bea04246ea4da5859a1fda6d1c04f0436394a4b6c82f0f5625b43194d99864a01ec338827e9b2b07fc45f4d81864a19bc2a84d7d8eea014400d800b08161024251858f0bae0eda6bdc6e70e1535c6287802c8233026c04582c712ee0264027804d067a0adc08c4d6d8b3e1b3c3198fd71059124e0de8492979b126424b8bcc9ad3082c177468f875226c22d2ca370b4a1a3a2d3c63f0b4e18fc6b2c7070d721772265c0df099535566aa82ee9ab316b40ec85da827f1a0c3459008800304fc0004d57a5562eca6a9c5390989351e00287c68f4f1e9c12843858c560e126a2c005010d2d0e1218ee889a313440718b4286ef0f5c1bb418982fa06247d94d4380aa016c76d431986320ce2695c31d06210dde1bb8d1b809611dc6a244c1898613040144ba78ce22e9a68acffb09b23dda680c38107521082677d16d014633122c8c59b032a1642673cd37237a177a356c6d303e63c8c356422f83a60a241174baf8da6038c7584319975e0c6244ac895238e46b2670c08d014212ca2e1c59f03e6170a66fc549183d335e18d8310965707c4595432ba04e0cac7ef49ed93da36ca669d03f0d0a400a667c16d02ee14f440c4cc5817a12ca65fd145044d32f61ce8ebb027132ee0cd848521aa00948dc4cb58d7a1b1c3074cb380f619c472b4cb18cc20d1a418c1f30c5611222e1c61d0b850d1e315883085d70bac1a34ca19f26258a5c9c4970d292b1e31d9296953b0434538c10b1ba121ce4398a9d159e03745ca4a398cc220c22bdc7d90af50fc61fc83f0941328245b14a19958e258a49aca19126a037c06e8b92943329c450c80e31471325e1948b6299270b3c0f9865a956b19646204a3d84ea086445f48838152220a504ca3d156a03845044a3d81c6037451e4c818cc2297a5a1cf9305bd04de09b853490170c8c93542518cbe09423b6c0230ed916d638d880a80db16d40364001830a00024adc73d12b522562348b428faf1f5c44a433588f60cd263cc487233124de39c893698ef1adc35f81650c26122c38c909f221e021a572d0d501921c9c3be87250eea017c01287c70f2a05dc14c910292af02dc4ab485d8da2217234bc7150d2d22de18f88b693e30c844f8465b8cb62b9230fc65b0c3d1db6007876c90171c9c4054aeb8cbe2baa0fcc71303f11da633387688ca719a432942558cd2095215cc04905711f8608487e087972f241e5845e98e7080410281db10b12e6605991ce964b2e6459283dd07b23a4a5cccb991d1e0f8c74f4c6b8546085a634c59f09be186c3b7813898cf00544cbc671132d31961558b6697971b9c68689e917964a5a05fc071017d318e2068d930815316e31e88ce8d1b198c3464c5185a24312627cdb5084d30e639e8541064636a45cf4c298a8242ea5d6c6d11759308607b84ed1e21256e2a0895a983b19c47324c198dae485a429c66510a5134607184d0962b337c33a8ce0883714ec336841b074e1182534c06920aa095a2d8c5b1047d055663a850514fd04be0aa812f181a29a427b8c6a9627016488f4a83841e218607b82ee90a303dc54145ed8bda21843d7883f10662b8c58b8cf11626214458a8a378c4628da428c29d018a19b44fc45ed90c21ebc4198ae30c32306431c88510bda07cc31986a10b81306630c88610f5e20fc58a8a37162d21868a38ae2849307cc12486328f931b4490042eb8f920baa428c6390c7a2c4a366c6cd229120c60f985c08be7214441885f28b831b4c430871f10661ecc4b685c0982f038459844df89ce2dda19dc2a70342137c19d81a1054e1234605c55f02560cfa19dc1730d3a0cea26fc53d0a82137a356c59f0dc21ab2224c2cf0891180630084da8f7b0ea43de4137826204dc0cd852e96cb11cc5b24c079d2610b474843b5808236d41da424580ca) (ReplayFast.packedGroup 6 0x21fe43f8c7e930b0e6c37f89a290cf186c2cf8cbc8ddb38b4353cd091c551a3638c853d18311a26094802887033664477878f0c4e076c030804307020d3c2be84131ba511b635384ce850f125c331868d0e961a2434a846d050e060487846df930a116a2b4c6590fc505560aa8569153215a45df86350dbe1bb443387ab0ad208e46474a3983e61daa2b4c6350cb215a2518ca89092e2982516c5d50f1d282e1588b048edb36640168118886f1db421b49d984fa379c13f490d8f1e153c31345698e2615a23cac49916410c1e18387951549063e2d189d8825b027c0c741238202444c0688122803b0074096404f921a013a036c54300d9124e19084928dd7007c37541b3815e06ca268c97309a127a639e8c28811714f4045476d804a1db22dac7250b6925ce2d5897293c7015c6a149db82f635340be82091a750ba6393872304fe0ba413e40d982c60362288c7390a2108ee525823a862f18e45e542d785ae0c5a122c2ab04891bae00886ea8bfb02b42fe49d98da63f5a0d9c1810365033e52580ce8f5b1c5c3d64235949608d24e7c01300f2010472b49cba05240043439030937f0e6c1cc8a5882b701cc0ad413f827e334a4cfc1c10a822554064869c93131ca43968276859309a41644191a22644540c8836c930f1a1480840459f623ebc7718fab1f5a01147ad40038d921af40018cb48eab0a440e985058c9a2c4a096c31d004a003c11a8505046204b40524421884214da09ec755027a276c7c545238976148a4c2c01300f9232e28688ca930702dc13d4981a0fe32da4bec1c1002925ee1928c1892ef03244384973874e26c24b1c663156900fe01d803f02ed24fe2d489e906fe498248bc5410e7a42aa484c66f128523c632c866516a115ee337857a91cf023c05184b0869b0d3483c48e5a4b6430425848dd8122318a063c197018d235e047807e91a3138c22d48cd8a92332a465c8dd0819231629c87368b5f1d643eb455d884a0eac03c8e5689f315740cd853489d7184430784890b5d05560aa84eb09f229ca45cc47d17f919ae3358a6886f7198c47240c7818e0dea073c0e7180122de24b8c048aaf12ec2ab913491530c94452c07b0a8605ca44dc73d03822d9a3b1c1c1125a1d8c4ad423d847a2fb45e1423d86522f3a0f3c1e7047921460d484f310a1225624b8f7a9123023c8d3488b807a48d2421c1ef03e22dca357c6af1c3910c68d8836c885b0b3c575442b908610c4216842b1de910c680984311ded002e0058ea9085610c46e448439df24074217901490773a143438e66903b0bdc5cf404d809a05d23fcc3390d391e9e19481ad137e314208cc32502311ad64da8bfc8127024c04f80a10332064c0c786b508a621c23cac30714151dd603e845a8edf12e45d646dd859a2422366c6dd0d99130607b8f8480130024260457b801215ea3b1c00918711d360048bb08dd7002455c46b58012260a1a7c009069d1a7e0048b448be700245b7457f801247e211ac009046908ee004823a857b002415e457d801222da2a7c0090ff10836004820c83d700240f5449d80121272282c009254113460048916875b00241d644cb80121e52263c00920f9029600480a4897b00248274029801200a21c7c84310750c1e07180df14590bee1ce8a46855b198c56f406d983a01b20e2c009086a2d1404d418f801202842de8982827319c470341218c5626a208ec66101320d1a07cc0f92531046e04c8a38823319c403d827c81f31e9c41b40e7892e303205cc11b023a1d3204ec0b7095d02663898bbf0e2630443528c1b0fee294a04acc13012a30b2045c31f242501be09c876f16ed01462f9868c809f00241c7920704661302026c18f02ed011626e8894805b02e4462401b817a46d200bc69f01fd002e6038dc4801300b4037804f009a002445c83070a4a3b0c0058017003313646fc401780de002401683070a4a3b0c00d804f1ca5002e028804f1c9d0026045800900de005c00580ed00323fb402284ed023218f44be4045805a01bc4c085251f2900660058045002e03b400d802d003201343f382fb0382226c156408b80360114037873b002e002c38386e701da0464045893f1f2a0384090408b803600640278017001613b407682fb117d006e004806f002e002c6b888a912fa239c07c80ed01c203dc96b4019805a0064005806f03fe0814263800901321dd40278d811e7e226c00d8987119635c431f82fb13ed006e03787750032002c10281ff1b02226c79f809900a2013c00d8d710c7e3d2c79c85eb1ead006e005877500320114037820503fe3604045873b038a14fc03f8f3f113636cc04e801b0a72107c004809903da013c47388a512fa25ec166820f09a210bc79b4099805a011403784e50e761b543ba80990116013c00b800b003200240ff8205038a0c842638d810a7e04cc073889b00fe36cc2658891097a22a47618d7d0dd5132e03784c71fda3f042768f94897b01bc0058019040a18fc18342fb808a01345d083610fcd0be625c87c8857f0bdc04dc73d064635e2037c09b13120afc04d888b0a0a002402285171302261443387ff0996229403781c1005901be0268017001601ba15fc09b060d0ad67118e810ace39f20e2c00b003207140ff409b813600b2156c04f0397375c6ec821b1bb9071602283210eea002c00c91c52445)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16f60e085410e7227a44ad83e908fe16f48d58b67041a04ac05b869c9c77226c0e083e89c071b9c7014d55859a083c6aa920c9c7316a431c86e724c208b405182a5212234323d5c3e114ad0b763d587ff05b938ce31182238562083c111920c85bb0b7435590c895431b4c937485385622a823d1c1f310a648643d14aa183de1bce1288aa10de52c1e15b8b069c63390471f83dd1c7538161ee8de502123812583c2b1160d38be0fe81fb005135ee6bd8af0843f39a4752821f1c9d389675084d71c0902ce0598ee69c43172c2c14b678e762d9a70ec63911bd385e59881ef1719117e02e806308bd37f673d8e810a3e385a614cc29195137ee1f391730f0537d671283db1c4d2b460f787ac95772f243c390d908b129c639e85f48d6b1ad484845f58dae2aea21ec61d0b3e17d2169c8c9210d03d621e82d2803303d4538821b00322b42538ce3b09b237da3f3c7e714e21f840868df494e329c46ea40f581ea13646fe4bfd89ba3ada07dc0fb175922e65fe88b91bf5282e15b8a0a980b0b048b680bd1809386605191a09c033a2c6f081091c0130566178c15181138564fb8e131c2a04246fe821f1bf13856729821f1cdd384e75c81091c1d30160518b96980707842c68274883f0e3420f4c01853234aa55dc66d20a503d65688fc48017002c55d8c01180a03d46014e11841e03dc7834795892a1e52706c53d13551ba602482888c8319043748d1e9c0718e43844dfb8912165a6f3d16d11dd0a260e98289162500b613e802d04fd376e33789d89ba31f6401481fd09a116b633785ad03f6177a6e6c7190a7604e21d7c56f075d37262a1866d10452f162a18bc4829f42d40a74dc783e607c457144e189c215c262ecc5d095527b66d989ed04963cf250ec1f103e6287200bc017216203fa520c7290e660dca230c7170e2629021e5cbc9079611824cccc151331371636790ea90bf1b3c42f4ba780c2017413d4b578466219203cc07907562e9a5a2c05f00c20174438827c96432c845ab494f9f4e3f447e68fd50ace2d12423c847177d01de2a18077129d30b603d83250a863bf46dc81729247150c03b8922924f34fc340485f90be249c6164dc19c1a0ce2226c44d089e16d448b4dbfa122420424484349b7303242a94dab9b6a154c72b4aa39b061a7c8ce862694231adc50847a1804e2a8a139c273123907568bd81d502e104b60cd812c845f1e841174ab78e2a2ada267c39d099d36a68e7840485f726fc17d4da38e32156c043899b0fae44b48934d958e421c9438c85550b36128c16a80870942446a05cc05701711576009855c81271ca404941c5925a0712418c661106136065038669127135f60bb80c9103110de29e8436867f023c19f836e982b0e741cc8c1484af0ac412b4d7b956601a45c24c13968a304a6bcc2a706dd35c600882149ac30c8c621441595ea1052346c3250d192ae655c859a9a9b1c5c3898bd29a932b4471d4d438cb2198c5314d3b810e0d446814d238dae176c35f87368fe71fcc04347f9838215044cf87f8860b045c1824d09841e322a5c9c66317252ade38b8ab686130a441844cdf92b6100c21a4cd38e7a2312629c54723e52d4632c8b508a5b45b429686268a1b020c286859a95a34afc72745b3a10e16ca182c2d106092b162c68b66901f1b9440742c980760b22208c66318a50e3e208838e8c9f2b4456184bf15890e3e327838f146d2b4625d84b915a132f63fe87b505dd203e407834a81eb083c07b80f49967168c33a91d09877150c6594b478cc22d1a615d0c300cd0e561ca8c6297c30e5c52f4095987602525decbbd17c202446154a47980e291a65cc9ed1e4d21de4108876968f19945a34cb78cca19845834cb589da1dba642c0a3042532065ff8dcc93f727ec6f74a4f9d1a3a1c1ed8e8885f7292417d8a4e98fb3a1c63e8e8a98ff19943308a2698fb0f647444c5d9cc21182628c0a31c31277e611867513bd310e38c8d22935b26b46474c239846332a61dcc3b190a0e5c1cd8c5c98770e641cd8c429873198c64048c58e322312616c6cf1ce130ae1e984049853459465b4c27962a244260dc67519a926ae4d5853093031c5c5f1461b9836308c30d8980984732e42a48caa9837332c30d8cc6982731f41cb8c52968b0e641cd8c3a8fa31c9438c8723010e1f445a24c0da366331219fc08d067d2f0e5e18e52949b070467b817d0e36226c67f8aeb0e8905f60bd817d229633d21f4c59b0b2a02f423f84ae87cf303452683e707d23a4a3c1c783256e4b020a1c14313ed2c361078a1496132c245868f44981b293474c83e31d65024e0d08092949b3a5475783e51d7127ee4fd8e0e948f291c24b8a4c980f126424a8a5c97db1cec6bd4bcb9c9e0f6472645eb979617a42f5901a97973f6c2f38fe0978739441f18e4c827b083c09e4bb1842234fc1b74bad9ca640e47204ba18baa2c925c8c58f1ac111162ea844496ef029c86e4b73a0c239425b7d00d1efe0b9c7ee4b518cca28a25a2c4630845071e047809f038d2c8623e8cc4960b38f4723864d1c612bae15390e095bf308c66f8c2a957311fc2ca4ab5817a46a2552cd131a0e0f5c6874a9d9cfa3a0c1f28e7694d312ac592413f827e410480386872079268e26e901a926718e446744b1817612c243fc87f183630442738c2690ff21fc49984e9193d) (ReplayFast.packedGroup 6 0x3484002864d08e61ba467d404f8cde1c942ea89e500121df43a187190852027c04680a102f2013c0128e570f8e109c87281a122d2064c22c912b1a0e33f467f8cf719e634646888d211a8e46dc5b280ad008e36b43f2404f8cde1c942ea89e503f6186435f80090e4e1c641208e2f009e439404b80cd01760dbc0d080010b2e354431f8911162a339c4d687110db61bbc280886f0ac620a44ef856b0d0e366a066c1790142023404f86bf0d82349c1c880871a2233f467f8cf7167a06848b4912b0c9202b469082af0eaa33ea05dc5d521ca025c050808d013e1c944f2877d0e861c6c22c840f070e02ec06680d522d218bc67e8cff1a0a34646898cf706862f1a06ac77d019a1c6c19b81a2819b1c642aa40bb813e1c9438d84290ac2165c0cf9141222233fc6828889154a344c67b918b08d217f43fa409786ea1c642148193010e0e1c22081950326021c2078d8d222218bc67e8cff1a0a34645528d1321fe0bfc3a091be809f027c2ea87270e4a0024214866f04f61664231913b081e348467291111a0e18bc67e804b08ee00c4146928f19ee41bc68140098dae0c9403d8009009e3bf445280c9012e265c4f3868d1b9220642b7809f01421f4411f8de6812f013c77e8325114a032404b91510231025e04b8721009e3bf419288a50192017c03d86d7017638bc1d3841b095a0e341878d5f01a902ee0278efd064a2294064805f0012366405d897f0afe2e0c1d380290466033205dcd99052a0c9402788a5012e1c8400486d7025614b45a04097809e3bf419288a50192017c00486b91242025c05d84d117061bd41d38029046644840aa878505e639d2066d159067102ee04b804f1dfa0c9445280c900be01ec71783a7083612b405d8d5f067102ee0278efd064a2294064805f1c5e25cc37a807b0836025c00481251c7a1cfa04bc6b912421af40278efd064a2294064805f001201ec08c88ef03f638bc8ac890d083645b46008338809f01ec2a183250cde1b5c04b804f004e0094009841b121a163c38d80cc809f025c03d83250cde1b5c027849f0b1e44dc3e3404f80f619bc12680971226150c22f804f090a028c0dc80091c320cf41c0404f837e06e4192866f0dae473462185810826013c717898a812f00243af80bb0a8601ec19286d7012e1cfc63389e70d1a46e44bf8025019b03b4026409780121d7c05d80ef12e6025a05dc627017607a204bc54308860334004875f012e109a077c0090c7e3474516876c819b0024717876c812f00243af83710825002603d8543064a025c00480ef03fa07ec2ea84ad0f1e11ec19d81bd036e0af405288ef04620d640ba80cd004a03b2066c3250a8601ec04b80ef03fa07ec00485d5095a1e3c23d833b036e0af447781bd014a08c41ac8175038200a461d80cd13550d666e0841b0d110cee07783251dfa240445242e98e36357c86a40ef8a8601ec6cc80ef1dfa0c9445280c900f6150c3378c2d1b5616b40958dda81df0c9433786d706be1b0435b86bf0d860ba42b782730046154c0ba4009812e01ec2a183250cde1f644b98dd10012003c4f885e11a4615f41ac8c2c812f018c0448097125a07a2004c973064a37440048efd01922292004c5430dae19bc0db800911de0aec1af836706c20af455186b70d7e347c690899b0e12120c306833a801306dc0de807b12e637444cf81fd0fb2150c337825901de028c0f48427001204a470641e98c4e12b41d484b281df1b5c87b81e901de15f2568c66515a1268e3688eaa924719c424e89231219171624e8626829f03744af81a9029d095e33282568b7b0b7c6a787b10b8a11b6402846c84af48340f787af0f4a095a1d7d02513463e0a19fc3e90b7a0cfc25742738dae177c39186ca807f160c01f8273075e0812139c273040128162ea83b0803300645d649ed94ca125c54649c387aa0f3c01281011c151b3e287893709460e52322c6cf1701183e4f68cb88a9f2dcc729433b8c6a2c5202ec4c700ba0cea15cc51d0aa908f60de80a4842300fc0ff416fa31e2812000cd0302de004c38c871b004a009c108823d02ca31dc57582a11b0648e42ff8d05010e33f486a80ab1a1e153c67a829b1a0e2a9467f83d90c8a345c6728b2f000233da11ec21102de004c38c86bf0d6e009401382b90eb22f7484f854f2222185c5528d0707b608f215cc21119f63484148804902de1c6c0138cff0572021c6888337053e0d4c2398cfd113e33dc88381d30c9a435c0be824116250ae669087190d7e1adc0098025004e103c84f854f2222185c5528d070d0a08f61ec8d1f1386345a108c16f00261c640128027229a084469f841719fa33fc6c68d05010e027c05182a52212103c84f854f21aa108c6909111154a341c67a8429009611dc3228185256233920b7c7270e321c8438d8375004a009c307816f229a085430082111a7e105c3038cfd1b16178c6908cff1a8a341404f8d0f00b21a1c884823d21aa344c68d8bb119ea156c6d3416f8e4e1c64390871b004a33ec15c8aeb1b0648e46828087015608f414d836f02de472215cccfb1a061c6435f86b70e3600940138d2107c2185c1dd83872222021c3ac8337053e20641a980fd19fe33f469882b88c1f1afc35b8d1f1c9231dc690860f07c13926108841719fe0a943428d209c871b9c9364e3d846208cc4bf81eb1219)) (q (ReplayFast.packedGroup 6 0x2cb419085dc8293052409d84fd0e761c2c35e8bed041e392c10c8c6b0a3208542c685dd19ae00441b483211412146c59a832d0456323a0a4c4fd0bbe1d8c641814914e5177e27e8ace8bbb31ac2c6836a89fb13f40708a7f0bba13f40708e7f09ce2a3227ec73b0e162e8c2ee8bb309ce13f451d45dd8ec621ca27ec0f711b213f47be45c79b9a15522dbc0f71e21061651d84e70ac21cec36a81ed0402160c3d085b722a2048485e8d170b8e18546e68a651526199c0c245c79eaa40b4071839b072e284c4f38a5e8b87382c75b84dd1d4116de10085c30b6e2a4a2e1c7a1040207b451d84e70e761b5438386b70dce24f41c98afb217222ac4f38803142a284c41985c28b6f28ec27386190c7a171c27385b70d4201bc53245c79b9a185475b45b7897235b454b45af944628ec3d18a788b4b07bc59c45218a922b62218c8eb01ca1484218410383963fbc08481028b33167c037413d951e04f4509458189e61dca0aec3250e6205722b5c9730f4115a637389fe8a5b1c4c2b441e98cb2188c0f4443d905a208421e446d8736038c0f982e112ca11b43d8433184e60a72090ca53024214b450f4121947604843698659066202642b18a5110ee28da2b1c27308bd048651d8121185d156e41b87b3147114b632f8099023e28ea27cc5a904a10cc652a86350132196419844d1905e07cc35442fb92720f541cc839b05f62b0406e8b7a899319a43d6449f8a8225ea234c63f08d111de35c868e88e737d4716402d8e5200b4422447199422542174c71905d111a629286ce8177180405d44678a32300a231c0d10201117e2d48e1c888b1c6c7a64443864a2d12133c6b10efa1c8c39387250e4215bc10882691046066438c915d040a099c47e44318e2a203a217ca4d0135109e02a8b7680a3188c028441b8cca47c2021c0430889104631c80c487eb1c64000894a84e718e471c897304e6435a002c7210009042e1a98c6b1c3e394c086810b1bb245ec6fc43e1a31e444a128c6e70c7224fc2ee41858c6226120a0c661082102a6369866510f900d60fb85a10cbe0b3c1158d3313761dc43d787a9006a1e9442087bb0ca609443288655213602a40a0842f052611cc0c28d66875338648ad4391997e34ca1c0c2b103de32fc933436796be0b341b3437d8cc218ac0f98edd0b8d092612486a11961089e0f982b7044e25b43cc43798732199c31881f312c10dde0708c8286cf2f5c64187f7147d0d2e409868081cb03941a5418f831e2852017c639005d0d7e29f8c1c83ff18c40f98768803f1e7c88a836e801b007c00689a703fd0d661ac847108f240d21acd03308e640ea1a3c01b146a0f04494433da506483c1cb8c1e867708746de43318d9a307a133c267000a3062195c5ab0bbd0c5e1998d40862b17ac195430996562d3c0f78bb8833f28740cf43078ea216dc2644123a27a203409142f387ca378a171c17317d205e605b8178854f068460542a18dae242214fc31b04620cc418a42958a7e35ba141c9eb1d0909f641f8a3684e719bc131cd0b053a0c5c0218d86849b342c119c3f3062d08be332811e83f707cc1a386a50fb907a633a82b70b4906fe07b8d54837b065c2a5880d0a6106e61fa90d8834707c4574419f944e07bc51941958b82211a03ac8bf0d0218f403a41939ce63afc1108e46830f1ccc3948431148105ee186829e82f3114c5cb921e81f313e42aa40ef88fa44e206ad28b14e903363bb81148177356457f40b18dae2f12055c2b103e218ac07c40978e7618fc35940758e0a04bc5d640618b5a1f6431f8c56809f1b9c28b4031801221ca017c6e70e0d006e1838a49157a03745b640058d7e0024337800512e6237c2ec83a9003643942278cff1a261a2c68f401b8e321afc35b8d1f0036103c84f843b084e4444689848707be18341f08d20803716bc04340058e4a1c6438d8009085219bc120800510f2006c0fd82590baa097c14f82a10b32118c6ba840f213e12448888d3d1a0e18bc67f8ce51a4211dc0188d5d1105006e38d800510f200243be87430e4e1c6436186bf0d6e1b04214866f048209cc1d483a70c5e33e467d8049003609fc6728759005e10ec34c884b1a2634840c3830880371c6c43c8cfb0092018438c8429088e01d4227825b010e34446898cff08ce02c414186871a42098c2638d0f1a320df45f781870fc9001635f89210e4e1c64004866f000a09f491b877f088e1d62002c7270e4a1c6435f86b7001219bc2ea89e5009e001413d859908c644ec84f847b017a348468780a5003618bc67e829919f6185c68285ef05fe358a002c5d50e320024214824121ca025c0558d270ab6021c683862f19fa344468c912b000a0de45f78d2119f61fac326822e8157025c03a800921ca19bc39285d513ca090422c80ab019a1c6484f8d3d081e18bc67e8cff1a26444487f8cfb1a4211a40e984870be6341417f8185077d02ae00480ba812f02b400490e50cde013c03a8241012e02ac38c87250baa116484f840f0176033469e8cff0c5e33f46828d132316444467d82ff08d2218a066cd9d1a4102ee87282e281571c6439285d508b2427c872877d0e8602ac6908005236e02ec6c88d971ab6276c6c78d730bde02bc1bb40bba2023482056c17d19ed02ae38c82a70155025e8728d27010e18bc67e8cff19ee3444895817b015a) (ReplayFast.packedGroup 6 0x52428c80d5006603ac31f806106c21e7c70a406180661cec31f87070d7219bc2ec83a5072607f403c80610642146435d80d501d61f9c88a81972226152c06780a11a0214dc4398dd9041e2e746378c950aae2f6203cc0330e7601e4085c63f08ee1c1a03cc0d5021621ac2c18101077a052408582011b9a19c4190803301aa21ac042816706c209ec0ed820500f24254439907b06fa308c6f6410b8292021406a810b064219c46e6827f06c20d440ef8197227a118c6db831315522b54569864f156e35b2085c08502ce042c1f0833e821702140b380fb03be44f43cf810a83bf021419f8167843214642c68467138e2cec30b8ae8810b00cc06a873b02ce021410c82150a32085c2c68011011e01fc3f6807c82cf18fc383892f0d721a3c465866f11be0fc446e8ee6810b0354042886b0402160c3d090e50076081408081dd03be059c05983bd8fce03ea0b3c1490202035436a8dcd098a03ec70a86fb10e633ac36540fb94f629e430e8166810b00cc06a808501f60cfe06a814901d6040c51d8a0f14f629e4533820f03e6038c79241038fce0d8419f40fb8e761b5488a81012226003c012808d014201f41e987c7064219c409c801f23021144202408581aa1cec07d81010a36003c190808481f703540818b99007a25d445f80fb0b5d040e0a4803301aa0ef421f8361175a040c2d788be887f0ef421f87e7127a16be30c81668a37040400f800f12e9059e51d8a7b02ce29e221fc025002604044ba87e71252072a1dec88517790a3e51d81f314bd0126053806b1bb21d5c024828e86fb083c6ec42ff9bba37c43438de88517072c10c8215042e119c3bf801111ad073610c879118d6335a098c0b700763b9c03e84511c0d042e1be8bb68213174c32140c18fce36dc586403394fe307c21f862501aa146c10780db183e052436a810b021a08643c882150a32085c2c684fd19ae008c01381cd011e027c051813102021f1c3f38e131c0222241ae81c70df606bc6a980f102123a847058e6f1cc6390470d83bd0182016412180330e9e0a2a084c0db183e04245888fef1c0a37cc6fb82431c120bfc5cb8af8821b394c08681091c3e1e7c6fc45a581aa03aa294cdeb0a062b0a28dc0d501d6054c6f545098e76306451b8ca6887f03545ce8a7b15aa037460f80eb18de140c6f5439983e6199c1ce85bc86fb2eb408681ca867f040c5d641ff84021f9c2558121180e067c71f41e7893222da0c1c1c11185036624b85711726069463240d581aa03640c1863d1955060e06c873b0e0e1b9c65540d581b21cec60f80d50e0e1b9c5ce833f059a18dc1c08b3a81ab307c30c80d50306079c338866d04020df40ff85091c82068e1cc81a317350e660f985a483ff2ecc64f89a91935079e191854301e204bc68b418382920c8c06a85430e76070455c8183052a000421783510f8d060e06a81c10daa27a4226873b0a862ae44ad81490646048c37d8c1f0e4619c433682e308a610fc321819b12aa267c2af8529025603b435a81e700222ec416c85df0bee07fc1a88c7d05ce060c4e882c486fb28ec5118a79123e29f20ffcc1f0bbe08045d680fb0eb6146c162864d0b5d0356191873b01aa07fc2a081c112b627a455c8d6f07d20b8c2578b670447023c15341ff81b2088c31c84ab183e1cec36a837d1ac204bc1d881ff0c5a304c74a41ff9476296c53c8a7503fe299a1bec3230956307c398812314fe18b45d98c9b188e0e6424a8eaf1c1204241be462d8a1213ea111c4ab183e29ec6258c9d092a18c206cc5e301b2307c111833f0c5a190a19fc3230e761b5438386b713ce0e842558541038224b455c833e87430e8486c83e68c5b088c06c85e30daa002433780d5122e04bc0308215041e394a111c0d91746178c191873b0aca18b435d86c1101a1c1c32180b1044615040e08d6f07d2189c2e980fa844718b436083230e7603642f186bb0e0e190c0588c1f174615942558223166e1e5431842238c4a088a316c0d902922e8c2b2862d1c66307c31285e30daa2cb4107850301c2345c7ab8f390df606ba316c0d9183e05245d185650c4a178c191873b01b618b4166820f021627140f98b390c6602c468b8503165918ce39d86330a8238ea319cc1f163a125459b84ab0c631424757462d83de0b843d7879b0c59189e6358ac481b303645d18e33167d185e4e08b388bfb08644e38b3e8acb38cc51142259b6a24f44c7855312ee176a087ca4b021d036606c86190c7e2e8c6548167841e167c0f98633106e1e7411240d9974603643378ca9195e167c319922b146d036639d87070d6e178c191855101b2163453f8c751946188c10784ff1fd5036639d87070d6e0c8c2a886d51ac2155407889e70d72178c00f8ba702ce28f423385f30af6036453b8ca30c4615922f9c7a115f624f20b3c16b02ce1f9c53f45659d72159475e40d58646052438c872500020fd468b842502460d4c688913f01a903f60a4835306a22eb42c1915101fa1f9a115cafb08090526115814917da1cec46c85dd042a377c1918bf48bdf160c8a845eb89d2433a2efcbcb1ca5146e74d83d91d4d13f61e783d1004e32121bec2cd06f908ae1158bed1956322c6d28a96899f0e7437f84ce84572fb45dd414997da05245dd814917da2a5c0708c8a82932fb427e81490e762e1c1078e331c96))) (q (q (ReplayFast.packedGroup 6 0x10e39d803101d215a4014803502a200cc09e8043043710fc0ef876b09ce1ebc5358a210b7e29b2074c66d0c7e486a021c033026a07bc5038f410442086c7ab8f390c7e07340744031805200d40a880330e7604bc0188043046a03cc7998a3500360f041078fcf09fa3ef211ac02f026a04f60d8819f10a2259a09acf331f8e0ac4503404382a200d40148031029204bc1b080430c3204d431c918f22261f9c63f819f1e6635ac2e08938826b05440148149025e00d4018858d07c2040c09091b3181a0f4471880f383de281c6f5404382920d8439d87070dce010c1f087e68087048460683a080630524097873b0daa435c1008813005e19b40808d17079e00c41b083630fce04840218dfb08960e82021cc0d174100c60a490d70e76080401783cf0a3204bc68b881302021b540ed8043027a37ac7058ea106ba0b4a014c03502a21cec190830701e600a409a87070ad61b9c1e785190062007c0edc21f13ee38541a340319b9a1cec38385550dce1ae40a4856b025e0d840ed90bd089600c41d08adf1ea9076e2b589b11bf6160c09081010fcd04d60148151060e03cc3928dcd064200d40a4873b0daa1bec11a802f03fa17542e5851903b60d841a8826904b22c8409a81210fce08ee40684630d9504d62ea8ba10bbe338407a9113047604d406041db806604bc39d801f03b504f6097813d164a33846f58e0b1d422e44169c7e1068d08d60798029006637342c18101025e076e2aa8eb71c1603dc30a413d803637aa014c0290c7a03cc18387251b9a1b540a486fb05a618fc2c1923b040a00ec0ed810102a207b401a813c83b70fe4468413d80661554202849103b6069409e86151852308c3c08835100a20a433b8c8309e615c20edc0330aaa1f9c30a813d90e63c4a014c151060e03cc6e68321006a052439d87070ad61af435c86e70d1e146449e92730b060e4c22a83ab089604040148c7318c6076c1b08351014208d418c87e7148620c409e44519e1228d478940f38ce2373401a81510aaa0c8439d8451005e486c31f812f01e611860f0858d04ed03ce0198149175a0d8475b861518462b7c3f383c101e6270c750445188c21b9c2288939067e187451a44618e761c1c30c833f08a311440f98c291bd911460198f351e66185421fc4ed09e6320a19fc93913522aba183cdcd006a054401981390aaa00141838ceb19f207cc49c43078b06040407ccd191a2e135c679403582a2052439d86d50646150c633843f006a3bf46e6807b06c201342c18d98806b10fc2a180330646048c36a873b18ce054436980f9070e11442308a43059e34cc3d487b10f7620143b0803509720cfc5128a271452139c37283070cb50cfe52184c9067d00d65358a2114de22c401a4451887e1cec01981510a861b546338323024603e41c3820101c2320c27980f71ec90e1e0f781f3182e067a07cc20101d23ccc4a68f05025e135c79a848905c20e241c380f885c31224877863d10e90546281814901d610fc6da86d50e760ef423b80db18ce2d240a8884d253d05460a480eb02a206dc2a186d50e760ef401980db18ce10fc6da847701d211b42288881135612dc35d87070c3218f41704503829203ac21f8db50daa1cec1de84770066036c63380e9169244f435787ad148511de39d86d513ce373403d8d9918760d842da446d81d6150c21f86d50e76319c06d80331a2e11b409c80e888db1b5439d83bd1c8103a60f781f312ce1fa40748b3088a303ac21f86d50e760ef42a18033227a04bc68b81391c820e661cc819e887f035404b812e877b03ac8a888130b0600144f3439983de2f942f6433f90a62a42170c6d30dca0b3417087af0f5220cc3da8751067e0e6494c8cc909e62a521ccca8f09e6330219fc2cd0dca083c35685a305de03dc548427b81ee382a0efca891c6628920e3c851021b369464140fb8646150409181c10fcd0356191873b1a2e02c2042c1c7042d01a6034814e80f30ac4571406190e635ec6d9403380661cec37387070c7a01e42d28061183e186406a8085141e2b0c0708528810b307c042846d14cd021633081f301ba33a442f40798b4a0184019873b0dce1c1c31c80d514f22b4c06e873b0dce1c1c31c8a790c7a307c6f5850318d9018606a80eb00c200cc39d86e70e0e18f460f8b870a0e37aa030c0d515520cfc51d403380f201841078519010a043401980fa810b01e406a803300c2083c28c886b1bb101e601980d500f22b545ce8a7b1896329406e82cd073231ba030c0d501d6052406a808500f200cc07d81df06c20d740308aa916fa09ec19fc0df170d09ee5548db300d20a2c57440618292035404280790066018407d81df06a609ec1ae836113822b4c62480dd041e257c6d987af00d220fc59c846704fe34b4398850884f72b545ce8c4b194a03740f98db31e0a3cb403482e71676119c79241df81aa021401980fb00c21f9a0b3c61d0b0901860cb913d0f3e36dc56b403380661cec31f87070d72018446f85db0e66059c889918f003d059e019873b0c7e1c1c35c80610292237c0ef80d501d602140b383610bfa040a0b3c0330e7618fc38386b900c2237c0ef80d501d61f9a030c14900c2077c40981010a32035401980eb0c7e01e4042816706c21f9a0efca3b0aca29ea0b3c0eb13ee2ac470a8a07141e01a452d406194fe) (ReplayFast.packedGroup 6 0x1cec01885950b3600cc55c81490182149401e8619026a042c00c835b06a2043c074813d057a066c34e80ea82871ab432d8a94827b05241ad82ab231e46ac075817302560c243578a3b0722290a085c73b021603a209ac73b0062166c2548525005204d43138afd042904d60a480f900861cec01885950066365406080290daa00641b1826f0ce500f607c80f3008600c4292803d1279042e3138bf5042903566e7833b1b7500f639d80c100520edc4c7803d01a903e639d80310b2a3654150863f01e6166c25481490182149401486d5127a499407c881322a214642eb87e712aa0d8c0a18a1a81f300a439d80310b3612a42ca8d95054218fc0798525127a49941c987070d72030490d865702ca03ec07c822501d503e63f3895501f103ee52b858d032503e651d8873134626b2079c04301e618fc1d2840881e7004c39d80310b36052401980c10086149401382150f42006436a85951b2a0d8c13c8db501d31cec06080d58fce255401980d510e6253206aca3b03e62a4a021c73b0062166c25485951b2a052429280290daa03a403c80ef004a004c07680430f4222fc1b1827912aa21cc6f780619bb208746eb40438e7600c42cd85f101d216546ca82a121ae169a018c52502921cec1b0835d006218fc38386b71832010c074807921ae22fa021c73b029200c401481c106ba18fc38386b71832143450883610182149420483a502ca03ac31f8029006624f42eb80190326078443989ad0c1e01846d28a2a8063070c0e0814906ba1cec01980c10a4a00a40188035008635bc10a801100fe119c3394043829200cc39d80c106c200c400c8043040100c60a480d5006228ec0e0835d06c20d4c29280330776138c0438d6f00f2195c07487a1039622fc51a89390c321b9410781f3087a48ba074c5250e7603a206ac1c102920d8439d8033018214944428bf510d6085400c88bf05c22d3490840318e760304292803100f20354074c2e107a6128490840d582921e840814079842e028c0a54031838607040a483610e7600cc0608525005200c4773807f1ae20062018c525029200c4233873b06c200cc060801900871cec0a4835d06a6043c0dd83610066030429280290f422bec01a84051c0e12f41308165055100c60e0814906c21cec01980c10a4a00a428682010062010c4a68a07146a1b940df4043870e042c07b85b709aa3c3a018c201006225346c08a351272083c0b3403181ee03e46d985b71e1613b41258ae6805303cc39d81490066035429f80c1005228ec3f3835d006200bc234866d0bea2aec01a403181e605240148a3b0e7600cc06a853f01821f9c0e18361008600c408181e101f601e4292821515e2004403e89c680f303a403c40f381e603aa03cc0f717ca01e47b140f38e7600cc06a853f0182010c018802914760c8c0c181c122d61abc53880e997ca210c57140d580660524074854b005228ec5d984f300861b5468b80d50fce0d841ae80f301e22efc3368201020639bc0f08e6306e22bc4246848504862c12079c7310a8614ec84c857681ab00cc0148a3b176613cc07980d501d503ce0148bb301d2152c09e40e9806600a451d8bb309e603a429d81bd01e6035409a813d808600a45788043040200cc0148a3b09e604f418486ae827b010c0a483611b5e2eb40f089c6826b0524021802914761f9c1b08e6f05622bc2079c0e90a7600cc0de8719005228ec5d984f3008603ac07980f10cda08042db815101f3281c0f8893881e700cc0a48a3b09e60d744398f01156503a6019802914762ecc27980f2808700a451d80331b9a010c5d984f301d203ce6ab8eb681d3171c021cdcd0ce20c84019873b0a7e0a5406080e8805300cc39d80290a7e03040218dcd027203a607484a3006a03e400090a081d3052439d92110b3616442af8353090a021a021c73b006600a429f80c10062010c07480f30a4a24dc46184a30a8e070c085813509c643bc00983a30ee904d6075840b129a186419f40f381e603a4021802900621cec019853f018203ac09a8309129904d600d8637067d042e0f981b1033e1e4c70b40f381d200a429f873b179203cc908859b091242840e190710dbd03ce0a4803301d2010c01480310e7614fc06086d50f0e4204373888500020e2c38382cb0c3234d40818121033e0b6c3d8880501e624e42f58a6a81e70b6c3d78833024228ac32d883d14dd03a601486d5030627a40748dbf000236d448b845312a903a639d8033005214fc06080310086060c0e0895b13d21b5422680e90dce1c1c30c8035122e114c4aa83990d5e2a4c720806d14560b142168a4281d300cc39d86270c8642a400c87830cf61eaa021c73b006600a429f80c10daa00bc234866d157600d448b804281831e7c2a5859480870524014803101d619b439d853f08d200cc0178abb0daa00d41b1815301e604d2018c53f00661cec36a8201102600bc234866d02022aec01a8917006100d668b8cf309b2343a018c1491a6e040401885d50a7e19b422284690e7600bc55d85190daa29c496c835d0a9a166c3f38131024203042ef4031829211a4336853f0e7600bc55d85190daa1c1c35b83bd122e0d8c0ed40298e7600a401880350216080201ac73b006215a4014803501d2010c0a4858d06a200cc09e918f2226086c7e58fbd05ce3d920a8c8731e65)) (q (ReplayFast.packedGroup 6 0x20bc3ff8a73152607cc26f83ea803f002c014803302921cec38386bb00f2027405985f3117e0d6c00f80c10faa496c23d847d0812182c2a98103151a03cc75c8eb70086186c253887281831cec0a480330052002c03c809d016617cc45f835b003e0d8432287070db2102c1ca840d07760dfc500898f1766040c06340b3825e0ec425583e7185e18ac60a902e813b163426d800d042e239c205812f027d01e639d800b005202cc03c800d042e239c2054079806600a400580b300f2030407488bf013a435c409893d020203e42ac87d5043e03cc07740f9917e435c2058aef14e6139c09f40c1a3660302074c0790166002c01981491766320c0ef84f5013a0d9c18d81cd002a007c075810280f302cc39d87070d721adc005802900660c8433788df1c0e176428c801f00f203a42ac87d50b862a34079c4e714e503be5fe8e0a81d319bc39d87070d6e381c35c88df0a3202cc190801f00f21f3451d86d9001600a4019840b0776031c53984e713da3aba063cc8315162a2425c82cd0e2614042d1862306c9007e00580290e76444c00f80a10183496c63140798066002c21f807901d614f42aa8eb91d6e188c61140b38e761c1c35c800b005212ac1d081210166146404e866f0bb242942a9810100f102ce0a48029001612ac1d081210e7635948528c570aa6040410a8102813b1464409810122a201e60a487e706c2385201ec02f079e29a201ac52115b5003603c86e70c0e1c1a005c00d00521cec0058541038227a455c8035013a255201ac00d0016150439d81c1157200cc060832313d2256c01486d51b6a36fc01a891707d212bc171822306dd002e00680290016444c3cf854b011a028425785928017003401480330e76002c373802f0e0e0ec430c8031007a006c17d84f7098100f60198029001a002c39d802f0dce1c1c30c803101d600f4617811b18422db201ec0b3006500c61d880eb1476048461c8031007a13a47a489bf17c100f652c837914d500c651d893903e626141bc8a5880170034014803300622f241e884fd21b20f3c3c38091002601fc01e800b0242083c5e1400b81d62f94005403d81d628d401e8049010500c6075800d005200cc0188a35007a020c059c4f70b6d020e5ba8da5181d012627b8dea807b28d451d812114c229b4166839709d23fda018c00d005200cc0188049024200f41e08c57042a083c7274049806605240068031006a03ac36a87e706c20d742c78049021214640ed4049829203ac00680310fce070c0148103234e085a01ec00d0052048410785df1122085a018c14901d600340148033006200f4592812100361f9c1b0835d01660a2c041403d81d6315c8e78215016a006450281da80630524075800d005200cc39d8031214a315c10a803d02420e841e0854f140a3524586836107d236dc0778592807b052401487e702060d845028e14806300f402480eb006614640184049829203ac01e800d00662c94081801b03c21634233860f15c6369458740318062384201ec00d164a0482018ca35041e03dc7b78f6b1ed23b4c0b08f6c801b00c42a080eb0a721494014800d007a01242a5857515ea1f9c1ca86190c7e031c6d484050c1603a4077c19b026503a66db8a1a818f28ec57a80eb09c643bc2448d93002601fc19f8b09051e375a024c03d001a00c429c85410e6a1c9439885250ac200a401981490b261284254804906a24454635801901de22fa024c0eb00521cec1a0836f0b1a41b402480ef07a6145407d8025002621cc080807f1bc237b43f38db3052605fc23c88d5084d012639d836f20da1634075802900660124074921b081221cc021860b0201012639d836f20da05242c680eb0df60ffc439873b06de00a401986d51bc237b40c68043032e118c889851b1b6e107c8c78db313c609045ff8dd5009211d41ac40439c4a137426a8f10807b003401885390a821c9429281490daa161c01e82150f2201e40f288c908161bec365403d82920d840758873039500360a480310a8203ac29280290a3200341b08587007a21cc4fb403d81d618fc3d08afb080a2bbc43982fe801b1cec0a48033005200c40218735001a00f41b740438a4a15d41ca863f0f422bec1708404807b14e420a82c9055607b42a080eb0e6a1c9439885250daa164c24884a1165241b401e87a10b0617cc0808d530c321bec3f385b314762a64165833f05be1ebc419875319e2306c349403d8b26149428c81ed01d618fc38386bd0d720c441f885d9072600f40cb8101018e03a402180f310e603ac1be40f3946a2b2455684ed114503a60758f09146a37b2063c0eb1476290c69987a91022031c7848a6114da2a542918a80818f04040cb8b6b1532010c327818e8087031c26a8748807b03ac3f38a3b1486275454c400d8292149428c81ed0062150407587350e4a1cc42b0802900660d041938351222a00343f38a3b007a164c25084a9026208346d88a431a66216c16787a911661eec18082290502216410090d70c7e0f4c53b821f156211444448475084d00f629c85250aea06841ca855f0c7e12243d0822a8063149401480330e761b5406080310b362ae42ca8d95095203cc07c803d03da08042c192730642381c378826b06de068410691ab110200fc8a885f3026e21cc3f384b71476290c167861902862a4a01ec0f90086) (ReplayFast.packedGroup 6 0x3e5c132825b18f2310c7cc8fa50d0a3e6c3808fa280f30cd45f5853280eb015c02d805513c2274c8fd91e719c501be03d805700b601644f7899d00de27844fe86630d2d01be4ce812b006b27f402d805523f61fbc41c87bb0cc6015c02c8655123625a2019c033006a0c9403740399abe374c19c403580b6015402c871b0e321d0c01c8d25006a34a201cc7430ade1c6438d807b225a00e40bd823f010e028c21140398e86082402d80591a72361443d8cbb1b1100ce39c805b00aa01640198743225e34946c2912d1a4e32ec48c403380622564037831f00720c7c0194039807224c4483892b0e2e1b44024c05500b2106c332905480730124070803912d1012602a8059114e225c450803d8ec21f043d2841a8067015c02c890f0e8e2572018c031140600cc191805b00b201bc38d87190e8633f468880359ba60ba2019c031140600d44ac809d0066002c28784e50e7a00f4190807500f2012201ec05700aa236c44b803d122902763be874280f31b5412988c500f2224c73588c080f3015c02a80e124060cf447b88070f1a47ba03ac53f0271012602b805511d222b44c9803d985647ba01ac05700aa24ec01e88b48067015c02a8033127622d401a803d8e0623b201ac241009100ce4ac800b09ca00d412080330092224a019c00b09ca00d402a805901c20954019803c80930c8c024806f84a6154201ec00b09ca0384901850f0daa1cf419e92830079012602c864b0e8500f64de89c911e6264c3368d60806b00d43c490b3100200f4071881e807b28ec0338940806b015c02a91ef208e0532018c03113de00d446989ef006200d44ee89531366038427f9202806b00d401e88b5007a016c07289a08087144c005403d807a28ec02d80e5128100f602d805723b2206c3e288170fe22054400800b09ca480c39d86d500aa07d407187611142224c63391fb115900d601a89bc80731efc3b040359182251c6d289a48067201c3d982388063280c01888c700621cec36a803304a635844494033947622d402b805501c647bc3c48801245a22ea018c73b0daa00c41298d610066241402b80550352037c0a38789100248b40a789408067015c02a8bb30e0623ea018cc830e761b5402a893b04a6053c6b088ec805f1b4c71b402980f631743c7401f817a12ac3388c5c80330af4520400d85ee002e00c873b0dce1c1c00f85fb0c0e0524300800d0052002c2b484ab005e0ec409786d51a2e2c940908c2f04761f9c757836101ce272c1ce8c08803f1cec00c85690052002c255812f003e291c757401f80661cec00c802f0062160c0808569003d00c601c800d00660524005873b003215a4097802900ea0d84018880d032e0404889854b02da36dc01280a11d6e108401a40318292002c019801900ea0d441b0873b0ad204bc01c802f00520ec4640800d0dce1c1c30c84ab0682040c0ff8a47006209047058e2b1b9604ec0c483ee8073003439d80190052002c2b484ab005e0ec40a4812f00ea0d4401c81010206010a01cc1490016006403a836100521cec2b484ab005e0ec409786d5001e25d491a8d610aaa3adc6ab8c2915be07cc4a7400d80161cec00c8569025e00bc01489f301d6345c2f7800d02be05ac8c9803901e2008c91a8bb1175900360a4873b003200bc2f78569227a00a400584ab076204bc0068075007a0d44021c1211d16382c1738bc2801b1cec00c802f0bde15a4005812f1a2e00a425583b10dce1c1c36a81e1001a17ec59280cb185e39040768dc7002209d415d8416807b1cec00c8569006644f400fc00b025e09ea00cc00b005200cc39d801f003218fc09784ab008601bc641803d0242291c03c8a88807b19dc07087fd0f6a00f461286e5059a2a0a01ec0491b6a0ecc01e406f8e7600cc014800b003e006431f8043025e12ac0378121148e2a5c03cc20f07823f9c006903680df0b3437284ab01ee13ec037820f05de1edc3dc84b5107e28dc608406f83ce303c7c380e1227a3d42021c12f09562ecc4138eae8033052400f86fb0c32002c01480330daa00640218079147610fc68b809d00de2ed40598b7e813b28ec5c780b316f501be03c8bbb006601e451d800b087e00a400f86190b3e01bc5c2407980f227045498079029200cc014800b003e186402180190df61b5421f8d17013a30f4059c0f7041e125c7c380d31fcd027601984f517c600cc00586770ffe209440187530052007c30c8043087e1cec0e680fd18be03640e38adc80f3335401980290016007c30c8043003201e45368a3109ce3aba03cc0330052002c00f86190086006421f8079187e125c757407981c21b72021cbb31906050425c80431982315454481f301c2133a021c1410dc2010c5438677059a03dc1078cbc8087156c75a4019803e190c30c800b005200cc1ff88e7042e2fac88980191766320c0a084b9008610fc5438a5d15121b94166820f03e637141ce8d768087010c33b8803106643446608c5503e60e740da4043950e29742cc8a88803300cc014800b17d6444c00c858322a2010c25887e714e61f540c240438066010c27980f2808711fc019802900162fac889801f0c860fe42e14019806600a40058beb2226239c10b801f0c860fe400c925b08fe010c21f85c28087002c01488e7006630e451d8217003e190c1fc84910c3200641558695109e)))) (q (q (q (ReplayFast.packedGroup 6 0x1be1ea8573020a01bc54e81d70dfa2f248508489071236d40e381bf036a076c43941bf9a26347c1f28d06820b0f540828025037d01be38283d503be01bc85490a10c72221444c8ddf0f4228ec49c81f31c69077e37c87050ae60f5439c806f1792428424483891a0606ec4da81db863e0e7c6da852702e10736464818483970c9448e41c79bde0bcc6f441c38a1e006c00981bfa14201ba099c713026503964b580e4837b25ac1de403f92d600fa0ddc96b117103d64b580f4836b25ac35a401792d6005a0d8c96b1ac106be4b585b2800725ac00141a792d60d320c9c96b122d01b64b5806c832325ac633418f92d625220c6c96b16a906264b58236830b25ac481418392d6279a0bdc96b035d05a64b58822819725ac065416792d621a20b0c96b06c5057e4b5894282a725ac39b415192d61b2a0a7c6e510c105361e5847d24fd052e29d80588293266400d414792d6245c0e08028806325ac2a081c10e7a0c84338812f0062279c03d88a919a6273c2b7820513b105161788dfe82870f2400d41418c42006a09fc7051a3d04f6315822681b3441406c4137892a006a09ac39b003504ce32c80e682631394073412f92d60d7a095c66f0016342c1198562824b320c47c8bb282430f8c00d411d85ee226204cc67519b1020e60d8cd0809b4544026405b8a82016a00dc0990106006c0928331185e04745bc409996f230d432c809904fa0ee2079c20f11b21c1479d405b8e3603ca00dcb790036016c08e8c2f0e661ca4391873118322c0c32b8099023d016e39887330e460474617872918322c640f787310e661c8c08e8c2f0e52306458c82b30cda302461a86d301321bcc335876b179e2afc859805b06f6031609580588037006c337812f185d006e00d80c5025e30bc58b8e33059a483461887a90f6a04840928c1f04e603dc3728d6909f104be08e80c5977e006e00d80c50c56324c5bc40c580360bf439987310e521c8c6178c19025d006e098801b0c46020e60f80830241006e0988619024a1ccc39887290e46195c3158c2f183219b42d4801b0266070413982511762315c062413381320054099401b8cae049400584e50132307c00d82f9253e2db2099cb5b023e2bca098c1310e661ca43918731183204945bc8b191c6607bc619863904e63912098cc2f13522de2097cc3516f22f3c4298b18824f209c5d9412582aa30da002c0050e7a1a3424f889b059201e208dc323016104661608fc282172f9c10341099ada1c740fd406f80de075a029c32d00a62d0c7794103864635f434e40fd853635e2045c08b057903e668190fd07e9033e0b480ce81e70c7c6b7407583ee01d2077c6390dce1442074c5490b01039e84486ab0f91001629f8005054103960e08323122e05c42b78210803f007c14340d9803e45ba069c01f0ecd031e5e6836681830ac415b8b0a806b198c3698497006902f628c846080b70b34159834522c6016a059c2130432078c172409d85460a5c1b4408ba4e6110a03cc66f000a1fca03bce030e520a7203ac6690b8101be38283c880b72e2c8224059975632645428da518f5015e07082dc80ab1a8435281f30c05014e1968245048e3f0a024ce83119e0594190873b0bba392c02485e91d090126190873b119e06446559263152d01062ee8acc807b1c5c65840398646027c1998125062e05c40b982f51f72273201ac7ad154241dc42782210d2100ce0e085410e7a1a7409687f8806301ec4aa402d8da21c7a014c73308ae21c46dc8176803f055401480311262007c485805504ad00a600f8029120e00a401a801f00ae015444b81a701ba05143c587cf20cd00a601481ef12b100a64ac86d30566015402c824f0d4a012200fc029003e015c02d805513c224144db91d910361e34016402992b200d40188979006600a44f74033a3be1e2485991f7136d00a60198969063a280c00f809d005100d600f89048067007c38b803311c21b4c3b087c50e3e007c32c88fe8067015c02a89b700f21f0c3c5802da3de2562014c53904a635ba00fca03006200cc00f8015003e015402c8979124a25a401e8958803f016c00f805500de00d4014802d1dfd007e00f805500de01640148ef1006a00b200fc01f006a00e4014803500de015c02a8edf005b274c4f7854913c100a601a8554803f00d40378075011600a4252801e80530c940458543014204946278174803f01bc01a8075064a022c2a1805700aa007c76f88a902ea427c76c917d1da213744e9401f80ea007c186918711dd007e5ab812700de00d403a808b0012150c5b8801f011e09b408c834f040a1574014401f824e01bc01a8075064a1b546338b71003e1e3c4868077008200b200fc053024e248c38d808b0a861b5463380550876007c477830f18760e3437386f504322ac2045c00900a6016c02a8059095a3bb44f18393046204942e289fd131a27d432c92150b4218a4912407580ea00d603783250a7a00d409581730ebe014c09589e3017a014c045812b13c6094c6da86f1016502f629e8325025605cc5b8841906e202ce29e8325025605cc04584130a624544364827f099626e201ac0350012016c02c89f5110e27f201ac9ef006a267203cc76112b101be03d806f00eb27bc03a899c80df01bc03d853d13de01e403d80b3092e2672059c3250daa015c02d80591f42) (ReplayFast.packedGroup 6 0x2eec3118bfb09e606b483387cb00ae322a07dc06f0c3200c43158bdf012613945dc862b17f206b483387cb00ae321a03dc06f0c322ecc311862b0062320c070807b17be139404980d78266330a049c06f0dce1c243948bdf0b52342c1f98613017633b203dcc8301c232ac21f8133199101e603786e70c72380c49f83c480e315b45464063826e238a02fc05f00c501be03d871300e201e4037809281ab035c081408f8646031c0a940898cde1b1406a857b07050046048808f01120c8c008815a81d31bb4714816f1c4d03960a684aa8173233465540959d0605cc73e408b9cee05f473c408381f21bc402c40818ff6063203cc65900f501be4eb808280c7018c07c4061a1ae01ba01dc4bf01d100460db823c801b039c351888c8007000c43940078116002c6818031027d000e06d873d0a8225540e08323125a00140b880030b2e02dc05c80070e4644bc69390d5010e003c04081eb0532039444f400781b6000c002873d0382150419189550b2e02dc4ad8193030e114c04088570022001c0158705156a2ec445f400781b62554002806500f2095c038400381b607042a0832302e2255439e8003011e024405a82a71015000e06d81c10a820c8c0b880070006065c08e809280070c8c0e089550a821cf40018d03030d000e0158541001a070449684c7000a255439e83510e0a1bf42178193007622fc63581850546000c36281bb19d900ee100803b0cda0202003c0db001a07042a0832302e2066c002892d0e7a2e7c1b7819723660b0c57282970536064c40e87050dfa00ac27581b1021e001c04a80fb038a018401881c2838b173c10041c38e0a15e4722819f0afe17340e140fb8056064c32b80db000a24b40e0815105b200440ee86eb0e9a03ec0308031135a01ac51d819f148604d422441b18336043c062400d801a1d8a0c3c37302a602d41378186831f343c0b98d12809f145c0278708831b0f5424d418187aa0f0a0bfc3d5078d006e1f6801a82fb0f5c00d417387be006a0b7c3dd0035057e1f2801a82b30f6c00d41558932006a0a3c3d9003504b61e0801a825313bc00d41278a3a1512087c51d0abd040e28e84c481ff147421240fd8a3a0ce202cc53100b103e629a805881db107402c40d98a56016206ac4c300b1031e29e8058817f1c6402c40b3854602ca01cc1b700710086010810e817306640b740038d86000a056c3932125029e314801a813311cc00d40618a2a27ec03081071bee08746fc409582520162049c1551535022e0aa893481070554648407b82aa2efc1668cad191a1fdc54d407982aa2d62038c155178101be33683a7065501ae04c808280bb078410a8c6b10c901362968c8e809706c402c403f8a5e016201bc00b00361cc439181c1125a051c5cf809b012601bc14c81ea806746cc88e8ba8806318dc00d401980321c8c191803104ee45348868cfe806300641918033228600c2019c2bb0032001403d825b19fa450c0458d1919f21c6467b803302b208246758cf3020e1852019ccf71a32074438c80590e3633d4893851f08461104223919d084a44442328d132316341c69083750096159c01b828d01720d9a018c7250e461c6c4ec856f02e5006668183230032021c018872506460d84134826702e500c638c8cff00620b542118d13090e1a1c69040318e4a1c6438d807b11de374c026401980321c9438c871b000a0904191835302060d4486d81d5015a01c412f8cff19f633f43a2910700ba34640e982af0e32443c63b84650c320a241df8c291926355a00cc1ed00120064018808706a60d4486d80ad19fe1d140b2863b18ed00c638c82d51d3a476c203863f05ed006638d80050956344c09380c707ea1c6402c872106460c9c1a9835110b602b405f8cff0e8a03f402e919d20d500162a08019054219bc0048031031e24b439e868d006600146818351085d00c639e80190d1a1504150866f005600c45638155184e01e2018c0190a820a840e081cb04d200fa00cc019006200ac15f403f8136226c0e0873d064633dc0be87d719fe01c43a280fd00ba44a421a4031803200ac01882bb007e1adc35f864100d6022c21a8cdf07ee44a4306408b8e3210cc69d406b838236544ad403f803215040af826f04d600ac018803f12aa267c2a98e3503b639da01fc01905ee00ae287800a803300c42a0832300320254015826f01f203c2015c3230a82070439e8095007e0064015800b0e0a01ac67f8d1f044233e2035c89b012a002c0e085410646006c01883b100de1cf401f801900561bf43828071031a447421b88bf039a2ec2015c5410136340c137815e80331cf40e0832312aa267c0768011176200c42a0832312aa36d404a800b1b7e24b439e81c102e604b44cf80ff1112006c1d8806f1d5a15e401f8169048200ac04d8e351b8600640e28e231d023a14725825d014e11940c08291039e39742828e7a805700c42a0832312aa36d404a800b1b7e24b439e81c102e604b44cf80ff1112006c1d8806f01da00ac01f824102761c1423988bf01aa022c34f8351014e119452b8a4f00d60a4c0bf80d8812b00c40aa83b1070a191c04a8e9883b7055466d81f312e1075e274801a838f037c03384ed0fa506fe7778058820b17ec302815080df1ce40378919020a1c140dac0eb10e6377a082c73900de24640758873038d)) (q (ReplayFast.packedGroup 6 0xde037801b001613940438a19190500a600d854909ea320a00cd02320421a0c812401780de0c8c00881c10e7600a4472800b002e100c02488bd0032055c508897d006500a6037800b002e100c008801902ae22f435d81b70382462400083f718b60c8c39d80f502ca00fc2ee8e81062a02e200cc06f0032150c191801103821cec472847b018e06dc8c48dfc803301bc0058017080622f400881c118b60c8c39d8a1100322394023809708a605d43ae810b00810066037800b002e100c45e86bb002206dc0e0918900b20c8c39d8a110d7a1e7c1fb8c5b014612040148313003205d43ae8213062a02e45b7402980de002c00b840318b600440db835701660d2200cc06f06461cec88e836b04de00ca00bc06f00220704021401180de005c0058011000a144a008c06f002e004400c83b106461cec1b98ab523660db4871800b0286144c8488db523850066037873b06460db41b98011002e438c00c90a513f2470c00a8cce803301bc499806f06461cec1b991b30022005c55a8110802f01bc00b8029064600ac008873b06da0dcc14c918f23660b0c05a869d02da031c6da918d099a37f200bc06f00520c8c39d8019002e061c34e401780de031c191873b06e6012431f800b0df200640148c5b00560db400d803702da09a40228899033a005a022c165057201c47e4902503e601aa01bc06f0056031c15c800b06461cec024840308020fec120836d027645ec0b5804500de00ac15c800b080218fc1a080611d0239dc2b380af036611ac6418cc70f2e0e74040402980de316c191873b06da002c014871b018a0c2c186803700921be431f804b02ba1e8406a81ae809701bc005803706461cec1b9804908060fec1b681991f220af40158029018a0ae438d8c5b0022061c0b28177091e36d407f403780de00a40158014805301bc39d832306da45fc1b9401180de1cec191836d06e60a64193801b0a86011c01b802b03220cbc0258117033212748d982c315ca004403980f101b60324014830301fa116c1b380d90569012e03783230e760db41b98299008e2e2201bc06f006e010a016c06f0e76012a00dc01b005a2e12030c6190806034a016c0ab00de2e543688bbf0cba1c4c5d18061147600ac5d9800b09ca125c9408af1196a0be401685891566036c3e281a5064600540638171060a2d8a055c06f172a02ac5df8ba300c228ec0158bb30016139439d849725022ee405f866f020e023c55940ab972a2efc0378ba3001613941ce84b90cba1c4c7c740678b46014633a805080c301bc005851300060184075806701371c14010406780de0184075800b0a26000c6ef406180de28ec005851300361cec191800503821504030809b173e340c6b78ab512320684033814313f2040a033c489214244646da889880c300c4037800b0a26150419181230e0a07040028a3b00361cec4fd8db50eba0ecc42a8dbf176204fc55a88be803701bc005873b00360c8c2a1804700c228ec28980370e0a000409180b1040200c472281a301ee383a01bc06f0646340c01b829480c301bc00d8bbf008e025c0338aed0b42018457384b90e7600ac0c88ae11692191438986e505a2416a033c06f0036025c5dc806f0056018451d873b0036064404b8047177e150c19181f901562d8431e820103e218ac09180f71ecd0186037801b0e7600ac0c88097008e2efc5cd8b5d01562ba2023c06f0e7600640c1401b80de002c023801b147603ac03380610c7e1ef428c8bbf023a2e1c5548cab01be04de31180f2823b01bc51d802b176604745538b8f0352188c07b820f1f521e7c7b8411d956601bc3898a3b0016139432c876e80c301bc51d802b00c22eca033c06f003628ec0158bb3008e3544030cb9b171a041c555401b80de006c0238067177219b414e80611c71019e00d80471772158c037401b972a2e8c0188bbb00de002c289853f000603ac51d8047025a006c0338aab0cda2aec6f2401b80de04b437080030016139439d88030ffa201c3ef88090ef6006c1388c530229011e0378a3b01d6002c2728661172a011c55980df1a5e1dbc5d141078352071a023ca3b1566037c02340d380de39f43828eb2810f0ddc5d9404780de03ac00587050c5637ba003c06f0002002c0d381611c0e001c2894021806237ba003c873004203ac4fb8ddd000e37bc1108dd6800f1464100881303b20eb444e4001800203ac4398cea800301bc39280010e4e1adc45e8123017e002c28782b90e76347c68c8cf300e2001c67b810719d636d402380872216449a023c0bf0e4e1c9439191b901fe028423d8483232a05a2003c06f017e002c28782b91a32062c023835306c234140438cff050a103c884911108ea137406987db030205fc1ba85e70f8e121c6904001817e347c00380190002047468781591a0e1a6c2dc8da30b69001e075800719d5000603786b7117a054c1dd8001003204dc888847d081e1f1c87e882a82a701bc1dd80bf00161cbc8888d19081e147c043862f21fa0064415414d812a436473c413f827e3acc74981591d3d04fe09f815f02e63a3a09fce9902fa3a9209bcd1f1a0e057c689411d831e347a088c3d10285040e0bb8029111503ee03786e501ee0b3400584e50e76038425a87770f6e04448ee82ec819b02fc32b808e80af038402b80cc80f7188c03d80fb1956) (ReplayFast.packedGroup 6 0x1c002873b064602c44b187ad03da00d44d6845f1669001e03780030016144c0378019002e006c00f802101ba2b0400180050cda001c0a582cd1906004400587050da61a3c0158036804301bc00d82cd00320044075801f000a005c0018c8300161c143698021158219b4003814b00521a3c561802b8b3a10c2010c06f003e005c0018c830016006c27281a912be1ec43bc81148033198c00d801900421c4c021929e8043007c00b80031906006c59980691595006621480050cde00cc010806f00060c8400580110e0a000439d80051832049c337803301d6005c00d8a17135e32240448018804301bc00b80031906125c331801f0036002c2728713005e019c5644005800a006c01081f30c5600ac00d8873049100ae0378661002e000c39d81911a9a0652010c017190d001600b8c45000a005c63a4005802e321c00b80031906125c002801f802e29ca002c0f700de18ac00d81f30022002c38280050b060404707400580de000c008800b0e0a3f4c7b38beb2225000e00b8a7300de00ac001800b00221c1400f800501d6008200fc06f000600ac018800b002e006c27282cd12a20e043d88b2d0ef2044a003c06f001600443828006803301bc00580110e0a000437e85e30c4605ec07940178036006438a8717003e038401680db14860c8c06380c5002e05d40328257145500b600d8019003e1c4c50b401f80de1a94351801b1a96002a00cc06f0022002c382801b0072000c07180e1003200fc190801f0cde00cc05e802d024a28345868a15092e188c7f484ab07fa1764557859d00a100b601f801f0cde006401c801b01c2036c0168045008e0e4c6a18040808f01bc337803314c21b8c00d82cd0976002c272885d0b46298a022c06f007e007c337802d003600e407080db0016139433180ad008301bc337800b00221c143ec8321003617842ec81ed03fa1b1c2d587ad148621242bf857d06a60b5a00fc04100de006400d803901c2000c071800b09ca0d040928a0d111e24e41ce862b09a22094427801e8083006400d803901c230e40208a92802f01bc00580110e0a000439d808f0e620c8400880c5002e05c40ba86c904ca2652020c06f007e006400d803901c2000c00584e503e618ac3d68a43008229743b48017096e187c545404180de006c01c80e103e61eb4521862b007e0c8400c80db00161394532839d0ed2125c06280c7247e10e201fc01b007203840018043003628ac5688015148500660378011003600e4070800b0e0a000439d803f0082006408d8043803608bc503401980de000c00d873b033e1eb452181910031010603780390022006c07080e300161c1400080470272052c25d801900de006c02382cd0da604ac5578b0d142a188c3718cb2807f006c07086650cb200fc0238a16807f01bc00580110e0a000439d8a07023631fa01cc039007e010403786570016004438280010036139439d8471011e2c9c0a58006808301bc33186590cae002c00887050002006c2728e0708e2052c531806f0022002c38280010cae381c272801b0cb2198c23880c701d6052c6d289450fb200cc10a813718c100fe037801100161c140008657032603ac0158020807301bc0058131003500ce037826300de0934005402980de004404d800a802f01bc063805f0e76011c0628039053e124c07c808301da0292008c029002200cc51a800311b200a40088085002d00f610b88d8806f006c53380dd158500a60148033802203ac6ef402980de24cc008801b1272015403789330022006c00cccb11271005e04e8216802301bc00881c10016144c019806f00520064008879f18b61cec0e081910e36005c0d283230036002c2728c751956313453f80e1092e1d2c4338f431052367c7bd8ca902c602a460c9068806701bc0148c5b0e7600440e080190322069400584e5006629cc4f68a65152e15c4634882515261ffc31f90b9117a0e4c35c850b12f900ce0378029003200443cf873b0382064400b8323003603ec07b8895188900a600881c10646006c6418ca301f62a3200cc01b003200f400c8029006e2f5200cc06f003200440e08033007e331a019c06f00520064019803f92660592014c06f002207040d2801b0da6002c2728028803301bc00881c1034a006c369800b09ca0064014ca43151a1c5c1568a65008e47a408f8a2a803301bc00d82cd0032186400881c1034a1b4c00584e5005200fc38b8037190601d41568b35008e311201fc01b17aa1fdc5ed403780360384124402980de00440e081a50036002c272802900ae320a014c06f00320c8c39d8029006701bc00d873b1302321c06180cd13ad00a631f8d03016201bc00b80110382069400d800b09ca39f402b8c83092e179200cc06f00020c8c00d8049003231d4014865701e2150c5934029859a29fc5ed80e1153d006603780190416012400d86d300523534539846f0fc61edc166814e805301bc024801b0da612e40148033059e13d45a8845d153100ce1918033003500a603788cf0646006c014803381f6290a014c01b09ea2a5a00cc06f0092000400b801100161cec014808f006e00640198764806f01bc0638011117a1e7c35d88cf002e151c01f84e3062a32ac54b83af01ee3dec3418f808053005c00881c105720064038802923460d9a014c01b059e00a401b88af18e9))) (q (q (ReplayFast.packedGroup 6 0x4c05d80a30011001e00d800b0a32000488a91130202027c04680a10cfe0f4400e80068037000400d80852225006e03b801f0001002e000800b008204048898023013e463c5a4807504260d2a005c0010016006c01680290056080400fc4f10d01006e0018001001600fc4068101222a1e7c889802501a2028467090910f8e050c0a885c900de01c463f81ad168d002e0058b49164e000488980a1013e040401280231aa2084c1e9867f062a23c200cc0951cf10056662898309650036641800d010e2a32006cbb30006139406b800d1346039c2dd8da08013474c02a4001800600240008512802701dc116807880030024009802d01263a0c000862b1525004e00481b5002a328c009810d1765005600d8015006e00bc01882cd0dca03dc25a87b705de083c00c401b836a004c00d8bbb174623643d3805d16c5006e0d6801b19563694645401b859a06d4371820f11b20bac02e8329230a37fa009ca9711b231ac02e80268017144c0014009836a000c0228041003e016c004800b009e006c02e80890691002e02d8003008a01042e883b1025e01b402f808f1ccd002600f805b0006011402080091cfa050c0058bc9006600d484883d10026027402786070f421a0402f92350856317c0018045029239da01ac003008a050c73e80a30916013441d4033863e15040208919037e05c4244819b021d002600f831f00b6000c2a080450af2162c0448033001239d4034803500ae2e5c3ae8855124d00d603480030b160c7c02d8541008a05dc05b89908067420423e80131b6a05e40bb4009800601140048dff1d02399c73c834309ba0052013c0631ce9007e01a8e7500ce018c07b80a68037000c0228041009e0532005c0031a0601140208db50016022c1e790910072013c30380a3012200cc2fc807b0d01002e001875d008a01044fc83b5001606f403a82151599001e73a828300c9000e73f8003000e026c00d80490b1a392c1078ccb1956139c684401b800600a430c800701361634725820f19aa33744d48bba800739fc003801b000601042c68e4b003e39f4025809700560a640978d09015639d200fc0030092006c05a40038006007c003401b800e00e400d80410006007e04081551cf9001e0038039008e00b400d80410105001e0038019056e399a003c03d0146009c021801f0e521ae400385d90bb6364c28c81650629001e01380430e5a1ca400380bd11b1009e46c803d05460a940518215004e01847ff806b0c860f340598ffa80d73fe47fe821503c6009c10c8029000e34ac1e984f11a2a019a030c03d0546028c10a80270f8e078c28c8219013234ac4c4846700c200a4278803d05460a9473f8e851cea37fc0358067015e134c08440618146190c04185ad093e39fc03089571cf9001e1008309000d026e01680468107020c73f80ad1956059443f86751d09020e01c801b0e561ca402380830bfe039441d8e7c810700e400d872d0e52020c73f80b112de02a473e8ce1231212ac227827f1cf23a0473384d5013502ce014812d016502d605c80b5037239e205cce7f024239da05ac16f1cfd02ce33a8cae816339e40a38e7680c304840b78e771afe39e2029c0b100a601847fc40b180a601844c3900e815f325c01740ad83ae04a464140ab83ae019a008c6d10da60042054c16f1cf101be30c806e80f7032c8a84001800201ea037c0e900dd029e0008144814b0004067405b80b601ba04ec06f000203ba03bc07700dd026e0008a0a81330004060409780020ea2047c001160d02260008c04810b00048ac40839c8601ba040c00119dd01d6701806e80e700042704071800232da034c00118a1019e0008a2e80cb0004591406380022c7a030c0011601017e00081c880af00041aa40559a1a01ba028cd0b00dd01360009154809700048b640498e1e01ba023cbdf00dd0116287806e808741cc03740418e7201ba01fc6f900dd00ee37b806e80731b9c037403780022fc201ac001066d00ce00082c680630004522402f80022da2016c63d00dd00ae00082c0805318fc03740218e1201ba00fc70d00dd006e385806e803300045fd401780020bc200ac00117e500460028aa68017154c1da806f0df21724065400980de13943538098800f0004060811880070004003800b17ee2ecc369800918b200440014009802200245a5811f0cca198c5a5800918b1002e6418bb3198e04d405388f4800f2ecc56d800501c6001c5d28cc7026a268a003c0e3000e268c00a839303da002a00acbaf00231c4c666400b80de1b4c2088ccd19961c4c33a8659026605044d1812120ed001e32c8ccc800b00045ca8bf1000a320c0d5800117e2425c369804c800b2e54037800117e2001464380ef191607a46474005800204f45f840038062198c031400180de002c00887050002001c002873b064602c400b8c4500de002c00887050002001c002873b064602c40018019002a19bc019897b018e007c00b8c83092e00ec0108c70803301bc00580110e0a000400380050e760c8c058801f002e000c641801b1a9a00645e88bd3045e125c57b897b0cde031c019803b00430e3c655401980de006c00b800b00221c140008007000a1cec19180b112c61eb40f68679107e3534117801918822c6c51b845f187d006603780171a9a000c641801b045e002c00887050002) (ReplayFast.packedGroup 3 0x16a4396872b0246152c0cb80590e2a010400384e5002200343f1882500e61244203839321260014567401b80020404012800f0046444c04f800300121cb405280d1222a02843e3880d00760544005872b024616a433e80130e52160c4ec4013804a003c0008023013e029405087c7011a20348c7807d0312080c029400b80020404012800f0046444c04f800300121cb4052803b222a02843e380d1042619fc0b3831500ca39d2004c001222604040108039013e008c10980850691001e00081010046444c04f80070b06021420b8680800f002c00080070052444c3ec809f010a105c1a440078cae001c028800300f2)) (q (ReplayFast.packedGroup 2 0x24394872b0e5a048c005867d16a6006c03f80050c2242448e9886d08b100160008101004a003c0119113013e000c004872d014a034488a80a10f8e203401d8151001616c439581230b5219f400980410e5218240028015003100160058001020203440129115222602843e38003101a002401d81510c12) (q (ReplayFast.packedGroup 1 0x84a001c0012226040488a80050006000440680a101a200943e3803f02a202147108680800b0004080802522260284007808d013e000c2a5880d032e) (ReplayFast.packedGroup 0 0xb8001101a44548898101013e0284011802501a21f1c0028003020a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29372 : (runProg 6 (evenMask 217) (s29372,get4 s29372 0) p29372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h27 h28 h30 h46 h56 h63 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29372 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,Z7708,(R u1 Z5 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4730 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1858,(R Z5653 u106 106),Z1858,Z1858⟩,⟨Z2646,(R (R Z6755 u4 4) u68 68),Z2646,Z2646⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨(R u7 Z1132 7),(R Z4878 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5772 u106 106),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6845 u4 4) u28 28) u68 68),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z4108 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5234 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2256,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2256,Z2256⟩,⟨Z3115,Z7037,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z714 7),(R Z4478 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R (R Z5369 u90 90) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,Z6460,Z2490,Z2490⟩,⟨Z3445,(R Z7255 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3757,(R Z7760 u28 28),(R u65 Z30 65)⟩,⟨(R u20 Z983 20),(R (R Z4774 u76 76) u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1920 u117 117),(R Z5683 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u56 Z2672 56),(R (R Z6782 u4 4) u68 68),(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u71 Z331 71),(R Z3995 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z4929,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,(R Z5800 u107 107),Z2061,Z2061⟩,⟨(R u57 Z2942 57),(R (R Z6865 u4 4) u68 68),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z621,(R Z4240 u117 117),Z621,Z621⟩,⟨(R u126 Z1541 126),Z5261,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2313,(R (R Z6028 u4 4) u68 68),Z2313,Z2313⟩,⟨(R u126 Z3195 126),Z7078,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4555 u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1734,(R (R Z5388 u90 90) u107 107),Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z6563 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,Z7383,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,Z7851,(R u65 Z70 65)⟩,⟨Z1076,(R (R Z4822 u76 76) u117 117),Z1076,Z1076⟩,⟨Z1954,(R (R Z5713 u106 106) u117 117),Z1954,Z1954⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z6802 u4 4) u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4019 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5002 u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2959 121),Z6884,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z657,(R (R Z4279 u90 90) u107 107),Z657,Z657⟩,⟨Z1606,(R Z5288 u117 117),Z1606,Z1606⟩,⟨(R u126 Z2390 126),Z6232,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3318,Z7124,Z3318,Z3318⟩⟩,⟨⟨Z800,(R Z4594 u107 107),Z800,Z800⟩,⟨Z1773,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1773,Z1773⟩,⟨Z2582,(R (R Z6720 u4 4) u68 68),Z2582,Z2582⟩,⟨Z3594,Z7503,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3841,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R Z4854 u76 76),Z1109,Z1109⟩,⟨Z1975,(R Z5743 u117 117),Z1975,Z1975⟩,⟨(R u62 (R u56 Z2783 56) 62),(R (R Z6822 u4 4) u68 68),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z456,(R Z4059 u90 90),Z456,Z456⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5194 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2210,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2210,Z2210⟩,⟨(R u57 Z3032 57),Z6933,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z690,(R Z4386 u107 107),Z690,Z690⟩,⟨Z1649,(R Z5335 u90 90),Z1649,Z1649⟩,⟨Z2454,Z6340,Z2454,Z2454⟩,⟨Z3380,Z7203,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4647 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1826,(R (R Z5565 u63 63) u127 127),Z1826,Z1826⟩,⟨Z2612,(R (R Z6739 u4 4) u68 68),Z2612,Z2612⟩,⟨Z3658,(R Z7596 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7729,(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4737 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1868 u68 68),(R (R Z5662 u63 63) u127 127),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2655,(R (R Z6759 u4 4) u68 68),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),(R Z3911 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z4884 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),(R (R Z5779 u106 106) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u56 Z2894 56),(R (R Z6849 u4 4) u68 68),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z550,(R Z4192 u90 90),Z550,Z550⟩,⟨Z1481,(R Z5243 u117 117),Z1481,Z1481⟩,⟨Z2260,(R (R Z6001 u4 4) u68 68),Z2260,Z2260⟩,⟨Z3119,Z7041,Z3119,Z3119⟩⟩,⟨⟨(R u7 Z722 7),Z4506,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5374 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2497,Z6484,Z2497,Z2497⟩,⟨Z3454,Z7289,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z7808,(R u65 Z34 65)⟩,⟨Z1023,(R (R Z4780 u76 76) u117 117),Z1023,Z1023⟩,⟨Z1924,Z5691,Z1924,Z1924⟩,⟨(R u56 Z2678 56),(R (R Z6788 u4 4) u68 68),(R u56 Z2678 56),(R u56 Z2678 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4002 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R (R Z4943 u90 90) u107 107),Z1177,Z1177⟩,⟨Z2074,(R (R (R Z5806 u63 63) u107 107) u127 127),Z2074,Z2074⟩,⟨(R u57 Z2946 57),(R (R Z6869 u4 4) u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z632,(R Z4258 u90 90),Z632,Z632⟩,⟨(R u27 Z1554 27),Z5266,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2334,Z6080,Z2334,Z2334⟩,⟨(R u126 Z3201 126),Z7084,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z771,(R Z4562 u106 106),Z771,Z771⟩,⟨Z1750,(R Z5395 u90 90),Z1750,Z1750⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,Z7421,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1083,(R (R Z4839 u76 76) u106 106),Z1083,Z1083⟩,⟨Z1960,(R Z5719 u107 107),Z1960,Z1960⟩,⟨Z2722,(R (R Z6807 u4 4) u68 68),Z2722,Z2722⟩⟩,⟨⟨(R u65 Z418 65),(R Z4024 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5016 u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2157 u46 46),(R Z5843 u117 117),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2963 121),Z6894,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4284 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5294 u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2402,Z6245,Z2402,Z2402⟩,⟨Z3322,Z7148,Z3322,Z3322⟩⟩,⟨⟨Z808,(R Z4599 u107 107),Z808,Z808⟩,⟨Z1791,(R Z5517 u117 117),Z1791,Z1791⟩,⟨Z2589,(R (R Z6725 u4 4) u68 68),Z2589,Z2589⟩,⟨Z3614,(R Z7528 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z267,Z3860,Z267,Z267⟩,⟨Z1114,(R (R Z4861 u76 76) u106 106),Z1114,Z1114⟩,⟨(R u7 Z1984 7),(R (R Z5752 u63 63) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2790 62),(R (R Z6832 u4 4) u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4079,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u27 Z1360 27),(R (R Z5199 u90 90) u107 107),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2244,(R (R Z5959 u4 4) u68 68),Z2244,Z2244⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z6949 u28 28),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨Z695,(R (R Z4419 u63 63) u127 127),Z695,Z695⟩,⟨Z1653,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1653,Z1653⟩,⟨Z2472,Z6384,Z2472,Z2472⟩,⟨Z3386,Z7219,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z856 65),(R Z4660 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1835,Z1835⟩,⟨Z2620,(R (R Z6743 u4 4) u68 68),Z2620,Z2620⟩,⟨Z3666,Z7625,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z7740 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4744 u76 76),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1879,(R (R Z5668 u106 106) u117 117),Z1879,Z1879⟩,⟨Z2662,(R (R Z6763 u4 4) u68 68),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z322 71),(R Z3974 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R (R Z4890 u76 76) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R (R (R Z5788 u63 63) u106 106) u127 127),Z2030,Z2030⟩,⟨(R (R u56 Z2902 56) u64 64),(R (R Z6857 u4 4) u68 68),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4216 u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1495,(R Z5249 u107 107),Z1495,Z1495⟩,⟨(R (R Z2289 u106 106) u107 107),(R (R Z6008 u4 4) u68 68),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3124,Z7049,Z3124,Z3124⟩⟩,⟨⟨(R u71 Z736 71),(R Z4518 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1706,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1706,Z1706⟩,⟨Z2501,Z6508,Z2501,Z2501⟩,⟨Z3470,Z7308,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,Z7814,(R u1 Z42 1)⟩,⟨Z1051,(R (R (R Z4790 u76 76) u90 90) u107 107),Z1051,Z1051⟩,⟨Z1937,(R Z5698 u117 117),Z1937,Z1937⟩,⟨(R u20 Z2682 20),(R (R Z6794 u4 4) u68 68),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4009 u76 76) u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4950 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R Z2080 u120 120),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2950 121),(R (R Z6875 u4 4) u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z646,(R Z4263 u90 90),Z646,Z646⟩,⟨Z1581,(R Z5271 u106 106),Z1581,Z1581⟩,⟨Z2344,Z6172,Z2344,Z2344⟩,⟨(R u126 Z3207 126),Z7089,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z780,(R Z4582 u106 106),Z780,Z780⟩,⟨(R Z1759 u106 106),(R Z5401 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3569,(R Z7450 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),(R Z4844 u76 76),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1965,(R (R Z5731 u63 63) u127 127),Z1965,Z1965⟩,⟨Z2741,(R (R Z6813 u4 4) u68 68),Z2741,Z2741⟩⟩,⟨⟨(R u65 Z427 65),(R Z4042 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5021 u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R Z2162 u46 46),(R Z5853 u117 117),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6901,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z679,(R (R Z4300 u90 90) u117 117),Z679,Z679⟩,⟨Z1637,(R Z5303 u117 117),Z1637,Z1637⟩,⟨Z2429,Z6272,Z2429,Z2429⟩,⟨Z3327,Z7163,Z3327,Z3327⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1816 u107 107),(R Z5532 u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2598,(R (R Z6731 u4 4) u68 68),Z2598,Z2598⟩,⟨Z3619,Z7557,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z287,Z3864,Z287,Z287⟩,⟨Z1119,(R (R Z4866 u76 76) u106 106),Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R (R Z5757 u106 106) u107 107) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2818 126),(R (R Z6837 u4 4) u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4086 u107 107),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R Z5207 u63 63) u90 90) u127 127),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2248,(R (R Z5963 u4 4) u68 68),Z2248,Z2248⟩,⟨(R (R Z3094 u28 28) u64 64),Z6979,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z701,Z4438,Z701,Z701⟩,⟨Z1657,(R Z5355 u90 90),Z1657,Z1657⟩,⟨(R (R Z2480 u46 46) u64 64),Z6404,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3424,Z7225,Z3424,Z3424⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z4672 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1845,(R (R (R Z5616 u63 63) u106 106) u127 127),Z1845,Z1845⟩,⟨Z2634,(R (R Z6747 u4 4) u68 68),Z2634,Z2634⟩,⟨Z3675,(R Z7633 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7752 u28 28),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),(R Z4749 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1899,(R Z5673 u107 107),Z1899,Z1899⟩,⟨Z2666,(R (R Z6772 u4 4) u68 68),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z327 71),(R Z3984 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2047 56),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z2936 57),(R (R Z6861 u4 4) u68 68),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z609,Z4224,Z609,Z609⟩,⟨Z1499,(R (R Z5257 u63 63) u127 127),Z1499,Z1499⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6020 u4 4) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7064,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4539 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1724,(R (R Z5383 u90 90) u107 107),Z1724,Z1724⟩,⟨Z2505,Z6519,Z2505,Z2505⟩,⟨Z3509,Z7348,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,Z7830,(R u65 Z66 65)⟩,⟨(R Z1072 u117 117),(R (R Z4797 u76 76) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1950 u46 46),(R (R Z5708 u106 106) u107 107),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2694,(R (R Z6798 u4 4) u68 68),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4014 u76 76) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z4990 u63 63) u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u57 Z2086 57),(R (R Z5831 u63 63) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2955 121),(R (R Z6879 u4 4) u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z651,(R (R Z4274 u90 90) u106 106),Z651,Z651⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5279 u107 107),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u126 Z2377 126),Z6188,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3302 126),Z7103,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z788,(R (R (R Z4588 u63 63) u106 106) u127 127),Z788,Z788⟩,⟨(R Z1764 u106 106),(R (R (R Z5407 u63 63) u90 90) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2570,(R (R Z6716 u4 4) u68 68),Z2570,Z2570⟩,⟨Z3577,Z7465,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z4849 u76 76) u106 106),Z1103,Z1103⟩,⟨Z1971,(R (R Z5737 u63 63) u127 127),Z1971,Z1971⟩,⟨(R u62 (R u56 Z2774 56) 62),(R (R Z6817 u4 4) u68 68),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z436,(R (R (R Z4048 u63 63) u76 76) u127 127),Z436,Z436⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5035 u63 63) u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2198,(R (R (R Z5859 u63 63) u117 117) u127 127),Z2198,Z2198⟩,⟨Z3018,Z6925,Z3018,Z3018⟩⟩,⟨⟨Z683,(R (R (R Z4311 u63 63) u90 90) u127 127),Z683,Z683⟩,⟨Z1642,(R (R Z5312 u63 63) u127 127),Z1642,Z1642⟩,⟨(R (R Z2450 u107 107) u127 127),Z6304,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3373,Z7185,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),Z4624,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R Z5554 u107 107),Z1820,Z1820⟩,⟨Z2607,(R (R Z6735 u4 4) u68 68),Z2607,Z2607⟩,⟨Z3644,Z7587,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z292,Z3874,Z292,Z292⟩,⟨Z1125,(R (R Z4870 u76 76) u107 107),Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R (R Z5764 u106 106) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z6841 u4 4) u28 28) u68 68),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u27 Z512 27),Z4094,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5226 u107 107),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨Z2252,(R (R Z5976 u4 4) u68 68),Z2252,Z2252⟩,⟨Z3105,(R Z6996 u28 28),Z3105,Z3105⟩⟩,⟨⟨Z705,(R (R Z4467 u63 63) u127 127),Z705,Z705⟩,⟨(R u1 Z1666 1),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z6424,Z2485,Z2485⟩,⟨Z3437,(R Z7248 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z883,(R (R Z4707 u63 63) u127 127),Z883,Z883⟩,⟨Z1850,(R (R Z5642 u63 63) u127 127),Z1850,Z1850⟩,⟨Z2642,(R (R Z6751 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3691,(R Z7688 u28 28),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3712,Z7723,(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z4731 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1861,(R Z5654 u107 107),Z1861,Z1861⟩,⟨Z2647,(R (R Z6756 u4 4) u68 68),Z2647,Z2647⟩⟩,⟨⟨Z297,Z3879,Z297,Z297⟩,⟨(R u7 Z1135 7),(R (R Z4879 u76 76) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R (R (R Z5773 u63 63) u106 106) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u56 Z2884 56),(R (R (R Z6846 u4 4) u28 28) u68 68),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4118 u63 63) u127 127),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1470 u30 30),Z5235,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2257,(R (R (R Z5992 u4 4) u28 28) u68 68),Z2257,Z2257⟩,⟨Z3116,Z7038,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z716 7),(R Z4480 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5371 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2491,Z6468,Z2491,Z2491⟩,⟨Z3446,(R Z7256 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7766 u28 28),(R u65 Z31 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4775 u76 76) u107 107),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R Z1921 u117 117),(R (R Z5686 u63 63) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u56 (R u20 Z2673 20) 56),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3996 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z4931,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2067,(R (R (R Z5801 u63 63) u107 107) u127 127),Z2067,Z2067⟩,⟨(R u57 Z2943 57),(R (R Z6866 u4 4) u68 68),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z626,Z4246,Z626,Z626⟩,⟨(R u126 Z1542 126),Z5262,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2316 u46 46),Z6048,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3197 126),Z7079,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z754,(R (R Z4556 u106 106) u107 107),Z754,Z754⟩,⟨Z1739,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1739,Z1739⟩,⟨(R u57 Z2518 57),Z6580,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,Z7390,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,Z7852,(R u65 Z71 65)⟩,⟨Z1077,(R (R (R Z4825 u63 63) u76 76) u127 127),Z1077,Z1077⟩,⟨Z1955,(R Z5715 u106 106),Z1955,Z1955⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z6803 u4 4) u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4020 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5012 u106 106) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2128 121),(R Z5839 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2960 121),Z6887,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z663,(R (R Z4280 u90 90) u107 107),Z663,Z663⟩,⟨Z1614,Z5290,Z1614,Z1614⟩,⟨(R u126 Z2394 126),Z6236,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R Z7132 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z804,(R Z4595 u107 107),Z804,Z804⟩,⟨Z1787,Z5509,Z1787,Z1787⟩,⟨Z2584,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2584,Z2584⟩,⟨Z3595,(R Z7512 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3854,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R (R Z4855 u76 76) u117 117),Z1110,Z1110⟩,⟨Z1976,(R (R Z5746 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u62 (R u56 Z2786 56) 62),(R (R Z6825 u4 4) u68 68),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z459,(R Z4060 u90 90),Z459,Z459⟩,⟨(R u27 Z1353 27),(R Z5196 u90 90),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2212,Z5902,Z2212,Z2212⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z6936 u28 28),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z691,(R Z4388 u107 107),Z691,Z691⟩,⟨Z1650,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1650,Z1650⟩,⟨Z2459,Z6356,Z2459,Z2459⟩,⟨Z3382,Z7204,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4648 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R (R Z5576 u63 63) u127 127),Z1829,Z1829⟩,⟨Z2613,(R (R Z6740 u4 4) u68 68),Z2613,Z2613⟩,⟨Z3661,Z7614,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R Z7734 u28 28),(R u65 Z19 65)⟩,⟨Z917,(R Z4739 u76 76),Z917,Z917⟩,⟨(R Z1869 u68 68),(R (R Z5663 u106 106) u107 107),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2658,(R (R Z6760 u4 4) u68 68),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3931,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R (R Z4885 u76 76) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),(R (R (R Z5782 u63 63) u106 106) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u56 Z2897 56),(R (R Z6852 u4 4) u68 68),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z553,Z4203,Z553,Z553⟩,⟨Z1485,(R (R Z5246 u63 63) u127 127),Z1485,Z1485⟩,⟨Z2261,(R (R Z6002 u4 4) u68 68),Z2261,Z2261⟩,⟨Z3120,Z7042,Z3120,Z3120⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4510 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5375 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6492,Z2498,Z2498⟩,⟨Z3456,Z7294,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z7809,Z35⟩,⟨Z1032,(R (R (R Z4783 u63 63) u76 76) u127 127),Z1032,Z1032⟩,⟨Z1925,(R (R Z5692 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u56 (R u20 Z2679 20) 56),(R (R Z6789 u4 4) u68 68),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4006 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z4946 u90 90),Z1182,Z1182⟩,⟨(R Z2077 u120 120),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z2947 57),(R (R Z6870 u4 4) u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z635,(R Z4259 u90 90),Z635,Z635⟩,⟨(R u27 Z1558 27),(R (R Z5267 u63 63) u127 127),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2336,Z6103,Z2336,Z2336⟩,⟨(R u126 Z3202 126),(R Z7085 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z774,(R Z4564 u106 106),Z774,Z774⟩,⟨Z1751,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1751,Z1751⟩,⟨(R u121 Z2541 121),Z6611,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R Z7445 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z4840 u76 76) u107 107),Z1088,Z1088⟩,⟨Z1961,(R Z5720 u107 107),Z1961,Z1961⟩,⟨Z2731,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z421 65),(R Z4030 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1235,(R (R Z5017 u106 106) u117 117),Z1235,Z1235⟩,⟨(R Z2159 u46 46),(R (R Z5846 u63 63) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2964 121),Z6895,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4288 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5297 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2406,Z6248,Z2406,Z2406⟩,⟨Z3323,Z7154,Z3323,Z3323⟩⟩,⟨⟨(R Z809 u76 76),(R Z4602 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1813 u107 107),(R (R Z5520 u63 63) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2590,(R (R Z6726 u4 4) u68 68),Z2590,Z2590⟩,⟨Z3615,Z7535,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z268,Z3861,Z268,Z268⟩,⟨Z1115,(R (R Z4862 u76 76) u106 106),Z1115,Z1115⟩,⟨(R u7 Z1986 7),(R (R Z5754 u106 106) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 Z2792 62),(R (R Z6833 u4 4) u68 68),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4082 u106 106),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R (R u27 Z1363 27) u28 28),(R Z5200 u90 90),(R (R u27 Z1363 27) u28 28),(R (R u27 Z1363 27) u28 28)⟩,⟨Z2245,(R (R Z5960 u4 4) u68 68),Z2245,Z2245⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z696,(R (R Z4420 u63 63) u127 127),Z696,Z696⟩,⟨Z1654,(R Z5352 u90 90),Z1654,Z1654⟩,⟨(R (R Z2475 u46 46) u64 64),Z6387,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3388,Z7220,Z3388,Z3388⟩⟩,⟨⟨Z859,Z4666,Z859,Z859⟩,⟨(R Z1842 u4 4),(R (R Z5586 u63 63) u127 127),(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨Z2623,(R (R Z6744 u4 4) u68 68),Z2623,Z2623⟩,⟨Z3668,Z7628,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R Z7742 u28 28),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R Z4745 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1893,(R Z5670 u106 106),Z1893,Z1893⟩,⟨Z2663,(R (R Z6764 u4 4) u68 68),Z2663,Z2663⟩⟩,⟨⟨(R u71 Z324 71),(R Z3975 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2041,(R Z5789 u107 107),Z2041,Z2041⟩,⟨(R (R u56 Z2903 56) u64 64),(R (R Z6858 u4 4) u68 68),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R Z4218 u107 107),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨Z1496,Z5252,Z1496,Z1496⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R Z6012 u4 4) u68 68),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7050,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4519 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1712,(R (R Z5380 u90 90) u106 106),Z1712,Z1712⟩,⟨Z2502,Z6512,Z2502,Z2502⟩,⟨Z3471,Z7309,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,Z7820,(R u1 Z43 1)⟩,⟨Z1054,(R (R Z4793 u76 76) u90 90),Z1054,Z1054⟩,⟨(R Z1945 u46 46),(R (R Z5701 u63 63) u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 Z2683 56),(R (R Z6795 u4 4) u68 68),(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4010 u76 76) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2081 u120 120),(R Z5819 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z2951 121),(R (R Z6876 u4 4) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z647,(R Z4266 u90 90),Z647,Z647⟩,⟨Z1582,(R (R Z5273 u106 106) u117 117),Z1582,Z1582⟩,⟨Z2345,Z6176,Z2345,Z2345⟩,⟨(R u126 Z3208 126),Z7091,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z782,(R Z4583 u106 106),Z782,Z782⟩,⟨(R Z1760 u106 106),(R (R (R Z5402 u63 63) u90 90) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2556 u117 117),(R (R Z6713 u4 4) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3570,Z7456,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨(R Z1100 u30 30),(R (R Z4845 u76 76) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1966,Z5732,Z1966,Z1966⟩,⟨Z2743,(R (R Z6814 u4 4) u68 68),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z428 65),(R Z4043 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5023 u107 107),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2193,Z5855,Z2193,Z2193⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6904,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z680,(R Z4307 u90 90),Z680,Z680⟩,⟨Z1638,(R (R Z5306 u63 63) u127 127),Z1638,Z1638⟩,⟨Z2431,Z6292,Z2431,Z2431⟩,⟨Z3335,Z7164,Z3335,Z3335⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R (R Z5547 u106 106) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2599,(R (R Z6732 u4 4) u68 68),Z2599,Z2599⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z288,Z3866,Z288,Z288⟩,⟨Z1121,(R (R (R (R Z4867 u63 63) u76 76) u106 106) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R (R Z5759 u106 106) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z6838 u4 4) u68 68),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z493,(R Z4087 u107 107),Z493,Z493⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z5223,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2249,(R (R Z5964 u4 4) u68 68),Z2249,Z2249⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6982 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z702,Z4446,Z702,Z702⟩,⟨Z1658,(R Z5357 u90 90),Z1658,Z1658⟩,⟨Z2481,Z6408,Z2481,Z2481⟩,⟨Z3425,(R Z7228 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u20 Z879 20),(R (R Z4690 u63 63) u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1846,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1846,Z1846⟩,⟨Z2635,(R (R Z6748 u4 4) u68 68),Z2635,Z2635⟩,⟨Z3677,Z7637,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R Z7753 u28 28),(R u65 Z27 65)⟩,⟨(R u20 Z971 20),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1902,(R (R Z5676 u107 107) u117 117),Z1902,Z1902⟩,⟨(R u56 Z2667 56),(R (R Z6775 u4 4) u68 68),(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3986 u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2052,(R Z5796 u107 107),Z2052,Z2052⟩,⟨(R u57 Z2938 57),(R (R Z6862 u4 4) u68 68),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z615,Z4226,Z615,Z615⟩,⟨(R u126 Z1530 126),(R Z5258 u106 106),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6021 u4 4) u68 68),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7069,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4540 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1726,(R (R Z5384 u90 90) u107 107),Z1726,Z1726⟩,⟨Z2506,Z6524,Z2506,Z2506⟩,⟨Z3512,(R Z7357 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,Z7831,(R u65 Z67 65)⟩,⟨(R Z1073 u117 117),(R (R (R (R Z4798 u63 63) u76 76) u90 90) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1951,(R Z5710 u106 106),Z1951,Z1951⟩,⟨Z2695,(R (R Z6799 u4 4) u68 68),Z2695,Z2695⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4015 u76 76) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1210,Z4991,Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z5833 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2956 121),(R (R Z6880 u4 4) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z652,(R (R Z4275 u90 90) u106 106),Z652,Z652⟩,⟨(R Z1603 u127 127),(R Z5280 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u126 Z2382 126),Z6192,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u126 Z3303 126),Z7105,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z794,(R Z4590 u107 107),Z794,Z794⟩,⟨Z1765,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1765,Z1765⟩,⟨Z2576,(R (R Z6717 u4 4) u68 68),Z2576,Z2576⟩,⟨Z3589,Z7489,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z4850 u76 76) u107 107),Z1105,Z1105⟩,⟨Z1972,(R Z5739 u117 117),Z1972,Z1972⟩,⟨(R u62 Z2777 62),(R (R Z6818 u4 4) u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z440,Z4055,Z440,Z440⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5041 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2202,(R (R Z5862 u63 63) u127 127),Z2202,Z2202⟩,⟨(R u57 Z3020 57),Z6926,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z686,Z4370,Z686,Z686⟩,⟨Z1643,(R Z5328 u90 90),Z1643,Z1643⟩,⟨(R Z2451 u127 127),Z6308,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3375,(R Z7192 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),(R Z4636 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1821,Z1821⟩,⟨Z2608,(R (R Z6736 u4 4) u68 68),Z2608,Z2608⟩,⟨Z3645,(R Z7590 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z293,Z3875,Z293,Z293⟩,⟨Z1126,(R (R Z4871 u76 76) u107 107),Z1126,Z1126⟩,⟨(R u71 Z2007 71),(R (R (R Z5767 u63 63) u106 106) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R (R Z6842 u4 4) u28 28) u68 68),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z515,Z4095,Z515,Z515⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5227,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2253,(R (R Z5980 u4 4) u68 68),Z2253,Z2253⟩,⟨Z3106,(R Z6997 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z707 7),Z4470,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1669 1),(R (R Z5363 u90 90) u106 106),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2486,Z6432,Z2486,Z2486⟩,⟨Z3439,(R Z7252 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z897,(R (R (R Z4718 u63 63) u117 117) u127 127),Z897,Z897⟩,⟨Z1852,(R (R Z5646 u63 63) u127 127),Z1852,Z1852⟩,⟨Z2643,(R (R Z6752 u4 4) u68 68),Z2643,Z2643⟩,⟨Z3696,(R Z7690 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3713,Z7726,(R u1 Z11 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4732 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1866 u68 68),Z5658,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2648,(R (R Z6757 u4 4) u68 68),Z2648,Z2648⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨(R u7 Z1137 7),(R (R (R Z4882 u63 63) u76 76) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z5777 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u56 Z2885 56),(R (R (R Z6847 u4 4) u28 28) u68 68),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4119 u63 63) u127 127),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5238 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2258,(R (R Z5996 u4 4) u68 68),Z2258,Z2258⟩,⟨Z3117,Z7039,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z719 7),Z4486,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2493,Z6472,Z2493,Z2493⟩,⟨Z3447,Z7268,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R Z7767 u28 28),(R u65 Z32 65)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z4777 u76 76),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R Z1922 u117 117),Z5688,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u20 Z2676 20),(R (R Z6785 u4 4) u68 68),(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 Z333 71),(R Z3998 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z4940 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,(R Z5802 u107 107),Z2069,Z2069⟩,⟨(R u57 Z2944 57),(R (R Z6867 u4 4) u68 68),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z628,(R (R Z4251 u63 63) u127 127),Z628,Z628⟩,⟨(R u126 Z1546 126),Z5263,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2318 u46 46),Z6056,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3198 126),Z7082,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z758,(R Z4559 u106 106),Z758,Z758⟩,⟨Z1741,(R Z5392 u90 90),Z1741,Z1741⟩,⟨(R u57 Z2524 57),Z6584,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3531,Z7391,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3805,Z88,Z88⟩,⟨Z1079,(R (R (R Z4837 u63 63) u76 76) u127 127),Z1079,Z1079⟩,⟨Z1956,(R (R (R Z5716 u63 63) u106 106) u127 127),Z1956,Z1956⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6804 u4 4) u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4022 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1232 u120 120),(R Z5013 u106 106),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5841,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4282 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5291 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2396 u106 106),Z6240,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3320,Z7146,Z3320,Z3320⟩⟩,⟨⟨(R Z805 u76 76),(R Z4596 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1788,Z5513,Z1788,Z1788⟩,⟨Z2585,(R (R Z6723 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3596,Z7515,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨Z1112,(R (R (R Z4858 u63 63) u76 76) u127 127),Z1112,Z1112⟩,⟨Z1977,(R Z5748 u117 117),Z1977,Z1977⟩,⟨(R u62 (R u56 Z2787 56) 62),(R (R Z6827 u4 4) u68 68),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z462,Z4070,Z462,Z462⟩,⟨(R u27 Z1355 27),(R Z5197 u90 90),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2242,(R (R Z5956 u4 4) u68 68),Z2242,Z2242⟩,⟨(R u57 (R u27 Z3034 27) 57),Z6939,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z692,Z4396,Z692,Z692⟩,⟨Z1651,(R Z5341 u90 90),Z1651,Z1651⟩,⟨Z2461,Z6360,Z2461,Z2461⟩,⟨Z3384,Z7211,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z853 65),Z4654,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,(R Z5577 u117 117),Z1830,Z1830⟩,⟨Z2614,(R (R Z6741 u4 4) u68 68),Z2614,Z2614⟩,⟨Z3663,Z7615,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R Z7738 u28 28),(R u65 Z20 65)⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z4740 u76 76),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,⟨(R Z1870 u68 68),(R Z5665 u106 106),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2660,(R (R Z6761 u4 4) u68 68),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z320 71),(R Z3939 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4888 u63 63) u76 76) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R (R Z5784 u106 106) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u56 Z2899 56) u64 64),(R (R Z6854 u4 4) u68 68),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z559,Z4212,Z559,Z559⟩,⟨Z1487,Z5247,Z1487,Z1487⟩,⟨Z2262,(R (R Z6003 u4 4) u68 68),Z2262,Z2262⟩,⟨Z3121,(R Z7043 u28 28),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4511 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2499,Z6500,Z2499,Z2499⟩,⟨Z3458,Z7300,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,Z7812,(R u1 Z40 1)⟩,⟨Z1044,(R (R Z4787 u76 76) u90 90),Z1044,Z1044⟩,⟨Z1928,Z5696,Z1928,Z1928⟩,⟨Z2680,(R (R Z6791 u4 4) u68 68),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z342 7),(R Z4007 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u20 Z1187 20),(R Z4947 u90 90),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2078,(R (R Z5812 u107 107) u117 117),Z2078,Z2078⟩,⟨(R u57 Z2948 57),(R (R Z6872 u4 4) u68 68),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z637,(R Z4260 u90 90),Z637,Z637⟩,⟨(R u27 Z1564 27),(R (R Z5268 u106 106) u107 107),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2339,Z6120,Z2339,Z2339⟩,⟨(R u126 Z3203 126),Z7086,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z777,(R Z4570 u106 106),Z777,Z777⟩,⟨Z1754,(R Z5397 u90 90),Z1754,Z1754⟩,⟨(R u121 Z2542 121),Z6652,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R Z7446 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1095,(R Z4842 u76 76),Z1095,Z1095⟩,⟨Z1962,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1962,Z1962⟩,⟨Z2735,(R (R Z6810 u4 4) u68 68),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4034 u76 76) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5019 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2160,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2160,Z2160⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6896,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4292 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1633,(R Z5299 u117 117),Z1633,Z1633⟩,⟨Z2408,Z6252,Z2408,Z2408⟩,⟨Z3324,Z7155,Z3324,Z3324⟩⟩,⟨⟨Z811,(R (R Z4608 u107 107) u117 117),Z811,Z811⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨Z2592,(R (R Z6727 u4 4) u68 68),Z2592,Z2592⟩,⟨Z3616,Z7542,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z269,Z3862,Z269,Z269⟩,⟨Z1116,(R (R Z4863 u76 76) u106 106),Z1116,Z1116⟩,⟨(R u7 Z1987 7),(R (R Z5755 u106 106) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2815 126),(R (R Z6834 u4 4) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4083 u106 106),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5202 u90 90),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z2246,(R (R Z5961 u4 4) u68 68),Z2246,Z2246⟩,⟨(R Z3092 u64 64),Z6976,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z699,(R Z4430 u106 106),Z699,Z699⟩,⟨Z1655,(R (R Z5353 u90 90) u106 106),Z1655,Z1655⟩,⟨(R (R Z2477 u46 46) u64 64),Z6392,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3390,Z7222,Z3390,Z3390⟩⟩,⟨⟨Z864,(R (R Z4670 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1843 u4 4),(R (R Z5597 u63 63) u127 127),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2629,(R (R Z6745 u4 4) u68 68),Z2629,Z2629⟩,⟨Z3670,Z7630,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R Z7743 u28 28),(R u65 Z24 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4746 u76 76),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1894,(R (R (R Z5671 u63 63) u106 106) u127 127),Z1894,Z1894⟩,⟨Z2664,(R (R Z6766 u4 4) u68 68),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z325 71),(R Z3976 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R (R Z4894 u76 76) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2042 56),(R Z5791 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R u56 Z2904 56) u64 64),(R (R Z6859 u4 4) u68 68),(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4219 u107 107),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨Z1497,Z5253,Z1497,Z1497⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z6014 u4 4) u68 68),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7055,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4520 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1720,(R (R (R (R Z5381 u63 63) u90 90) u106 106) u127 127),Z1720,Z1720⟩,⟨Z2503,Z6515,Z2503,Z2503⟩,⟨Z3472,(R Z7333 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,Z7822,(R u1 Z44 1)⟩,⟨Z1060,(R (R Z4794 u76 76) u90 90),Z1060,Z1060⟩,⟨(R Z1948 u46 46),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u20 Z2684 20) 56),(R (R (R Z6796 u4 4) u28 28) u68 68),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4011 u76 76) u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u20 Z1199 20),(R Z4969 u106 106),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2082 u120 120),(R (R Z5822 u63 63) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z2953 121),(R (R Z6877 u4 4) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z649,(R Z4270 u90 90),Z649,Z649⟩,⟨(R Z1600 u91 91),(R (R (R Z5276 u63 63) u106 106) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2346,Z6180,Z2346,Z2346⟩,⟨(R u126 Z3209 126),Z7092,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z783,(R (R (R Z4586 u63 63) u106 106) u127 127),Z783,Z783⟩,⟨(R Z1762 u106 106),(R Z5403 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2560,(R (R Z6714 u4 4) u68 68),Z2560,Z2560⟩,⟨Z3572,Z7463,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1101 u30 30),(R Z4847 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1968,Z5733,Z1968,Z1968⟩,⟨Z2744,(R (R Z6815 u4 4) u68 68),Z2744,Z2744⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4045 u63 63) u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1279 121),(R Z5024 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R (R Z5856 u63 63) u127 127),Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6918,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z681,(R (R (R Z4309 u63 63) u90 90) u127 127),Z681,Z681⟩,⟨Z1639,(R Z5308 u117 117),Z1639,Z1639⟩,⟨(R (R Z2448 u107 107) u127 127),Z6296,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3337,Z7167,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1818,(R (R (R Z5550 u63 63) u106 106) u127 127),Z1818,Z1818⟩,⟨Z2602,(R (R Z6733 u4 4) u68 68),Z2602,Z2602⟩,⟨Z3633,Z7561,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z289,Z3868,Z289,Z289⟩,⟨Z1123,(R (R Z4868 u76 76) u107 107),Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5760 u63 63) u106 106) u107 107) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u56 Z2826 56),(R (R (R Z6839 u4 4) u28 28) u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4088 u107 107),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z5224,(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨Z2250,(R (R Z5968 u4 4) u68 68),Z2250,Z2250⟩,⟨Z3102,(R Z6993 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z703,Z4462,Z703,Z703⟩,⟨Z1659,(R Z5358 u90 90),Z1659,Z1659⟩,⟨Z2482,Z6416,Z2482,Z2482⟩,⟨Z3430,Z7235,Z3430,Z3430⟩⟩,⟨⟨Z881,(R (R Z4691 u63 63) u127 127),Z881,Z881⟩,⟨Z1847,(R (R Z5631 u63 63) u127 127),Z1847,Z1847⟩,⟨Z2637,(R (R Z6749 u4 4) u68 68),Z2637,Z2637⟩,⟨Z3689,Z7638,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3753,(R Z7754 u28 28),(R u65 Z28 65)⟩,⟨(R u20 Z974 20),(R (R Z4768 u76 76) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1908,(R Z5678 u107 107),Z1908,Z1908⟩,⟨(R u20 Z2670 20),(R (R Z6779 u4 4) u68 68),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3988 u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R Z4921 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2057,(R Z5797 u107 107),Z2057,Z2057⟩,⟨(R u57 Z2940 57),(R (R Z6863 u4 4) u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨(R u126 Z1535 126),(R Z5259 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2295,(R (R Z6023 u4 4) u68 68),Z2295,Z2295⟩,⟨(R u62 Z3181 62),Z7075,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4551 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R (R Z5385 u90 90) u107 107),Z1729,Z1729⟩,⟨Z2507,Z6532,Z2507,Z2507⟩,⟨Z3515,(R Z7358 u28 28),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,Z7844,(R u65 Z68 65)⟩,⟨(R Z1074 u117 117),(R (R Z4816 u76 76) u106 106),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1952,(R Z5711 u106 106),Z1952,Z1952⟩,⟨Z2700,(R (R Z6800 u4 4) u68 68),Z2700,Z2700⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4016 u76 76) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z4992 u106 106),Z1222,Z1222⟩,⟨(R u57 Z2091 57),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2957 121),(R (R Z6881 u4 4) u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z653,(R (R Z4276 u90 90) u106 106),Z653,Z653⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5281 u107 107) u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u126 Z2384 126),Z6212,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3306 126),Z7107,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z798,(R Z4591 u107 107),Z798,Z798⟩,⟨Z1768,(R (R Z5413 u90 90) u117 117),Z1768,Z1768⟩,⟨Z2579,(R (R Z6718 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3591,Z7497,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3839,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1106,(R Z4852 u76 76),Z1106,Z1106⟩,⟨Z1973,Z5741,Z1973,Z1973⟩,⟨(R u62 Z2780 62),(R (R (R Z6819 u4 4) u28 28) u68 68),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z452,Z4056,Z452,Z452⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5046 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2207,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2207,Z2207⟩,⟨(R u57 Z3021 57),Z6928,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z687,(R Z4383 u106 106),Z687,Z687⟩,⟨Z1644,(R (R Z5331 u90 90) u107 107),Z1644,Z1644⟩,⟨(R (R Z2452 u107 107) u127 127),Z6316,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3376,Z7198,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),Z4643,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5559,Z1823,Z1823⟩,⟨Z2610,(R (R Z6737 u4 4) u68 68),Z2610,Z2610⟩,⟨Z3651,(R Z7594 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z294,Z3876,Z294,Z294⟩,⟨Z1127,(R (R (R Z4872 u76 76) u107 107) u117 117),Z1127,Z1127⟩,⟨(R u71 Z2010 71),(R Z5768 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z6843 u4 4) u28 28) u68 68),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4096,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1447,Z5229,Z1447,Z1447⟩,⟨Z2254,(R (R Z5984 u4 4) u68 68),Z2254,Z2254⟩,⟨Z3107,Z7011,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z710 7),(R Z4474 u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R (R Z5364 u90 90) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2487,Z6448,Z2487,Z2487⟩,⟨Z3441,(R Z7253 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z909,(R (R (R Z4719 u63 63) u117 117) u127 127),Z909,Z909⟩,⟨Z1855,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1855,Z1855⟩,⟨Z2644,(R (R Z6753 u4 4) u68 68),Z2644,Z2644⟩,⟨Z3707,(R Z7693 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3715,Z7728,(R u1 Z15 1)⟩,⟨(R Z915 u90 90),(R Z4734 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1867 u68 68),Z5661,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2649,(R (R Z6758 u4 4) u68 68),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z317 7),(R Z3895 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z4883 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R (R (R Z5778 u63 63) u106 106) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u56 Z2888 56),(R (R Z6848 u4 4) u68 68),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z547,(R Z4191 u90 90),Z547,Z547⟩,⟨Z1476,Z5241,Z1476,Z1476⟩,⟨Z2259,(R (R Z6000 u4 4) u68 68),Z2259,Z2259⟩,⟨Z3118,Z7040,Z3118,Z3118⟩⟩,⟨⟨(R u7 Z720 7),Z4494,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6476,Z2495,Z2495⟩,⟨Z3452,Z7283,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R Z7768 u28 28),(R u65 Z33 65)⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R Z4778 u76 76),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨(R Z1923 u117 117),(R Z5689 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u56 Z2677 56),(R (R Z6786 u4 4) u68 68),(R u56 Z2677 56),(R u56 Z2677 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z3999 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R (R Z4942 u90 90) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R (R Z5803 u107 107) u117 117),Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R (R Z6868 u4 4) u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z631,(R (R Z4252 u63 63) u127 127),Z631,Z631⟩,⟨Z1553,(R Z5264 u117 117),Z1553,Z1553⟩,⟨(R Z2320 u46 46),Z6060,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3199 126),Z7083,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z770,(R Z4560 u106 106),Z770,Z770⟩,⟨Z1744,(R (R Z5393 u90 90) u117 117),Z1744,Z1744⟩,⟨(R u57 Z2525 57),Z6592,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3534,Z7407,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R Z4838 u76 76),Z1082,Z1082⟩,⟨Z1957,(R Z5718 u107 107),Z1957,Z1957⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6805 u4 4) u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4023 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5015 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2151,(R (R Z5842 u63 63) u127 127),Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z6893,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4283 u90 90),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5292,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2401,Z6244,Z2401,Z2401⟩,⟨Z3321,Z7147,Z3321,Z3321⟩⟩,⟨⟨(R Z806 u76 76),(R Z4598 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1790,Z5514,Z1790,Z1790⟩,⟨Z2586,(R (R Z6724 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3613,Z7518,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z261,Z3859,Z261,Z261⟩,⟨Z1113,(R (R (R Z4859 u76 76) u106 106) u107 107),Z1113,Z1113⟩,⟨(R u7 Z1981 7),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2789 62),(R (R (R Z6829 u4 4) u28 28) u68 68),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4074,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u27 Z1358 27),(R (R Z5198 u90 90) u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2243,(R (R Z5958 u4 4) u68 68),Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z6942,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z693,(R (R Z4418 u63 63) u127 127),Z693,Z693⟩,⟨Z1652,(R Z5344 u90 90),Z1652,Z1652⟩,⟨Z2463,Z6380,Z2463,Z2463⟩,⟨Z3385,Z7213,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z854 65),(R Z4658 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,(R (R Z5580 u63 63) u127 127),Z1832,Z1832⟩,⟨Z2619,(R (R Z6742 u4 4) u68 68),Z2619,Z2619⟩,⟨Z3665,Z7623,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7739 u28 28),(R u65 Z21 65)⟩,⟨(R u27 (R u20 Z926 20) 27),(R (R Z4742 u76 76) u107 107),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,⟨Z1871,(R Z5667 u106 106),Z1871,Z1871⟩,⟨Z2661,(R (R Z6762 u4 4) u68 68),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z321 71),(R Z3973 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R Z4889 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2024,(R (R (R (R Z5785 u63 63) u106 106) u117 117) u127 127),Z2024,Z2024⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6856 u4 4) u68 68),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R (R Z567 u4 4) u28 28),(R Z4215 u106 106),(R (R Z567 u4 4) u28 28),(R (R Z567 u4 4) u28 28)⟩,⟨Z1490,(R Z5248 u106 106),Z1490,Z1490⟩,⟨Z2285,(R (R Z6004 u4 4) u68 68),Z2285,Z2285⟩,⟨Z3123,Z7046,Z3123,Z3123⟩⟩,⟨⟨(R u71 Z733 71),(R Z4516 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1704 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,Z6504,Z2500,Z2500⟩,⟨Z3469,Z7303,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,Z7813,(R u1 Z41 1)⟩,⟨Z1046,(R (R (R Z4789 u76 76) u90 90) u106 106),Z1046,Z1046⟩,⟨Z1931,(R (R Z5697 u63 63) u127 127),Z1931,Z1931⟩,⟨(R u20 Z2681 20),(R (R Z6793 u4 4) u68 68),(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4008 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u20 Z1193 20),(R (R Z4948 u90 90) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2079 u120 120),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2949 121),(R (R Z6874 u4 4) u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z644,(R Z4262 u90 90),Z644,Z644⟩,⟨(R u27 Z1565 27),(R Z5269 u106 106),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2342,(R Z6131 u28 28),Z2342,Z2342⟩,⟨(R u126 Z3206 126),Z7088,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z779,(R (R Z4576 u106 106) u117 117),Z779,Z779⟩,⟨Z1757,(R (R Z5399 u90 90) u117 117),Z1757,Z1757⟩,⟨(R u121 Z2547 121),Z6672,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R Z7448 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4843 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1963,Z5730,Z1963,Z1963⟩,⟨Z2740,(R (R Z6811 u4 4) u68 68),Z2740,Z2740⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4036 u76 76) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R (R (R Z5020 u63 63) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),(R (R Z5852 u63 63) u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6897,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4294 u90 90),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1635,(R (R Z5302 u63 63) u127 127),Z1635,Z1635⟩,⟨Z2423,Z6268,Z2423,Z2423⟩,⟨Z3325,Z7158,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z814 1),(R Z4614 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1815 u107 107),(R (R Z5531 u63 63) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2593,(R (R Z6729 u4 4) u68 68),Z2593,Z2593⟩,⟨Z3618,Z7548,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z270,Z3863,Z270,Z270⟩,⟨Z1118,(R (R (R Z4864 u76 76) u106 106) u117 117),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R (R Z5756 u106 106) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2816 126),(R (R Z6835 u4 4) u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4084 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z5204 u90 90) u117 117),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,⟨Z2247,(R (R Z5962 u4 4) u68 68),Z2247,Z2247⟩,⟨(R (R Z3093 u28 28) u64 64),Z6977,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z700,(R Z4434 u107 107),Z700,Z700⟩,⟨Z1656,(R (R Z5354 u90 90) u107 107),Z1656,Z1656⟩,⟨(R (R Z2478 u46 46) u64 64),Z6400,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3415,Z7223,Z3415,Z3415⟩⟩,⟨⟨(R u20 Z875 20),(R (R Z4671 u63 63) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1844 u4 4),(R (R Z5607 u63 63) u127 127),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2632,(R (R Z6746 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3671,Z7631,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R Z7744 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4747 u76 76) u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1895,(R Z5672 u107 107),Z1895,Z1895⟩,⟨Z2665,(R (R (R Z6769 u4 4) u28 28) u68 68),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z326 71),(R Z3983 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2044 56),(R Z5794 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z2935 57),(R (R Z6860 u4 4) u68 68),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z599,(R Z4220 u107 107),Z599,Z599⟩,⟨Z1498,(R Z5254 u117 117),Z1498,Z1498⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z6016 u4 4) u68 68),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7061,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z742 71),Z4528,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R (R Z5382 u90 90) u107 107),Z1723,Z1723⟩,⟨Z2504,Z6516,Z2504,Z2504⟩,⟨Z3475,Z7338,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,Z7823,(R u1 Z45 1)⟩,⟨Z1070,(R (R (R Z4795 u76 76) u90 90) u117 117),Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R (R Z5707 u63 63) u127 127),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6797 u4 4) u68 68),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4012 u76 76) u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),Z4971,(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2083,(R (R Z5827 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u121 Z2954 121),(R (R Z6878 u4 4) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z650,(R Z4272 u90 90),Z650,Z650⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z5278 u107 107),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2347,Z6184,Z2347,Z2347⟩,⟨(R u126 Z3210 126),Z7101,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z787,(R (R (R Z4587 u63 63) u106 106) u127 127),Z787,Z787⟩,⟨(R Z1763 u106 106),(R (R Z5404 u90 90) u117 117),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2563,(R (R Z6715 u4 4) u68 68),Z2563,Z2563⟩,⟨Z3574,Z7464,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1102 u30 30),(R (R (R Z4848 u63 63) u76 76) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1969,(R Z5734 u117 117),Z1969,Z1969⟩,⟨Z2772,(R (R Z6816 u4 4) u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4046 u63 63) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z5858 u117 117),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6919,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z682,(R (R (R Z4310 u63 63) u90 90) u127 127),Z682,Z682⟩,⟨Z1640,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1640,Z1640⟩,⟨(R Z2449 u107 107),Z6300,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3372,Z7168,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z827 1),Z4622,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1819,(R Z5552 u107 107),Z1819,Z1819⟩,⟨Z2605,(R (R Z6734 u4 4) u68 68),Z2605,Z2605⟩,⟨Z3642,(R Z7578 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z291,Z3873,Z291,Z291⟩,⟨Z1124,(R (R Z4869 u76 76) u107 107),Z1124,Z1124⟩,⟨(R u7 Z1996 7),(R Z5761 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z6840 u4 4) u28 28) u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u27 Z503 27),Z4091,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5225 u106 106),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2251,(R (R Z5972 u4 4) u68 68),Z2251,Z2251⟩,⟨Z3103,(R Z6995 u28 28),Z3103,Z3103⟩⟩,⟨⟨Z704,(R (R Z4466 u63 63) u127 127),Z704,Z704⟩,⟨(R u1 Z1663 1),(R (R Z5359 u90 90) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z6419,Z2484,Z2484⟩,⟨Z3433,(R Z7238 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z882,(R (R Z4706 u63 63) u127 127),Z882,Z882⟩,⟨Z1849,(R (R Z5637 u63 63) u127 127),Z1849,Z1849⟩,⟨Z2640,(R (R Z6750 u4 4) u68 68),Z2640,Z2640⟩,⟨Z3690,(R Z7646 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3756,(R Z7759 u28 28),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),(R Z4772 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1919,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1919,Z1919⟩,⟨(R u56 Z2671 56),(R (R Z6780 u4 4) u68 68),(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3994 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z4927 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R (R Z5798 u107 107) u117 117),Z2058,Z2058⟩,⟨(R u57 Z2941 57),(R (R Z6864 u4 4) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z620,(R Z4239 u117 117),Z620,Z620⟩,⟨(R u126 Z1536 126),Z5260,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2310,(R (R Z6024 u4 4) u68 68),Z2310,Z2310⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7077,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4554 u106 106) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1732,(R (R (R Z5386 u90 90) u107 107) u117 117),Z1732,Z1732⟩,⟨(R u57 Z2509 57),(R Z6551 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,(R Z7359 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,Z7845,(R u65 Z69 65)⟩,⟨(R Z1075 u117 117),(R Z4819 u76 76),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1953,(R Z5712 u106 106),Z1953,Z1953⟩,⟨Z2706,(R (R Z6801 u4 4) u68 68),Z2706,Z2706⟩⟩,⟨⟨(R Z386 u68 68),(R Z4018 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R Z1229 u84 84),(R (R Z5001 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u57 Z2095 57),(R (R Z5837 u63 63) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),(R (R Z6883 u4 4) u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z654,(R (R Z4278 u90 90) u107 107),Z654,Z654⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u126 Z2388 126),Z6224,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7108 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z799,(R Z4592 u107 107),Z799,Z799⟩,⟨Z1770,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1770,Z1770⟩,⟨Z2581,(R (R Z6719 u4 4) u68 68),Z2581,Z2581⟩,⟨Z3593,(R Z7502 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3840,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R Z4853 u76 76),Z1108,Z1108⟩,⟨Z1974,(R (R Z5742 u63 63) u127 127),Z1974,Z1974⟩,⟨(R u62 Z2781 62),(R (R Z6821 u4 4) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z453,(R Z4058 u90 90),Z453,Z453⟩,⟨(R Z1312 u28 28),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2208,(R (R Z5868 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u57 (R u27 Z3022 27) 57),Z6929,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z689,(R Z4384 u106 106),Z689,Z689⟩,⟨Z1646,(R Z5333 u90 90),Z1646,Z1646⟩,⟨(R (R Z2453 u107 107) u127 127),Z6328,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3378,Z7199,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4646 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5562 u117 117),Z1824,Z1824⟩,⟨Z2611,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2611,Z2611⟩,⟨Z3656,(R Z7595 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z295,Z3877,Z295,Z295⟩,⟨Z1128,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z1128,Z1128⟩,⟨(R u71 Z2012 71),(R (R Z5770 u106 106) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R (R Z6844 u4 4) u28 28) u68 68),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4107 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1461,(R Z5231 u117 117),Z1461,Z1461⟩,⟨Z2255,(R (R Z5988 u4 4) u68 68),Z2255,Z2255⟩,⟨Z3114,Z7024,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z713 7),(R Z4476 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),(R Z5367 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2489,Z6452,Z2489,Z2489⟩,⟨Z3443,(R Z7254 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4720 u63 63) u117 117) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R (R Z5652 u63 63) u127 127),Z1856,Z1856⟩,⟨Z2645,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2645,Z2645⟩,⟨Z3708,(R Z7696 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29372 ok29372)
