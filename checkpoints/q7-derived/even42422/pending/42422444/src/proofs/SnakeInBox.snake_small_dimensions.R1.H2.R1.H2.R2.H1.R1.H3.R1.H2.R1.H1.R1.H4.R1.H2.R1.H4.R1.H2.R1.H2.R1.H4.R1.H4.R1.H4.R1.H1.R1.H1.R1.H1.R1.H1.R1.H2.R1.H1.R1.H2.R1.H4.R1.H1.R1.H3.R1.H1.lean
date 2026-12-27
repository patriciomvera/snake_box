import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s29635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94563637493771) (lf 57349) (lf 57349)) (node (lf 87045020344130017658339344) (lf 9150593952646429409308) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120453641) (lf 1103473178103300116) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 828752501322055700) (lf 7986798647) (lf 7986798647))) (node (node (lf 684626317392527492) (lf 900825487650652224) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055082509) (lf 1008916274136809524) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 134705074077790) (lf 5436448841) (lf 5436448841)) (node (lf 3293455) (lf 855768595756744730) (lf 3293455) (lf 3293455))) (node (node (lf 5435957257) (lf 1035951068658057312) (lf 5435957257) (lf 5435957257)) (node (lf 105564995960976) (lf 1117015860944044086) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101304989) (lf 7010555456314998652936) (lf 15101304989) (lf 15101304989)) (node (lf 3178821) (lf 1044926384021225508) (lf 3178821) (lf 3178821))) (node (node (lf 828746454143238280) (lf 1008889885857841176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 1008918473160163404) (lf 1581121) (lf 1581121)) (node (lf 136904835915977) (lf 76971182915596) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506545) (lf 891809488611885104) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1335429) (lf 5637570571) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 1116987273641377836) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 765696607303057434) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007707) (lf 1071957876316946452) (lf 1007707) (lf 1007707))) (node (node (lf 80999653353768227677749252) (lf 109960223162440) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 123151745466420) (lf 130304007577765) (lf 130304007577765)) (node (lf 7986667591) (lf 134706148212846) (lf 7986667591) (lf 7986667591)) (node (lf 3440925) (lf 828759098794573850) (lf 3440925) (lf 3440925))) (node (node (lf 10403111059) (lf 7526974227183351070744) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 102263037788218) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269373598) (lf 891787498379329544) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490125) (lf 882795692287361060) (lf 3490125) (lf 3490125))) (node (node (lf 120409073885339) (lf 774704901438930972) (lf 120409073885339) (lf 120409073885339)) (node (lf 1153027620231119024) (lf 1035951066443415636) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130857051963562) (lf 1044931879968833548) (lf 130857051963562) (lf 130857051963562)) (node (lf 3359103) (lf 999907981276201030) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 109960223064118) (lf 2483101701) (lf 2483101701)) (node (lf 11544076420) (lf 9150620983040286703660) (lf 11544076420) (lf 11544076420)) (node (lf 1495239061920104460) (lf 101166076616740) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 14093884496544902529086) (lf 999881586956828694) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7527046286980775231620) (lf 9328836692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1008908577555300406) (lf 3154468903) (lf 3154468903)) (node (lf 8120868937) (lf 6051207670890045292552) (lf 8120868937) (lf 8120868937)) (node (lf 3244331) (lf 127554354970656) (lf 3244331) (lf 3244331))) (node (node (lf 702645114753925252) (lf 918817891967991832) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 105015911276715) (lf 918839885556187200) (lf 105015911276715) (lf 105015911276715)) (node (lf 843875) (lf 7453151215494289850380) (lf 843875) (lf 843875)) (node (lf 3391835) (lf 999900283486847014) (lf 3391835) (lf 3391835))) (node (node (lf 103914386186381) (lf 864776894657511452) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235375299) (lf 9150621008329054142554) (lf 15235375299) (lf 15235375299)) (node (lf 24696963120) (lf 8781541968785162420236) (lf 24696963120) (lf 24696963120)) (node (lf 83571944095768) (lf 999903577189777470) (lf 83571944095768) (lf 83571944095768)))) (node (node (node (lf 13221798021) (lf 9329164342) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1035930175722176564) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 1103478677137915946) (lf 5436465223) (lf 5436465223)) (node (lf 3383707) (lf 101165136740374) (lf 3383707) (lf 3383707))) (node (node (lf 1302667) (lf 123154631229526) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 112155958018102) (lf 1450033) (lf 1450033)) (node (lf 104576584825607806998102042) (lf 999873890375434248) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3424567) (lf 999903577189629984) (lf 3424567) (lf 3424567))) (node (node (lf 86871553228934) (lf 7084387477402337886232) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 1035933475868033088) (lf 35738356244535) (lf 35738356244535)) (node (lf 135805726957799) (lf 6051225687487578062860) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457381) (lf 999900283755282474) (lf 3457381) (lf 3457381))) (node (node (lf 6375596059) (lf 864776898818342940) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 1103489669972656136) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023635) (lf 6051225691885624573972) (lf 2023635) (lf 2023635)) (lf 85771235786780)))) (node (node (node (node (lf 548869) (lf 1035922479140667403) (lf 548869) (lf 548869)) (node (lf 87046201075363972919787536) (lf 1116978477951549468) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4899512329) (lf 1103490770289606676) (lf 4899512329) (lf 4899512329)) (node (lf 2039929) (lf 8191093040436098662420) (lf 2039929) (lf 2039929))) (node (node (lf 900803498022609030) (lf 105562176667712) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1351106279510458380) (lf 112155823800372) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728595) (lf 134705745215550) (lf 1728595) (lf 1728595)) (node (lf 3277077) (lf 6125057707475405668378) (lf 3277077) (lf 3277077))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 9731940489) (lf 9731940489)) (node (lf 3959857203) (lf 136347898544182) (lf 3959857203) (lf 3959857203)) (node (lf 69825498701915) (lf 882806691161735176) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162439) (lf 7305703376888051138596) (lf 3162439) (lf 3162439))) (node (node (lf 101165338640520) (lf 981868287690981400) (lf 101165338640520) (lf 101165338640520)) (node (lf 175926222913568) (lf 8486511192379956658252) (lf 175926222913568) (lf 175926222913568)) (node (lf 16644907208) (lf 8191102043237306908684) (lf 16644907208) (lf 16644907208)) (node (lf 3408249) (lf 891817192172601406) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335431) (lf 123154362794036) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 134701583253536) (lf 13893214411) (lf 13893214411)) (node (lf 2105581) (lf 909808493958610964) (lf 2105581) (lf 2105581))) (node (node (lf 95117487743109) (lf 109960223506504) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 1008926169741606964) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839167561) (lf 6051162634893771505672) (lf 5839167561) (lf 5839167561)) (node (lf 3211553) (lf 999900282681540634) (lf 3211553) (lf 3211553))) (node (node (lf 14161240211) (lf 8486204919017992585240) (lf 14161240211) (lf 14161240211)) (node (lf 16644571321) (lf 102263037804602) (lf 16644571321) (lf 16644571321)) (node (lf 1843297) (lf 1044957168468213768) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 999889283538616356) (lf 3244369) (lf 3244369))) (node (node (lf 6862900449933387776138) (lf 85765531271196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 5033730115) (lf 126452293746772) (lf 5033730115) (lf 5033730115)) (node (lf 1957999) (lf 909828289194442764) (lf 1957999) (lf 1957999)) (node (lf 3473791) (lf 999910180299456586) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 9060401206) (lf 4630618117) (lf 4630618117)) (node (lf 95668720124038) (lf 109955995058228) (lf 95668720124038) (lf 95668720124038)) (node (lf 112713566560397) (lf 134705745002532) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018049) (lf 828752501456273430) (lf 17249018049) (lf 17249018049))) (node (node (lf 90119) (lf 126452897726548) (lf 90119) (lf 90119)) (node (lf 7449468967) (lf 918839882200645686) (lf 7449468967) (lf 7449468967)) (node (lf 6510157849) (lf 7231799291609604079624) (lf 6510157849) (lf 6510157849)) (node (lf 3391789) (lf 127554489204768) (lf 3391789) (lf 3391789))) (node (node (lf 85772108734596) (lf 1008889885857579032) (lf 85772108734596) (lf 85772108734596)) (node (lf 855787295844221098) (lf 105561572671552) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 23891558468) (lf 8781316788803793485836) (lf 23891558468) (lf 23891558468)) (node (lf 3539291) (lf 8191210143922015158310) (lf 3539291) (lf 3539291))) (node (node (lf 990878240020267148) (lf 1116978477548355612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5167980613) (lf 1035951068054077536) (lf 5167980613) (lf 5167980613)) (node (lf 974899) (lf 999876089399083020) (lf 974899) (lf 974899)) (node (lf 1035911486239457304) (lf 891820483728162884) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 319495) (lf 102260219002891) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 918839882200645684) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989323) (lf 101166881923120) (lf 6375989323) (lf 6375989323)) (node (lf 3260681) (lf 7305766419586253045782) (lf 3260681) (lf 3260681))) (node (node (lf 1433735) (lf 136347495612427) (lf 1433735) (lf 1433735)) (node (lf 4362477615) (lf 112158642372662) (lf 4362477615) (lf 4362477615)) (node (lf 122610245066907) (lf 6493992579054663139336) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440955) (lf 999906875724562464) (lf 3440955) (lf 3440955))) (node (node (lf 1677910037) (lf 8486340027006813945880) (lf 1677910037) (lf 1677910037)) (node (lf 69823350956063) (lf 1008916274136907848) (lf 69823350956063) (lf 69823350956063)) (node (lf 135805324288167) (lf 7010456379322219577356) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408231) (lf 999892582073499690) (lf 3408231) (lf 3408231))) (node (node (lf 10671579287) (lf 981870486714220572) (lf 10671579287) (lf 10671579287)) (node (lf 127007083520195) (lf 134705744773128) (lf 127007083520195) (lf 127007083520195)) (node (lf 1728691) (lf 7010456383720266088468) (lf 1728691) (lf 1728691)) (lf 1035913683047514123)))) (node (node (node (node (lf 286731) (lf 9060139060) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 94563771777068) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147913) (lf 1103478675795738646) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905775456441) (lf 747678907372978196) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 352267) (lf 1008911876090232843) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 112158642372660) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 134703462613062) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 1044925283838492698) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 1117019159478976523) (lf 1543675923) (lf 1543675923)) (node (lf 102266595197074) (lf 8265006138411358617658) (lf 102266595197074) (lf 102266595197074)) (node (lf 69825364418591) (lf 127555697967112) (lf 69825364418591) (lf 69825364418591)) (node (lf 3342663) (lf 891813892295540772) (lf 3342663) (lf 3342663))) (node (node (lf 85231410240267290920763402) (lf 83571340132376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197744825) (lf 1117004866230616140) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040878283) (lf 7305676342096147333132) (lf 16040878283) (lf 16040878283)) (node (lf 3219847) (lf 891820490707484740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 126453166161972) (lf 1597579) (lf 1597579)) (node (lf 434213) (lf 1008900880974118956) (lf 434213) (lf 434213)) (node (lf 14698504387) (lf 134703462531104) (lf 14698504387) (lf 14698504387)) (node (lf 2007261) (lf 6272586621870053474326) (lf 2007261) (lf 2007261))) (node (node (lf 95118293049477) (lf 1035940073541779532) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486540) (lf 1117015860944044084) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8120967255) (lf 5682263782215928414216) (lf 8120967255) (lf 8120967255)) (node (lf 3211559) (lf 909811792493494298) (lf 3211559) (lf 3211559))) (node (node (lf 46732801155093) (lf 7084324427007554584600) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115739) (lf 1008908579568877626) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510223393) (lf 6051198665889813790732) (lf 6510223393) (lf 6510223393)) (node (lf 3424597) (lf 828759099599880230) (lf 3424597) (lf 3424597))) (node (node (lf 1286173) (lf 85767544537116) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 1035951066443415638) (lf 13356277955) (lf 13356277955)) (node (lf 8523735119) (lf 7305766414088694906892) (lf 8523735119) (lf 8523735119)) (node (lf 774702701744422923) (lf 15570763856) (lf 774702701744422923) (lf 774702701744422923)))) (node (node (node (lf 10000343173) (lf 119856096297014) (lf 10000343173) (lf 10000343173)) (node (lf 1035923583015338118) (lf 119852807667764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 101166210834470) (lf 130305886822541) (lf 130305886822541)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 136348770959444) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1008911876090232886) (lf 12819243183) (lf 12819243183)) (node (lf 12691900407449786056728) (lf 693629111553441800) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3522861) (lf 104465953177632) (lf 3522861) (lf 3522861))) (node (node (lf 84023517438318590189256710) (lf 837753097467379736) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855786745484361882) (lf 105561572687936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 6272568601973985820684) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 999890383050244134) (lf 3318163) (lf 3318163))) (node (node (lf 990895282651824268) (lf 8043618171436002656284) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 112713432342723) (lf 16443572347) (lf 112713432342723) (lf 112713432342723)) (node (lf 811059) (lf 675621310113693716) (lf 811059) (lf 811059)) (node (lf 85770967089180) (lf 909835981749305414) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1368199) (lf 102263910219834) (lf 1368199) (lf 1368199)) (node (lf 12550774955) (lf 1008911876090232884) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 134701986218032) (lf 7449862223) (lf 7449862223)) (node (lf 3244301) (lf 891795194960723990) (lf 3244301) (lf 3244301))) (node (node (lf 1695919) (lf 1008926169741606923) (lf 1695919) (lf 1695919)) (node (lf 532529) (lf 136347495596086) (lf 532529) (lf 532529)) (node (lf 999920078253867162) (lf 6494001586253917896712) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3350935) (lf 130849266335776) (lf 3350935) (lf 3350935))) (node (node (lf 18143619751945) (lf 8486367048604578218008) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691405487) (lf 1008916274136924232) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726941351) (lf 8191048000041778364428) (lf 135805726941351) (lf 135805726941351)) (node (lf 3285391) (lf 909828291610361904) (lf 3285391) (lf 3285391))) (node (node (lf 14966579351) (lf 85770363371548) (lf 14966579351) (lf 14966579351)) (node (lf 1035937878814244998) (lf 134699569905676) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8523817079) (lf 765693303332274196) (lf 8523817079) (lf 8523817079)) (lf 85771236130844)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105557411659787) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 94566456131628) (lf 12013838499) (lf 12013838499)) (node (lf 1044945627757707400) (lf 1103490770423824406) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1153058410315284664) (lf 855785094202769428) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1400971) (lf 1116998268757737483) (lf 1400971) (lf 1400971)) (node (lf 130303739125925) (lf 126450682986548) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 134705073340496) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244315) (lf 7231889373497756303386) (lf 3244315) (lf 3244315))) (node (node (lf 10134659219) (lf 136348771008632) (lf 10134659219) (lf 10134659219)) (node (lf 169328347742228) (lf 918836587021303866) (lf 169328347742228) (lf 169328347742228)) (node (lf 105785658228184424395685918) (lf 1044939576281907208) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3342667) (lf 1071957877390688292) (lf 3342667) (lf 3342667))) (node (node (lf 102815008792731) (lf 9150593950447406153752) (lf 102815008792731) (lf 102815008792731)) (node (lf 869299194305118384) (lf 8456421460) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130857723248842) (lf 8781415867995595816972) (lf 130857723248842) (lf 130857723248842)) (node (lf 3441021) (lf 127556503666756) (lf 3441021) (lf 3441021)))) (node (node (node (lf 7158066364012550996100) (lf 102258474139659) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11544076450) (lf 1116987273641639980) (lf 11544076450) (lf 11544076450)) (node (lf 44535388921869) (lf 1103473179177041956) (lf 44535388921869) (lf 44535388921869)) (node (lf 1810621) (lf 747680004065984534) (lf 1810621) (lf 1810621))) (node (node (lf 6346382602072256233604) (lf 112158642372619) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 136347898544180) (lf 3288719403) (lf 3288719403)) (node (lf 8120885273) (lf 6493920521460625080328) (lf 8120885273) (lf 8120885273)) (node (lf 3457321) (lf 747687700647411744) (lf 3457321) (lf 3457321))) (node (node (lf 83418980840614172431630340) (lf 83566508015640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957843482) (lf 900825484362317888) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140752589668572) (lf 828743704692031500) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227993) (lf 882806693175001126) (lf 3227993) (lf 3227993))) (node (node (lf 18143888187405) (lf 1035913683047710748) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624729795) (lf 126452293746774) (lf 13624729795) (lf 13624729795)) (node (lf 16040911023) (lf 7453376395475658784780) (lf 16040911023) (lf 16040911023)) (node (lf 83572212285464) (lf 130857454469230) (lf 83572212285464) (lf 83572212285464)))) (node (node (node (lf 11074117765) (lf 126452897726518) (lf 11074117765) (lf 11074117765)) (node (lf 3288637449) (lf 8456159284) (lf 3288637449) (lf 3288637449)) (node (lf 1062970472097464460) (lf 134701315129382) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3350935) (lf 828759098526138390) (lf 3350935) (lf 3350935))) (node (node (lf 1187975) (lf 119852807929867) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 109956800512054) (lf 16040452267) (lf 16040452267)) (node (lf 12765696389844703002698) (lf 792708304429383688) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3473717) (lf 12348686368) (lf 3473717) (lf 3473717))) (node (node (lf 711652314142883974) (lf 83568655515672) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559213) (lf 8486511185782886891584) (lf 12953559213) (lf 12953559213)) (node (lf 13208400242012121219110) (lf 7453160222693544607756) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3514795) (lf 1044931881982099498) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 864776896133988380) (lf 4228128799) (lf 4228128799)) (node (lf 109964384813188) (lf 1103472077786349576) (lf 109964384813188) (lf 109964384813188)) (node (lf 2007267) (lf 828744804740546580) (lf 2007267) (lf 2007267)) (node (lf 837755301926486044) (lf 127558247759952) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 79791760533807327459983364) (lf 1035930175722176523) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417261) (lf 918844280247222324) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 134702926594110) (lf 14966972615) (lf 14966972615)) (node (lf 3162383) (lf 738675003700281370) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 1117012563684425818) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 136347495612470) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305051) (lf 8191102041038283653128) (lf 15101305051) (lf 15101305051)) (node (lf 3473729) (lf 828753601907441700) (lf 3473729) (lf 3473729))) (node (node (lf 84122774184073) (lf 8265042148516679974936) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565935583390) (lf 981894678385999944) (lf 105565935583390) (lf 105565935583390)) (node (lf 8781695141208057757862) (lf 765688905285763084) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3408241) (lf 1071957878195994672) (lf 3408241) (lf 3408241))) (node (node (lf 53328528777241) (lf 1116978477548617756) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120453701) (lf 1103478675124649996) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 81369229426708) (lf 8523800679) (lf 8523800679)) (lf 837764092583575563))))) (node (node (node (node (node (lf 90117) (lf 94563771711499) (lf 90117) (lf 90117)) (node (lf 87046200935750735069642768) (lf 1008892086894460956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899528713) (lf 1103475377126588436) (lf 4899528713) (lf 4899528713)) (node (lf 7986667575) (lf 7231862348601457147924) (lf 7986667575) (lf 7986667575))) (node (node (lf 7379382255801213173892) (lf 918839882200645643) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11068262641749675245580) (lf 1035937872303685684) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223437) (lf 16443572408) (lf 6510223437) (lf 6510223437)) (node (lf 3326223) (lf 882790193923620890) (lf 3326223) (lf 3326223))) (node (node (lf 3288604689) (lf 1035951066443415563) (lf 3288604689) (lf 3288604689)) (node (lf 105564995944592) (lf 123153758814262) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832738461) (lf 7305703361494888349704) (lf 14832738461) (lf 14832738461)) (node (lf 3227973) (lf 828755800930730020) (lf 3227973) (lf 3227973))) (node (node (lf 84122707067016) (lf 1035911484024717336) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738356162593) (lf 1117004865827668044) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093896) (lf 828752500785184780) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359091) (lf 8781541988576371720240) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597573) (lf 9328820276) (lf 1597573) (lf 1597573)) (node (lf 12013887651) (lf 9150422824656682041388) (lf 12013887651) (lf 12013887651)) (node (lf 12175202411205714526218) (lf 101165405528090) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007675) (lf 855765298430066708) (lf 1007675) (lf 1007675))) (node (node (lf 81000833945388945089052676) (lf 109960223178824) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511117) (lf 126450683002932) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839052823) (lf 5460866824533992112136) (lf 5839052823) (lf 5839052823)) (node (lf 3490077) (lf 8191147086930162090010) (lf 3490077) (lf 3490077))) (node (node (lf 12013723795) (lf 702645110390882328) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1008908577555529786) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708908190) (lf 1044943974328483848) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3539277) (lf 891802891542118436) (lf 3539277) (lf 3539277))) (node (node (lf 102815008776339) (lf 774704903452196892) (lf 102815008776339) (lf 102815008776339)) (node (lf 1153027620096901296) (lf 1117015860944044116) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1941709) (lf 855785093665898508) (lf 1941709) (lf 1941709)) (node (lf 3383707) (lf 127556637884486) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 112159514787894) (lf 4630585349) (lf 4630585349)) (node (lf 6912598055) (lf 1116987274044571692) (lf 6912598055) (lf 6912598055)) (node (lf 1495237412451287052) (lf 1103490771363348516) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 14093884496544902398014) (lf 6125057705276382412822) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 139275) (lf 119852807913483) (lf 139275) (lf 139275)) (node (lf 4228243499) (lf 1035930175722176566) (lf 4228243499) (lf 4228243499)) (node (lf 5704851481) (lf 6124994647185017716744) (lf 5704851481) (lf 5704851481)) (node (lf 3260715) (lf 792724797103849504) (lf 3260715) (lf 3260715))) (node (node (lf 85772108734610) (lf 83568521281560) (lf 85772108734610) (lf 85772108734610)) (node (lf 105015911276699) (lf 1008911876090396736) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892579) (lf 666609716033650700) (lf 1892579) (lf 1892579)) (node (lf 3440987) (lf 127555698212902) (lf 3440987) (lf 3440987))) (node (node (lf 121506572230797) (lf 85767544553500) (lf 121506572230797) (lf 121506572230797)) (node (lf 8338874188302428700867) (lf 1035947769519194202) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 24696717360) (lf 8191264172823892541452) (lf 24696717360) (lf 24696717360)) (node (lf 83572212531224) (lf 127556100161598) (lf 83572212531224) (lf 83572212531224)))) (node (node (node (lf 7231862348606289805445) (lf 864793387331960843) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90067113590792198824411146) (lf 1116994970222805044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 101166479269930) (lf 6376005711) (lf 6376005711)) (node (lf 3178761) (lf 999900282413105174) (lf 3178761) (lf 3178761))) (node (node (lf 1433739) (lf 126452897726550) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 1008918473160097846) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610379350219) (lf 127552475889672) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522871) (lf 127556100014112) (lf 3522871) (lf 3522871))) (node (node (lf 1253401) (lf 837753099212242968) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 1116998269160849472) (lf 69823350956091) (lf 69823350956091)) (node (lf 131407277777095) (lf 6125012663782550487052) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506533) (lf 127555698245674) (lf 3506533) (lf 3506533))) (node (node (lf 4228112407) (lf 900805693018800156) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 1103490769484300296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023603) (lf 6125012668180596998164) (lf 2023603) (lf 2023603)) (lf 85767678558219)))) (node (node (node (node (lf 155655) (lf 1116987273641295883) (lf 155655) (lf 155655)) (node (lf 87046201075363972785569808) (lf 94561624293420) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 5436416009) (lf 134705744871444) (lf 5436416009) (lf 5436416009)) (node (lf 25233924214) (lf 1044925283435839508) (lf 25233924214) (lf 25233924214))) (node (node (lf 1138699) (lf 105558888153099) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 112155958018100) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5839167571) (lf 134703328395332) (lf 5839167571) (lf 5839167571)) (node (lf 3162391) (lf 6272631660065350516762) (lf 3162391) (lf 3162391))) (node (node (lf 11879456909) (lf 123154363039840) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 7527136375461634375738) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701911) (lf 891813890416492552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211591) (lf 8191147092427720228900) (lf 3211591) (lf 3211591))) (node (node (lf 101165338624136) (lf 1008889885857857560) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691421881) (lf 9150593979034708475980) (lf 106115691421881) (lf 106115691421881)) (node (lf 16040960227) (lf 1044926382410612748) (lf 16040960227) (lf 16040960227)) (node (lf 3449251) (lf 104465953325118) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 123154631229492) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 864785694911365164) (lf 303139) (lf 303139)) (node (lf 13758980291) (lf 134701985955872) (lf 13758980291) (lf 13758980291)) (node (lf 2105565) (lf 999880487445594132) (lf 2105565) (lf 2105565))) (node (node (lf 95118293082253) (lf 112155958018059) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 1117012562409111604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8120885333) (lf 6272523563778688778248) (lf 8120885333) (lf 8120885333)) (node (lf 3244321) (lf 127555698114586) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 9150287705672744402968) (lf 1220629) (lf 1220629)) (node (lf 16644513944) (lf 9150566947541339553850) (lf 16644513944) (lf 16644513944)) (node (lf 6510338129) (lf 5534689831825006821388) (lf 6510338129) (lf 6510338129)) (node (lf 3260753) (lf 127554355331108) (lf 3260753) (lf 3260753))) (node (node (lf 8043492070650799079562) (lf 837755296490618908) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 136347898544212) (lf 5033746499) (lf 5033746499)) (node (lf 8523735143) (lf 101164465651724) (lf 8523735143) (lf 8523735143)) (node (lf 3539327) (lf 127556906319946) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630683653) (lf 5771804683) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 112155286749236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793849485) (lf 1103512761596231716) (lf 121509793849485) (lf 121509793849485)) (node (lf 17248821441) (lf 738672807629848598) (lf 17248821441) (lf 17248821441))) (node (node (lf 253963) (lf 126450682986507) (lf 253963) (lf 253963)) (node (lf 7449600047) (lf 105558753935414) (lf 7449600047) (lf 7449600047)) (node (lf 8120967193) (lf 7305586267904576503816) (lf 8120967193) (lf 8120967193)) (node (lf 3440941) (lf 101166881308704) (lf 3440941) (lf 3440941))) (node (node (lf 1237015) (lf 1035911484024455192) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 981890277923536960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 23891558436) (lf 5682272791614206427148) (lf 23891558436) (lf 23891558436)) (node (lf 3162463) (lf 1044939578295173158) (lf 3162463) (lf 3162463))) (node (node (lf 990895282651873428) (lf 85770363125788) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5704851525) (lf 1117015861346893920) (lf 5704851525) (lf 5704851525)) (node (lf 1007715) (lf 8781650055176219508748) (lf 1007715) (lf 1007715)) (node (lf 1116976279532273688) (lf 1044943978355015748) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 581639) (lf 102263910203450) (lf 581639) (lf 581639)) (node (lf 11745468587) (lf 105558753935412) (lf 11745468587) (lf 11745468587)) (node (lf 7449731147) (lf 1103489672657010736) (lf 7449731147) (lf 7449731147)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217))) (node (node (lf 1695879) (lf 9060728918) (lf 1695879) (lf 1695879)) (node (lf 4362477613) (lf 5772050486) (lf 4362477613) (lf 4362477613)) (node (lf 122610245001371) (lf 828752500516749320) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473723) (lf 108857020432416) (lf 3473723) (lf 3473723))) (node (node (lf 18143619768329) (lf 9150422813661565763608) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 1117002666804412488) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 7231817308207136849932) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424615) (lf 855785096081817648) (lf 3424615) (lf 3424615))) (node (node (lf 12819095707) (lf 1008892084881096732) (lf 12819095707) (lf 12819095707)) (node (lf 127007486189767) (lf 1103512759717183496) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108019663920054450) (lf 693635711844433940) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1116978477548142603)))) (node (node (node (node (lf 548875) (lf 3624304651) (lf 548875) (lf 548875)) (node (lf 3422904355) (lf 1008900880973856812) (lf 3422904355) (lf 3422904355)) (node (lf 128106595131529) (lf 134702523662358) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303956185273) (lf 1044926382947483668) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 614411) (lf 1035933476472012864) (lf 614411) (lf 614411)) (node (lf 130304007577771) (lf 5772050484) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569875) (lf 1103503967784779846) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 828753601236353050) (lf 3326231) (lf 3326231))) (node (node (lf 1812111379) (lf 1117019160754192486) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856932) (lf 8486367067296275890234) (lf 169328347856932) (lf 169328347856932)) (node (lf 105785658228184424664186958) (lf 1071957875511640072) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3162443) (lf 101166076264484) (lf 3162443) (lf 3162443))) (node (node (lf 85232590831888008332066826) (lf 8265123213309972791320) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744817) (lf 123151745466452) (lf 141300197744817) (lf 141300197744817)) (node (lf 16040878251) (lf 7453250294686092181516) (lf 16040878251) (lf 16040878251)) (node (lf 3375485) (lf 909834889216999492) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1335443) (lf 136347495333899) (lf 1335443) (lf 1335443)) (node (lf 303109) (lf 1116987273641623596) (lf 303109) (lf 303109)) (node (lf 8043708269824413548682) (lf 16442327072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007229) (lf 828747003898052630) (lf 2007229) (lf 2007229))) (node (node (lf 112710479093893) (lf 1035940071326973963) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 123153758814260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6510272537) (lf 666607513789169672) (lf 6510272537) (lf 6510272537)) (node (lf 3227943) (lf 999883785980477466) (lf 3227943) (lf 3227943))) (node (node (lf 46732801187861) (lf 774702704428941336) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 9150620990736868098106) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 6124985642184786214924) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3490133) (lf 7305703377987562766374) (lf 3490133) (lf 3490133))) (node (node (lf 18143888236565) (lf 85767678754844) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 1117015860944044118) (lf 13624713411) (lf 13624713411)) (node (lf 8523735087) (lf 7453340366678639755276) (lf 8523735087) (lf 8523735087)) (node (lf 83571943833624) (lf 130854232637520) (lf 83571943833624) (lf 83571943833624)))) (node (node (node (lf 11074084997) (lf 123154362794038) (lf 11074084997) (lf 11074084997)) (node (lf 3288653861) (lf 123151745204276) (lf 3288653861) (lf 3288653861)) (node (lf 1062970472097464516) (lf 1103489671985922086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3227907) (lf 747680006884605974) (lf 3227907) (lf 3227907))) (node (node (lf 647215) (lf 9060728916) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1035933474257109046) (lf 16040468655) (lf 16040468655)) (node (lf 12691900407449651839000) (lf 693629114774667272) (lf 12691900407449651839000) (lf 12691900407449651839000)) (node (lf 3375413) (lf 107764488110112) (lf 3375413) (lf 3375413))) (node (node (lf 84023517546404981246148614) (lf 864774695634255896) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559227) (lf 8265123235300205346880) (lf 12953559227) (lf 12953559227)) (node (lf 65428391780423) (lf 6493929530858903093260) (lf 65428391780423) (lf 65428391780423)) (node (lf 3342687) (lf 127554489548838) (lf 3342687) (lf 3342687))) (node (node (lf 1302559) (lf 9150422815860589019164) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1103458883646619656) (lf 112713432342661) (lf 112713432342661)) (node (lf 679987) (lf 6051207677487115059220) (lf 679987) (lf 679987)) (node (lf 85771235524636) (lf 999907975236288582) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1630343) (lf 981886979388424203) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 1035933474257109044) (lf 12550791339) (lf 12550791339)) (node (lf 13893198023) (lf 134705745100848) (lf 13893198023) (lf 13893198023)) (node (lf 3260685) (lf 8781541974282720559126) (lf 3260685) (lf 3260685))) (node (node (lf 7600842271574581133446) (lf 1008926172627337306) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 401425) (lf 8456405046) (lf 401425) (lf 401425)) (node (lf 999920078253801626) (lf 828753600028393480) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375425) (lf 127558247759904) (lf 3375425) (lf 3375425))) (node (node (lf 2214797333) (lf 864774699795087384) (lf 2214797333) (lf 2214797333)) (node (lf 106115691405471) (lf 1117002666804428872) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143297191) (lf 8781343810401557757964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309935) (lf 101166881570864) (lf 3309935) (lf 3309935))) (node (node (lf 14966841503) (lf 981870486714236956) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177416278150) (lf 1103472078054785036) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121147495) (lf 792714901499150356) (lf 8121147495) (lf 8121147495)) (lf 94561490010123)))) (node (node (node (node (lf 1106053) (lf 109960223064116) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 864785690750533676) (lf 15235063971) (lf 15235063971)) (node (lf 127556839325832) (lf 134700241387542) (lf 127556839325832) (lf 127556839325832)) (node (lf 1121531563521933496) (lf 101165002522644) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1663115) (lf 105562176995392) (lf 1663115) (lf 1663115)) (node (lf 103915460059277) (lf 136347495596084) (lf 103915460059277) (lf 103915460059277)) (node (lf 5839151175) (lf 16443572304) (lf 5839151175) (lf 5839151175)) (node (lf 3277083) (lf 7453250302382673575962) (lf 3277083) (lf 3277083))) (node (node (lf 10403094675) (lf 6346382606463792283672) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 102260353433658) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025195727) (lf 7305793433487435923464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375437) (lf 855774094523088932) (lf 3375437) (lf 3375437))) (node (node (lf 120407194837147) (lf 1008889887871205400) (lf 120407194837147) (lf 120407194837147)) (node (lf 9445602264933595545776) (lf 1008926169741606996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857723248810) (lf 828759097855049740) (lf 130857723248810) (lf 130857723248810)) (node (lf 3473789) (lf 1071964475802632260) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1089541) (lf 102263909990454) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 9150566939844758159404) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 1103478676735262756) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153055660864929980) (lf 101165136347158) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 7526974222789667537028) (lf 5772050439) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 918836583665713206) (lf 3288719399) (lf 3288719399)) (node (lf 6510256201) (lf 7010429355525432049672) (lf 6510256201) (lf 6510256201)) (node (lf 3522857) (lf 792723697592205344) (lf 3522857) (lf 3522857))) (node (node (lf 86321931657363) (lf 837753097467363352) (lf 86321931657363) (lf 86321931657363)) (node (lf 11585104749883086422042) (lf 8265042170506912530496) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17181712606) (lf 7010429357724455305228) (lf 17181712606) (lf 17181712606)) (node (lf 3277145) (lf 891813892429758502) (lf 3277145) (lf 3277145))) (node (node (lf 1279039888305635340) (lf 1116978477548339228) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161600707) (lf 136347898544214) (lf 14161600707) (lf 14161600707)) (node (lf 131407076245678) (lf 891789697402585100) (lf 131407076245678) (lf 131407076245678)) (node (lf 837753102903230488) (lf 882809985938522174) (lf 837753102903230488) (lf 837753102903230488)))) (node (node (node (lf 13221601413) (lf 136348770959414) (lf 13221601413) (lf 13221601413)) (node (lf 162730942447652) (lf 864793387331960884) (lf 162730942447652) (lf 162730942447652)) (node (lf 1062970472097415308) (lf 1103503965637296166) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3449251) (lf 8781442895090918227990) (lf 3449251) (lf 3449251))) (node (node (lf 1302673) (lf 119856096297046) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 109956934729782) (lf 12819226791) (lf 12819226791)) (node (lf 12765696389844703002650) (lf 101164196823048) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3506485) (lf 122058139484192) (lf 3506485) (lf 3506485))) (node (node (lf 711652314142883974) (lf 1008889885857595416) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953559197) (lf 9150593972437638709312) (lf 12953559197) (lf 12953559197)) (node (lf 13208400238163494748198) (lf 675616915288408076) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 855785095679164458) (lf 3375461) (lf 3375461))) (node (node (lf 6375612447) (lf 8043645193033766928412) (lf 6375612447) (lf 6375612447)) (node (lf 112163408068740) (lf 1103473177297993736) (lf 112163408068740) (lf 112163408068740)) (node (lf 2007251) (lf 7010438369321756573716) (lf 2007251) (lf 2007251)) (node (lf 864776894657298443) (lf 1071984269562069086) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 84122371432581) (lf 1116994970222805003) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941055131685) (lf 109956800512052) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714439) (lf 134703329247300) (lf 16040714439) (lf 16040714439)) (node (lf 3211535) (lf 747682203089240090) (lf 3211535) (lf 3211535))) (node (node (lf 5435957261) (lf 119855828156506) (lf 5435957261) (lf 5435957261)) (node (lf 105564995961004) (lf 8456421430) (lf 105564995961004) (lf 105564995961004)) (node (lf 14832853197) (lf 1044926382142177288) (lf 14832853197) (lf 14832853197)) (node (lf 3506497) (lf 7010510435711887654948) (lf 3506497) (lf 3506497))) (node (node (lf 101715094462613) (lf 918817892505059352) (lf 101715094462613) (lf 101715094462613)) (node (lf 864796144299262110) (lf 9150593976835685220424) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076843046387410583718) (lf 101164465258508) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3441009) (lf 7453340386469849055280) (lf 3441009) (lf 3441009))) (node (node (lf 53328528777233) (lf 85770363387932) (lf 53328528777233) (lf 53328528777233)) (node (lf 4899528773) (lf 909804098797781004) (lf 4899528773) (lf 4899528773)) (node (lf 8523800663) (lf 999880487445200916) (lf 8523800663) (lf 8523800663)) (lf 837764098019508268))))) (node (node (node (node (node (lf 155653) (lf 981879282806915083) (lf 155653) (lf 155653)) (node (lf 87046201075363972919820312) (lf 9150620974244193681436) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 5436416069) (lf 1103478675661520916) (lf 5436416069) (lf 5436416069)) (node (lf 16712130791) (lf 7305649324896429572116) (lf 16712130791) (lf 16712130791))) (node (node (lf 900799099506311300) (lf 105562176651328) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1351106279510458404) (lf 1117002666804314164) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6510223433) (lf 134706147819630) (lf 6510223433) (lf 6510223433)) (node (lf 3195157) (lf 84667764310042) (lf 3195157) (lf 3195157))) (node (node (lf 5436088337) (lf 1117015861950873696) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 1117019159478976566) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 1044931879700398088) (lf 1826911) (lf 1826911)) (node (lf 3260741) (lf 1044928583044513828) (lf 3260741) (lf 3260741))) (node (node (lf 101165338640532) (lf 1116976278525345816) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926223028272) (lf 1035940071327055948) (lf 175926223028272) (lf 175926223028272)) (node (lf 16644907238) (lf 1044925282898968588) (lf 16644907238) (lf 16644907238)) (node (lf 3252619) (lf 999895880608383024) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1138823) (lf 9060401204) (lf 1138823) (lf 1138823)) (node (lf 15235113123) (lf 864785692227010604) (lf 15235113123) (lf 15235113123)) (node (lf 12175256455500754599946) (lf 909811795379175450) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3113082) (lf 7453367392674450538516) (lf 3113082) (lf 3113082))) (node (node (lf 81000834017446539126980612) (lf 1008916276754251848) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 136347495612468) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641372183) (lf 5682227753418909384712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 882806692369694746) (lf 3522845) (lf 3522845))) (node (node (lf 14161207443) (lf 702645110525100056) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184537) (lf 1035930175722405946) (lf 136902151184537) (lf 136902151184537)) (node (lf 123160269275294) (lf 999873890375827464) (lf 123160269275294) (lf 123160269275294)) (node (lf 3178833) (lf 1044943976207532068) (lf 3178833) (lf 3178833))) (node (node (lf 120409073901723) (lf 8486276978811053899804) (lf 120409073901723) (lf 120409073901723)) (node (lf 1597507) (lf 123153758814292) (lf 1597507) (lf 1597507)) (node (lf 1941677) (lf 882806691430170636) (lf 1941677) (lf 1941677)) (node (lf 3408255) (lf 1071965575314260038) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 9060384822) (lf 1409392645) (lf 1409392645)) (node (lf 6912663591) (lf 102258474139700) (lf 6912663591) (lf 6912663591)) (node (lf 1495239061920055308) (lf 134701180911652) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 14093884496544365527102) (lf 6272631657866327261206) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 253969) (lf 123154362794068) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 1116994970222805046) (lf 7449468971) (lf 7449468971)) (node (lf 8120868889) (lf 6493929528659879837704) (lf 8120868889) (lf 8120868889)) (node (lf 3309867) (lf 101166210138144) (lf 3309867) (lf 3309867))) (node (node (lf 83572884127876) (lf 83568655499288) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 1035933474257272896) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859779) (lf 8191020978444014092300) (lf 1859779) (lf 1859779)) (node (lf 3473755) (lf 1071957877524906022) (lf 3473755) (lf 3473755))) (node (node (lf 103914386137229) (lf 85767678771228) (lf 103914386137229) (lf 103914386137229)) (node (lf 1613893) (lf 1117012562812010586) (lf 1613893) (lf 1613893)) (node (lf 974947) (lf 1044946173620207628) (lf 974947) (lf 974947)) (node (lf 83571944112152) (lf 1044957172092092478) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 73735) (lf 918836583665713163) (lf 73735) (lf 73735)) (node (lf 10994466657705893576714) (lf 102263037575220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 909820591472197674) (lf 7449747535) (lf 7449747535)) (node (lf 3211529) (lf 127555698081814) (lf 3211529) (lf 3211529))) (node (node (lf 1695883) (lf 126450683002891) (lf 1695883) (lf 1695883)) (node (lf 4362477615) (lf 1035940071326974006) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350171) (lf 6125057697579801018376) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359035) (lf 891820483057057824) (lf 3359035) (lf 3359035))) (node (node (lf 18143619768341) (lf 837753099346460696) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 9150503904843137646664) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407277777063) (lf 6272586616372495335436) (lf 131407277777063) (lf 131407277777063)) (node (lf 3539301) (lf 7453340383171314171946) (lf 3539301) (lf 3539301))) (node (node (lf 6375596055) (lf 9150503880653881835548) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 1103492968507588616) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859795) (lf 6272586620770541846548) (lf 1859795) (lf 1859795)) (lf 85771235803164)))) (node (node (node (node (lf 548871) (lf 1116987274916986924) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 864785690750517292) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 134700240994326) (lf 128106595147973) (lf 128106595147973)) (node (lf 141303956300009) (lf 6494001592850987663380) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 106507) (lf 981890277923356683) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1008918473160097844) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6107603027) (lf 134705745264708) (lf 6107603027) (lf 6107603027)) (node (lf 3211543) (lf 6493992588950267789338) (lf 3211543) (lf 3211543))) (node (node (lf 11879456905) (lf 123153758814219) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 864793388674187322) (lf 12550824099) (lf 12550824099)) (node (lf 69825364451415) (lf 101164197216264) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227975) (lf 1044931881579446308) (lf 3227975) (lf 3227975))) (node (node (lf 1269787) (lf 1035911484024733720) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 9150621000632472748108) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040960203) (lf 828755799320117260) (lf 16040960203) (lf 16040960203)) (node (lf 3473785) (lf 999903583229689918) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204363) (lf 126452897726516) (lf 1204363) (lf 1204363)) (node (lf 3557138469) (lf 9150503889449974857772) (lf 3557138469) (lf 3557138469)) (node (lf 14698520779) (lf 16443179040) (lf 14698520779) (lf 14698520779)) (node (lf 2105533) (lf 693636808134836246) (lf 2105533) (lf 2105533))) (node (node (lf 112710479126669) (lf 981896874993221643) (lf 112710479126669) (lf 112710479126669)) (node (lf 8707709976289488486564) (lf 119855223881780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167513) (lf 6493884492663606050824) (lf 5839167513) (lf 5839167513)) (node (lf 3277089) (lf 855768596964950042) (lf 3277089) (lf 3277089))) (node (node (lf 29139004497941) (lf 702645113209454616) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261784) (lf 8486511182484352008250) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510338081) (lf 5682263784414951669772) (lf 6510338081) (lf 6510338081)) (node (lf 3342673) (lf 1044957170347261988) (lf 3342673) (lf 3342673))) (node (node (lf 8043618172539944263818) (lf 864776894657495068) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5570617411) (lf 1035947767908483158) (lf 5570617411) (lf 5570617411)) (node (lf 7449927759) (lf 127555697999884) (lf 7449927759) (lf 7449927759)) (node (lf 702645113813434392) (lf 1071967774337515594) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 4630814725) (lf 9328836662) (lf 4630814725) (lf 4630814725)) (node (lf 126455045701766) (lf 5637586996) (lf 126455045701766) (lf 126455045701766)) (node (lf 130305886871693) (lf 1103478676869480486) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303889002688) (lf 1044925283570057238) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 385035) (lf 136348502523988) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 105558888153142) (lf 11879702699) (lf 11879702699)) (node (lf 12691792315561036808216) (lf 675614716265152520) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3457325) (lf 96762392346656) (lf 3457325) (lf 3457325))) (node (node (lf 47832447000599) (lf 1116976278525083672) (lf 47832447000599) (lf 47832447000599)) (node (lf 855787295844155546) (lf 1008911876090413120) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 195719646969892) (lf 675616912067182604) (lf 195719646969892) (lf 195719646969892)) (node (lf 3244383) (lf 882796791798988838) (lf 3244383) (lf 3244383))) (node (node (lf 990895282651873420) (lf 7084387479601361141788) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5704884293) (lf 1117019159881777254) (lf 5704884293) (lf 5704884293)) (node (lf 1007699) (lf 1071984264059142156) (lf 1007699) (lf 1007699)) (node (lf 83571944439832) (lf 999906875724660804) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 1122439) (lf 102263641784378) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 105558888153140) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989319) (lf 1103490772168654896) (lf 6375989319) (lf 6375989319)) (node (lf 3178765) (lf 7453367393773962166294) (lf 3178765) (lf 3178765))) (node (node (lf 1433759) (lf 8456421387) (lf 1433759) (lf 1433759)) (node (lf 401453) (lf 123151745450038) (lf 401453) (lf 401453)) (node (lf 120410684874907) (lf 7305649318299359805448) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506491) (lf 122052099571744) (lf 3506491) (lf 3506491))) (node (node (lf 2214797335) (lf 837753102030815256) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705567) (lf 109959619182664) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407143526599) (lf 7453178237092054122508) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457383) (lf 882806693846089776) (lf 3457383) (lf 3457383))) (node (node (lf 14966579355) (lf 1035913683047972892) (lf 14966579355) (lf 14966579355)) (node (lf 927851487757353094) (lf 1103463281961631756) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040053) (lf 738671705165398036) (lf 2040053) (lf 2040053)) (lf 1116978478823964700)))) (node (node (node (node (lf 286739) (lf 102258474123275) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 1035922479140732972) (lf 11208532131) (lf 11208532131)) (node (lf 127556839325892) (lf 101165137092630) (lf 127556839325892) (lf 127556839325892)) (node (lf 1153058410315284712) (lf 828759098391920660) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1155211) (lf 1035933474257109003) (lf 1155211) (lf 1155211)) (node (lf 103915460059301) (lf 119852807913524) (lf 103915460059301) (lf 103915460059301)) (node (lf 119860928987282) (lf 134705745281094) (lf 119860928987282) (lf 119860928987282)) (node (lf 3162395) (lf 747682205907861530) (lf 3162395) (lf 3162395))) (node (node (lf 1812127763) (lf 126452293746699) (lf 1812127763) (lf 1812127763)) (node (lf 169328347856916) (lf 9150449853951027707962) (lf 169328347856916) (lf 169328347856916)) (node (lf 105784551419033653416149022) (lf 855758701360300040) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195211) (lf 999900283352629284) (lf 3195211) (lf 3195211))) (node (node (lf 85232590957989897410068490) (lf 981868290106933272) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171377) (lf 126450683002964) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040681643) (lf 8191120057635816423436) (lf 16040681643) (lf 16040681643)) (node (lf 3391869) (lf 107764488208452) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1597587) (lf 136348770959412) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 1008900880974135340) (lf 3557138469) (lf 3557138469)) (node (lf 1679437) (lf 134705073340448) (lf 1679437) (lf 1679437)) (node (lf 1941725) (lf 7010456384819777716246) (lf 1941725) (lf 1941725))) (node (node (lf 112711552835717) (lf 1117004865827602443) (lf 112711552835717) (lf 112711552835717)) (node (lf 8707709976289488437388) (lf 1117019159478976564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8120885321) (lf 6051198663690790535176) (lf 8120885321) (lf 8120885321)) (node (lf 3260711) (lf 127553684242458) (lf 3260711) (lf 3260711))) (node (node (lf 83418980732527781374738436) (lf 8264916047727113371672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 1035930177333149754) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140752589668572) (lf 6272559594774731063308) (lf 140752589668572) (lf 140752589668572)) (node (lf 3178841) (lf 1044931881713664038) (lf 3178841) (lf 3178841))) (node (node (lf 18143888236557) (lf 981870486713958428) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 123153758814294) (lf 14161584323) (lf 14161584323)) (node (lf 13503584176538181550126) (lf 855760900383555596) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 83572212269080) (lf 127558248497246) (lf 83572212269080) (lf 83572212269080)))) (node (node (node (lf 13221568645) (lf 123151745204235) (lf 13221568645) (lf 13221568645)) (node (lf 2617548809) (lf 126450682740788) (lf 2617548809) (lf 2617548809)) (node (lf 990904631520952460) (lf 1103490771497566246) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260675) (lf 8191102048734865047574) (lf 3260675) (lf 3260675))) (node (node (lf 81605370723245044590002182) (lf 8456405003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1116998268757737526) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 738665108095631368) (lf 1794139) (lf 1794139)) (node (lf 3391797) (lf 108863999754272) (lf 3391797) (lf 3391797))) (node (node (lf 84023517546408279848181766) (lf 918817891968008216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685107373) (lf 8486484164185122619456) (lf 12685107373) (lf 12685107373)) (node (lf 61029808136231) (lf 7010438364923710062604) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408225) (lf 1044957170481479718) (lf 3408225) (lf 3408225))) (node (node (lf 2214846491) (lf 837755301054070812) (lf 2214846491) (lf 2214846491)) (node (lf 112163609419970) (lf 666607519896076296) (lf 112163609419970) (lf 112163609419970)) (node (lf 13651140118577370775602) (lf 6124994653782087483412) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 85771235541020) (lf 127556637032518) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 1122313) (lf 1008908580172857402) (lf 1122313) (lf 1122313)) (node (lf 12550758563) (lf 1116998268757737524) (lf 12550758563) (lf 12550758563)) (node (lf 14966972619) (lf 127555160989744) (lf 14966972619) (lf 14966972619)) (node (lf 3293453) (lf 909809593470238742) (lf 3293453) (lf 3293453))) (node (node (lf 1187857) (lf 1035947767908483083) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 123151745466422) (lf 106114751783085) (lf 106114751783085)) (node (lf 990912328639266970) (lf 7305658325498614562824) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3408193) (lf 130857453862944) (lf 3408193) (lf 3408193))) (node (node (lf 1677893641) (lf 900803493995544600) (lf 1677893641) (lf 1677893641)) (node (lf 864796144299262110) (lf 109959619199048) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9076870068535266394310) (lf 738667307118886924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342703) (lf 999900284157935664) (lf 3342703) (lf 3342703))) (node (node (lf 53328528793625) (lf 1008892084881113116) (lf 53328528793625) (lf 53328528793625)) (node (lf 1035941177349128326) (lf 1103473177566429196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147479) (lf 101165002129428) (lf 8121147479) (lf 8121147479)) (lf 94561624227851)))) (node (node (node (node (lf 1138821) (lf 112155286732811) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 94563637575724) (lf 11476983971) (lf 11476983971)) (node (lf 127556839309448) (lf 1103503964563554326) (lf 127556839309448) (lf 127556839309448)) (node (lf 1153058410180968632) (lf 999900282278887444) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1155085) (lf 105561572507659) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 8456405044) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376054855) (lf 134706147213392) (lf 6376054855) (lf 6376054855)) (node (lf 3326235) (lf 765696604417376282) (lf 3326235) (lf 3326235))) (node (node (lf 12013707411) (lf 702645108243398680) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1008908577555513402) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373646) (lf 882780299124572168) (lf 123160269373646) (lf 123160269373646)) (node (lf 3391821) (lf 8191210142822503530532) (lf 3391821) (lf 3391821))) (node (node (lf 102814874558611) (lf 1116976278928293912) (lf 102814874558611) (lf 102814874558611)) (node (lf 1153027620231151800) (lf 1035947767908483156) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130857723052202) (lf 792710505600253964) (lf 130857723052202) (lf 130857723052202)) (node (lf 3506557) (lf 909835988728627270) (lf 3506557) (lf 3506557)))) (node (node (node (lf 872488965) (lf 105562176487478) (lf 872488965) (lf 872488965)) (node (lf 11074289796) (lf 8486511174787770613804) (lf 11074289796) (lf 11074289796)) (node (lf 44535388872717) (lf 792723702625468452) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826438225983) (lf 855766396733489174) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7527046280383705464964) (lf 9060401236) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 102260219002934) (lf 4228259887) (lf 4228259887)) (node (lf 8120967253) (lf 7305577260705321746440) (lf 8120967253) (lf 8120967253)) (node (lf 3162411) (lf 101166075904032) (lf 3162411) (lf 3162411))) (node (node (lf 86321931657349) (lf 864774695634239512) (lf 86321931657349) (lf 86321931657349)) (node (lf 105016045559963) (lf 8265060184905422045248) (lf 105016045559963) (lf 105016045559963)) (node (lf 17181712604) (lf 7231790286609372577804) (lf 17181712604) (lf 17181712604)) (node (lf 3342681) (lf 909828290939273254) (lf 3342681) (lf 3342681))) (node (node (lf 1279038238836817932) (lf 85770363109404) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15235342531) (lf 8486511200076538052698) (lf 15235342531) (lf 15235342531)) (node (lf 7449747505) (lf 8191246158425383026700) (lf 7449747505) (lf 7449747505)) (node (lf 864774695634010123) (lf 891817185193279550) (lf 864774695634010123) (lf 864774695634010123)))) (node (node (node (lf 11074183301) (lf 9060728886) (lf 11074183301) (lf 11074183301)) (node (lf 162730271342600) (lf 918836583665713204) (lf 162730271342600) (lf 162730271342600)) (node (lf 1695823) (lf 134705745018918) (lf 1695823) (lf 1695823)) (node (lf 3482023) (lf 855785094336987158) (lf 3482023) (lf 3482023))) (node (node (lf 1433745) (lf 123154362794070) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1008916274136809526) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844702937114) (lf 891787497707929608) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522869) (lf 15570763808) (lf 3522869) (lf 3522869))) (node (node (lf 83573018345606) (lf 1035911484024471576) (lf 83573018345606) (lf 83573018345606)) (node (lf 12684992669) (lf 1008911878103760960) (lf 12684992669) (lf 12684992669)) (node (lf 131407277777123) (lf 8191029985643268849676) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391845) (lf 891813892698193962) (lf 3391845) (lf 3391845))) (node (node (lf 2080595991) (lf 8486367050803601473564) (lf 2080595991) (lf 2080595991)) (node (lf 112163609419908) (lf 1103478674856214536) (lf 112163609419908) (lf 112163609419908)) (node (lf 2007219) (lf 7305586274501646270484) (lf 2007219) (lf 2007219)) (lf 918820090991050763))) (node (node (node (lf 110511187370117) (lf 1116994971498381370) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 109956934729780) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040845519) (lf 134703463465030) (lf 16040845519) (lf 16040845519)) (node (lf 3244303) (lf 765696601867157530) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 119855223881739) (lf 2214731785) (lf 2214731785)) (node (lf 97318457409680) (lf 1117012562409111606) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853149) (lf 6494019600652427411464) (lf 14832853149) (lf 14832853149)) (node (lf 3522881) (lf 7305658340891777351716) (lf 3522881) (lf 3522881))) (node (node (lf 101715094462601) (lf 83568655761432) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565935485086) (lf 1008916276150272072) (lf 105565935485086) (lf 105565935485086)) (node (lf 9076870068535266164902) (lf 855760899175350284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457393) (lf 855780691592855600) (lf 3457393) (lf 3457393))) (node (node (lf 53330676293661) (lf 9150566931048665137180) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 1103512759985618956) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523800631) (lf 6125057704176870785044) (lf 8523800631) (lf 8523800631)) (lf 864785690750451723))))) (node (node (node (node (node (lf 286725) (lf 1008900880973791243) (lf 286725) (lf 286725)) (node (lf 87046201075363972919820304) (lf 1035913684658733084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 44535120437257) (lf 134702523645972) (lf 44535120437257) (lf 44535120437257)) (node (lf 16645021926) (lf 738671708118220820) (lf 16645021926) (lf 16645021926))) (node (node (lf 900803497552822404) (lf 105558753935371) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068262641749675245580) (lf 109959619084340) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553310987325458780586000) (lf 1103503967247908926) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3227925) (lf 999883785980084250) (lf 3227925) (lf 3227925))) (node (node (lf 5436219409) (lf 1117015860944044043) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 126452293746742) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 855785093397463048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 828759099465662500) (lf 3342661) (lf 3342661))) (node (node (lf 828746454143238280) (lf 83571340115992) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028256) (lf 9150566957436944203852) (lf 175926223028256) (lf 175926223028256)) (node (lf 15638249672) (lf 828753600296828940) (lf 15638249672) (lf 15638249672)) (node (lf 3375481) (lf 882809992917844030) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1204359) (lf 119852807651339) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 8486367059599694495788) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 120410416455883) (lf 134701180551200) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105589) (lf 882786896194338836) (lf 2105589) (lf 2105589))) (node (node (lf 81000834017453136398098442) (lf 1008916274136809483) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 103915460010125) (lf 8456421428) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510272597) (lf 630578716770140168) (lf 6510272597) (lf 6510272597)) (node (lf 3178785) (lf 101165405175834) (lf 3178785) (lf 3178785))) (node (node (lf 12013756563) (lf 8264843990133075312664) (lf 12013756563) (lf 12013756563)) (node (lf 12886417560) (lf 1116994970223034426) (lf 12886417560) (lf 12886417560)) (node (lf 122610177917086) (lf 127552476282888) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211601) (lf 8191264186018032074788) (lf 3211601) (lf 3211601))) (node (node (lf 120409073868947) (lf 9150359765465805717532) (lf 120409073868947) (lf 120409073868947)) (node (lf 4765294659) (lf 1117019159478976596) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 891813890684928012) (lf 15906480301) (lf 15906480301)) (node (lf 3441023) (lf 111063023091786) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 9328820278) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 105557411676212) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 121509793849541) (lf 1103503965503078436) (lf 121509793849541) (lf 121509793849541)) (node (lf 17249018081) (lf 6493992586751244533782) (lf 17249018081) (lf 17249018081))) (node (node (lf 647185) (lf 123151745449995) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 102263037575222) (lf 4228243495) (lf 4228243495)) (node (lf 8120967241) (lf 828744803935240200) (lf 8120967241) (lf 8120967241)) (node (lf 3375405) (lf 91264834125856) (lf 3375405) (lf 3375405))) (node (node (lf 85771907383428) (lf 981868287690702872) (lf 85771907383428) (lf 85771907383428)) (node (lf 102816351084699) (lf 1116998268757901376) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859747) (lf 1044916486805815308) (lf 1859747) (lf 1859747)) (node (lf 3490139) (lf 855775194034716710) (lf 3490139) (lf 3490139))) (node (node (lf 846763051944411276) (lf 1035913683047727132) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 9150621011627589025888) (lf 46734412161093) (lf 46734412161093)) (node (lf 974931) (lf 8781559983183671934988) (lf 974931) (lf 974931)) (node (lf 1008889888475185176) (lf 1071984267414585406) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 188423) (lf 102263641767994) (lf 188423) (lf 188423)) (node (lf 10994520702000933650442) (lf 900825483422728244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 134702523875376) (lf 5302214727) (lf 5302214727)) (node (lf 3227913) (lf 1071957876451164182) (lf 3227913) (lf 3227913))) (node (node (lf 1302663) (lf 136348502523990) (lf 1302663) (lf 1302663)) (node (lf 401455) (lf 1117004865827602486) (lf 401455) (lf 401455)) (node (lf 121510733373595) (lf 6272631650169745866760) (lf 121510733373595) (lf 121510733373595)) (node (lf 3391803) (lf 107757508788256) (lf 3391803) (lf 3391803))) (node (node (lf 13745439023113) (lf 8264979098121896673304) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 109956934828104) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805324288199) (lf 828747003226963980) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359079) (lf 8191210146121038413866) (lf 3359079) (lf 3359079))) (node (node (lf 6375858207) (lf 85767679016988) (lf 6375858207) (lf 6375858207)) (node (lf 113812943986883) (lf 134699301863432) (lf 113812943986883) (lf 113812943986883)) (node (lf 1859763) (lf 828747003763834900) (lf 1859763) (lf 1859763)) (lf 981870486713761803)))) (node (node (node (node (lf 155659) (lf 94566456066059) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 94563637559340) (lf 2885984291) (lf 2885984291)) (node (lf 110514274869385) (lf 1103472078725873686) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303956299961) (lf 828753600833699860) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 221195) (lf 1008911878707740736) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 1117004865827602484) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1103512763743715396) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 828752501724708890) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 123154631475296) (lf 1204243) (lf 1204243)) (node (lf 12550824083) (lf 864793388808405050) (lf 12550824083) (lf 12550824083)) (node (lf 69825364451407) (lf 999900281473581064) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260743) (lf 855785095276511268) (lf 3260743) (lf 3260743))) (node (node (lf 50031738724379) (lf 1116976278525362200) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691389105) (lf 1035940072937799756) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906463915) (lf 7010528436916257636364) (lf 15906463915) (lf 15906463915)) (node (lf 3187075) (lf 1071961177267748926) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 126450682724363) (lf 1335435) (lf 1335435)) (node (lf 368677) (lf 94563772039212) (lf 368677) (lf 368677)) (node (lf 14698537163) (lf 134703328296992) (lf 14698537163) (lf 14698537163)) (node (lf 2007277) (lf 6051225692985136201750) (lf 2007277) (lf 2007277))) (node (node (lf 112711552868493) (lf 1008918473160097803) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1035951066443415604) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510272585) (lf 5534689829625983565832) (lf 6510272585) (lf 6510272585)) (node (lf 3326241) (lf 891797393983979546) (lf 3326241) (lf 3326241))) (node (node (lf 46731190542357) (lf 774702702281457688) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 9150593969139103825978) (lf 1531963) (lf 1531963)) (node (lf 53332689952801) (lf 666609712812425228) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375445) (lf 828755801064947750) (lf 3375445) (lf 3375445))) (node (node (lf 8043618172539877081226) (lf 918820090991247388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 6644359235) (lf 1117012562409111638) (lf 6644359235) (lf 6644359235)) (node (lf 7449927727) (lf 7231979437793722482700) (lf 7449927727) (lf 7449927727)) (node (lf 702645114081869848) (lf 122058139484240) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 9463472261) (lf 119852807667723) (lf 9463472261) (lf 9463472261)) (node (lf 126455515504774) (lf 5771804724) (lf 126455515504774) (lf 126455515504774)) (node (lf 121509793800333) (lf 134702523793446) (lf 121509793800333) (lf 121509793800333)) (node (lf 3187075) (lf 6494001593950499291158) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 136347495596043) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 981890277923356726) (lf 11879702695) (lf 11879702695)) (node (lf 12691900401952093700120) (lf 8191029983444245594120) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3506477) (lf 127555160375328) (lf 3506477) (lf 3506477))) (node (node (lf 84022336846697872777953286) (lf 83571339853848) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846779546229620890) (lf 1035933474257289280) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 23891312676) (lf 6051207673089068548108) (lf 23891312676) (lf 23891312676)) (node (lf 3277151) (lf 891803991053746214) (lf 3277151) (lf 3277151))) (node (node (lf 8117414155484147122316) (lf 837755298369716252) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926090784102505085681668) (lf 134701181263908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1007667) (lf 5682272796012252938260) (lf 1007667) (lf 1007667)) (node (lf 83572212875288) (lf 127556502814788) (lf 83572212875288) (lf 83572212875288)))) (node (node (node (lf 1237127) (lf 102260353220619) (lf 1237127) (lf 1237127)) (node (lf 11611234467) (lf 981890277923356724) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 1103492971191943216) (lf 7449731143) (lf 7449731143)) (node (lf 3195149) (lf 882787995705966614) (lf 3195149) (lf 3195149))) (node (node (lf 1695903) (lf 9329164374) (lf 1695903) (lf 1695903)) (node (lf 4362477613) (lf 126450682986550) (lf 4362477613) (lf 4362477613)) (node (lf 999920078253867210) (lf 1044925282630533128) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522875) (lf 15569911840) (lf 3522875) (lf 3522875))) (node (node (lf 1677910025) (lf 8265006119719660945432) (lf 1677910025) (lf 1677910025)) (node (lf 69823216672815) (lf 981894675970048072) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805726941383) (lf 693631313797922828) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162479) (lf 891813893100847152) (lf 3162479) (lf 3162479))) (node (node (lf 12819095703) (lf 1116978477548601372) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 666609718919331852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023543) (lf 747678904554356756) (lf 2023543) (lf 2023543)) (lf 85770362912779)))) (node (node (node (node (lf 548883) (lf 102263909990452) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 1116987273641361452) (lf 11476967587) (lf 11476967587)) (node (lf 110514207752328) (lf 1103489670912180246) (lf 110514207752328) (lf 110514207752328)) (node (lf 9445854497302812360888) (lf 1044931880505704468) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1269899) (lf 1116998269764829248) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 123151745450036) (lf 95119232770189) (lf 95119232770189)) (node (lf 5704818709) (lf 1103512763877933126) (lf 5704818709) (lf 5704818709)) (node (lf 3195163) (lf 828755800259641370) (lf 3195163) (lf 3195163))) (node (node (lf 3422740499) (lf 136347898544139) (lf 3422740499) (lf 3422740499)) (node (lf 1387137825643986964) (lf 9150503897146556252218) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424664121374) (lf 8191210127429340741640) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244363) (lf 127555698196516) (lf 3244363) (lf 3244363))) (node (node (lf 87421711769747) (lf 8486511163792654336024) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695665) (lf 136347495612500) (lf 141300197695665) (lf 141300197695665)) (node (lf 15235375275) (lf 1044928581433901068) (lf 15235375275) (lf 15235375275)) (node (lf 3416479) (lf 999906881764573252) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597603) (lf 8456142859) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 1035922479141011500) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 16443572256) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941693) (lf 693636811356061718) (lf 1941693) (lf 1941693))) (node (node (lf 112711552966797) (lf 1117004867103031372) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 126452293746740) (lf 1433647) (lf 1433647)) (node (lf 5839069209) (lf 6124985639985762959368) (lf 5839069209) (lf 5839069209)) (node (lf 3408169) (lf 8781650062872800903194) (lf 3408169) (lf 3408169))) (node (node (lf 83418980840616371656237074) (lf 9150359763266782461976) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 11585104751532957909018) (lf 1116994970625966138) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101313244) (lf 6493920523659648335884) (lf 15101313244) (lf 15101313244)) (node (lf 3211609) (lf 855785095410728998) (lf 3211609) (lf 3211609))) (node (node (lf 15944730714125) (lf 1008892084880834588) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 1117019159478976598) (lf 15235326147) (lf 15235326147)) (node (lf 16040911055) (lf 8191210129628363997196) (lf 16040911055) (lf 16040911055)) (node (lf 83571943850008) (lf 1071978769453793374) (lf 83571943850008) (lf 83571943850008)))) (node (node (node (lf 10000375941) (lf 123154631229494) (lf 10000375941) (lf 10000375941)) (node (lf 3288653833) (lf 136347495350324) (lf 3288653833) (lf 3288653833)) (node (lf 1062962225558880396) (lf 1103492970520854566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3326211) (lf 6494019608349008805910) (lf 3326211) (lf 3326211))) (node (node (lf 1187979) (lf 119855827861590) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 105561572507702) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 747672307484590088) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424565) (lf 111063023042592) (lf 3424565) (lf 3424565))) (node (node (lf 84023517546408279781031942) (lf 83568521297944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685107357) (lf 9150566950839874437184) (lf 12685107357) (lf 12685107357)) (node (lf 13208400242012121219142) (lf 7231799293808627335180) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490145) (lf 828759099868315690) (lf 3490145) (lf 3490145))) (node (node (lf 2214846487) (lf 7379562406379015110684) (lf 2214846487) (lf 2214846487)) (node (lf 918844288368394372) (lf 134699301470216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2023669) (lf 6272568606372032331796) (lf 2023669) (lf 2023669)) (node (lf 837755296490422283) (lf 1044957172628963398) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 4899151881) (lf 1008908580441292858) (lf 4899151881) (lf 4899151881)) (node (lf 6862972516324592599178) (lf 105561572507700) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 1103512762401538096) (lf 16040714443) (lf 16040714443)) (node (lf 3326221) (lf 999881586957221910) (lf 3326221) (lf 3326221))) (node (node (lf 1140957193) (lf 1117012562409111563) (lf 1140957193) (lf 1140957193)) (node (lf 106114751766673) (lf 126450683002934) (lf 106114751766673) (lf 106114751766673)) (node (lf 999919527894007962) (lf 747672310303211528) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440961) (lf 6494001601647080685604) (lf 3440961) (lf 3440961))) (node (node (lf 2214797321) (lf 900803494129762328) (lf 2214797321) (lf 2214797321)) (node (lf 105565935583406) (lf 8265123239698251857992) (lf 105565935583406) (lf 105565935583406)) (node (lf 9076870068535266394278) (lf 747674506507845644) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375473) (lf 127555698294832) (lf 3375473) (lf 3375473))) (node (node (lf 35736342732825) (lf 1035913683047989276) (lf 35736342732825) (lf 35736342732825)) (node (lf 1646665) (lf 1103475376589717516) (lf 1646665) (lf 1646665)) (node (lf 8121147447) (lf 855765297221861396) (lf 8121147447) (lf 8121147447)) (lf 94567328563244)))) (node (node (node (node (lf 1204357) (lf 9060384820) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 94563771793452) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 134705744887830) (lf 1663051) (lf 1663051)) (node (lf 1040507) (lf 127555698065428) (lf 1040507) (lf 1040507))) (node (node (lf 42334217805837) (lf 918844280247222279) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 119852807929908) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376054807) (lf 134705745477726) (lf 6376054807) (lf 6376054807)) (node (lf 3375389) (lf 8191120065332397817882) (lf 3375389) (lf 3375389))) (node (node (lf 14161191059) (lf 702645108377616408) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1116994970223018042) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 1044942874816839688) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3457357) (lf 1044939578160955428) (lf 3457357) (lf 3457357))) (node (node (lf 120407060603027) (lf 774704901304713244) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231151792) (lf 1117012562409111636) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 129757540335786) (lf 8191147079233580695564) (lf 129757540335786) (lf 129757540335786)) (node (lf 3539325) (lf 108863999836230) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409359877) (lf 105557411676171) (lf 1409359877) (lf 1409359877)) (node (lf 94569074278532) (lf 9150593961442522431532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920104516) (lf 134702523777060) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 14093884496544902529118) (lf 82468741054486) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7527046286980976582794) (lf 5772050443) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 102260353220662) (lf 7449485359) (lf 7449485359)) (node (lf 6510256153) (lf 675614713043927048) (lf 6510256153) (lf 6510256153)) (node (lf 3195179) (lf 999889283538255904) (lf 3195179) (lf 3195179))) (node (node (lf 702645114753925252) (lf 900803493190074392) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 103916399648923) (lf 9150503900445091135552) (lf 103916399648923) (lf 103916399648923)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 101166210482214) (lf 3359067) (lf 3359067))) (node (node (lf 86322065875085) (lf 837755296490635292) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 9150593986731289870426) (lf 14161633475) (lf 14161633475)) (node (lf 24696963152) (lf 1044943974596919308) (lf 24696963152) (lf 24696963152)) (node (lf 900803497418096664) (lf 8191246185913173721150) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 13221666949) (lf 8456159243) (lf 13221666949) (lf 13221666949)) (node (lf 162730942431240) (lf 1008908577555300404) (lf 162730942431240) (lf 162730942431240)) (node (lf 5436465227) (lf 1103512761730449446) (lf 5436465227) (lf 5436465227)) (node (lf 3547567) (lf 891813891356016662) (lf 3547567) (lf 3547567))) (node (node (lf 1695889) (lf 123151745466379) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 109959619084342) (lf 16040583343) (lf 16040583343)) (node (lf 12765696388194831515674) (lf 74772159660040) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359031) (lf 104458973855776) (lf 3359031) (lf 3359031))) (node (node (lf 86871620378758) (lf 83571339870232) (lf 86871620378758) (lf 86871620378758)) (node (lf 1564735) (lf 9150620994035402981440) (lf 1564735) (lf 1564735)) (node (lf 128108608643271) (lf 8781325796003048243212) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424613) (lf 101166478917674) (lf 3424613) (lf 3424613))) (node (node (lf 4228112411) (lf 9150449837458353291292) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 134702523547656) (lf 1630279) (lf 1630279)) (node (lf 2023651) (lf 675621313334919188) (lf 2023651) (lf 2023651)) (lf 85770967351324))) (node (node (node (lf 110511187435657) (lf 102263037575179) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 981894675969933364) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510223439) (lf 16443179088) (lf 6510223439) (lf 6510223439)) (node (lf 3260687) (lf 101165404782618) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 119856096591962) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 1035951066443415606) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305037) (lf 828759097586614280) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 8191102056431446442020) (lf 3547567) (lf 3547567))) (node (node (lf 101715094446217) (lf 981868287690965016) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015844126878) (lf 1117002667207360584) (lf 105015844126878) (lf 105015844126878)) (node (lf 9076870067985174806694) (lf 882782497342226444) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3482023) (lf 1044939578966261808) (lf 3482023) (lf 3482023))) (node (node (lf 53330676293657) (lf 8486511165991677591580) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416071) (lf 1103472078591655956) (lf 5436416071) (lf 5436416071)) (node (lf 7986798679) (lf 6493992585651732906004) (lf 7986798679) (lf 7986798679)) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p29635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfba0b0c06f02c1020e0368082811301b404440bb812a02ea05cc095017102fe04a80be82b701bc0ad408580da021230bc5ed0c2d186e2f6861a8c3317b430c41ab812e06aa0d4c09703510fc603983f087e701cc1f950d382f6434a80bc3b9202d4016029900484a301c4128512982f6428a893c177040544960b190a2a247151401c51218db21b363bf86cc8393169c1ac82ac82bf01bc0af41c7839218e40e35093809e01bc84950c18b4e114a845c1df00d20c7486046c3811e1b0a819c057027d0fd603983f48d8706541d082668d370d541a643a18d861a6a1ccc3a10c5a0e6238cc6f10e311a5602990328103014404046798f1e1a52124c07100660922327c1030126422c298864f0cf1447e159911d82160c0288dc03507b541660389058a23300dc1ed5117842a08f288ac0db01be149a35fc6bf04cd19fe03680530109035633f80d4a12705f4849508b88be422a889c411010941f6019802902c1273683e80a4937f26fc1b389cc810305e4040511185a60c02344c7710d11443e168837ea21b0e0c100510b81224232884c7090cc5441e03280930cb243a2882d0b30411440e1d584248e2b1e4438a510181320b34079507181aa41c40a850ff821643f603882cf01e543ee2038486a1f3423c10450f383be023c87950f781be43d607882fc93af0e0c4eb50f3822a0c74846424f80e2093a878c03d014943be06f8300a1db199c36050e988be01941d590e8a1d70194874c40107c51a0e34180d4a1cf01940b58150a1cb036c07682fca1c7199c39450b582d642d2870c67901a9437e1d883d6a1bb0e0418046b581aa1ad410442f984f20be286dc68f0d311b163a886c4a1b3046486bc06f03e2056a381c7850e05435610b82b0a1a704640ac415d80de0572388c6f10e2143461c78300a0fb41f406a50cf82c60caa866c05921970a5c864c217046d19ee33d80d4a18f042c17c50c580ca03dc05080792187199c33850c1822a053a131c33304c542fe247850709b5428603890a0a17b0b441bd50b181da42c285dc09104c542e61758388a16f1e94373c7970dcd42d603280fd03ae08040a790b38d1e1aaa361c7710d8542c606d8300a15f1cb43788676a15b01740a246758d8a1d4433a50ab859e0c02840c09502160a7c84050a9859e0922853c60b0c4a1e243cb8794a14b1b6435cc77f0d7141ce06d80e720e5428e037811902b942861679058a13f17c4305509d8f4a1d063cb8740a1370bc41c246818d02035284cc3090629190e2fd850b0c85425e1848312a12b0c2c1b583368d0b1a143c88664a0f7042483d415980de07bc0ac508986124222831c2650d7f035483186be8d7b1e3c35e509382120202848c2110aaa091a359c7850d65423e35586678f0a199a846c06701aa41c40ab508b820e0352844c31320920cda372c7a30dc9421e1899053a0a6182a337c7910cdd3fbe2ea86251fde1e0a842c6610c85420e7ef875a84831754120875aa103016405c46b18d6241fe3c886bea0fb19e43c7866ca0f7025402780b88cb31c4406a86590d0519f633e80d4a0f30e9c83bc0d507c619f4386c7850e1941d608a906ea0e70144040506fa0de0352347c7850d1d41c634787850cf941be33f9025029d1a2e3c7868aa0b7035482d8662a0db0b6c835c071049141a63b8869aa0cf01b404046978f221a5a832c4750a4d1c263c78708a0c71e4433d464f8c9e418635382028d6b416c35341ad812e06b2348c6910ee21ad282fc6a920bb1e4434242418f461e0a11cc239004209020d7c097024206ba82dc78f0cf1416610a8248810f01b4043477d8b82197632e877ca0af01cc1d883f09fc3008c01b82368f431904330c7a10cc21e4e3c986248dc7025c0d743798be23f821bbc37901da0dda32fc65f0dc5412682486e48443087c11085eaa0ab02b422d50538f121b563cb86d48eab03c429245338c4a14cc3aa8794a0a3406401c504f8bfa190a36fc7a30dbd41361788ffc8eab1e5c3aa46d78c3e190a32dc6d7070e196c37b504b8f4241263d186d2a08f0c5480dc62520361b5a398c78b0e6141163a387590dd91cfe3d1873ea0871cfc3d18786a0831e2c36b503f8a0602b40e64ff78bb23fda81ec35b0c7540ee16b8276a073187c31f85bf0f421e8c3bb50378bfa0d9c18f50358432085c1a7503380da043404045218772148230ec6470c3940c609f8033047940be1aa834ea05b036c06f851ea0570d6431d4d2387fe348a1f6c07307d940a60048005000211841ff84a307c20544813c70f204b1dc4348456787de157e2af85670bd5408e0f88160a04303940758038a03f153c80ec6250ebe406e3c58798a033086410d85eaa02f01cc23983eca02b01cc30a860507e9404e23e80f2a02313fc22c500f8c0a186a806c035028d402e28485328e971e3c3a5500989fe116a803c5ed0c394016036810d0109400e03684130109400624387090f1e1c927ffc2d30b75148604d84730865147629080ef0a393ff631283850f2a1e5c37a4ffb8b4e176c7fcc50306ba18ea7fbc35b1feb140c31d4ff389b23fc6312873f1fdf1e8c3c94fed843a09da7f5c60b0a963fa63c4875d8f2e1d727f3c6250d9a1dfc3cd4fe5816618b4315862908b6017c0e84fe3823e04a40e54fe18c1619043c38fdf8f461e82128c21d05aa09427eec24504b5) (ReplayFast.packedGroup 6 0x225448a861f011a02443c188090d9a4762404c1a111ca244427e882f0bda22cc31d864712062024047808d012247fc74dc2711ac9232e16b837c905f023c0488357105e21e4184833b0dd61b348ed480989fa239448885ed116618ec40481d0916746f4049808d0b46232a404c4fd11ca244448a808f0122191c3248903112a481440480b7116646fc38d86e51d3606848f6520591ca24443248895122a187c901c08d01220a261778fe7051147fe27e81bf1d37023c049809123fe10b42d184f509e63a6c2f2859905b2480623e85baa3ff245430f8093011a22cc220c483210a11028fec64923f70c9430c51f987720fba8fbc6a503790f762d2863a87ab0f5401183dca3eb1e0c32e85c2a3e70ecc1eb51f1860e1b7418951ef8e661e62465c8b311960f3422151ed90f247ae1b18338a3d3023404891d691cb232c25588e48dd31ba48209098a3cf09c481751d389f6474a8f2c4fd034213c226ec50909b9478e2e9833aa3c30b5c1bd51c98e8e47228efc6211fe147761aa863aa3b70234048835b06ba22548ecc80923af0bbc14451d5826606f28e9c42d09dd47260478093239147460de882f0266232a8e7c2710b354736116828aa3971e4c18486e5067547268db88caa38f09c41a451c5a10a46fa8e1c71f0e894706184833aa37f024c04691baa37b1c8c368808d01221694404822f051546ee2418440a373023c04681bb83fa06ea8dbc48d09bd46d6049846b0eb146ce00f8236a36313ec27a515b8402456c05051af80b602ea8d6c05d047946ae337870aa35306e405051a78a8616628d2c50103a10ff602183fd07c6468e8848078a34313e427f81ab003e02ea8cfc04f017514ee0f48121035114de29d862b0a6d4676050915b0405466e086900380aa400a8ccc17b02b519d616082110ce9465e07d8049087a02928cac1a9035a04a4277519380ae0512891c5472245464601a811d023e0fd42b6c56d0ade17aa8c7c2a30c750ef61de83bb0bd51afe04882c306661afa8c6c40d07dd462e2318758a313406c18b518780de07bc0795185872a18ea8c1c03d080e10f48c0c07922ff430c051517d8b46167a89ac10d226905660be815922f7007c833513580a244d28bcc29f047145de16982fca1171b04347908aa2eb0ccc16186790d7a45d400a8266a2eb0ccc0ef8190a2e70e3c8b8c2d1060145be1b980f2a2db07cc809516b8b7645a62a1859ea2cf14c42435165874e0f828b1c5a50565458608c8160a2bf00d41f6515d8406028c8adc66f0d5145661db83d8a2af11f489d515588f20fd2809c2df2025454e34386708af7150c2bd5151a11e080a8a7c3b1229b11e41f6514b86120cd28a4c43d0145451e01b823ca28b0c4c36a86f50709450e2988202a28310341f646558ac60fd2154d0250ca90a9e15482a70c750e461c8863aa27f0ec41f651138b46444a859c52d093e080c8598150a27b12940ab50618eb2418289dc2df0b7544e624b8134a26f40d411b513582fe419a899c3b107e944c62a883f4874306441d08266a25f014c833512d874e0f8a157c5a505590aae15786370555444e11b821b0b3d441e16f837aa2070ec420683d8a1f740742a650f383de057a878c3b107b143ae2d282b08ceb028433a8264a1cf189437e8386876f0edc1da85eaa1c301641548451017943160f08758a12b0b7c1be50918cc218fa844c05120cd41ce839815aa10b1c843cc504f8232056a806c0232019273604689cca063187c842456780e6159a811c467220d098e0488262a02b040487d4d238126440a3d1c2c721e51e7e03590908f3b0234862479b8bda40523cbc05d20611e5603991128f23075c873478f88c243aa3c5c08d21e11e1631190888eff188c84a47758c3e413a3b9c40b1a451dc6037902280f3019403c44e18c42138226ec62109b9136631084d88323023c0c840a5811a0292132c09104c9064e0478192832b023c0ca43e380d60f8a050c08d0141108e049842287c301ac1f043e580d60f92123c069048d055e033815682a3019c0a8415380ce054a0aac06702a9053e033814e8843024c21040a3811a028a053c08d014d099e0488266884b024c212463f8c3e18fa19ac6230669137e31084de89b7188426d433b8c460cea19cc62306710cde31183368c83187c32046458c3e1912040c06f01011dae3c5876a8dc31e2c370475f8f161d7a3b7c7970f291c763cb871c8d931e5c36446538f0a194a39cc7850e711a1e3c286868eb31e3c87047138f1e1dba37fc78f0e251bf637f86fc8ddf1bfc37746dd8dfe1b72368c6ff0da11aee37f86ba8d4b1bfc35247578eb21d5a3a3c7590e8d1cce3ac87328e431d6439046a38eb21a8a3b6c77f0ed91c7e3bf871e8ec31dfc3b045d58f4617523b3c7a30ecd1bc637887748ea71bc43a9473d8de21cf2396c6f10e591c1e37887068ea31d443b9474f8ee21d3a39dc7710e751ab63b886ac8ca31e4432846258f3e18923ccc79d0c491e563ca86248f071e6c31246578f3218922eac7830ba9006632b80188cab195400c46538ca60062328c651003144ae084804f20cd42a603890a8a17f188485f46438c3e190a81dc099207518762f6861ca01f17b48074433813610ca060c095018102f604a80bc849b01c4126424b80e2092a13bc09904ed3fb604c8fec8c2b17b430a43ef80e6)) (q (ReplayFast.packedGroup 6 0x41ac17e87cf9cb23cc418e8f6a8f5f3d8c6d6827d1eed147e11d86490f5d122611d84890c96147c3d7c61901ca038c04d80990bbe18143e7451f8912205c3ea87af101a1fb441188b7013e22dc07180e1012a00c400e88d107b60dfc48c83cd06d636ba244c7af0a3e1f54185862311a21fc4244809b0132168c2cf853f0a863fbc30089128913026c04b8489091a46c447c47f7850236323f8c23b0f5e147c48488b711a200c400e848307b60f347ca47e5845e153a28fc82b0fe21f943fb87f10476211c07280e1012e236c28f88508fef08ec43587f7108521ae3f8886a90e312042df486b91b6238428488ee90c3026c04b84fd09e5216e42d8d5b086e355a42dc439087639ba42bc2c10eb11fc63f8882b86b608ec32480e301c220aa3f8c7d50476039407180e1012e211c28f837f10ae3aa47c6836b248e063c3f8485790ae23cc28588fe90af141c286890e90a3063c754484d805e41aa423c64904761fdc30c48438c9218623fbc0e501c2026c04b85e10a4a13da3eac7d510ae211c253884c8fab1ebc42d823b10a2205c3ea818f10861fda428c6490476026c04b885109f213d42f08618904713fc41148438136025400e8099012e3a5c6b3809f04fe210c8898e8e90570dfc1ce4823813602542d184588fb30f342a447d38a0611623e7c5bb0b411e162d48640864337d46f381b51a7108ee190878504761ebe3e78623214e17c4430478d8a961ae63b086d8847708ec3fd882324a20c843c2883b0fa61f641ac85f701c6025404c802f012e41ac305878d0d7220ac11485a505620b841c7825b1bd21ebc18e8d7d036606dc6a6482b86b2025404c916290470c843c287d324851f8618383148fa7205c3f0887684770c843c2823b0fa620ea40bc35b247d1f8625888708fa717dc40b822d060e421a3ddcded036a34c211dc0e304f2035c17e823a8f6b47dc31247af812a025c6a58de8847708ec31c862b01c603843f04395a036425a11dc3210f0a1ed41ca823b0f861eec2fb87af0fa91f0e07280e10136025c29284f2872b0c843c287b5072a1f543e985f7045a414c84b439584f200740178823046e0e541c583210f0a1ed492187c31bd20ccc415423b84f2038c06b801d005e08ec17e882b845e38ba411c64b04f2038c07080d705fa1f861bf839e8f9f17dc3dd47c3813237943e181b5036e37c23e1cde5012a026469a81b31af11eee31190a68f6b0d6c04a8097247e071c09587b50f73426436e86230c491ed641584bd10450c861928e8906411ebe0c7885086430c943d783210f72211c256884c8f5f1ebc3dd87b502661f0a3ddc12f025a208a3d7c7af0fa604c43f043218f7600b4192801d027e494404c80970f8621ac411830b062a1b4c36f88c10c06053465d83208f7700b4192801d027e038c017906b01ae419c92887bb0f5e1f3c0bb8caf029a1f923e7cdef1966374418e82571bee0e3c6f947bb805a0c9400e813f24a21f3c3dd8095012e35f40a688709afb373c69581b51ba132ee6eb83331b9d1f3e0168325003a04fc07180d720ce4944070837f19761f3c1b58de8997712b4477836b1bb605bc65d478590fa49443c28e8b0fda216c07180e1012a490c1bf891906d635f2745c85b0616188c04a8097038e04ac82388349d130254016801d012e05140e34e2f812a026404b8d611d1609f4746478590b6038c00e802f0f0a41ac41a823d012e08c4744831d1c5d352e927831d1b9e38b40dc8d4a8f0b20d41188784a4a3038401681608abb15742f5524f812a025c73d8de30372358a926c7830cba16fa925c23d05651df63be8782a4931e0c3b085489bcb025404c80971aca39f40dc8de4a48f23fc1b58850a48b0ac407180d7060148d600e802f047937a604a80971bd235f691a8df7036e35f26f4cde91d01490e016801d028d490628484da8f1700f403c90c30f1548fe04a80970a0207326b7c1b9036635ba91ec0e301ae0bf291dc65d0f0548e631c83a2a46f1d743b785cb0a9537a66f481b91ad148d60d981b51a7548be167922ea467016c05e4225844608942f5523181220ae4340522f842a092a8c6c3b1231948b62aa83e4a45704548385229858e079c33e52278a5a14c4692522582de0552911c52b0a313ba629585311dd1488608582910179487e2fc8640a43b11ec1f9521b859a0bf290ccdad008a387a90bc48d09b53fa62a78fe90c15485690280f3012e0d3a909c439086e34f2908c2ef1ff9468e8d183e0a41f05bc695520da13a136a905c03d0872028a904c4d70841481e2b9824a8323077408a8190a273012c89c520581320b5c07951ff8b46166a342c409092e1a1403c51f98222045469646858d0a04d28f6c1270dc541c60339070a3b707740c890db02a14766030823c815f0bdc1ac85a7015e0ac28e8c0f101be092c0108084a39307a40908160a37b11cc8fc491583d60d148f04303821602f217dc30301ba0bea488d0410ded23d628180b703a123962d585c0916715042a548958b563d1243cc559105f1d9c3ad48098a0214e20a4c6490c75050e0a4801f02851fa641786a3011a20243f4808f23a12026404882f922a187c3cc48099012472447a480991ca244427e882f0bda22cc31d8649112a245430f808f0122202443c890386c6189437783389013239448884fd105e17b4459863b0c92) (ReplayFast.packedGroup 6 0x6c40dc8ddd1e9e36ec7c090811a053e0603980711f023d3a6eec40b19bb00ac66e8ddca2bb06e48ae465181220844328515d81f2028a6eec8bd00e601b424b8ddd1a35414e0dc915c99bb00ac036807300de332c66e81650256060c8294ce1808a03e467051f78e2a108a8c2c2571a6d3d8e12b82591bf937fe12a8dfe872f0e5c8c245578b56155a65ec6dd063100ae01585050a6e47dc65e83f700e601bc7b1840b1ce2127c45e51f78a0a14dc1fb8f63093a22f27edcfdb08163e0612b8f80a31f060c3e251698806102c7cf5153894a237265ec50500e601bc0368cdd244e332c24f88dc805700ac2018cbc9e470c64682c6b90a9d32f665e802b00e600a47ed840b235a340e12a8f2299db009c00d81468057341465e83f700e601b401491531fb634842028d1b235a33b4015864b0fa2340a015c02b0a79454e03683f707fe0fec7f78d1c805700ac00d84ff07ad451668583ff1a19340e1298d02a23705b40eb8208a22709547894d059a0a0c6c48284c11189421e18e8fbc9fb701cc0388fdb1e9d40ae2058fd49bbb0fdc7f74cbd80da01cc8158cbd00de37740c1816f0f8a414e25487c0a057100c3ef806d00de32bc659816d09461f12721c70f0e1a409433e800f02a134162948e4299f7341467d4ff58a821522721c31b1c8515f636a83188af315f42ef85789fdf00ac00d83d899c306e46704f49889e463a784c42d0b31390e26384af11cd38e62d380b708b537961ab837a9b9f0eac2104cd183ba48aa658c6d50625329e1189096994b32946598ca3036a32c2652cca5194e06dc6684ca5837206cc6524ce5846a153a670c0a322a604d2667c3571bc920468d580a2899f01c4037816f02ee38e218dc07300e201bc18d8649099e0c947478f410c323e8473186051b9d133e039806d099e1814670841b0c223394745857a899f192430a8ce1199e339218dc07300da006c01484cf0636106c2c0823d10223d2411880d901d20c04039806f1e12391c6e7c4a31d2d33d618391448637133c18d80e901b201cc036801b005208f467a83ff081633b412983011a0533d6440881b114a21042988cf1860e08c418986d50dea223e1788388899f223c26743fd874e0ff2267c31b0c1203a406c807100de01b400d8029047a0c046e7832702c633d42678cc319e2128c7eb44cf99ea11847ed807100de04047f78e430946133c39d8d4a9fdf01c403782590082393c03c84a30cd21cec2674cf580e601c40368cf51dfa09647994fdb80e601c403683ff081633d27e9c2311ded3d8e7b188a5095223727b1c4a70976228a447c0e901b20c047b182f1111e129c4444f63803600a411e807300e201bc7998e4f1dee128c11888249e9320f412282f1112520f6178883c90232044122882c9cab22cc6edc6b90625345e038806f00da345c66181751ba9345e038806d02de05a465b4ce580e601c4037801b005208f46728d170f6608c472184a31df9345e00d8029047a01c403784b310a620a40a68cf98462390a672c01b005208f4038806f00da1f14412823119ca05bc721431b9d1e0c6a667c581199e3a5a670cce119f2237426488a299f312cc25b88a499c31f1c3df84af0f892326464824510890c6e037831b1ced333e2bd84b310a60914480457b9bb61eda18dc0730636128c7e9431b9ec603a40738cf9063615ec1be8d17109115ee037806d199e0c943e2816d19c10c6e7b18cf900e601c418d83250f8a212403b82451146238c30285810af50c6e03788eb01d2039c444831b06fa21241b38e6a863722247b18cf91092209412b8255063a0c6c8a24cf980de23ac07480e700e201b467c8e5502de1f14192888906fa21241b38f489faf0bc44444f639d1e3eba74bc8e3048a2122747c0eb01ce1492745c06f1d1605bc0bb8e3a9d173a2c037806d1d1b05b46634e8b80da336a6ecce8b02d605c46ec4e8b9bea059c71d4157848e1a440ab4e8982d63b6a68bc06f00da333c18e8d169cdf3d547eb85551fb538be7d085551f6d381603980710c0a15ea6f9c5ab0c7d37c61b387751bd30e146f3c6fd0f5534161298d0491eb0d7447a4de589fa06840e54ddb848a1f223e8c0e901b20c023d6c7d10f59375e27e863a9b9f01c40368cf31e62096477c4daf84ae09547834d8d84aa349a6bec2571edd35e600d80290479355e319924a9a9b419c010906a9a9719a4387840107c2002403c4cbb8b2a165c2ba4c638bca17a41134c2386aa0d2a60ac3a707f60f82489c04f0212020a487c45f086e10841e787030e2d242623d83ee91ff1124479c3b3086523be110906a91c30d5c7fa48db89ae06521e0c3c10bd5234606c80d70766017c01c48c189d6148245bc2c1048d21f602f83da90ef04940b0486b821202123efc06f00da060a3d6c7ad0f8204cc3d947d190d61f4409887de90d704bc096881e90a338142518dd2908f192c815484380a2021a41dc1cd0396015c05e482b8e421d8a406c62b0c5210a422c47fb86ba169c05b82b08fe3007c88d47ed86ce0e1a3eac09b013245a23c3c39b0ef70b842e046c38ebe1dea30bc6050c92185a28fc65720820c4a244c4890a3e21f411d883b0bee49443ea835f0c1617dc04c80970f121e1c36f876f0c42173c6318c1518460c7c160821103ba045436147d5891208ec41d87fb24a2038c06b802f05da))) (q (q (ReplayFast.packedGroup 6 0x1e267f587890ba232c26edc5c91bb54bf602b80b8a5f71a8435290410c4a173c18a52f98d7222ca97bc3670c854bd611a91f0a5e714342848bb2a5e33cfc12b8d0ca5df179c1a44579a02e15e2976c3671ff94bae1b38cf4a5d3123c5cb52e78ec249d2972c23119e941562819054a5c712ac5da52e1825e253a92cc10d24b14b7e285863e8bab0c1c30085d4a5bb1ae418c52db8dfa42e296cc4a716e9130625584c116e14b5e27685eaa5ab110c415854ca5a708d4968c3070625208627e835710410f061df83c0997b32f431251f1a3e21892967c02b10814b3602c80baa59712c44f352c985c20ab25adcb5b16994b1e2558aa0a58b08a418946db846222ca2e6c6db0dba1ccc31285cd09313ba67748498a58712ac4fa52c1869207ac0d5501da03a152a95fc0b505614af628684d8a57717ec2869030a57303bc1be52b78b8e1b5a821d04309bd4ad61ac8148915300ac454488180562202959c2d7256307ac1bd52af860e0c5a956c5ed0c8e18ea955c5fd06ce1902954c19903991d8e3998762a54f412c32052a583d204840d5528b8c3e4a2a924c541249147be8f784989be717e46f952a391661704950c2530ab115d63028574a53f299c1b38a48a53b1b4c189529b864a0e7294cc133026224b24bbc4bf12ed131e25884c716cd4a5e2868bb0a52b14347c65293a0821d0a948c023047949962eb863aa38349940c4509785ee0ad20a4c5ed029141268e09049212d15de2bf85770b020fb2947c5810aed388670c8e210c7a3872946c5ab243d4a2e3b78789213d206e015881aa5130bc48fa5287894e239a59cc4a716714a1625d84a714f94a0608d814696e712ec25e84a716e525de25d84a712ed49fe258897ca4f3085c11e51cba16e19027e6c52b0a6230d2774c5d306293b9e31191ca8f6b04cc3da4dfb9dce14ac2988ee9092e37ea773d2791f9a14b4773527b897a129c5525279892e38ac2968df8a4ef01841ed519d81f24672859c1db21651afe0ef86be8273012c09c465988da1962829c0f920a5355e3178d568aaf17e42ab4d4b8202352a487c3a9121d48a60349228a24f03f4893522388c6488a8c8c47b2321408e0809022a0270254809523f8b4a48fa328c0690ca149661678d4c91b7078446d522d88de48b28a4c0fb2291476e08a91daa34314048d051a9808a46a28c1c0fb2305098e16182628f3f0b143cf479d807a1e725fdc4fd17f5495e10f824ca4a3018492c524f88be495a8aec2cf24a142160f6924e9fdb07b485a4e39808a4572632c5031c7130961b3877482b304340ac4795821a1e52435c04f10d5308616a8fec97f706842794821834213c42f4834e9003023c04891c08e4711f416c80f2850f0a1c4108093011a02442d290850c42200440288c3046a0f34145872308852006143927f210a3084311861f0b4a200441084350c6e18a4049808d012213ac6128c6517f649dc05f927902160d141cf47238da21c8a842d08524ef18a431a8287104246fc29e927690032084049808d2502169493d86250f061b4438f91e9100149ee41085a50126023430f927b08860f3446a480188860f344004c25834221fa610c08f01260244612858f18414a062d292810d9a2274941c61f0f0549fe93f8286a4f31c8c38f86d124f149fe31a86290a6a49fa940c08d012247343fe527f8b4a208493b91bf24f71c8c38f86d124f549f630f862111f949ee3c1861f24f549e62d287830c4649e293dc08d012247344075279811a02448e687f8a4ef2084049808d01221694403823505161b3c3908443079a231a410d2770b4a208293bc091011a08d414586cb20821b4418985cf0c4920862d187fe903b08c42a54287850e169417687f28f031c843c042878b4a168c14387f3103a1b2c117875f1042153a143c08d01220a1a410c3cd10410a1e2d287f3045e0a1a93ac22f116549ce167824ea4e308bc937c25d116649b63ae86b68273125c09c526b8066007c11e5269842a0932933c66300f149960af91610315498e23e81f30a4522de10888b6a4c301740a345ff8bfe17d42fd8bcc9bb337646638dd902da336a815c10d06011dce81587731a4d40ae201902a971b2e9c1e68b8ca4bf153c92ec6c30b81404e03681092025467e084919ea4b7014408c81790281496614790c8a4af0ea421b8420a4ab0dfc1be8353069d24262b18908a4a704a427686e2a4a31594127524f88ea13ac291524b8b4615142158598a48f08bc118899ea33304648cc4b5ba48e2d0c2558b5aa48f129c2588b46a48707bc1be523f84e20ab2915c5ab0c821e9c370876b063e17442ac48798a8222cc2d58878a1b7436c0ca4fef80b602e266ec4ad096612e45d14659811e01ac24e81e10cb23052664c0550826020a46ec089010e037c01183ec918b237446284b11179237625e84ab11b91f1e3e384a70f8900ae0158cdd080601bc03683f707f63fbc66452278a0607428c7c2531985414e0229052a2b70bc410450b589d606aa843c1d7020641c27edd0bb0d8a48c27c0c0f922b53bae12b8ecc9dcb191c29e402b805633740b484a3025601bc036918e9bbb0794681c4a502a1337666e8d0300e60fdc7f78ee5080e3baa681cd0319ba01cc7ed4d039bba340c66e802b00e601c40378f9f1e9e39c408887d107020e3c84390b49a073374015807300e2) (ReplayFast.packedGroup 6 0xc6c466465b9052219c3d680e901ce0364036882511ce0c6c29688bd097e1f1c8fe886d11120c04424837d1d121bdc183865b1fae1b8481b82551a0121b68fe88891d120e1a433c8d310511eb6739831b10da178474787ad09fa13c40c691e51052242c29688d70c124f7c46988670efe1b9c37a93928f5b39cc07480e711ae0df418d88290a5a01bc0368ced0306393446987ad09663a246fb4e73918a39ca9f0cde727254f7e41488970636226c28588889d1322241b388489a1f398c7448d0e9f1f3e3c2aa8f88a7bb06849edc35706954a8e20f859891af231446b51b1885a46c28e3c18f217d454e09987e09e4b0c2419b48d791ae39ce9ed88e6996303f4100908f00f1235e4148cb1063521b6414886d0a16142446b4e4d8f9a142c3e24cb1996222f472684bf0f893936073806d064a4702658c50b11a5242e424850b10b924163738334920333cc2aa8d0a90a716ac7394829905208c442989051962242a452c355238d214e01588a51052214c039806f003600a418d8581047a08c472691531e49214e48088290a8208c440e87650dba4b44429476b8a821e943d387a90eba1dac32e92a2a5df473c13892eea39f16948e753db918a23342538904a537192494d53d989fe14d243cc5f910f1352e2308d4aa7af05949eb537789fe3b929b0c4fd26c120263258808a02707cc809523f86aa48fa8d4c0f9235141be27e93769c87019c837445780ce390a22ac4570c6a11529ebc1d726bd468e203804300f11e460b58d4b080240943c88017000a468a9eac05320a14f4e17b82f501e54f46099909887af017c1eb532fa65e4e4a9e7c5090ee9425e0559096a79b0154043402586ae0384071837d00494f2e08480bc8bff1a5c33245f18be217fa9e4c35b23494f1e1b18950a78b07cc1bd53c3a3c207ac0e653c183a2073408d90aca7374e6c5b153bf9e6e095468353bd807206747e053bb8a0a14e29dcc08503054ede18493aca76b18f478753b384c2452a7abc09701320d3a781c62d03a11fde7ab87f71e054ec67c38f970c7a3e6a9d0c09b27414ebe0f9834aa75b0d8c19b53ab86c229629bbc19f26ed4ea616682d30b354e9e175825ea29301248a453a583d204840ad53a383d61b8a8d9c03323654e861d98038a73f05440078758a6bf04440a84bbf877e10ca5d7d2f3175e142c5df465b8cb60c4a2ffc5ff26bd4e760df818a99a31294668539b966e0d84584539386c60e1a9c4d389272536be01f807899d708b4824487590ea33ac6d78ef8a73308b412d5397824a17aa9cac0dd01b60dea9c7d38f1f5d2c360f8818890eb21d45865393962a0dac56a539186c61b5c85b8338a71f3ecc31e8f8a91f73d047ba82571a1d21d612c825319e521b648588fb0a0e23aa433c86710ea129c43648d391a6129c4755285a50a2a4c2578a7aa71b34447bb938b84ae3d0a8e5c0b70fa5264e1b191cb067126261b18367157d25b61b0896c92ef26244c9850d131525d64bb8974932b26542838990961b3cc46d78cfe95972c341b58acaa7130d9c1b18ac4a70f14049565385823a047c2f553518be24d429c1c4fd09dd4e06184830715814dfe1b38a4a99cb3394955537d85e237c29bdc48123e94de605581cca6ef124c2785375948e0dac52d537385e21df29b8ca6d06ce293a9b7c6bd0d4d45be1b8916ea6db06641a6536b8b4a1404423536986ba02ac17b82b0a6cf11e420d53658952130c4a253639a0a0c4a9b0c1a109e94d7e2fc8bb6a6bb037406d837ca6b7290411a8ab4a6b31414404535785a20df29aac36707092d961e68b64a6a74c7c3c953518bf617f457c534f8e2a1c9a9a6c6050c8e4d2e2c08614a41b17ec286848f241a18fa8fdc64723f54d262fd87a0a68f0d9c330928c96cb0f2c5b2534587961f92974c48d25d1376e6ed854a945f12c425e8a2e8d931b2437a522b8a1248ac84e8774a68742bc2434fdb85723f6a9a0c4c50956262a7eec7650d763f7295dc35f25754cfe2fd848f0a1a483436b533d8166489a99dc75f11654ce60c681caa66f08c450c53358b8e136a999c2f10b81412e33d8715249d339682592d0931314242858988851708d4672828b0da21d92998c6c30b8549c61229270a65f244418a532d848a1562995c17b03951e363c68312a65308c41838e54a64f4104969531d877a0fd298dc7630a9d464e240843e96cf072c8c981cc92eb4c6c5b384b312e925e698e8b71095a25e2992c4c315014b6e96d8624a6470bb42e05321a0ba1c2a98fc73f09b54c7625484c313154c6e25784c912f9232e1a788cb06954c66019803709294c5e17585c0a62b0bac6f8531381be1492988c76f0f4a1912987c307208d4906166839ea42f3fc490b522b891a49025bdc5cf06250a16176828496e717f491547bf85d60e12263c02b0f7d009604b80251f8112d625a8b73098e4c3a260d309069112d625a84c116f512d65c98ba3096a2da25bdcb7b09522eca987cb97095e2daa986c4b314f94c2e2578944953f2a7c5568507154d2a7e2858509153d3f061a5834d01324c22770c09701320d3276fcedf1f8214c47704edf8a5a14ac76f5309861a0c3c01c5307826a417c101507580ce41d2982c22d06254c0e23d83eca57b123c95e53018ede1bd41c452ff846a407a84fc235196317c46584feb85de08d467a4cb1a13e)) (q (ReplayFast.packedGroup 6 0x2d2609381a896432bcc590836116912ca65948afb06c22d42271c0550109111e22384e327f54cbe1b1942aa2d708a465e4c258266411a3f6c7ed18493d5e1a98f569ff316943ea4e798b4e3fe26f0c03107e935de11482aa9aeb45ac2ce4ce986124cba3ddc7bb1bc132b66ba8e79036e37b2655c1b71aed32a66558ce9195209ec6564ce984fa09fc67454578a4a13e427a545586d640c2a29c69d0e321092a27c1b50405510638683e2a86f1c4499a4cfd8132025c673469b8132025c34d4ce786a60d32655ccab19ce0a0467e541586020aaaa09c037006a0c429ebc35505220b441a781eb01e54cae1aa932b04da1302995c039034e3f02213c5a727a6109c8085147821602ea7f4cc6b220631b2619cbe91866326a649c2df0b3530de23b913a986330c454d491f9272255c099891e89131774319862f013202547ab82b1091130ce2008c9498630f345474c2f820203fc63841538222054a614c22f142d30361178a12803318c4313853d00310aa6030914707b10066a27812b0032060c6148c0d055250dc2f6927a981b513c095801903063034614d1c92829303660682a9092e51042fb82311fd1305e1188b7a8f031e042224c0d855204cca27812b0032060c0c586310c66472499589c48f13174418942a985522a4c2f68789172d0066a2781630c62189c00c8497181a305c641817d183e14f464d93d703ae14c434786ab1926450a60bd44f0032125c60681630c62189c60d841318f6322c29e817d0a62305c9eb81d715421a3c09986ab2285306e2f68588981b18c431385ed186e30bc209853d0969006600c82a984622a4a00cd439289e058c00c82a9187e05f4607811127ae1a34349905d0e7a30344358bf3008a06e409a4c0d87ee13342988c448553513c0b188bb07ee0aa4641817d183e4f5c349873d099a14c464d42a99176014c11e8217041a08e4a2982a89177014c11e8217047218cc317886b200a0ac2154d44f02c60fdc20982a902fa31ec63f8c7d0a6211842668c150e121cd2154c8bb117e2e4c2988c8b1922306c02583a702220aa4a0940198bda30b461b8c2702fa08e40298c0d186608f40338111041a085c614809128a630c425a8413185e012c6fb83a70031514e319862f08221e5443582b0a89f17b4a278173065630b2a28c231152d513e2f6944f131d2dee2a787650dba2dec80f544fa84a2512884d1091a0109061208548a89b19bc71c54499f9a5124619544b8e121c02a24c52d0a623262a23c44907b5204607d8d0108722042a22cbe9081a2f82a21c101234551062f68aa50bda2e5c09989f8a87f28040998ba2a87b0154878543b93de04c44dd54398c62189c29e48678096219aa1bc9f519272a840998b92932b128c24f8c9292ef25dc4ca899aa86b17f430f836b0f4150ce2d294318a86166a996c60126594e668529398a85f046c7f6542d86c250ae3118ffca85309b4817542785b623baa12c2310f11508e3108656a75f107c8d35331a662153a5fdc42d17f53cd623e8475234d33ee0f693ae99df3cd467d8cee9e6b3cd412b82551e193cd678082591e6950860ee81d503c23902665c06500ce01ac665541f88c211947c1541d8a5e081aa0dc06501fe0ae406a5419806e00bc014802106ae1302983c11103ae4c1aa0bc4f90a0206aaa08c6350c720ac29e5c04f27950cd61b5830b06694b5e96b834e9acf1694138834d0692179c0938fed0b3d358e6b194111acd40e62d585f92071505631986310395358e0dc8d66962706e40d98d6295a72d84589836b15a5504e25193d6a66b076408286829d073c5c7bb82531e85379e2848fdf0e7e4cd431f4d7f879215223f6cde70fd935ae6b581b7036635fa6b5cd6b03723a0a6f1cd331bc606d46f74d679af606cc6b35411836e39faa07c231045e282a426c84d01e5503602080789d1b05dc7464cc582ee05b46624cc182ee05b4660540b806604faa04c11502a1501e80c91aca80b04540c9540386b60732a00c22504ed4ffe23a84eb11e54ff60f5834523294fee23a88f2a7f308742b2824aa7ef13540d546b5857a1ad271ac1d91c694fd61d5846707c54fce01e8078a7e307c443b433786160cda9f7c1f102bd3596048808f1ac944160eb9105029d4e1e0b28d388e0f1c1c33b49ff80a608f24eec35d0b4a4e1a0ffc9ff125207fc4ee5143820a450a9f6c21d05aa41aa839c11920e54fae0288144a7d311cc1dc83f49bd34a341788de89407280c5ae897303f22782501d3e9140607dc4cd53e983fe07f4496516785a643bc7ff511987fe459a238c4710b69376e16e824e8f131e242e28dda8f131e24305423f80c2446411f53e788ea10ca9f2d3e5126a12f44994937946628fc25f8936a7cb132c2628a308293168c0a4478786be1de43c3476d8eda1ea29f1c43109dd420e946908311654f7e03093a0a6bf191c30a5181a08a136a89ec06f1f82048401c4fd78aaa3e8a470c5a311c1006638880189d1f15ac8c645ff807e044c0d980fd032617fc03c4e8987ea00dc1264e7383ca127c9af4e4d88da30526fbc46109463052680c46707560f82676c11303aa064a485c4090876460246bc52d03b6449a469c1211fd91a1601f868490db079489e4867874e0fec3e3c497079d1eb61188e548def150c8e7431b9c9a0c6a32dc8c51052219c32d850b094e) (ReplayFast.packedGroup 6 0x34bc08183b91a82024c1d88d3d006a090c6a184551886117c2988405090e227c39294790eb10fbe12182b7057e51fc69b424387de328c12183f71a86036c27184051a790fbe121840b1a850de68d18d3c84870fbc6998d430486118c6a281f31a7607c4695831d1a5e07b48fc8d030a6205b4a5291048487350c68183ef1a66074c5f782431a5e525c32c8d3b03de07ac0f98d2b23f23514297816d093e41c40a882c90d261cf43a984d106f2488a32ccd431a06090ca4b8d2f07de34cc03481d3058e035435694a31a5607c46a2852f294a196410454a78046020aa52c0db01da0e041c183011a6d19660f886591a89528e1f78d3300d2350c681949703a60b1c33e86b3063a091c00a816d1c85525e6a18d0307de34cc04780cd1a5a07a40f581ed1a5634ec6a2849f02ad45061d891409a07041469742438aa2340c69f8d430486328c6979497081e34f42988d031a7e4fa46a18d4118860ea4a50d1f7090d525e6818d3f01de0fca121d49707de090c69954978aa2340c69f80ef292e34f48c68d46a92f525c6a183ef1a6601a40e991a30cc609143458759011e003c696814f03d234aa916c07900120f8a681d22d1a05524e1fc91649a07350c6818d2b1a5e07c46a2852f0a6e0ffc24e8b70a45b350c2308d031a5607a4696808f03a60fbc69980691a5e04140f78d3b058e19f438681f11a8a03bc07683f7093a0f9491685510b763522681cd2f0946350c1ff846107de34cc03481d317de041468186930d1e1c441f0922d002619f415d877c9a0705b41f78d3328d2340ca49549f82c60222a4ec49f1a89524e18e8d3a9a9b040c6974d0383a607bc0f581f31a5647e46818d4487df036c07683ef1a563534a49906b0042526e6b190669a9b036c0768163292e353465143ef81b603b4835802107de058c833949719450fbe076906b006e524ca4d83ef1a8d526e076824f293615946a3549b9a7e03b4835802101b6524c04293ed1a6a02440e98d4908de0b141fb8d2f1a86128c082945aa927328c06d80ed20d6085469882591a6e0c046518d3904b234dc1c794931a5d196606d80ed02c6525c651906700421964a4cd06b1a651966697816d1a5607a469680db058e19646a34cc9893a393428c874f0e1d19660bb8ca302c6332469e8089082234fc6a181050cb1525e0bb8d2ea92b12941f254939a8e328c07e8d3b03a603b4032905927da093c6988d350ad6159469f8d4908de4fe4333940d0802350aa48c28f05f9523e2b58d46a91b128c695548b83de0582a44c4751a8948c622f83a908450b562a882d51a6a02441678d3705ba352403382b724621d643a886a70b6a03c4076863d1a8a14942948d2f070605b4104415783c6019c18e80110cfa42343598015048d0046007801102ad4e5e0919396a90f35049f48d3ea90b058c0b5815b1a55520e2328d42a8af07cc2ca94570a4d4e7e2088d46a3a31ca4392868f273d0fbe208856b23a20fbaa40c01d0136035c6a08d47010a350c20887171a7d51fe036810d01e551f614782faa8db076415e8758a7f30244161867c8e2f0ffc08283ab00d6117c049946d1a6e458c9fc87170cfa074c0ec81db03ae075469d8d451a5634b422f85bd1a92109426a92a5035e498c8d2c357234951b6a36947d02c6466c909810d020a01ac22f80930a624464392872b0eb21ab415b90dda1ba0822a3ed47d1a8a466c9098d3d021a041422f9067003e4464394870d1bee435c695547da336484c082845f0a5e121c394870d093a34029fcd3f903ae07546958d2d1ac64e929fcd16300d6024c22f81050eb21c941d5870d07c61544082845f2232484c2de841309c635249cdc0dd01be16ea8b1c2b705720aec15f8d351a664fe46a441e183ca07849cd421d843a08541aa9162a8f70e3c69c547983ae51de0b08d2aa8eb11946a4547387da037c0425471881e138aa37cd35122a34b2a36c1d703aa4e6e9cd8d2aa8d716f46a1546588c2350aa1bc2591a614f960be840319454f1e69781d52737472469641599a8e4e6c20881591a7d4e6e0868d63011105668cd8d3d021a024416480690aaa11bc1d38d2f1a7205640be8d3b01120fdc1f194371a85358e0be8d388abb15842ae4b35881a2422569c35d01560742488c7bf12224c12190cd6306412b0e5698b3506c22c1a4b9cad306ce0d8c561496d92a625b44b94e419c7e14ac720495392a6257a9c4ccdb02de38ea6e8d38927352b46568836b1621354e0b7817502ee37426a7c355278d2d1e5a3827f04f6354a5a3cd4f04fa391a4d1cb4713be04cc53a4937a7ca24da4c3d299130d246e48d9465134604c44cf5465825a04bc507491b9266246c099892e9c53140c2294e27a426389a621cc431c5210ec6a14c43887a10dc6a04c0f981e310ca328bfea8d3075c2518154a8cf04447215465894600623c5c0f70f15518e02b8146a88f016ca2351f7a3ee1c9aa2fc05f028d511e1d99446a8a317b41189451094e12c454d5451846217b4a2f94509833128c24e8c1c9813127c00c4995983230244ca8018a8c317b41948bdea8bf12ac558522f84a248bc159545d8bda0ca4641545ba0e2115ca2cc01707c1344678b8f4304aa34429e3d02f03d60d22970c92913da04c44dc4953a78e254a94cd29925c226f2a15c229247d2d461b1836715811f0e29187c301e5)))) (q (q (q (ReplayFast.packedGroup 6 0x1a74008908c88d7236c69b81291a7e30546a4855508d6090c38c8d3888d704a469f81251a56043c16682d11a6a34ec18e846b10d930562af8d2f11b634dc34e81251a5607940948d3f094a0dd40879071211a05ac9c3831d1946434469d48db824a34ac0f281291a7e12941ba810f1a9a34bca358d490abe1a460b690708abf02440498d350b2a35021bcd0e91a810566019824c82530494695812902b234cc69c831d1a760de465182430abe1a4469b8719871e0df2348c3790ea1157e168918482b3523c0ac4379a73e00d400f94728667037c1f64159806a0fd40928d2b06ea043c22e847908e635146a08d4303ca024c681833320e205646954333824a34ac23c949c825304946958375021e04a422e847908e635146a08d4303ca024c681849f211904a601a83ed024a157c81286690d22328c1bc8d33025234dc6a1920f1a9a468c69e8e8f1a8d04a60198129059e0cca1bcc6911946157c812866904ae0de469b80c702511a462af86930e5a0fdc2078d2f1a8634f429894a9182a34dc094879528e90de60928d47081a483c1bc8d428abf0494695855f0acf075c697455f824a34ac087814f02b305b46974129824a34ac0338375006a04a416782d1059a34cc69d8d3503c602440ac869d0cf911ae34888b6825304946958375021e00d4013802d04862fb4079947f01ea328c697816b03ae053c7219025011e000c3348d2d00f2049c09483f70ace351a199d483240e35220cac2cf049105663599131116d049600f819501ba04946a482d31a6e0b7469982572936328a092c719032a0484696808f024a048c1ba8bed28d634dc16682cf1a6a34cc199846b02b2328c6a388db0abe34fa46dcd3300d211bc46d867a88d70ccc0ca946b1a6e0b3c6998069024234b41668d350e32023c1ba846b0cf6056465188db81fa34ba199c1211a5a0654a358d3705a234ec1668d3506660b3c699821106ea41fc1334719824234b40ea8d2e832b00b401382430e3203cc0ca8d3b11b63524a358d371a720e3c9ae48db8e32351c092812317da15742dd47198d3a4f1c22e80df032a34ec1248d3300d20484696808f06ea1a0c38c88db1a9251ac69b947b0601236e22e847b08fa11dc69f8d451a4635020cac2491a6601a40908d2d011e0dd40ef81950d3a236c22e847b08fa11dc3418d3f1a8a350438c8d2389ae348a46dc195024a048c5f688db0aba351a79ac4d50a4d236e2dd81948ea3095c6514195832a1a766818d42832b35240ca81211a5a023c1ba81df049234cc034846b0d061c643408751006a1a746a288db0aaa34fc6a393e907e235042068d4309ae493c69e48db8c7a0dd4238469d88d600d48aa8d3f1a720924699855500d20484696808f06ea077c33e86670e1a4fbc0b1817d27ca48b4651446b88de11aca4341959a92092469980690242090c34e85df02be520c2a88d491a5a077c1af808f06ea00d400f802700661a0406a875120d21ab42da863d1a8a065423a8f350b4218dc2d28fc104ed06560b181df021e090c293852509aa14a40ca8d2f06c6082234ec12502462fb42a185ea86eb0adc019906b06e9109612a8d3086eb34cc1608d35058e34ec1ba834528a60b246a48243084a3514a2b84930a4d109669982c11a6a0b246a485951a820b1c69d8375068a34b419782bb1a6e090c01682b728a651fc6518d2f01a6043c01a84d711b61a6434e86670e32109400483ab1a7e4c0c1fb949686eb34cc15d8d37048600b415b9453058e34ec01380f3058234d4019903b05ee0dd2a29cd33058e34ec15b824306fe0b246a484771a8211ec69f83ab08fa35141608d35058e34ec069810f065e0d1469684d728a6236aa57c5df0b3152b603284631a06090c33e86672346058c0af920ea3ef11946a08c4329520ea48fb5213806e0fd49f483f11a8211e46a2845d1a8e10442068ca31a7a484c29583a923ee4052a20cd0317da468c69e83b700f20fdc2008d3f1a8e15ac1f8510580d234d404886630eb241e669d81d91a5d332629781db1a7e118483c85ab199141e629781db0a0a34fc2308d470a6e127466485b311be41e2328cd3d1a7e0e9c230806b01360fdc681824308ea19446a48d2f220a01b4086947f21fa44041688d331a6a34ec2aa81d928824fe2882c09b0ca235246978d3f1a7a328ca568551220952b62308d032959194669f8d3d1a5e090c23a82d328fe328c2308d030ca21544a56c3fd02c605ac9f78d2a8ca3010c1d3846100d6340c2ca91571a6a34ec04881d9058619f433d86672346058c0b58d2b24e6435c699810f0ca130563888d3d07ee14c468194ad1a7e01ac23083a71bee30542de83e31a5612746a485511a8a16548ab8d351a7602440ec838328da1a9c104816327dd52b62de8d471a9252ae2b193e8a953340c6a08c4308be121a3cac47b04860b4ca3f801d0f2a351a868c2df021a4342a52d4971a5d528ea358d36a92f03f4a3cc17700f1488e0f0846f058a0244a3c9223220b1554882522381220b14237806b1a061a0c38887590cc610041219222a8f301ac68186830e221d64331840104861544911c78f292a0024695807902c6057a83ccd0300d6466c6978d3d03b60fe483c51f9858a09925f7c55117de44169398d3297df15442aa8d4908fa3ffa44fc45707c11cf68a68d470cb3008c3ca8d3722c6) (ReplayFast.packedGroup 6 0x91e3158f02848707ac0e3423b820a462a10ec05b2741053e2dd84770b3d034e04a835701664ef2031c4290083168c8d34011889248ca002c00505aa328c0088d3305760b1c16082551a6e34ec69a8d311a720e3ca3e4011800a034c0084005800a519469f806301be520c6a18d4908be35041dc86551a8d00160028d3300230044695806301ea037416a8ca3049e351c2b58d431a5e34fca468790800b01040088d2b00c603d406f82d51946019412b8d371a8e34e41c78d431a5e05ac0eb821d0eb219f4331870d2346053c69e8009000a390c122878f228234fa10ec091011e51ba0a7c06301ea0b54651840b00f101060088d2b00c603d406f82d51946019469d81e3043a34dc6a18d2f02d60104699831d04aa351c0a78d308083087469b8d3b05aa328c8508d310082018c93980111a5634bc0b58d4303c603d403290a927da351c10f8d350ad24fe43339440843b0b54651825904ae087469882151a65087603180dd05aa328c12b9498829f053c3ac867d1c86198c3598005002a468c03c82471a7a10042a8918d1a7d053e0318d43002234ac07a82d5194602440078d35029e49448128d3d0cd2468a0f0c52f0a3104961fb901680230044121816080c7018c0928d3305aa1d42092c063024a0b74a358d48824b018c16a81251945018e69b8d47043a018c699856b24e5018e6a18d37043a01cc12181e100c6119422f8d491a820b4c04d80f280c7078469c8d37043a01cc12180631a920b4c88880f304760e3c67e40639a6e018c1508d350582350c68182d51946019417c80910cfa1acc45b86810d8a1a0c378821105920b442da826706d634ea17ccd391a6e45cc83c41e1854234d410882c105aa328c6a18d031a6e087403280f108ba11e423d8d451a920784164c0910d021b142af42a185aa328c12a86588527169c423421d843a34fc03182431a860a4c6a082a11a6a026488090fd1a660b240378d2b05aa328c2b39023058e0e5a150cd3f00c60b546518d430526350417c83791a660b041509023278e34aa1bcc21d048601c4167884c85f30a4c6a08d3f1a860be48558d3285f3018c16a8ca321d21c2c83f82110582408c8888d4920f247e416882f8852734fc6a1846105aa328c681821d00ca0044121809b21fa34cc14982c91a6a0c0488882d11a9234ec83c93f90d661e7c18e94768593090c3e8910085270874121809b21fa34cc69f80630526352416980f300de34ac15085951a690a8623082d51946340c0328d39071e34ec83c831d27f21acc45b429388c20b5465184011a06018c032801104860b2412a8d311a720e3c6978d3b03b2194469a910527f21c341f18009290a01e210ecd3f01e2087418090f508ba018c16a8ca3052634cc69780fd1a860de46a4847d08ee0a846a28d410e1a024c9148397a8f634ea1bcc2d519460b2412a8d311a720a3c1c78d3520f2488c811846a85430b54651847706f2350a149d0f50c7218d4124d3ed21420aca10ec0f105fa117407882d519460194008824304f20e5c31b830105260a8469a8d310122083c12a8d331a720e3c69781d11a7603f40ec82c30d0242a4362821d04c609221cbc0f106022fb41cb8d3880c7351c03191111a921a7469985551a7e15442c383f71a8e018c8888d49081a34f42a893e91a8647dc2988d2e80c71a7469985511a8e0b54651806322ee0bf46a480f1056e0b4416685551a7e463469e80430b0e0b5465183f71a86340c23291052949018e34e8d330aa2351c12182f51a861c5c2128d3f00e6018c69a809105821c646a284791bc203ca38cc40d1a7a0b5465181e12959018e6a3840d00e60b540088243051e440403183e724264082212c69d1a66350c13c82d5194611845f787191a6a0a3c21247199a8a340c16a8ca300ca0244160821128f634ec0f390628e2f15442c38d468d3b1544939469180aa419a16ac2d51a8d196669b8d310ca30b34a48455f85fa09e48fc446ba91235021f7c21513fd0b562358d4905aa34fc208865912110b561f78d3722c6350c6818d2f05aa34ac0cac46103ae05b41ff84a3032a004ca2d446b87de528a0cac16d07fe06521f7cd2f290211ac1f78d4888d7350c69782430f2a0dd469f87171a810fbe697948107de466c69e8d431a5e104469f8cc90e2e35143288d4087df466c69e810d05aa34aca4f83ef0946127c69f873d1a890fbe6a184051a5e14c42328d0305aa34ac0eb8b710a6e1cf469f8717074e227c6a0847507dd0dd623b82d328fd0b5600882431ac6056a124c1a91a5906560eb84a3113d056623083f9225904a60ec812882af0ec459a412987060822092d059286d00460948d3f28ca34bc0088d490abe1a740ca81251a560dd408781d70d2100460088d4502ae1a740ca81291a7e04946958375021e007c016824328d634dc6a18d2f03ae1e44651947f021a11d48338d4102c6024c8384157832a056469981291a7e049469583750d3a09246a4855502ae34ec16894a2849306540ac8d33024a34ac1ba810f05be0b6469d8d3503c60c748854195825234fc092948c82b309240ac82cf1a6e35340928d2b05b634ec0f182d4802300cc0088d3320da34ec0088d33032a34dc6a681251a560794019824d05aa41aa008c1251a56004418e846b1a7500460948d3f182a35242aa81251a5607942528375021e)) (q (ReplayFast.packedGroup 6 0x49461aa8348814b117c21c8487215e02922dac3a720ed132e26585b499a3023c6684fbf893e128c7df5233894646aa83bc06b08de41da916ce61245a396272fc49d1cbd48c6282852d1c812fb62498beca45b16f47334bed892200e242dc85b17da356421e8e74a013169c8044e878296075ca1081e51d0d48a67b784a31cb1488e2518f9ea42f18849245213889e46ba907c3e308ee473a904c05904793a0630f8623166d38f610882c104c938d62d2854704de166a716ce2d03ba075c0f18e809c5b38b40ea81df1c7938b671a8e2ca40f0d5413890eaa3ef04cc65e51ab9eb246ac8cb472381321c8a862c08f2189275624f8e8e937f07ac1a18b4892ff26fc4bf89d4a3eb2acc2868aa0a3e314242838b74a3970d4c1a451a38c3e47c28cdc52d0a563bba8c5c22f266d461609d81c69faf01541ed4fb99f723f5c7a15181954e12ac54e45a181ca10bc27984f522da17942d0517786ee3e2a813d0271d1d45ce17d8f72a2c7024415c867ca2b3173418a4d91812202346c850a5a14a097a734c49d093e39a27f7c4591fde114a8a0c231194f4be4653513186ba0d544e986231a0626ea896c231182944862a08d7ea21710b4020422784de151c11344c9a21613249928a96a21724fc9858948899313249865045a08a1372882c2f125c9440e24185c29aef02746bb498581f6261287fc329030943f623b8432a1eb354c0b98caf82da32ba4c3d299130e27c40968a9ca1a337a454c50b3831e123485949e193c21aaa859d181066d42ae3048328a14f272c0998af2a117018488149bf92fe26fa4f0c68f1d1d25fe84589e106d6270232cc65912fe04cc4a349858872117c4e6492b925650ec097812d153524ae4c2892b02662532850c36706c6291284bd3ab14c9423e1b1861f0f2640c437285c92759423607c80a4a1170d8c1b089ca99d304cc67450798b2e17aa161c2c705863cba839c1b3272533a60fe8ce8a0e3048ca45464386d6190a831c36b0ee9180e9a8860316112f165d78bc49d73075475c45ff83aa17fa59ac0431669417e2369494832b04140ca505982da51a2828c5fb25bd359e1aa8d66a0770244a0d502386b6425a6e7c4671b9d3f9e21b9230852713fc1494f5988c2524a1bac09b06e93d5604a90fe9ea703dc9f94e7382f241ca726c1691ce533b624e8e4c806306cc676402580620092795c64727b135960468d64835f07a40d74f0980da4f52782c357277933462368cd08aef18142bb4025803a00925bbc4ff0a792dbe5b78b790a162dda781d01708b13b261a98fc09d8708e411e821728213aee02e90509d7303e4a274e8f83ba5022746c469086e14bc927934f202939b627f853d0c52114a340c06703c61a0272bc1eb24090e361c683930c7539160b690b29a37346c20183ff07f6347268dcd1b081210146904d1b9f92102c68d4de5882631926f0c2db049d36865de833a8dc31b8418f4d8d8a161fb26b1c2f1260135362d5924c9a93169c1a392bf2611351e28594549a8b1074899841a8c2f160430b47ed83fa1fb20fac1f51399350e2d5876b1be535063258d2e9a7f063c9a94d3d82564ce269dc5a723b934e62a0932c9a6f16048074a67843646b235cca8314ce338c524454b8a961ae46984b93813e3f9c146479585da1e524bcc59f0b320b6616c85ba8acf16ac2b3497592ea25e45b48981096e2e4a5dec09120c52d1e5de8b471aa10ef6a0983bc8edb16ac946876d0ab134d69f6824f05b60d22699c6050c2934c618483169a5f140429e4d2da5ba22ca695c23125ba2072694cec51ca205ac67945f78bee429a691c48323e9340e118878899c7187c9a3470780920f3c38380a28f131e0c31287610dba1e2236ac75d0daa1e263c4854a99b30d8c3214cd585be07cc66a8cd903e60b7c23e852703420dfa3c8c4610f2133760eb820299b30734a018de499ab13f42809262999305cc8a14ca382e644e22ffc1710bfd3056184936297df15946ed4bed90b639b25dec09d168e39141408e568fef027413e87f6975b0084a054735a5c21cd4097813312951cd64c1812d1531034602d9158818f133439a87390e121aac1f080d1018e080a59ac40911ae423ca4b4acd82e6450c82f9138952b044c34249b588d248224ccc1cd00ae072a4c7c2112116098a4b6c5a52569258608d81aa92a7015c05d490993122b3246dcbaf179521b62d18f088527175c149484d909a21b466c82551d8521b612c825319ad213675d8cd504ae3ae23cfc053010d1e562d5925d24e91dee2d2827106aa0aca3a8c4830b7d1cf639e8ec11e5a14bc795473d8e7a1d4412a8ec90a5e3d523a8cce30a5e34a239ecd8d1ea51c66315845a8e2f0d740e546f180ba014c0c346b3806a008c09f46598cb227a40968a948cb304bc09889b48997337432c84c509962e4a133c2671b42361413d8d968d3b18a431b839a8cb333745d98cdd097e2e5a32acbad0a162ef2328c639073916d62da8999130a129c4c745b58b6a4d044c045b5897a49fa2b4c35b06a606a22b3c5410b7e1b0c2a4455f9d1a4e2228cc28322420c4a235c3670f7d11762d29433055a16a43bd442583e614921f1c5a504e2167a1cbc42d22f90de6310921685f3169c8e542d588c6079c3ac42c992a625b41b3836b12c10a861ad839e84cf099c7ac827f1e19099e140827d1e09) (ReplayFast.packedGroup 6 0x2c6c2588b1c9e0b2e942588b9893d74b0c4f54efda7d211520fbc1ff03ee07f44cb4ef783d6441a764d2cd05613aee7458fee9d2f13e431d4e8b81b64c4a735c4ef0c6217aa72dc3b12605395e29281ed09e9393e15692090561034622980d108b1391e8c381889c1b414c1464e05875641da3d0c61f0f4137fe1aa92ee8283046c0a04da9918a13026d2c271069935e60b293069a934eec8184d17886216625b8cb6f0a1214345b84cf986ba02dc28181cc99eb1e94373877e99cb14248184cc1831e3302662c2f126a90a8632582a0998718a46974cc18f261b943bf4cb98a8647fa654c5b70b7203ca429c853234d2fb6158901924112f6e7ee927496ff0b8491f4b798332238a5bac5bd1a252dce5b98b75087210dc6d24b759f2610f46d44b739b563e9c21d8f9490530d744144b6da23e0ab25b5d3a503952d960f581ca94fb340c53e401b803647d2391c01b0e452d1e00d8bec9677006c75d4b3980363b222d0c01b0b412b6e00d8e56950b006c6a440d38036034a10ec01b043929e600d93de91d7006c9eb44278036109a473c01b26551f0e00d87c28983006c26048e380364f4a466c01b1e09232600d93a0918b006c8b748bd80364c22458c01b1f8122a600d91009147006c90248a18036485244bc01b22d903ce00d80f28073006c01c489596722cea449c5011dc9223e0fe888e9113196c826485d80e6473a42cc23523ed214e80b857e9093465427948458b4e4ad22eac2310a820c1c2ea929c82930d6c28181488f1308d43c445f7908a17dc54287df8cb6340a2fbc65b0bee1f7a422cb6b284a29ea414c5a7016e0aca3efc4ab15b51f466818a788f9b0f3492447c986aa3f6232dc61f0cb6187c5ba8b6d0f92187c3108b7909f23b923e4c61f09562dfa3e2d3a9218d1ece3d9834523611ece2d1842d072e16742a191568cb72df496c8b6c899f474c5fd85e5099d15ee23e8524899f13ec216839727fa13ca263cb6516d5051600d8bed27c600e2075c0730bd503a6187813e80e7006c8914071864a25d2037c01b104247941368bec80db18847f9402b868a06b2014c4a52355009e9cb815a8037196c6bc84cf005201c403780e9064a006c3d987c5098e4d342bd8027094633e2013cd7900e601c41188efc803703ac074802b0052133c19280270036051468b87c9095a01b42c088a08f93196c26788a3269a3a5a075c029099e03a41928649004e006c30a8605028a01b42568e971a2d03a674584cf0052192430c860501d203ac2dd889700e21f343e4857b1129136621b84d88f9f094c5ed47cb848a2dca267c7cb119a133c94388288f97133c462420b8b4a166a102ce0d1bfe32e2062c20b018a08123e0c27124a217362f383e2899f133c2e6832a862f08c418b45cd8052192c3ef801b004e34bc0a344cf8f96225c44487c509561f02036c8c9117a2114038806f00da05342678cc281b304bc0fc82451bdd00a606c806f00da00a43e791ad21ea17323e7c7d101b201c4037806d06372134662817702da463c66040e7995205bc5a340d99092036418d80e726be036426388490f8a214c2c087d10f920bc444987cc81cf03643e784c710924d343e4861101cd0c6e18d88288f6f04543db484188c20f8240dc4d508651ede26a819281cf03a4073837d0aa203ac2dd80d910a61f343db85ab06ce3f1a2e6c06f00da354c65f8169196503662e6802b1082206c00d8029047a214c07480d906020bc4118807100de391c67a831d1ded17366bc85cc907b3efc735481f860e1e322e6cf8310b2173407480d900e2207c466883d060223247e9483d8b023812412c35d104920b631285cb0a99173642c85cc904b02dc2d382b48b9b209441e87cf01d20364039807100de01b4180832911524d349bb81830256217441688b10fc20f342e648259f0620f442980e901b201c403688e7060220947278cef1c0a23ac11488e30b563392727c82500e2006c01485811d2e08f47e9485d848a393c2518f3290b30bc4429483d907a212619487ce907b396c9a68859109203a406c8301107a2174449c0eb01d201cc03785ab0b76224a7c1d0ab0f9d396e42288491153129c41447cf9d161f3c44b87c09137076c10147cf9d161f3c44b84ab0f89225e037806d03111f3e3e787cb9d1601bc03681890f95222626284b9117922064408f108f9f225c07480e706fa1f3c42980d90602222445448978f9e4b3a442c6050c311f3e07480d90602214c073807100de0df43e788850b0203a407585bb01b20c0444b88590b5620f47bc489790a603a4073837d01b20c04444c36711111f3e42e82f10f9d224e72d84a31f0522261788f6a910b187432d48818aaa3c62429c89b0cb6220407580e900e601bc4448885112e4d3493188930b76127424f8852910b22242558884a4c72224440934d112617ec6a151f58bd22fb48f7c275069d3f6613891e7069a179c0f99095239d36062f58347280128d62e683150b9e174c8f74a2f945e28d42558a30995b01440424c0d846230323ddccad0f7535866b081b7036a37e26b0c00503663602656ccad037206cc6b04a9f953e47d45544fd19b5a06e476e4fc98c4e18cc1d14ef39de614c47ec4dbb881e415a199c3b1081e0cca44fcdbb1fa210ec7e44013a8b6004c44f4d6d811a024c6b65075811e41d292ec46f07c9))) (q (q (ReplayFast.packedGroup 6 0x7b4391530b8c3e08d465e530989fe168c229841f23a201b2983c26f0289404613694189fef49ac9304bbfa866167c2db8bbe8aaf1da43d285569fe7168c808859922fa02b43914ad1833a0d3a468cad10b3120a62158038904b02dc1ae85a30a0620a441288f5039a09ac137811b06021f4c468845a96f3067490a437f86ae109c2f2837e828b13f48378144902f067409d81ca87d3168c2148e2887cf0fa41f3480996f2481a2bdc13d2679109e216936086ff140c216886d17f62b0c2bd40af8a0602dc2d3864b1fee500c7f98817015e20240f6837f0dc6109c150437f83e60dfc16b82df23fd4c0e7d3823ca52300dc9484f25a6d223126dfd0991a7a3c924e8c9d11199362e6c585551b7d4be61aa8271247e1dec5e18095016a22f4260898911d5274613a84c0904718844e840af8b4e13fc41188470bba176405752e38a7e4b8a977c5a90ded133e21683e30f82179426740af84e2229490780af11894b9613886f70b722cc2971c41f04c2167a970c3cd093140de1299036a5bf187c32b52a3a33e46bc20b45579be612742ab5249860e187c8234bc38a8a2f0a416c7651059351e2fd8d4683ef0e040fb47b38c4649220a2d2a30289133e3d984cea0eb077483a45a181be168232cc1b10cb10cfe04b833e91d7042c47552dda392060a8c0d4252301408e2d2923f0ef6408c04a80b116f2231490785e700e606748f352d987c6483c21952cf8c3e340a8c0d28b23012de613887c119ce37fc23b8b78a59b169413891cf1a9e32a49224f2382663c8a965c2ed22054b0e176828ca57f378467752a3812e026c27948c9a22a14da1c8c8c90721029607d80a4a32721c48c985a925454ae61228ba89af7104c0c58d7b28bd4ad608682b493a3188c4e84849885a21b427d83e312f211f40778848a53b18e415a4f0f9e1e3cdc1298f6a9fdf10b4436939b1fdd2c766548b1ca533192c74b5297a77e3c3a110d3190441424604c809501ae038ca0a4fd5a2561a5415846b18d6238f2429c54310a527a617889e89f9f2cbc58f84a7164d0c0e02c830293d30bb4514448d891a279c24789e8947f28cc51c84a7147d27ce4f98af09c4f17942cc49f39c4e2be2246c48d091627ca713c4a71601374650089ef094e27e25c5cba3079a2e2a6a2d33b0cad345e9b38d44898f4a5c2634bc5976e2e9c2538bc696a3254c06f8e26963b485404c80731a2e00e2568c47d12f112f658e84ab097a2c8a2c9c59316a22b425aed3a5119607bc1a54b3186920df4594c34903d60d3a585cb21121212ac6e84ac9895227ba2c5c5470b152aee55d836b06ce2c2a55dcabb06c62b222c5c0730b16026490a4b0f92b2255c253895a931303c495c459396622d741b08b028b1701cc2c9858b01c62f12484c90916511b862fe86410dc21e9a484c90906d626245874baf8c3e424232ac655175d3f2e7ea8fcf07fe3f2a7eac40507f63f521f3c3b907ce25e2590cb2115972b2c1b1836715794a5e1e483cb17054a36293853692e307dc4b852878aca166a713c3f5082d2f162a29215204216ea5e1c42b22f9195632a8bc30a0e2ee25d7c6551791236e5d788db178a141c5dd4e2587920f2c5c04ca59cc23e2c18e8f3e96272c4c6524c439886389c7124d27996a094c65b4d1f9a3e10242028d269a3f347c2058fce96271eec12a8b12a4ff3c7c7a582551a3110062008cf2910b192444252639f623e6421e8dac88033cec2008f3ea48b053c2cd5237a42a3ffc0a78545204148562cd859d013601ca854d0a920da0e7a13fcef91b0e09fc79751f19f1a398c18e8f4096e33f4c1ce4b6f96e22dbc8f88b7ca40b00fc01e8004a2d303f41045145a2d245128fbc50b215541ce9db9073213147d61b5928ca3cb026404a9244a3a3141429b51ab845248da8cac86b0569463e04c8095056545be4358cf29bc7378c54984b1152d419627581ed20c945b61308334a2b308c49684a2585da289289ec91310860742891c24514e5447e12b8ecaa233095c7b542f998ca232417c510f846208bc5064f339e662aca485c1051af1218607b890a834700b40d1406f90c201ba301c35926f117d62fa8602a15717e46a141e188c607826b6c10521552c6e0828b1a8f2303f43c8402b83d600aa542c08f1ad90cfe19f8a84a203019c8e848eb812a23aa485c04912151fde17087f6952b05d454a50f5820651b211dc1db047507860ed81e0a157118488c4b1b83b65072342c1750d0927ae770913c91cf188c1ca469b8d36239a260cee1098121f67cc8fa307f23ec2262c9eb097a4b2a25cc4b9095613144b244b992c612e458d43b7876e21f281ec53d09953fce28093c90236500a7eec6290c5a0ab27ecc1f3221d0c0e14f83029a7f123c2868d3e9fa706246bd948a9e0b192c29e4e7b8c962dda6f1c4bd258d35ee0c58119031100a676d8ed91af63b4c76a80291c7532ae0ce803896833c1425e92e29587069456184f30bd233ea561c1a509e9068e1aa8035003e13044588269034603ca4b9c97315852c4e6f18b13195639ea4afc13112bd195632a8509252d2c665a08361163136a61a98da89f8f0c1c0998fc1879a4562764cec90559241648287a49f7f050c002424b84a2092a7d3c05900ba07427c1c5010c9640f21c8cb4709dd092e12582cf05590e2e1c583909e67297c1b18a70963b) (ReplayFast.packedGroup 6 0xae79f8463199e036c6df87290e4e199c38a866f00563cc4085810d1b0e3b1467984391c7229047a9433382c6413c694402b9e7e0af415f82b91e6e3d1479791891b0e00ac79c815727160ccc679402ba49e452426a84d7036200ac749518985c204249c68f451e7e055c7f38f389b7f333c79f80f5090e10e421b8d871e72042c79882bf1b7d42d679f8f41001a361c084810b19e63cc485a85bd0d063d147a18f3d02ae32fc79c50b599e601947628f3f08c6333c07a8725201243140b18d29274a3a4a804c0650e521c94333823b000601e2341cf3f0b7a3d14a558f42801b3cfc7a08463199e03d4046800d1ca2019c0f287590d061c943a98487086a10e479e852109aa127c28a400d801a3b126dfcf4502ae3d0a006c08d1e7e3d042318dbf0dfe08ec00690091e7a10e4211500980ca33cc80b807f1fdd36fe6678f3f01ea198c3928487087a10e479c8f3d202e103c679803d28f1333e79f80df07ee10141ff8f39227e3cea605c0671ca12f6e7078bcd97823cf25e3c5bd1e612f161748208978306c40da8e93023642d25dbc5951e5d2c166798ec501b62c125d3ccf31d8a2e367a98b0582c62c12520c163148234a25afd1c91ca12cce7628cf3160b34a455ac1711483413c70740ff8d4e03fc298915a940b302c31d497185da08bc5ed45c9834209c42e4485984624baa410c5a506ba0ad415780b1260d0c5e1e2925e84f708e417d8f0c83ef07dc4b840af85c2481a037c06f140a2e9c18b80af04f62ccc5e28ab526764bec51a83c5171a402404e81bd031a1f2429b431780de28145208ba7156a0c5c42c45c98f922082037cba700de2f1c2538bb680df2ad403780af16be2f341b38b0480df02bc5af850104f62ccc1ab8dbf1782068418b92111482333c4cc812b00de411c2e4850520622f326dfc621015e41345af43958c461e4c31286e51b7d09ee5e68ab50c460e540578b5f06c609ec8a590498dca188c3c9427b84524624170826104f62904824835d055d4626057932f16bd41260578b5f0c462ad450290730c4936fe36e8dbe815f0c5c55a80af140a2c1418393d4867f0d6445282711bfe1f045e1834d08ee3ffc19f4d3d86b216941388dff0f8211dc9cd8fff1d910c5e30f8bcc815f0c5c9ad8d3d05ea02bc599826906b250641cf86290c564c0c1564d3d862e02bc599935b1a63169445282710bce491218bc0af16662f341b8835f156a4d6c58285a504e208c492285e70bb240bc0c683171f0606845e38bc124562e9a18bc61f160a2ad41839188815f2f3455a8d31062e2f049ad8b0527ae2f1c05793d29a63281455a933b062e2f045d3935b0b4a063c118854b1a624b8c8244317956a2f349ec84fd0c464d6c1ac8b050c4a1bbc18b8d3d0efd0c5e582830b062d4f66582830b0c464cec82343178dba0c5a9ebc5fd06d633928c4d33b23114d6e9ad8b05156a0c1c9eb8bcd2676187c8c452c3a5a608b436c86cd25854f5e6a08a41156a4f5c582935b171a341496953d794822c1455a935b25a6239c36e8b330c4a0dfc3108bc0a7ab30945d353d3971a44b2976c61f25d94f1e1928d36a77f03f483053bda30224aa3eac7d519514eee30085f91611487690e89c8a53f4a7c54353b7893a4eda90ccfb124323eac0528daca76f0fec676870f0e7613429d5c4eb27cd4e8625684a712914e7e53882ef142533568098cd4a7331aa434b811503264e5e26a851ca72706d46d65339a672285a9c4c2391852312211bcfa7046d30a61188c28a70f07cc45153798c8e18629b3d3e119b14d3e176824527324b4a53ec65b14f94b6694892d8850b08c414286cb8d9641043af93050ba22072429c5a528664fb442952eb85e24baa902d35d22e141ce37e86dd0dde41ca6e8d20500f113162628dd086a322f41a84a798bd640640938a78a63319c438681590aa2161238cc6290e314a360e881cd02364faa8bdc4f925193fce15982b516b30b3481541ff88264f320fbc16303fe07dc0fc8b589fdf057c0ae80db22f52fee316862905f642c445482b291b7460446d484989f6168c4248fee8b9b17348f34ac38f563362213c35709fa10b42138bfb158617947f94871879221c4361854ea52708b44734d318266063c6989293236d48760998af08ab715042ad5001997e4d3c927428f851e08e2734c43d200205626a9c563243932fe22f84372029215e048885688db1a2c38484a508da51646ee4cb3808601e4a2180fd1d8d32be98c901892630bb417889309337354c4cd816902e632fa4cdcd53195e32ca4b7c99b12b60d9c4b7483d9cd220f29b1c26b0565346678f8f7f04b23462512c2f1144943be07890ee934b09144d25361a7da49cc15552b5a2564ad4044535587e60fc406f94a6a47318ac91c4ef59e7611b47a04d6f80d235ba767d1e1217a0ac26f5ceef1dea16f47674d6f84220b045de4d619ac23a146b08d6f1bd54d4e23d92a2908b13ec422476d8bf21db2482c9050c814d1e91d9322a50f150c6109286a46f4ea491b53418b4a10c44688144a67b107c2cf533b974e04cc5025339946604cc4d353378c461f3250ac23114294cb61178231125d2dae8278b6aa65718a431b83a2a64b168c1f3842b07854c4e2fd850d175d353630f8d4ca4f72ac493d8a9aa61b2e441e68baa8ca318ac32851b1a3a621b41cb91b11d16)) (q (ReplayFast.packedGroup 6 0x3b145c685e70bc6333c07a80db189e3cdc1cc8031070601fc4ec8201004e39440a689c0814b001c79c801b1d8a2e3479f80f50362029408681091e62361c8a486730d5a16f47a28cd51e6e0e0c2988206814b029474981b1000e3ce400d8ec5171a333c79f80f519e62c1465980432306198c3348cb11b0e19e4356810b04063cc42948383205a3cdc26a90710326045472840a58362001c79c801b1d8a2e342f385e30bd2333c79f80f501ba313c0528cf3160a019465991830cce361c08580cf015602b47988d8111823cbc79e845f22c502960d880071e72006c7628b8d0bce178c79f80f501b6313c08681091e62361c024843d229204a433986ad0b7a3d1466a8f3707060af4103820102c611fc0138c0b139900c67988ec51e6e0e644eb4007806233cc0848d87021a3cc400d8ec5171a333c79f80f501b614c415c81b1036a03547498f3d02522d2422f80a5065e0d1c00080071fb63cba15cc4e9006233cc0848d8700363b145c68f3f22861abc39682b90ada0ec41d98f3b1e7a10e46b642b99e7e13a4762801b171a450c354866f0a6200c467981091b0e043479880f5233a028c15c843907663cf25c6c1d903ae3cdc3c8d0711ca115b60848d870036178c2f480d7189e011c0228ef91c1e047478444e99d8a006c2f385e301b6313c0b1816d004e3942018cec51e7e037c06d807500ca2c142748e5103ae14c42b68f3b07620fb420680ff0cc619a433586ad0e5a449c3c88f3d006203560dc80d48f233cfc07a809308be36fc3ac456d89461e422aec5ff1d2513a600d80db0246058215cc01b01ba035c13c828104fa3be4797821900c222f413b417789aa05da094c01b0bce178c2f480dd189e09e413e812882ef493c79e41299b023cba07fccf3199e3d4c018cd8702164e32015c53102ee43e4a4b401b8572361c79f810b1e6215b479f8bcd1e76118415c8d87171a3ce402d803119e63b140858f310056333c6278129292e000c9c580ff00363cda07fc17700ca076487a80fe82533cfc15c8d87171a3ce402d803119e63b140bb853102163cc401580f5189e19a43568f43003604a479b401b81be036c06b9115084a44ec27c853d0aba18b4325910709d2006a5e6cb8d1e72037c1d88bb787da2e9e2068f42971b00c467982b91b0e3b140bb8f3f0a62042c798802b199e0f140678cb30cd61cb42de8cbf1e8a3cf41dc901722aa158c20e478f9fce3cf2199c45f1e790ae6762803119e600f40158ccf1e7e14c4a4b81770cca19a4335866f0d5a1cb475c8e9305723ce43c7843508720cca3c7cccf1e7e03d406d8e390146121c707845f17990ae60188cf3007a333ca4b866b0e5a19943378f3f0a6200ac06d843d229232fc71c8bda81ab2f0470740319e7e00c479d810d1e6216f47a28f430822354a018c1091b0e0234762810d1e6200ac79f80f50f1e3ce415c843508723cf41d993fb2756135474981b503aa035401881931c1e043c08a8e5102f2435a06ac46100d614c4834867901aa1a9c174820685733cfc2308ec50212361c0158ccf01b635b439487270e1a1c543378e391c1e0ae400483e1094639440bc904e857304246c38ec51c72383c07a80db01460ae40d88ab5836a13544dac9611d251e3e76281091b0e3cfc07a843d009235b439487270e1a1c0c3378df710ce028c7288e0f0362496a3a6ce9306674ffc79e42b981ea036c71c80a31b9e2f6a067cec502163cc40848cf31e7e3cec230806b199e03d402183fd00f2154433186670dfe16f47a291571e6e07649fc8fe70f1e3cba015cf3f1e8214ac7a0802b1e76033c6c38ec5011a01ac79f8463199e03d40ed82b9047619f43928683090e33cc21a8439087a3cf479c80551e86104c8f942b986663cfc2318ccf0e9a33cc0868f31057a0ae479b8f2f156a1ca4393870d0e2a165479e83ab087234044da8421094a3a4c26a8e51068a06ba55acccf1e7e03d424384390f1f165479e474d83b60ccc2d48f3f08c6333c07a80df18a21a0c394874d090e10d421c843d1e7a3ce4479859509aa0b0c28b93490a291a0e03a8ccf01b62ad2199cf3f08c6333c07a83331e7a0eac21c94a086673d141998f31021a01ac3c78682956b199c5c6478f86663cc476281db021a33cc79f8463199e03d406f85af0b6639a479c878f0e521d342438517086a1354479478f999e036c386866720be3d4c728816315691a0e762808d1e7e333c06d823b0cc62e9a199c5bd1e7d033e0158f3b1e82033c199456d8b7a3d12199cf3d021233cc79f8f410ada0ccc79c456d997e1c9c38a8fe686673cf41d58ec503b6042c798806b1e7e118c66780f506663cbc8b1870d093a0f82199c05b021604248658874819f3b140ed810b1e6201ac79f846301ea033c33391630b7a0cca067cec503b6042c798806b1e7e118c07a85bd1e8a165479791630ada1c34067456d9d8a04246798ccf0012525a067cf3f02163cc42de8f45021233cc3c78551273500ae7a090b500563cf40678d8702161a0c79840cf9e8242d40158f3d019e33cc0868f31057e0ae4199cbb71e89033e0678ccf01ea3b141998e0f02e206e48a88f52866700ac79e80cf1e7e118c66780f5189e3b1419986630cd219ac3a586ad0e5a121c21a852109aa145c2d993e91e8a15b427688d7148306d4749433380ea333c06d83331ea5) (q (ReplayFast.packedGroup 6 0x3d02015c1ab1e723cfc02383f7000e00042958463005606c40f08e51010233cc0808ec511ae09f435586af093a199c3968f3b1ea65034243840d1b0e3be421a8303271909f600388d70d5a352c15e41e19e7e06ac79c804704fa0784679427d805606c479f81ab1e72011c1fb8007081e3cec13e8ec4805700ac76241e187ee001c0f082bd974e3cea0f0c10103ca40a4236926680573cfc29581ab1e72011c003802b1ca2127c4c581890327104c7a14141800e050452089268057076c79f810508c614ac0d58f39008e0fdc0038001010233cc03281e1090e10d48d78d87011a00f47a9802b0cc60e040c9823a83c3076c08280070e521cac80486670d5a3d4ca0691691b0e0b9477c90811e6106ae79f804707ee001c00082d51e8214ac2318ec5035639440408cf328862cd433581b10e5a09dc80a41ab83b60414231852b000e127c15e81e10a2a13540d58e93022a2754722869303621cb413b84868357001c08d82e304ee06ac24381eb0e52440479b868f06de0552171c1b1037e03546c342bd820a001c3a787530e561abc24382bd19b90b5676282d51ca207c48b042d59e7e0b8c13b804705aa33cc24d87291ada11fa24dcf3f05aa33cc023870d1bee11fe79d834788223d0a171c1d71e7e001c0d891430d5219bc8a48d87037e4e6474942d583ae3cfc2988105008e0fdc00380010086510c01586690cd60e04356872d19ba06c413b901508ca0bc47a291111e610af60d882768573409c7ac427d820a14bc23686a719b909de0008435087a254c6c342239e76405c3c74193856e0ba41808f30808f12d40238f390002064c4ba8f3f195a147426a800719e6510c33186ff249e3cf423a8b0d0a49064e0c98f40840f32b467941938c123b140238f39000e14b49db8f3b202e3cf40c98cf308122dbc26a8e8d1e7d064e4ba80471e7205e47288f3f093e101453e40478002017c0c98f3b040e3d0424e8046840f064c79d83c50256141479f83ff14fa03fc25184a1093633cc728810103e23b14292853108ea11f45b488a716fa3cf47a2849907561cbc7ef85ab0b661b5c0ec9076808f29f420180468327017c8784177893e45347a040a7800e510c335872d197e029a0b2c001080a102c79c8cf300be021207fc4a301fe05e4728412988aa430483d40ff893a128c7a090d91ca103a62988ec4814f405c79e4047810a33ca00dc40322123d4a003cec502c600040038cf3003639440b290891c1d009e21e87068037006c0b98e0e8037001c67980010101003621c8486800f01d40b88e0f224a34a2000c0db0002361c08480e90002361c0848cf302163cc40038f411d8a3cfc07a801b1e5e003414b88748037076c297846320761ab48ad400d8002361c0848cf300ca042c79880071e823b140ed8f3f0a5e118c00d85e70bc617a407a80dd189e088c13b8d8106823a4c79b808f07061ad2000c0071e823b140ed8f3f0a5e118c66780f5011a009c24387270e4a1cac33786ad001a2c6c10180a302c60004023803d04763be467986951e620b8c053400d81fe383c762800d01b606c40da89b4804f3cfc21e80271e7103fe79f80071e823b142978463199e03d402281b901aa3ce401393430145009e0068f3f01be10d421c88f31e79003626a8027001a3a4c07f8d87036a3b1207fc01b09aa0034749802703623b140d98e0f023a518a006c02703623cfc0038f4108c6006c06d8127137e06a479b834703ce3cbc0068d870212042c6798f311d8a40ec29783830d5a45a4074c1631665003600d8027036226fc79b812701b606a41a38f2f000e3d040f38f3f08c603d40068f31021a3b1467980650d064fe2006c01b004e06c409380db03520d1c79789bf1e6e0b0c0038f4103ce3cfc07a82e104fa03fc6798ec50a5e00341c181b90412383c0b1805101d103fe79f80071e82118c00d85e70bc617a407a8c4f00ea019401e8985139a21d479e843d14f23ce2013cec51e7e001c7a08463003603d429781db004e3cdc8388e5101fe14543a986af02da080a07fc007093e3d0206ac43d26864522013c0071e82076c79f852f004e361c00d80f501b600341018b1b02c60e0c798810d1a52033e091815a801b001c7a081db1e7e14bc0468463199e03d435386af0e961cb428b84870c7a10e47a28f3d0b2a0b0c0068759014b01ac79d40279e7e001c7a0801b01ea04240858cf31e623b14032852f004e41c479b839907060af458d86a705aa14dc44840279e7e001c7a08ec50a5e042c798810919e6333c07a80df1ca234a466e86ab0d4e199c2368cb301fe3cec2de8f39231a158c7a240078036333c79f80f51d8a2e340038f39004e33cc5828cb30086198c33286690cf219bc35680d51d2602948a48cb10406361c294810b205a3cc426a838303263cdc08a8790814b033c6c38ec501aa3a4c0d98e0f00360474052946281ab001c79c8ccf004e2c146798cb30cc61bfc052801b1e7e036c09381ab1fda05da067c0071e72333c0138b0519e632cc33186ff014a3b1400d8f3f01b606d406a8e931e7a049c0d584d5249d009e0528ec5003604246c38027036a06e47498e0f024e00c60288146804f001c79c8f3f0212361c052801b1d8a2e348a4866d0cf2009c83889bf222a39443db8e92804f3cfc0848d87000e3ce48a486730d5a043479880a50036) (ReplayFast.packedGroup 6 0x125c20280311ca20444762853703ae11e456681b31d2607b402340319e723cfc202800d1c1e125c025853708f207c401885010a7a18b40e580478a4e1354275890f1e7900c629b8ec51e723cfc202800d1c1e125c018818b008e03fe1a389e2808f07c40068e0f000206e40d98d871d26013c05d91a111a604a2018c00d1c1e001c9d2892303663a4a006c1c5008e3ce40068e5102323cfc13b925b19e60f5c0a0401ba3923a4a006cf3f001a33cc018801b1e76011c79c8c4f04fa11948c88f44801b00c400d8f3b068e006c79d800d0a6e11e48af4031808e3ce4000803107ee102410340318296071407f8e9302a200c467941519d8a011c79c81c5001a14a400380750106062433486ad1d7240cc6c34141a8c6361a07fc0ff0a6e003207fc09700ce006c79d80471e720714000847903da3fb44b080f31e7a135415b80931d8a075c79f845f020a412a041c043292d006e0e280831b0e006c0d58e508037006c00081c50106361c97e85a7001a13fc0238f39000e128c79f845305723a4c08d8fed0a6d020e0418f3e8037011c79c83fb038a001c00089531b0e050479e843b01fe394492d8cf310c23d4c00d8663093a1bfc7a08dcf1d8a07c455a40ff82823cf423380fe828300040e289531b0e0f7c0068529000e050472884a301fe3bd47628151285e3a4a0a8c9e11d7105060238f3907f60714003925b19e63d4c331870919da3d04469851681ff011c79c83fb001a14a400384a322ca1c3c39d918109a1020e0238f3907f6071400685290002118413b80fb04fa121c679872901021c346fb8e50808f003402380831e76050407f8f3d088e14da0a0c0831e760ffc79f40ff838a000402392131b0e003427c8529000e119c1d580ff19e6020472884a31d8a0f840eb80f909421c3c22b81b5204a1ab47499059223625841b281eb1e6d03fe23381c50002011c9098d87000e3d4c335872d02a23cfa023cf3f01063cec0e28007000211841ff80470e521c9433380ff1e7a05046c38f5319e602047288ec50946075c01541418892254a023c0831e76011c1ff846100be0034294814119e60404243843507b505060418f3b07fe11840068529000e00040408e511e0a3b14251819503ae041415b802b0d4e446c1748140808f0ffc23081c500020ecc79e80ff0e52054467984e307a23b148d780471ad90546006852902021004023848681ff0ffc0e2800d0a52001c38686671a0203fc6798f531d8a0b8c6c3408380be00041d8815119e6103c04181791ca205dc79f816514f9054679f82d51b0e05441d883d708723cf42398bb687af001c2058f530cd61cb433486ad01ee07140068529090e118c22f8f411e7a3fb42748e9285ab0714003800112a6112421a8f3f1e7a117c1eb8cf30202102c20087290e4e199c38a82d500f10f5e02f8001081e02120a8c3b1000e000408781190236394474981dd07ae361c5d3817702a21a4c396840109c633ca200c1c51e7e00044a9800d0a520404205833287af0ec45d381191ca2046c74981dd021e0034294800702ee054434786ab09d109f60e2800d0a52001c13b944321c640520e2c00d04fa361c2008007038a3ce479f8ec5037e3a4c0ea85290362041410186ab0cce510c67986af0e5a1c3435384050a6e11b41eb8f3b01fe3d621ebc3d70a42121c21b8f3c88db001c0e28f391e7e09f46c38ec5037e3a4c0ea800d0a5206c408282030d56199ca218cf30d521a5c00084d5280a15b21ebc46508be3d141eb8f3c8803001c0e28f391e7e09f46c38ec5037e3a4c0ea800d0a5206c408282030d56199ca218cf30d5e1cb435384350a6e39b4202848708ca3d141ebd0130b2a3cdc8ba8f2e838b09f46c38ec5037e3a4c0ea808f0362003429480071e7e041410186ab0d5e199c39681c51e7601ac230906107ae33cc200940d06660b9c77c83031e610f5e79f81c51e761184762800d0a52001c0d8810500020ffc33c41c580020714a388cf2838b09f46c38ec5037e3a4c0ea800d0a52001c0d88f3f020a080c357872d0d56199c0e28501000201d41eb940d1df24384956833306064e342068588866710d42248333090d0f5e2058f3e84fb003428081b10a52027423f8f3908da33cc7628f3f04fa0fdc69784010c520ec478183d684fb03dc0038f5304fa19a47a086ad113511b67628f3f001a11fc79c846d000206c429480070a6e126c79d83ff08c219e6250856d81023942250c1d719ba128c01586a68937103c8a7447f88da000423f8e510936128428bce93001a14a400384091ea619a435684e99d723b12250c08119e5126e5af847f836211fc33991491e7d11fe0d8800d0a52001c3568cdd1d8911b607c8ec488473d4c07b917e86df378c93d41e18d4e2f120d5c11928c503a615b80f2801b3cfc074800c808f10e46c3400d83563ce40238193001905068158f3080571c2434583e1002e0542006cf3f1d8a04140158f4103563ce402f804707ee001c67981e105c6361c0a08f5304fa062433581f10e5a2f0479e845f00190b8e082800112a610d42248f3d08be121c39487270cce1c54a4b82d58012108a0f0ccf31e7e3b140158f4103563ce402383f7000e06c413e8d87037e3a4c0ea914303c24e64728427d820a001c01e8f530cca19a433786ad0146482c75c84350e99078608c802b0ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39440ec80071e7e14c456684a11e72126c79d400b9e82003c79e800d1c1e019c005806b1ca23cec79f849b1e72125c21b80fe824b3d040528f4508fa006c79b81d9001e3cf4049800d1c1e001c00087590d4e009c6c38095024a06cc74981ed01e60b4c7988383041204d62988f3e824b07640078f3d01261d64353800722863cfa052c0a5004e361a074c06501d102967a080a5006300c479f40a580363cdc16581d9001e3cf4049800d1c1e02946798065007e03f4074d05b292d02960528f3900363cdc1658f4109363cec0358f3f03b2003c79e8093000e00040828531266a418439680c783620ccc8d740a580363cdc16581d9001e3cf4049800d1c1e001c24b80a319e60294033800b1ca203a46c380c701fe10dc79f40ff801e3cf41d4800d1c1e012c00383cf0e021c1437f8689084204d426a81b103664a9474940e988763382052c00f1e7a024c00d8f3703b20b2c0518cf3001a383c05280c71b0e03e421d944d0cf5031e1fb886a814b006c79b80a5014f041479f40a5801e3cf404981d90596028c67983a9001a383c24b804b000e19f433d91b50d0e1c0c83f86a7079e10d421d8d87009e467c9e581b104f2054489c8f31002a48848fc8f2e8147019420480fd20b6020a00dcf41001e3cf40068e0f000e000479f8027020a14c46c38095112e3d1400d8cf3007e011c20594971e72198c33585bd00b61af43968f31066602f4910830304f23cbc77c820f23f1006e0138d871e7e3d040078f3d001a383c0528f3b00363ce421b80a3014d006e7a184130035029e21b88668037009c00d40a58002025444b8f4503e611e407982d1178d00c61fb840507fe3ce48a78f3a803721ac6c340179cae1472007c0171b0e006c02780c7001e3ce4224840f23e5003e05380c7002e361c00d804f014a3d040078e93001a383c00380010176112479f8f39080a14ac24b80ff09a6182401880e9098903fe0068e0f0226001c39b905d01d244e2063c0171b0e006c02780a51e82003470780011e76127406380bb086a112479f8f391eb2512c43340c7814a3d0479d849d00360034707800f1d26044c00381b102963ce479f8125032629f200dc0a51e82107c00d8f3e814b0034707800f1d26044c00b8d87014a112479f8f39018e33cc08080e90d09031e05280171b0e112479c8f3f086a003470780c71e76219c381872902ed031e05280171b0e031c05b800d1c1e112479c84971e7e10140078e9301fe003470780e983663b12063c00d002e361c05284491e720004707800f1d26044c79f80c7014e02e2063c00d1c1e001c027805919e63be4a21866520ba08c409c40a5801a383c0528f3908ea003c74980171b0e031c011804f086633cc26a84090bfe3b12063c0a51e72005c6c380010176029e0d88ec5001a383c0078e93022607545668f3e814b005c6c3805b07660f6a007c0171b0e026c000800f1e8211d427581ed01e602940d88fed035a00cc00f8127017602e4452844d04d20d541688e4e814b3cfc00b8d87001e3d0423a84eb11fe3ce40068e0f092e012c0528e511d8a14c448540a5801e3d04090877081471c0c3948d6c801f3cfc00b8d87083e003470780070a56006c0b28ec503b6029c08282030d561a9c34787391c9a39440f48121001e3ce42248125018e11cc05280a2818f026c00080c701e5003e082852b000e076c10186ab0e721a1c353809b083e00347078001080a328c005800f014603a411d4165802e361c20f8f3f003614ac231800d1c1e001c0d8919f086a112479c8497080a059424387290e72460426941659e7e0414762401b99e6040400d40c7856e013c9e5803904f209ac1068e351e5e09949b78164814f14b40068e0f000e0e941d983b91e723cec24b83fb093a031a00bc00d1c1e005c7624027801a383c00bc1b9002d006e79e809b001a383c679803f00ca001c0008f3f081614ac23180790cc619a433587090d161c4c39d872d1c9a121c72884350146009c79c849719da133479d8521014e4fa426a841d0aa2158c00d8f4501e60adc23885110062231c3ac40a38e961c24231852b1e7a001c23984771e763d1424e925d0aa616ac42084d10b5e182c28983ad218a410a013cf3f0a5633cc2058463000e0034707803f00f219ac3968487086a23cc26a83d519e63cfc205800d1c1e001c01f80790cc61d2c384852b08c62e9c79d849d10820f9428a8513075e079c3b6401b801a383c0f4855d1d89005e0068e0f002e044472881130035005e0068e0f008a001c79f8017004e04940518cf30f3a09e42118435047e09e404e800110ea486c13f40a3802e0004a3880a3086a005c01383b31fad028e79f8f3b01f600347078045014619dc39681779ada3b12092c3ff024a3cea013c0171e7e03ec0068e0f008a001c0008f3d0872028c3388687026a009c679817707ee138a0bbc017000e003470780451e7e3cf421c802719e603ec05186770e5a117c0008487094e2044a388f3a804f102c21140179e7e3ce48a4866d0dfe005c1fb83f90445005e79f8f39000e003470791490ce21a1c07d84972272005c0134165800e0b4c16f8f311e6e0546081910c829733b49909138806300c41d88ba707da050623c853682530034707800703e207b47288ec51d2606cc66e4047a886438c65f4031801a383c79c804b1e7e) (ReplayFast.packedGroup 6 0xea6091815c81071024041411d823a49821bfc42706fd018e2db8062874b188469f43838a8a0f9a1b2c5430b150cfe0fe936685eb2b7456c84a714f902be18390372345029e19f8ab314a617f41c180a705ea2abc1b2896d0a8602bc3d483590dee09c41f185a90c8218fc1af834d09ce2a7a19fcab314a617f417a8aaf0a8602bc3d486eb014e0af41b586410b5245b410542f594a6154405787a9014e16941c18359156616ac8fa921f057a0d7c13888a51a620c3417a8e4e815f02bc1b2418f867e34f2057c65d074a294c5598383014e05244228aa9031e2abc2a18383014e21145548621029226dc4b68cc1057a1bdc1f185a9089602bc2e0418f956626dc1c180a70aa216ac0c7833f06be420c1148b7f0b81063e15e818f19ea47d21d2ca8d014e1d842d283a515020ea43ec803e87530e0c2a08aaf278e2a849d0803e874b197438f87611afe0f2429f919287070e0c79982bd0c464134538438387062abc0538a711566187c529866125de4aaa1c1cab314e2338c52943659bc62ac2053c0a7155e284c4b88a52814f0e0c5588365014e0e9454040a786ca4e7c60680a707510e962c0939f05f6303411c8f0c86cb0e941c18ab10c2e0d9454043a99426303412f86b70eba4d1401f43a587062ac419281250c92181455086150b0212dc5404391a1ca057a1c1d2c7007d0d9655084a9007d084e31086250dde423c9d691eb0a1e084c5de428d8d9608d4177828d20360c640dc92da86934da431a8602868f0bb411690a526090af601f84bd165e0af44b384ad16450cce69585cb1a050c461e5803e85ff08c4178825f0daa1ada171c3c904620b566829158857b0af45968a5f27021eb215ec60523fa09fe5888ac10b26441452f40fb9b16373206ac0fb01a904d62409121079220ac222412986b20f72092c12904fe25344a1813512820f344a78125269a252c2d582bc825324fc264827f129a191c4a78943026a25041e684810ace252c2f6861f025224ec15c893d12720b54176892f0b4a0d644ee8e97123a33044a342d5929e04d44a0861f26f50ae6178932e826b0ae44a18125026a253c4a285fb269a3cac4a585051a86253a162c3cd0a823fd4161c75d0aad06ee27f8d3a827f35dc0dd4129858624fc094893d05e20b1488185c1129216a49a6813e858b187c91d42c3825224f417883c909024cc4114932d0ef648fc2d28543057f4ea488e412985720afc094893e857f0d4c1e48481057e08a4996877b04e202743c0845c857f12041e48871266216a417686f7125d0af614a8938857346044a642959a7220bc7fa427f928a12ac4a1427da1e60e7a13bc133146908fe75593931db9088e90e8a56841318e41a4834d061e505a103d3b51e29080e14a90c883ab446468341c584aa22020d6d247181a07f488741ab918a472a0c9c6330bba0d3a0bbc355056a3f7405a826d0071059665486f682af24ac7df4151825e04b4526414ba7964a3209fc6f7001d04e602b811b037e04fa09ac945095224fa094d34d024b250c9d089448243522c0c2410581620ac207fcd1304ae3de2063c9011a2500fe5768a97060e00fc3d68ba0814b1e7c95a403f814a031c01f8a3101fe21145cd86211a062a5a07fc0ff16d2031c0528a97170212041ea8e2504623e54790832513021e7c03b8d1c81ff031c05285810c9234ca063cb4315da031c1b38ba4818f2d0c5769105152d029e204840b266102965d19425152d00fe01f861f174900fe57692f5152d00c61188d030b9e3952013c40d20ad006e118822f1421003e8c082fb13d208e461483291e0d00368cd8ef2801717cc9dd4007a5722bca000cec5004e361c018800100ca45ba000c00b1e7e14bc082800f1e7a11a40ed8093001a383c00380a50cfa19ec830868f20fe06c40d98e93003600fc79c800b001a383c1d880011c9a3942000c001004e361c01f8f3900b602e413c809502424a9429d80390d360cbc1a2820d21763cba052c03f1e7200c40528e51014e006c72d8f45057e031c798401b9e7e3cec1ff800f1e7a0eac3868f3f00362102074c2190621029e0138d87007e3ce402d809500163cfc297810503b61414007800d1c1e001c00086ab040608240d881b305d202e49098e931e620a4414f8121254a0e4463184ee814b0adc0058f3f0a5e04140ed80070002029479880c71e8a029c34786ab21b9029e0068e0f022200fc79c80310016001c05340c7856e009c6c3803f1e72016c0008c4f05960b1479b8f2f24420a44228844f071a0bfa052cf3f0b7a02947a240a79bba396c79d40a5801a383c088803f1e72002c79f852f020a076c00382e91e8608240ab86ab1e761a3c6ee403f8062009c6c3800b1e7e14bc0078f3d000e011c8b7403180163cfc2978105001e3cf4234800d1c1e0fdc0188f3900960ea421b84870e521c0c3e34031857a0fdc0138d8700163cfc297810503b6003c79e800700020eac0188f39093a2104387870d0d5a1ca406391428063003c79e83ab00163cfc297810508d210dc243872900361c34420401b893a002e0078f3d0016117c79f400b9e8200c40528f4500363cdc0ec8f41001e3cf4049800d1c1e00040058cf3007e03f4a4b80e90cd20b0c3568723026a04a2005c00d1c1e3d040528f450002006c79b80a700160494161872303da3a4c0d9811303e2)) (q (ReplayFast.packedGroup 6 0xd642d3827d1e92105a02dc16702420c94324805b02ba11a400f83590181016e090832522560c8c1fb816708ba016c8a3831b08cd1176090832522560c8c0b3845d07ee11b64cd846688d3057413e801f228d119e09289590026263222ec6b316a1115e118812488a3094492b8de124a111361b587ca82a3247c0a889c3026226a208bc1171099111e6f6816d1ba511160b98cd6884f293c09689c487db04840b3832502850e8e26189e6822f05cc08b416782ce19241f683a308462a8a1d1c3ed02ce109c1d1858102420c944c689dd08890e8e21381670c9218542f185df0c0a08c41d188e7164911165ca84bf1761109e0b38649084e18543028bb915ee28dc30f92f4884f0fb40b3858104622bdc51b92d30db21d840a4854f170a0f345ca4347860e0d1a1f6cd4100e301c409041678aa2059c191ca7d0b0e0484192831f279a4d547e5431f8ee6415c68f42f384ca4d3c3ca8afa84cb004c50f425d86be1f2a0b3c12107ee0994192816705e609744ac813115d50bce13283f7002509762d582650c9217b42a082310afa152c6a080a30ef22afc470875115c1059e1328afb0027091418386010a8208c440e875b0eca1b7c3b386bb0dba0c7c19185590ab6096c12e92af03c60b2c2d682f302ce004a1e8d12b225e0ad21d2c2b500a63b0a132ca4f12e2284432485ed1cf22a2c13285ab154d0a5625f8a9284cb293c14a83cd152507ee1e89324824304841328a5903f6293c85581210a0a142c1b6c537014d0cee93590ac85fb380c2028e06824309940908afb04620bf458184a715e50bf66a089cb15e63c8c1e68e7b15d1048613281fb02420bf41ac940f1a590bf60fd85ab0c9218642f7861f0f421dbc3c3426584ca07ee0fd8121110a0bf413c823926162c1c8c5830706d90bf60fd8121110a0bf458382310c3e32f217ec33b03f6048432486190bde177c2f18885046215f495787a50da61b9417e8bc9147a0e8c15e836b229609843c2820a8747483c8e7913b11490bf60fd8231024215f43d288850746129c17e8ba887470cec0fd86490c32178c4428bb9146e25b41d187750caa211427e8b95170a3f1c4fb43a386be0dac4528b2486db3104823433b83f6048444282fd17722ea42459377171e08c410242fd8c3e07ec0908231197907ee0fd8885153107ee44281fb154508161e6931b25c107ee0fd85371dca221441886490c32177c2f184f90ca248e446482d11fb24b3417e412182560cec1b682051a8204841cdc427024908161028649025622141b68a990676401c39a89b907362a0c2538497014e39ec0c2818b233e35ec8e48d6a87370814442836d153212a419d436d910a0814095836d02424b3c503813317510db610288850e6a350419d836d1306129c4cb436d82620cfe259803e867708144428b95025622141028aa3026604c44fb812113190c46122887885273784939839a840b0814132c649200e2214122800117de09446f0824d24e60084019869d242908161498265040a187c1188d4485270994095888515de04cc09889c702422572132c8850c92186452a82050b56293c30f85ef149a1dac9a382c520a2282c5258293014d081652c90a702562964090895f15e504861ad86490c32178c94d8fd30746061409082d1021a47240f7801f230a0bf467c922124a907ee25380a682431924090839c837b225c1cf41b5a1320af20d4c32b277a387a08bc2051ec6349a068d1131a19028e0518ae3007e0f345bd40a38bda238415e80a315fe181430a858115ba0c4460a40a3994e0af200ac50b01a2120c29485fb067e16c42d9861f2062351c29984b306da1e4c37287990e4207ec8df85ab095e1a8c0d481b1065e028c04f81b51d6614ec73b86811c861b1400a811704ca0cea051c435088a3724051919f1a4906a621a81b1065e3a2c0de852508ea11e40d481b5088a0f1405185b5113e467c69041a983520e9429d8eb11c0a3aba1d2ce751c0a39c20d4c4a31c863abc08781a8837b10d40f681f1074a38dc03394671c8606f400a8117013e36821d2c1b1036606d483a8ddf12a6356a19fc50b0bf62eba068d1f7088e06c422680d1067e0e942d1852909f610b442485e523a63aec42284a716890cfe30f866119b1034619f84470c3e034488585a90cc24142068c44d01a2187c1f68ff1238d0fb62c086050c2a19246a38ace81a3113422385a3065e142c2fd80d108a2150c0318605175e16a492591ff0b3215dc1f68cbb10a64a1a228d1f7074b0e942538b9c81a311342f684470b4606c429484fb085a114442485e70bbe0342228c42d09f617b42d185430c0a46c42f480d0889b111c8fb84b100de142c2fd861f089a0e946818aaa889b442c2d48bae888f111c285861f089a47dc22884570cc2418a22bc4b315ca4f1c4aa4451865e142c2fd845115761b5a228c61f0cc1113630f84af0fa1111e25884a71705109e25980a6884718149a5440192ca100421382bc880310042118951269a25a499481248847108c1f2443b9a060492213c4a712c50f761ae83dc884725942548962880312e44b543e7879609da1f2c7df02490f867fe88e70c4a0b8411486ef27660ab21ebc50926210f3e247850d207237cc3d2875d0e8213647fa41ab9eae06aa082c35d02090f260348856875f16949b143ada4d24d821d5c357102d) (ReplayFast.packedGroup 6 0xc462d282711e490a164058091050a20ca150c833058a0c4443d82a126d6177445242a1862221ec16282a105c2192c0478093011a0244405822d0506146436385d3060a1cfc9ee88f726b21382188c091011e3b9a17ed1b7119d0bce400883285c71ba440040fb8fd20b8c04680911b2e165407d42e3812602346e242c5858a004c47484a7119d0b16009890685570d7427e88211f4e051213ec5030b4638a422d80b3035106d60da80a684cb026404d80e301ca35d2110c55f228a0f92102cbed055907fe86a82b4839300dc0adc5a50a8e09bc0ad41c5807222f4a1441a9813620a20adc59b21fa167a0abc1c5018d053667b853119ad052e31290470dba0c2418c822d144504c60308053082d045e0a5814d0262004c895811703fe489c0d44117822e44ac92c92392656116a0a5d25907de4fb489582ab0026045c8c0814d026248e40a58f05277a055c70a8e01050224da0a8cc070c7505361ac835318420d6c83d813124b2045c1f78381029a0084019906701b615a40ad8321248e3c1c7008d831c923af43fb8169008a075c7c0414da4b2045c83683988263496408b839902620d6c5d6906c8263496408b9239018104869a885f51775045e009832a80e34c648cb405b842a4822009c121064a01c43248013084625d2009c0710026045c0908325024a01c402d80130262129c4c19329161d04c6053803f091605345c48997046204c4102414d8db61d9436e84ad22b22c3a0a4cd251ea2095c7c240e79aba128c6de40d981ce4532038c121064a004c02d807101b205243ef84ad14f5052625b801281b304941f284a912ae0b8c4bd407181b205440098121064a05247f7912b00ea14040a184f9269a016c29b91150d22419c011915527ce01c422b814304620724621814d10b507262568a8882cf23141a541518292036431a82210471052609080d9064a14040a184f90c7218d49a6805b002619242f681490a6e4fbc88a899b1a2e18440e481512546105c3f8816703da505a0b3cb13124224b449482c5124505461c191548293192402d8537252249dc073841681b3192429e4077849e03c4744407190a2054439a824524dd016e3248b7700260484192839b00b619245bb405b8c9201c421180d90292048419280130462045c02d815100ee256a02dc05b25a2129c36c893325ce260a06cc0d900e105360a6815081b3169c4b681670442211409085ed01b218442c08caf047a476402c8efd082d036606c85a712da059c110835902420c94948841d246a49ac1e2844f07a6057401c8ec3042e0e3c260899b225a1002110c35902420c9489586950749059e422814901b214740b341c9844242a20b7d3ed24e60ab20b3c01302420c94324816702a2261c118861f02de18540e485d50e6a16044ba41c9891e1964246416f82a21814188873482cf08c40098121064a38244bb8117895a0cfa073c47922aa16043cd40d982420c940a481428183050c052d12b251901de2598d2d12b9016e4cb934f1269004e00986490c0a18542c08121064a29f402d8231014a01dc4ac830706261b643b0854f079625f2052c05b04620fb400986490c0a18542c08a7d02ce048419280a50472039c9e682fd01b20302073c231196a054406cc3471235029632485ed014a04a2060c42712b1029609083250026192430286150b020d6431a80a507da016c53e816701820e8c49240c194fa03041f3897c818308c40968bd51979016e00986490c0a18542c08a7d02420c949b28a9280270304090832502ce004c11480e7048a016c06c926902de045c0ba8444822f04841928117064505be0608121064a059c009822901ce091419183f700b60364935815d24d21e5c65b8dd502de119a073ca4f12b2109c69640d98472014c34a8ec312d903060908167064a03044fb8aa3131a2bdc5c2812d060e3f045ca40138242059c192814302420c940b3832300b6045c073801313ee0994551401382420c940b3832300b6045c073899b00ea004c52789b301b209141d68a93025e09f2009c121064a059c191805b022e039c1fb81c90026109a13ecdef02da375208bc3f708cd039e19290f3239244a40ae8fef0066007c01a824d16722c4c4e789b3138a27dc4fd824504620dac77d40c186460fdc0b38121064a03043cb823924d60d642d3815d08ce266c02992791fa90306090832502ce050c19180c10242039c03a80d904620c947f783f702ce0bcc4c68735088d03665278aa324e22842060c121064a039c7f7832300b603041fb816706b2169c23382b5226a4ddc08b8265149e2a8c54980d9014d099609681c98462111a08bc9f5097e279a073c121064a0c8c02d80c102ce045c1ac85a7108a0ad41c780e7239244a41d48b13069626cc4e289f7091a208c2ea411782420c94191805b0182045c1c8827c822f0484192832300b603041fb846701ce44a408b40e782420c8c192805b04fa03061fb8251049a49a41279273075a008401980dd08ce057483380e7146e0994508405b82ce016c128824d24d2093c939802101ba02ec0e480b880b70484192912b06460fdc0b3805b0f2e49ac0ae846c80b70484192912b0646059c02d80c104fb059c09083250286266c0928959124a26344be8245046204cc6fe40c182420c9489586490bda05740af801f006a036c07780b907ea))) (q (q (ReplayFast.packedGroup 6 0x514046809301e22a140d78d591b864ac46d980cd08f6067c6dc40cd812602346e1819b1b8d022e0a280fb0196000c2f6808d011603c4077847708e60dec07380cd035e47b492985970bd618140e487e904a2084c1ad408b828a03ec06580030116039c6b2808d01223bdc6c7821d0ff642c40cb421d812202346b281af1aa236542908d91033f129409341978dc600d408d88f50865039e07d8377011a000c0488d99028a365407d80cb0336363a045c14501f6032c001808d0b2a022c30283770fd24fa412880cd06b606bc0cf408b81f6032c2ca85ed0116478406691ed24a641e2066c14501f6032c001808f011a35c46b9819b1ad1022e0a280fb0b2a000c1ae808f011a039c28193c3011635c46b981cf1ad218f409580cc81170d749258e350006022c0cb922700720174412419f84260722073c14501f6032c001808d0a4210cc01a819f035e4e8c0e4812701ce084e093808d033637042528d5e839302346db8db11aaa129446f88ed0a1223620cfc14501f6032c001808f011a35c46b9819b06ee35a20cdc63d024e243428388fc828b032c28e40fb800603ec047808d0122066474d40fb8006023c04680911d3603ec0a2834526ae1fea0a2d011033a000c07d85ed11c2319417c805f048d03ee07d8003028a090c9ab9206828b000c06581450ef637fc2c892d8828b000c0468093012209c46c940fb8196000c3bd81c92359032e2e480ca819b21fc1718836819713f4001835d039a16940cf84fd0006022c06680df1d1603ec2f293830196165c0a240fb819a3a2c06f80dd0bda13f42d2819f00060d74045819b270610c4065814504de165401c821d00a2017c15582130b4a4fa491780fa843b13f456940fb81f6105c2c342138c0a23bc2bb414586ba0acc85681d081974e0c21885a509fa0d742f681d1027a05140ff826f1c6a3ffc06582b283370d74001819b0b4a3b3c27e808b0126023404884ed1b2636cc6e1826f168e049c10e821316d50876049808d093e3562093c88b11da0d8c43740cd8116000c27e812706ba0334109c13d03a1049e2d2819f03360d741b28127007207fc1378e3527521f5492241278b4a067c1b2819b006e2c749a040cd833e13f4001835d03a242b42d282b5075e0c02065c6051675032638f92828187200441b4003816e09e406180c9019603340478291024e000c10e8213112108760478093011a02441e7871b23760f444414127921a092c45c400386ba049c148927d015602c414b80b7115e02ac058835d0362030c001808b011e02448f385a50b9a072413885e7061e087490a834d1d32483c42a80a7079a0b7c8c38e7d261e35e471842978116023c04891e70b4a09c418792151d3a0d3444b8e7d0a5e3a7a148c127073602dc04780910b920e8c14e83a91d3a3ab414b829105ae4f1441043a9811e024424188b910ca47ac37787ab19b222aa14ec0b7053a120c45c836310c90a761ae85ed011e024474e829d1bae3a9c3098eb48747023c04888631dce20621cdc5c9121a187c448808f0122240c13f4127873618a409383a30336067c05580b106ca16642cf826f0e4605121d1c0b704f2023c049808d01220e8c1d483cf0e3646ec44188b907a32194456904523d50f3e04780910dca0f3c44688fd23d621ca1e7c6e50e7e023c049809109ba137c8f1887e8753030c06480cb019a023c448890d042723c4109827e8747049c1cd8629016206741c8c36507c5092e0478093011a23f447691bb238642fa093c1270736421405885ed04960e44276814520321834006439184960e6c0938229037e02ac05880b70126023493e83a90722110445c4391835e148414b86290bda0e443f486050a862efc53c83a30b0210521d1d3b912e90e4611485f9011e02441c883a30a16220c9c88864875302ac045819902ca1fa493e8d448747024c046854125aa0f3445f83cf1185092e1cd8127052e421431480ab016202dc13c85ed0186032406580cd0116023c44888af121a092c4788213057a06640b287e9079e237a125c891011e024483781a109da051490a827f203216a42f78992824f0e6c314808b011e02440ad81271122243413f82218c3e240a0adc0ab016202dc2e48199033a09c491f816503920d9491b412781160e6c8428629037e02ac05880b706ba056c0938629006a0e0c21883b30dc606bc1d18291082a184c0c283d1082d056e1cd90850c5206fc05580b106ba056c01b80350a8a10c41dc86e3035e0e8c2ca822110d6092c2c3873c844315d4309886b277208821d1d0b11fb9056e045839b210a18a405880b7024f049c7ee815b028a43bc219415b815602dc0ad8e35033610bc3ea8ffe824f070c058835d0bda09bc148859700723f8c09385eb0c1a181430782511d050e6e0e185ed07b90e4643788ab266e22fa1adcd891b9615546de43478c7a203c177889c867f1fd42fe9390864b218c41c931510fd0c8e400831b8dd60b1636691d6850b475c36490b88327004c0c9880b011a024441988cf06361b3c8e64193850a1fac162864b011a02441ac85a5119e0c6c37682f310f609c41918e9703262fdc41981a728c604cc60143238fd6023c049808d11ee46dc3a486a505410c6e14287eb011e023435182a1a3aa20ca142c2c50116023c04882a1050a20cc9b585d906323b9c43d4319a41e) (ReplayFast.packedGroup 6 0x14406d80df01ea04347d88f770056021c0b1807b018a05e404480031dba39940eb80670a6236b406581b1047e258480b84d51f56117c21c80090d5219ec174911a80131c54337842100124232065c1d7233a012489f8f98818b0144043807b00563b74086886b1c3e032c7e88dad1c3e46a433986ad1f6214c466481db1f6a453c80b8f99080a4862043c8dd0057014476e810d1eee3ec407a886b1b5a3e8c03584610056021c3cf8843279a00ec78b8e1f1f32498c43e82811fa20f9406a82e703e900ae0288fb108c23b740868f7701ea21ac0b1807b0a620ffc06281791cca128c0ca81d700560782062cedd0a623ddc6d68e1f01963f448d486730d5a0bc406240cb9eee36b4044c27905021ebc8648f1680a3032c7da808500a2138c044886b02c6387c6d68edd03b614b493190528197021401180cb229a3e8a065c67f09c602140288e1f1f323c5c24b83fb046229ea064c1ff13fd030e16b80991c8d024e2ef820a81234fb46ed820a811f188c681408b81162672046c2710a86059418c936c8117187c21d400d917a47bc01c4003a30200340c98819107e000c3fe808d25850036001800d0fe6003400187f510b2203a006c22f001a0bac046809105061b3437c881308d620da006c2ef011a024428c85cf2405000e047809301861a8434f90410e7e022c00680030fce209c46181330fc2213a061c00d0006023c04680c30fce209c8ea88c28187023c04991df011746dc26f848f117d0036064800d121a235425388ec801b030c064887f06aa022c00640c38192000c3f780c9011e023446a80c30dda1a8c8ea88368187030c064c0030326032c06487db01ce133c43180151115039e06481930196187c8e288828193032c06491b90d4a187c31240c98196187c0018093011a032426784410fb9032600180cb0fae03243f186ef1585032e2d2800d0bda000c0c9808f011a032c3ed88910c8e13e48ee88631032200437686a323aa221a065c5a50c3e00340658355099e039c4578093011a1e0c38f8443079a00fa073c4f92559032e00180cb0fae205430f808f011a1ed443440cb811e024411040c98006064c04780910fae47ac3ed408b89f20a1c956400d801a1a94312861f122d003600187eb011e023415088ce8007003436680032506245a006c003001a202c0c991e9113100360c9808b0b92000c06488b50126023447b800d0e8a1c7c22183cd119d032604580030326226405b80c911ee00343a187450ebe19743bd822911664ccc97787e88193068467c408b800621ec001904905e50036001808f01260bf2001c1931126032c00180e70006032c00680c924fa022a064c805109e209c0648fea81170234048808b01f60a24407408b811e024c045885e81f70d9c047809309ba42749e740c9909e0d9c47e400d801a000c1bf80cb0192039e486880710aa033617792ec8193033440780c90ffd0336049808d012203348eb86cf0e4246ec94188b8819b023404882c48197003444880cb111a0dfc441889d019303248df40cb907e000c3fe808f0126206444391b7264e1d0a045c7990e8e1372006c00d0006024c046809106ee022c06587f910fe20e41b38f651b660bbc7bd82cd218d032e001808b011e023404880cb101e217c1b0831b066d032e001808b011e02448f586ef0f56032c42a8cd91095032e047809123d61bbc3d586eb0d9a47a440392f71005022e0478863113a224441f877f0dde1eac321888a801b023c00685050116032c431883f0efe42dc83140cb80060034282808b019603ec19240cb811e024419f87f88117000c065400d8006032c048800d019a022c431837710720d9c7b3408b8006033404880e7011e049c2fd93910115049e4458003019a039c07dc363024d039e04780910ffa1fe419f880e819b000c07d80e7019a201c2858802819b000c07d80e7019a0af4285886e819b000c066800301f6039c284808f01220ce4375871f024e223421691bf1105049e047809106721bac366808d23ad039e047808d0122227440780e710fd03ee001812701f6142c06640fb901e21fc047809119d620da073c31b0671032e0468091113a203c43f8323106d003606580030b2a30842cb800d019a03ec0a2816901ce1fa49f48e6e82d315e43f491bd1cdd05160e0858f0bda070c31d86131db614c47d740fb80061654006808d1b9637242de82fb1b3d039e302928e801b0034073800301960bec00180cd256614ac0468d9d068e36d2006c5970b1e000c2ca80cb0bda07040e1863b019a1f1429680fb028a184c0064145837e4e740c293cb10da06ba07dc1bf0a5637e476680fb02d24e9472040fb8f620bbc3de40e7800603342ca852d0a563bc2065c0cb0b2a032c001808f011a163c2cb80e71ae23adc75987c50b7a3a8a073c08f01ce03ec2968e8481f7000c06640e78196165c00180cd0a5e120c07d80e7113a220c284886d111903ee3ff880f10da142440240e7811a024414240cb8006023c04680911d3e3a7429580ca819b023c046809101972244486827f100e0c6c8f5408b99d62062001c0cd0006022c542808d012602446c980fb019636cc9ca8ada8197024c045808d0006039c6e380cb01f605140cd8dc281cf000c0468093011603ec5428ef71b66032c0d78d59028a370c24f8126819b032c07d80030116)) (q (ReplayFast.packedGroup 6 0x17b4317805104720ac4021807117ce2fa42c48099012a0f141ef841681330fdc9488be1288a511c93b8be317ca10d49fa870d0e5235b45eb40718c5e000c31982391c9e0084158929124d617b4617825718b231742c4807102c60cec0ba8c0080e30fdc62e855100e2314ca2186630e12056462a85630b7a317a038d08b288e49dc62a8c57016e43a40a3871101323002021c0650c5e000c319802f00a208e4727802105624a44935801d0aa217b46388bdd18c231346338c2f18e616241fb804318d63fa4a23927718de02dc03890e9028e1c4460280998cd636ba021c551000617b4021809918da118407a409987ee49ac001856318ee119403880790cc60f240e981611822075c61540718006058c0ba833b1809019600180650472085c8668279047a018402e807118e22f745fc8c6b01323012038c065042e08f402e8061047209e4866802f00e2095c62c8bf518a6300404cc43d080e05d43c5407180ca433410b823d00c208e413c801d0bda2f9c5e9807117c102565f185bd0ac62faa038c5bd232e2fa45f593190ac62f8a032c02f00a30144038806517b101c612c87ce80a3000c5ee80951875007601780030bda161400e8be8805f000c2f680710b0a09445f48c7300a2000c319862f042a00ba038c07102d605c404c8071047204042b28050820308e4080417180e215ac2b98c9b0b7a328204cc071013205ae5f48be70aca16f45f5409980e202646488c950aca16f464b409980e205ac2b28c33050e106404c805082d709e4038855102d605c40c08c8f02b21c2c337919704b22ff402d8c4a830316f40384171800630bc2f68c9d191611bc1fe8163065631fa0b5c0990203040412c8c44820316f412c8c4a80e3000c2a88bdd18e615ac636856518e201c45fc941f0bb218bc633810118d6511c2cc4101820217b407ad0cf07f901c60018c7318e201c461d86330bda18bc04e82b501ab30a4945918a80e3000c2f6809900b608e46358bf904f201c204cc061222d025612a8c4c80cb095c61c405184b23122017ce4f04710076639825718b9000e00185ed0b120a5a001c003003a026401780951aae48f2001c2970006176431793ed22ba166a001c0510006035414b405180060a5c31885d90bae019402884110afe3c143198627073a06042ec85d70bba176c1718c8106ea39ac15e405180a2019431980030c4e2dc2032c0030c623c14001838f0bba18cc2f6806501b603bc052836f11ce46047e791cb047633ec14782bd188d0196001838f00a20a7414b85d90bae17742ed806502fa1044a3f91350afe11dc23e8e6b132a0af464c8c3518b6321c60e82c70329019617085d90bae0294032857f082e16a418b40658bda0dbc052800307d6238c15582c5147e2f3c97a89f28007000c16785ed0c6618bc007911d0491000e0b5805102c60fdc17d827920560c0488e80f528723a2c0b8828f28c249ac2f6806500060ca464040658bda0ca463f40039f9a118c053803f00060b5c5f8400380ca076c0f480030f3a2fd41608bf683d306c409992611802300c6e883c90cc505c6028816b05f60c04a1c8e8b223a40ac13c816307ee0a846138bd9188e31145f9852f0f161e740538277007d05ae16985d70bb242c402882970bda16142bf841106524702052c5ed04620dba028c6310c6605c4052817102d617b41958051024a08c461f416b8c6218cc8bc93c080a301440b54171828618c431986270bda18bc0b8832b02a105c62f693bc80a32f7c61686310c66189c317829102e207a40a8811900a105ae616816b17bd0a5e14b945c85c718c431986270bb60e740f981eb05c6320214bd181052e17742f68c83071e322445282e714ae298c1b58ab885cf2f4468142e389e20af216bc79d0f1609de21e8276858b17b41b78b41213e28ba15ec5ed11b50aae91a88e304710a461488c1282d718c431986270c5e05c40b58151209e304a150c5ed06520a84877862f0c66479485885d9275251fc88e94610492095400042a1a16217b41948239187e443ca07935723160d9c63c429d8bb218bc9d442978bda4e22148cbdf02d630b2144cc2917fd09ae13593a921d50a1e3ef8a8714fa29ec52485fd0bee0a1c541860505120a4427c8a7f0a1a12b41f291fb253e40c2148c291253e29242fe85f70512191c6a44291850e2a0c2fb8605051247ec25683e4851317dc009828903822254144c289150e2b7c183865b0a3e0a241188a8685130bd41b38888850f0a1c0188a86850f154414387df0d710a1e00985f6813f027c9614285a0fe42ea103c2071e310a0e099833284ff4b4c820942284df0c442a1920e84970bec7834247941a223c4cf4243861a47ba11fce0d197908ee46281a5069508866f88a4c843b490c4f54213a23e336a0fac6b1116d02be5dc81f5169e2bdc1b3861f154618947fe865f015d07d600981e1a30201ba0e4c35713a1070e7e2852d1dc507060438a6a835f448c523419f8a1a2892001c003277d066e001823a832f000c84341938006194a0c0c47d084905a66ec81810115051617682f11455049e1e682311f8217442e9854d0ec64b8207dd26902dd039ea18806e81ab004c2c240cb93121092062cb550462150440f8ace81132ab4043cd0300f7172c2e782310f19019e0fe92da80a32d9c0a1402b81da0582004c86b1b5a) (q (ReplayFast.packedGroup 6 0x2a921e5d18116290f268c08b82878f460457343c1a30228b21ded181151d0ede8c08b3e875f46044f243a9a30228021d1d181134d0e768c08a74873746045314397a302295a1c8d18115350e368c08ad4871746045784381a30228ca1bfd18114510dee8c08a4286eb46045804365a3022d8a1add18117210d268c08b36868f46045dd4345a3022f2a19fd18116110cee8c08baa8673460458b4337a302288a196d18115890cae8c08b1e864b460455c4323a302288218dd18113bd0c5e8c089d2862b46045044313a302285a17ed18113750be68c089f885eb46044e442f3a30227ba177d06f00850ba61788ad685cf4fb41268de128310326435900501910b9617682f1144d0b8e1788a1a85af0d5417b88e3118a06941a642bf9a3e0a1a159c5a5055a0afc15942cf8b4e0d5413880051c9d0b1655d8b18857b08c44dd42b1878e0a1a155d181098d0a9e254828685430e04007429d933200e214bc6f50de61d047ef92b709b50a4630f850919ca1e4c2e3931e851f0674138839107c61674082854322cd0a2e0d084fd04e2172467383490b42231208bc5a709fe045a144cf971f26135c752428385da26944d042819a36105c143427786ba4f0213ac635253908162de92a080f729b403d8d0314d9000e001820484cf000c1de4129800604a211dc00307b90896001929881d7000c07541e980060eda0ebc0030781074e001838a83a3000c7c141bd800623820ddc0031a7506ae001838c833f000c96b41818006501a0b8c003284d05ae0018e7882b3000c784415180064e120a1c003263904fe00191dc822f000c42341018006089207ac003054d034e001863a818b000c2f540c189f6010a04ac19f02890226001936a80df12ec1434043818202240378095050e010c0e084bb11262d4a060c01300dd0256037809500260224537934d01890256037801301122d2c5a984a70381022604a92cf011102ce1b183e0814b0bc47b9406fa3022aac1188aab00de2e1c044861f0c4a1b7418985d121f60f345cf406f8182010c0378c650112187c51d8789155501be1e2806f165644b4555406f8ef223e40218357014a18a407a806f01a6027405980b7089228ec0808bc322fa22f4568836482030f14130828b1555034e052862900860d5c28188f90fa6034c406810104e64aa407941018112029431480430a0601bc40687d301a61dec51d842b11f2039c98b85c116ae0b8409f81ab1b52099c07985e707a6160c2dc859a81a71dec51d842b014a18a404488f90086034c13a80e72645034e1ab8fe5195640fa037c0430112319451d810104ea045c2d485ab249601bc03180d2827f0d5c95440d3814a18a447c80430e324154069835f118a2bf45ab8feb1555045e052862911f2010c98b8b570e32415471480b3085610a446281c882030294314808911f2010c5e180e7262e2d5c38c90551c5202cc2148da881cf16a42d580e681eb010c1ab85031f4e0294314804306ae1de447c80f5147643245e188bd069e067490a85a9264503d6052862911f2010c05b8271240e2f0c17088bd0b82479c2d48b788183014455540a580062384021409989020a1a021c089259e010c04ac2f114a24bb404440438112010c5678a6f060e276c30f8c25038101c61e5828680cb0d54928834d060a063409f831280ab000c0dd405184621b52021d181002627f45558283173d00769538314803308bc9d340058a8e00cc13a830d04860e5c9604003800618c431385ed2079000e0288043000a007431885d90bae189c2f6800302fe14f400c84110b0a15fc05283ef181d000e0028003190a319c2de8c7e80a3010c00e86310c4e0144032817d0a7a0152032c01d0bb2001402180510822175c2f680030c5e16142bf83ef0c6644ac15a8117001d014600e8fef003a05f46414043850e01440218c1b191a101464d4051850e306c64a83ff193500660028003194231cc2de8c9a800b014400e862f0c66006411c8053047a085c7ea817f000607fc8498065000a01c420889950c4e18c429c91810bda512460c8bb280e3019400e80510c5e18cc00c823900a608f410b8fd502fe000c0ff90930c62189c5028c1f1812327a032c01d00a218bc31980190472014c11e82171faa05fc0388004803301940029181003a17b400c8411081e3124646849704622a6a00cc0650256460402885ed003224ac265801d0bda44ac9e4832c8033019400c812b00a20074318862702fa303c29e945080cb4604028801d00ca05fca1c80a517fd019600e80030c6218cc2f6862f2256030415a8288800b007400186330c5e01948ca800480cb22ec00e4005803a21ac00e805100ca05fc14391810c6218cc2f681d1012a001404c8c2717e606e45648018813346042f68c28800b000c5ff8c050502001204ac2870bda28cc2548a3880cb4604028801d000618c431985ed0c5e1e7c489913d056a24ac032828880e3007403f805102fa000c31986270bda43fc24481bc80cb00740bf814280a350e40288c8300ab17b4265801d082631ec2088c7d18fe000c63386310c66189c3178c2d1f9214c401f849702a205e4609819509460b945a64051990601446a98c7c80a331fc143805107f231ea028c01d0c6218bc02a83d507b20ecc4358458808750f400e402f880a0a1a00ec065003a154401780030c66) (ReplayFast.packedGroup 6 0x7443e140b186ae0a2c08281d1048602c40cc82b3053906661ab828b0162090c00e842707c607344cc80bd26ba2332082c28b020a0f24104842708fa389a09ac35704e60d3c1a685e71925041614580b106ae090c4cc88cd117a00e41a782ef1d164e1a058c2d706b2109a055c01d001d02363108d44803b0234044801d0332067405589150b4a00949ab9095020902ae452808d003a06840c6808901561d0c3d385a5051e37fc20f85a9236e0cec0e092ab071502ae820808d002a0c1400e8089258a1694012815b0ef500761ab8da519f20234280871702560d5c4cc80ab06be0224465830f003902ae1af80ab011a14041ab80ef16ca33e4058881b0b9902c601a812b06ae0234280899919f20076090808d011200948f3885d060a00542d4801d0676101451a40ab811a14041ab81cd011a14040448025016202ac177804305ae0712055c08d01121f22046c08d051606841ab82710b9a08ec1a6809b07920c44326408d811a02ac30f83570b4a09c48f38265069a039c2f3835f063200541eb81b8815702340c680ab07ce0f44855920d25de0782055c08d031a187c09a8dff0b5202aa09ac08d031a0d7c14840ab9bce1e4a046c13505160234326823a811b04d414580ab03f60f7c1ab8603011904d631080ab03f60d5c2d2827123ce0d34182835f04d610ac1b2822925923ff2055c13503f606640d082710a8616940b2920f0b3e02ac40d92910ef507ee09a835b03c215041a283df044607ec3bc875d080a15220fdc27103f616942df91030b520b84082c10510b904d613885a5016e140c0de87fb0c9a06ac09a422389060d12104c1a1051610a20dcc34516b621641ba418f887a465c8579014822f0fe41b28b0b2421027e1bd8e7b064a027c1ad40f3864a04cc18a40bf817e004c19d92cf072102fe6a080130446063c20780bf05fa4b4c8208f05284609ba05fc117002635049de81b906a6063c09983e50a6e02fc0f882b11e0a0af403f80f2817f350408b818f00264ef40dc81330a6e0f9405f83530256060c03f807d1e0a0af407981ed226e03543dd40f3841203ca15ecf0504de004c32583cf064a43dc95d839e84130d4c325837124820822158c18f037202fc3258353025607c40b091c9006646cc8548b12817f192c5bb8d41017e14f429b80db01be3cd413741b98372004c6a0822302660e6c325832506d614dc28290b3055709bc29e41b99a82004c155818f802600540c780131a8204cc21d418f826641040098d41057a4b44111412984de04a208bcd410026045c17982fd05aa13fc1d782b1031e44b418b418f9a82004c08b82f305aa13fc1d782b1013218d411181b9062a063c37b82710a8616e490785a91aea16fc20f87790e3a10fa0dcc2d504de18846a08013022e06e216acd410026045c11182fd05aa103c969904108774b7c18a42d58c9604a2155c3170c4606e617e822325ea103a08bc01307fe35040098589044606e411c8117002a0aac16a41b9887604ac76081b303723a446c2886b25b910ee6a08013277910d61c8822d07010ffe118801501a90fde71984d71cc50f9e1f383450a0e0d1a03cc3f700f10a1e1ff82868807100c1434407880e0a1a204c409050d10ce24282868817102c1434431895e0a1a217c4d5092910b626a8522808713c4021442989e6010a213c4f50085106627b804287c710b402143c9885e010a0d2c1a500850ef6276804286b310c402143038a36010a180c4e50085069e0d380428343068402142d78922010a159c49300850a2e27e804284df13e4021426b9ff209ba12ec0271df9059e1a98166844b169413541659ff20592102c5a504c907ee1ab8428833f0d54972413f8a8a07ea09accfd10110056102813f05fa1694192819f04ba04d41cd82b9073a0d641128014840b0c9430f876f0ef21da40f085f90a8216ac6a68d45040a170212ec325033e0b5c267839b286a0e5a09fc19f07ca0a2c1cd8325027e09720cfc30100860c9430f87930e7e16940cf85ab03c20acc8d343018b52067e021819f06490b5e19285a90b56442c0f0413f81120dba09ad2ef06aa0c9430f85a5026a1dbc11287a5027e0e72159c41f257a0f3a12ec2b90739067e98983ce802b029c00a83ce831f078412e818e827f4aac1cb4135827e1dec2d28355231e0a2c91f8271026a483c16b82b2826b0ef4085809d04e216942f38543114a07844758135085e0a1c9a9859c827f1694132828b06021694132822904e20ef41aa91cf07c616a4218887124ee0a1c09f8ec921d602a49cd919f117a067c2b0856f083104fe181813e860308a42f38543114a07841af9083084d04fe2d2826504e20d541f1920f04d60b5c326813f09ce0d349ae8300877b0ef41d783c7079204cc924835a816702cc18b4415882a3f2c143431f863e0a1a184c309060e0cb215fc41d057d10ae28f832488530c3c5684427864a0c542028f2306750e968cf83a4857b460415e4421a30250fa073d18101cd105e8c08a3e82d346040b44223a302088a045d181011504868c08120829746040a5440fa3024ce2202d181261910068c08c3087fb46047e743fba3022e2a1fcd1811d010fbe8c0913087db46044d143eba3024ba21f3d18125e50f968c0883487bf460448c43dda3022e5a1ecd18115f10f4e8c08b2687a346045d943cfa302))))) (q (q (q (ReplayFast.packedGroup 6 0x28741c48abd06be0b84138806481d7004c0e08aeb10b22a4a009c0130009039e282850905160412072c5e9084d0386286850913e902fe0d093da817b0d5c77085a504e21dec811815b069902ce127824d01da41f2054c0011c5e127c72f409f815e2bd43e58bb4813b47c47b08e2f03e9026e31e8f74812b331c68580c7011f128c057408d800a004c1bb807b015e242476f8af519c62ed2045c2fb1e1a0254796408981324a22036c4311449019e00280130052280c0fb938f210642ac2958592803b340c053401583e63cd2007c687026d002e0768754800b002c1928391000a0f3c24592df001e1cc405f84991cf61002007c36f0017002c0478015001e0274075400f803a005400586250dba003c01f83a922a60dd2007c00b003a1dbc3d2800f04e208142d28121011a039c8288baf07ba0be4284813322d602a2007c00f002a105a00ec61f00160384199400f801e007430f833a803b003c97a838a801f007400582f90266003a00ec015094e03940454015800a005400e864b0c4204a200ec005017e0ffc65e4015802a001400e809f067d007630f8005017e32f498780bc802b002c18a861f02320e8a005c09b000a002c044801d07f9002e0058015000a02fc1fc8067066e4bd41964067a526105a00ac3f90295003e0b2810b079d001600a806d000a0fb41c6930f0c3e0d92002c00f002a01b400285a507f2019c18a83ef0165019e00a800507f2019c08b81330f321ccc31286dd184a4f442e992e10671045e00a800507f2189436e806702661e6439985a5184a3ba408b85d3078a4c2407941178dba00140368127094e04d2033c067022e001421a406785e2045c00a806d05e60cec002861f0702189465e8ffd00ce2e4c37e86d1025a0da411f8388822f0cac178942d0715005600a811c815b10bc1f1406d8016059c036833b038221641c5406d82ce0c240cc8b0b00da02b408b89110645045e58580ad10b2045c1bd40ad871a0d941bf819d076e17f40b480ad0f41067631183cd25fd01b6585819902ce0d7403683948333059c1e5832d10b20d220b3c16700160e6a0b4c5fd0c461e4c3d086e50b5205a419a40418b460f8c2a180410b3e16a4130890482d3098465c4167802a0e741cb862306c2484418941658c3e0d1a09fc1f3085904d61e883d305f20f741a38ce900f5049e21081b4823b0a841ce4119a5ea0bd2085d30f07b103ae3dc83fc816b393c10a8fdc8153001405481a506e60d546d240a98152179c002923f241e238a054c005003a0d542d28271114a0abc3bd82f7071e06ac1c9816501820a4c2c2919f1a2102361a384a70675001609080b501524d7400e82710b4a09941aa80eb247e3b241148059000a2f0c45e803923ce067c0d3808d03c103ae05a80a913120d7c00e827111d6420400a85e725f2082c2d480eb0f420cec19f8fc706b502d6054935d22e2481a054c01d04e20d543e08dff24a20d342c880a90ef6481c112811d20560ca48e48168815309c4928830d061e37fc3e0847706aa0d342d282650152042c0d28119016a06a208cc0bb0046206a085c27124a20c3c6ff87c108ee0d541a685a502ca4fdc7ff83e31d9102a61389251061e0d541a687c101b602a49fb83591179033e0678b5c820b068402140f381820f8c22940eb862a0bd442c831a81cb187c1a240e181e60cea06bcdab1d4e06dc70d40d580660c3481a821716524fda05ec22d064502c62058d0a815726bc5348a910fda292a04ec31702660caa036c00b00da0e741e5809b87fe239a036c28b0a02026c04e8379001601b41fe862106c60cc41ff842a80db188431286fd0c7218d4036838506920c9417583e106f5027604d800b05160cac0e0833b06c601b681885f10c421e4c7ef90310b8e01b204dc50107ce0a2a036c63500da19142d493ae81174bd41ba40638132170a008c3cd242d002e055808b0136168c00883e70a06002c0c6837900c5026e04d80b101aa02f41ab92c3066609fc04e812b03420a2c0e740bd817a01443bc40d581160dd404d80b1046a4b44045809b046a1b741fd882c817b4b2c1e340b186de022e661808a815b16ac0f0409b803a003c00e809b017e07442d183c10702049c189409b803a105a031c33b003a0e04008806303c216ac99187771fbe37cc28683dc80c7018c045c1d10155018e2a183910676004401f85090c421e4c7ef8063083e16642d4863f0bfa0e2a031c01d0702004431086250dba0cec01f850900da174c98240118342026a005c01d06ae090c04d801101be266441d806303c2002c045806304ca181c05683ab099502b601c80eb076a0fa2045c06303c2188418283e9078a15041f5824080230d5c00e8265039a266404580110212026c056881b07660ee4140401186ae090c00880bd02ce0c3c13e408b81364e5c1ab81cb1332073404d80b10216042406a81d30116047c21783b507760a02045c1351aea0d041ab89990396026c13280d702320eac04583e71a1d035e075807312f216642b08571271903561ab81cd133202c41a5830f16ce026c1f383570396036c0e6810b07324664716801d133209940e48109026a090c0d8816320d608dc25a80d507063bfc75f8f0b1e3a3ca47938ccb058e193a058c01d04ca02f40b385e9117a04fc25a409b851602c404d80d701c2038c07280250412) (ReplayFast.packedGroup 6 0x4401c802d06ee0cbc4c490d300b214a428480a10092129c09f80a5802639dc7768eb323b607f403d40a180260164284801113124d7405293ed0142228a052c013002200e41bb8357036201642848073065e26248698529069e17a42f1817101420df421682b71cee3a1c7598f511ed2045410883a08143004c0088039005a04940bf81f321620522039c013002200e4016812513124d741bb817f00b214a419e834303d622849ab82db00e6020e0d0850900f310b40a44073800a004c0088039005a049408d8377068626240bf80590092517c0378281083a18442c0814280bf3a3c08a90da805b004c016405d802643440e04057802601ea008c013002200b60b18327007100460028039024a01e4025805900de02840bf802d0b02004430f80571d8e01cc93982f11d99015e0098d63035d004600280590072049403c804b00de05fc050802d0b0218440bd85290c3e004466680570106008402e824d1c960954729405780260b9c7299289035d00b6009841d0836017c1d8802d004a0722016c005083a106c1d8805f028e4a0401688b106a218b49f682030846345c39e4011800a004c02c852d0072049403c804b00de02840bf85290c3e18442c080110106008402f8057049a0a0406483cd04ba02aa041c013028e4a040a8830f0a7e308c0d6901c8023001402c8039024a012c03785810c26129c197817f036206f417391db014a0324041814d19a60c740d08a550022292a041c1d901fa020c33186690d161ab49128367040103267a6831d01d5029600280130b020f14075836700f501e60028125014200e40bf80591a2a3f0c309807900de100c20480491f7a3eec09e81bd21bd01e603c805d04724a4411e923502510286009803900b2013476f850502fe34547e180a11e3601e412c806f04420702050c0050c261844533815101d200140a8805d028e0314050828104ce0362050c1e91ff608e204bcec71dd6337a03ccd15000a3c6c12c82551efa3d1c7e1858124e50166053801300b2187c03c904d148d01e602c85fd23a240c2036c013148e37a452a4059800a224c024864706be013402c8079084601b203cc61f00f101b652a879500da282a03cc079281e0206038901e80b301341b3805880f30014449806d9ace14da02cc005002601644498049054e01ea02cc005002600e41938647084606bc4498049135a01ec02c80731ca601b424f8f5080e7004c53984510f2a2832036c0051ca6128c7a7847901b244cc8068f4d092e384202cc03902f602cc8e48ec71c2206cc74a404d802642849ba404b802607041b38a4c809301944d8403d8b4603ca01dc26f0a6900e609b803b1e26115c002801300da3ec42c0803b1e2600f401c804b1f6500f6009803b00923c4a01cc06d1f6200ec78985a9046608ac1178039012e169471a804d000201a401e80d11ebe166c03e8413082238f40398f951f3e1b0408783a703250136002806d1f621604126404ba2ce3dcc1298ddb000100ee002806d1a6e00e48e48013252208a409b8e6100760494025849f00f625649758990809704dc7d791551f3e128c0579039132100ee934823900721bc411e8217043600ec7d790650b4a234201dcf5f0002398413c813703ca127c10585a51c7a053c36082df0d1e32940aa40399f62004c01c8f130076012617d80a5221d00ee002803900da34dc01d8f5f04a2000401ec0131e26094c0688b591ee500ee009827900723c4c036803b1d4e083c01e800100d2094c0688f7300fe104c208902b00f23e547cf82d1009a0e9c7c581930d82098a01ec005002600e40368d370b4a05bc1aa8de1049a02cc1278f8b006e3984078890907ea488a01cd235252249ac11c8059038a00e41068217042a3d7c01e801300da48d4935929100b200e410a800100d2085c7af820d0472071413c803b1d4e01fc20984111f2a3e7c1d380790092064c360826322ed0126753806d007601fc03c82c104f204dc024804b1b56386c14f81791ee6398476c81030946263c66881971f163ebc23790131f6501e608a81131cc2020470d403d802609e40368ea7026e34349788f7321620a7c85e8dab1f1603dc01e826321da01e202cc06d00763a9c03e806100b201746868f951b56035c70d80f7152900ee0368137024a032409a827906aa08c47899035047a014c01d805900ba34346d580d701ee0284861807882cb010c21384750849052e1ae828b16cd03260098137059245da036c0050026052c30286190c5218b40b2886b01923fcc00280130296059430286190c5218b40648f1326f20bec606806d1ee50326064823882cb00140a5900f1a1a100c7cf856b000210247ca908b01a1056e23d85ba8297161c7d84135826a04de0b181371c36428c730816d1db104de0b98ed8826b004c4989172825b00dc094c8bd04da4942093c01306aa22f4598412180260514125411d802608e48c5814505f630f208bc03f014e01c460b40eb8ace2952032c0eb0216045c00981c1007e36340324119886200fa08bc013153a2bcc0e0810b007e07f40098cf10381042e0858a9d15e6004c00281c105e20c1c8ac823100a21eb417f86d90ef22ea43b085c3269a101c2a7410ba59e293400981c1020b0d9c30f904c81d703ac5cc40658026187c0e081fd149a195c312828d20821bf4352907321ce)) (q (ReplayFast.packedGroup 6 0x4606580e90106017c0088169004e00e40d6913f0325012602493ed00b201a4065805f00b63f72034c24d1bb638d202cc16502d23d52024d3ed075a032c02f86290c5a092405a40318a623b4c24b8df4804f05a40db4007808e001c013811500f205940b9927300020124122803114b1012655b8049160e44146ff8134808f011c009c0130b0e03aa023c0cb00be035c009c117086600e2003c0070023032c074808300be002606b8008800f001c55b804905e231a46814007800e039c316862900d203ec000938d048a011a003c059000209140238011000e0164000801310ea01ac16f8069048a038c098823d025a29648a08ac68023001c02c801301e210440088874800f001c02cc01305b603c402c8f6b049a087c01b825100d249441fa80b3245204fa02cc013049a0b7471a81448027093c00082450026011e03a8a5905fe0162003c001048a2bec1538006802721d4009815b0072064c098823d00d2085c10d85a52489004e43a938d0002091407f806b002633fc0d5840d252200e47b6846507ea01a413c847908e63dd47b8852b2002011c0c784d702c605d46cd8ea102723852035c00101fe031c2aa8d7c80d308e48c5812080af0024013800f00ae01a401c810708c202e408c8001057601ac0a780b11f5a11d404c8525032a07c4733414f9f6e3ea42c685910b2a053a035c009004e01a408c8001057601ac0058fb71f52165461b8f611f1a084435f8ea92392398c0f182ed1779046608c800b05ba3eda08cc027049d02e601c8009004e003c02b85bd00d1026676d8ed7001611d484284250a4a39fc76881f11c76093c25187a3000101a67b88f7508ea02c4212852500723b2c7bc8f6b03e20b2c0ca8e5880af003c0048027093a02bc0178c690072015c2958bb50b564dca017c00f093a0702007c00f0071009e04180e8801f3dbc00481070b7a3e8c7d2808317de4e6c05880011f4201a415d84630a5602e4176800f1f3a10e421b8da71f223b548d7900303b6066c0d88d0b0d4e449a007c595186e3d747c481e71add0026013811900720a1c004802f001e069c7b78531013202e617880b8805f009c01c8009050e00bc7c88f6d1aa616f40da4119804e21ac0de81cd039604620e6d01708a9072e143803882333dbc08c81c185e2015a0dec4e30072037c143913f034e14c415480a704623c42013c1bd0072009c18f41bd81d206f42b180390356102c5ba41bd832600e20dcc49d02f506de086900510d605c20dac02f1f3506be2988eda802b052400a40b180164802013c1ad050e009c05841ad805e102c6844065819201944f88de913d906ae01c840b19fd01360269097012d069e1438ed482330a9c08c41a581ae14e20c9c40b050e342a09ec193027a2ba204fc0a5028620f404f401380260ba2045c0130115067e0098b6c833b004c0d6419980260b8a0cbc01305c9064e00982c48323004c123418d802608720c1c01303ed05f600981ae82f7004c5124005884600120a2c0130289028e051800482f34d7c002417380264d5a0b8c01317f505be9bc800482db004c13d4169802643ba0b3c01312dd059600990b082ab004c97c4153802620920a6c0132121052600989888287004c2c9413f8026242209ec013157504ee4498004826f004c4bf4135802625ca097c013059104a6009902a824b004c887411b80262c8208ac01322cd044e4ee800482233b94002410380264d7207ed377000903de0098aca81e74ab400240eb8c3a0012074d00f0009039e803800481b3184c00240d78c8e0012068c6110009033e30680048197181400240c98026070205cc013167902ae0098a68814b004c1bb40a1802629ca04bc01314ed020e2c0800480f7004c523407980260bea039c61b0009017e30c800480bb004c506405980262b5a024c01316c100b60098a5a804b004c193401f80264812008d29107e9003e80180df227d003602c800d0096004c2539370801b001402c800f001a388c9428fc30b02017425384970ace02ba007c00d00b2003c0088049094e4724009935d06ee26240f788a303de05844d99071003e358481780b88023004c01c800f26ba490c16d898903de228c9ab8377001a01642948357019e05f4008834f039617a414580e700f100462948082801f0164006800f00220094009818d06be0ddc0d0933f1525009600981eb122a06341af8529094e00940b1837713120df419781a1056e0b6c284813f24560a5c7158e771ea23da452381530f7e0844142868c804b12fc0924011801a016402484a70022049401289b28023004c294806f030626cc065807b1bf607f42098eee801f016400780490022129c0098377065e058c1af8057136607f41c38e851c7e1bec02f875720150046007801100b100960fc812f1bf1004609284bf0091003e02c800f024a12cc14a8124801f004c0d8800d00b214a40b1837713120cbc0088509027e38ac73b8eb30222476c0c884a7001e1a62008c01306ee0d5c294828b16ca232c2f48164801b004c02c8529002200b4092837700e6028404b813b027a0d5c012828b014a082402183bf0019029600980ca812f004c0508073002200e4016812506ee0cbc0bf90d300b20124253809703e60294296923100be3a1204bc01306fa4d5c16d89b300f607f404b405f83ba017a050c01300e6) (ReplayFast.packedGroup 6 0x44000815d02be00d409180ed02ca0fd461185bb004d0006007800b000601240088017003a059408a8161006a0fd40148001252e055c09a4029801600740b2926b02c1007600b800f0016000c024801110ea00741fa802724d600ac2dd4027800207540358134802f003c00591c9000601241aa834b0bd2178c0918161031605940c08874801f002c8e480030292040c83890f3014a030c817400b80060044024800b029244ec00f8001003a0fd40358095015e095c914400b8006012400080110016045400780b1002e157c47d821303aa14b40b3401780060622007c00b0022045400180490002035c089805f0bc6229400781870226000c0248ff710e9003e0078dd90f2e21d2007c12f03a9002e00180110092003c00b83f525224a5c0058874803b4a4443a4017801e000c02480ef02d211e401c8141000247042af88fb03aa14ac0b3400f800601240008011003a003c01380170129009e01780ef001e01240088027000611d41408031272e00a405f81a105160392014c001238200a4109403186aa035c02a805f0bc649441a58031007a03ca018c049008500be00780490022009c1aa8003005e035c02a805f0bc649441a58031050200fc79a830101e6010e14c8874807f069401ec7f1282d00c606b805f0bc633ec29b402f801e01240088027000200740018095002e3a2c9cb8525034607b40c48213029600a60358182802f001c07f82570135003e024801100020074001800b82d205948e0855f0072002c06b917b0a79002e292805302cd000e0088049000605940b48115021a05cc454800b001e005c01392510bc60c3402f89ff02e1005e0058003021a011c0b4801122661044073801702e1009e0008007003a04fc09a80a90a0a42aa00ece5d1f1e023c7c4400f8016000c086816902ca22a40b98049000209e473991c902c2071c19081a3026e3d6c7688e191b4603e402286748017000c086804702d2059445481730252004408a8049000e0a8c152800b0a6e003c739887723920584710834d006a0fd400e84132762125c01f811b1dbd007600380e71f7218ac0578135252a010a007c04700060434895804f02ca05a409482a3054a002c29b8173002204544548049000209e400780730822009c6f28039030a051c0d1801c804f011c001800f00e61044086912b009e05940b4812905460a94005853702e6004408a88a90092000413c9147007201641a6801d813e14ac04e400f8006004408a816502d2043445480928017002c79a80d702de09bc9324003801e03f400780d70006007413a853c803b035c084804f1a5e02ea007c047004e00e42098411005e00c402b800f083e00748958109009e02ec02c8029007a4e5c1458426807b107c003861f08320a241fb8437007900a60238027003a44ac0278031021202ec02c835d0822015c20f80390826000c00880071ce61c5c31a862b05160ab402f9397051210dca5782d9247e052409e9295011900760038047004e00c42088057083e00bc01c84130006187c13a80291ce647240e3842706424e5c00e80e1035d00a602b841f16e6003c008827900b602c491f802880b7001c30f922d007b128c6818a8a8063011c0138413000600c413a805a8063011c0138039082610440018049000200440188065247e00e403393970079019e0528007040e027c29582531ee9019600880b102aa027c029c5310a563b6a018c04f005e011c0138039082610440018049000e39cc8e480530bc6033c032902f014a3c3c0a1803101ed01962ef85e32392169c01c80110092001c14d80d3089603041e19397051252bc2d482d902aa089c0a49021011a043c286920d1db63e3470e81df03662b32029c5a700be18ac7ee84530202014c2cb80c480a7048c0d4402f808e009c2098003029a004400385e10bca17a402f86290c5618b47ee82b52256013c02984531bca075c2ca8065014a019c0c293f1005d019e0a8814680cb3f74316862904d205dc136818d023e0612029c003008e009c20984110092004491f805280b347240df818480a7015c20f85e100be18a42f28039000e02944bc88d101de21dc04f852b1f2e47c421b90ab15c9009e00180491d05000e00180e70c5a01cc2ef862900a6005c013823d042e07fc224917c804f004400180171b76014c93c80eb00ae107c03985df01ce18a42cf401780e6177c0738629002210544ff93e9042e167a001c053008e1044209929124d608f410d8217002e18a4315862d01ae033c0018027015a114a017c0592761009e99e8056802f014c023823d042e104c208802720ce005c697802f0c6a18e427f8ec8805f011c029802720ce1044209853d002f08f410b821b007249ac948820504f2005c07880ef0292049c0b0802f01ea016c02b800f083e2dcc09e8da31f0e48cc72e402f81e2004431a9244802f08f410b821b002e5044017844b22f90166710849702360192017c6350022015c20f8978802f017c2f0823d042e0864935822901ea016c02b841f002e2dcc02c80a5027a3dac0178f8c80b3353c02c405b8b4e116a014c039005214c404f4059807209e4003861f02c214940c280290256051c29880a7261e028a013c0470826014c11e821724d64a4410284110452004413c80dd01b6037c084807f2736040c09381611d8609dc29e852500cd))) (q (q (ReplayFast.packedGroup 5 0x35c1b3802b149e0154a078008803729541b380a0802b0004003800b82f2032c014806d0f960284057800b26f9002645985410585000600a800702f2032c0148001026a04fc02885410aad000600a835f000e05e42f180d700020154611813b0a6e07b4004830308f24fdc3f884148013035c79a82aa800300240038179019601e407e802100024f2c8d2801a804333bc1268021006e0f6c15f401b800e03f400481790bc6032c000802300fa006c9f68ddb049a34d401986372429006e03c81790196006c013810a804705e406583d50046037c1f9841480470f540bc80cb010a008c1f88414804f04cc7098e0b04a6385a00dc231004e0a0c7804015800e035c5bb800702f2177c0658015029a006c78f809124fe3d2c1298f7f02d2059408a947f059a082a00dc1790196035c052801f06aa006c29e86350a020e9200ac035022209bc00a8231011500d61188f1e80374afc68c4007807200d4053803b0052001c2fe90310f4214142d4801b014a070a01ac03b006a0d7c05e804c807700a4003807900760414092805d05da3c3201dc00700524b7c42c9041024a4b42003c03b00f2503c0038f0c807700a401280350c3e054c92692cf0007000c0534035806a029c01cd2cf005100d601492cf006a0bb417080290c3e1dbc37a87a5032248fc02680a51dc614b43ba80250c8900d6014861f1a4600e401a816d033a4c0409240398052187c055802b1ff900d6014861f02aa01347fe807b0bfa0554016804d06164f5c2268041014100a6043809705e22964014942d14c900a60438029006a025c00e85a926e500d6043809705e2188c532811d003a0d5413885a50b5231d42e082d30ef246ac0cf403180124a442d388f5016e15ec8d681c9003e07fa014c145005100be0258a9c80574dfc5484029a31605b2013d24702d9009601292cf00f60ae452240258b5200942d5861f1a062952012c61f259e01ec52686f705e2503c0b680830101007671a85a506aa09c46ff801f1c9d006e91f8dff239e09c40b985e71a9d005e0309278800305fc000401381b20002008c0d10001003e24180aa80130094000400785da0662001c483149500060008003019603a4041805f00f20022001c013000e000c008800b001d0046000823900f2006c0bd8f068017035c282850d0075000e01c800b0006003e0008239000201e400390ab032e3c1c1178a148017000403c807700160fd47f08e83082221d2005c47b08f2052400080070472081ca078125181a0d9c2958f8c8007000411c80790a56303478881b91e0d0006024800300160004077816902c249ac43a4001801e002c8e480030092) (ReplayFast.packedGroup 4 0x16a49779431005a0984004877900c6170c055843300172ddc05340098dce0cd403d40078006025c06485c10ef21ddc3ae8fdf0a92171431f850500de0db2001c00300120282001c551000e0bc403d800305e2028417682e1048a0174a1588788013000c178807b0bfa0bb402e80c905c20004008808300e2002c026802d061600242d4885280130bc406480710bfa002437082530a9d002e04192ef001250ac2a740098eb61d747ef87790c7e16fc282843306d9001e001804d05e2001a001c2f1012d000601492cf0002000c053800906be01340bc85e30472494410b801713fe0afa004c0030016029a003c0070141000e0148003000208e430f924d001a16a400e40038052187c29480090ede1bd40078cc50005002600480a5009a00542988ee2802b0024006c04d014a00a430f8793249a3f7c77180250a5a1dd2004c029001210cc0064009800208e41aa929124d648d40148009002e018426081c5117a040c00f814903d6228416f8deb0a620032004c00104720d5491a80310012000411c82cf000208e408a801c80130004002862b019608e41aa929124d648d4860841d13fe056481a80d50779001e6f487cb00f50006014861f000e035c0bc80cb00020054017804d00361f3400480ab0f2a015402e4009805205e4065801b009a)) (q (ReplayFast.packedGroup 3 0xbc430f8001002605ac15c8ffd00160d7c6ff89aa8013003400080090106000c55b8ff50eca1d7437e8779266616a484d835f1bfe1ecc532400d8002004c54e83cd152200340048083156e1504005901d137a08a40a9400d8c42188c06081bb14c9002e00080130006358c0fe800a80132a741538aa6800f1f9493680188007001c00180830001000e050800300ba49d43b286bb024a0bb40be825a800f0324038800300ba04942a7875d0ef21d9435d82ed04be102c2e140038006025c30f80c90002001c0388083014248ec47240078002000c04b8007010602847fa86c311c9001e00080130b4a000c04b8587000e) (q (ReplayFast.packedGroup 2 0x140058003010604748c58d45156d000e00480710006002c00282f123162864998840b000d002e00182f10006187c3be92ed004900260028003141e2a740668a4c800b000c17880090c3e1df400480030b5216ac00582b900060bc4004861f0002004c7fe835f1bfe297453080050111002e00485a90006) (ReplayFast.packedGroup 0 0x870002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29635 : (runProg 6 (evenMask 217) (s29635,get4 s29635 0) p29635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h50 h56 h64 h80 h84 h90 h91 h104 h106 h107 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u108 := (R u44 Z2242 44)
  have u52 := (R u56 (R u50 (R u20 Z2679 20) 50) 56)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u54 := (R u62 (R u56 (R u50 Z2783 50) 56) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4215 u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z779,Z5040,Z779,Z779⟩,⟨Z1825,Z6118,Z1825,Z1825⟩,⟨(R u57 Z3033 57),(R Z7085 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z188 u84 84),Z4422,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1088,(R Z5356 u90 90),Z1088,Z1088⟩,⟨(R u56 Z2042 56),(R Z6558 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3388,(R Z7298 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z341 7),Z4654,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5492 u91 91),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2390 126),Z6830,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3632,(R Z7499 u52 52),Z3632,Z3632⟩⟩,⟨⟨(R Z593 u80 80),(R Z4861 u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1606,(R Z5710 u106 106),Z1606,Z1606⟩,⟨Z2700,(R (R Z6941 u80 80) u104 104),Z2700,Z2700⟩,⟨Z3831,(R Z7713 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4275 u90 90) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R Z5220 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z6247,Z1893,Z1893⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7136 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z268,(R Z4474 u106 106),Z268,Z268⟩,⟨Z1115,(R (R Z5383 u90 90) u107 107),Z1115,Z1115⟩,⟨(R u44 Z2197 44),(R Z6710 u52 52),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3454,(R Z7343 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z424 65),Z4740,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R (R Z5550 u106 106) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6864 u104 104),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3677,(R Z7541 u104 104),Z3677,Z3677⟩⟩,⟨⟨Z635,(R Z4922 u91 91),Z635,Z635⟩,⟨(R Z1657 u80 80),(R Z5769 u106 106),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6990 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3880,(R Z7751 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4322 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5305,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6363 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z3233 u64 64),(R Z7199 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z298,(R (R Z4556 u106 106) u107 107),Z298,Z298⟩,⟨(R u7 Z1141 7),(R Z5424 u91 91),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u44 Z2256 44),Z6750,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3521,(R (R Z7409 u52 52) u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z488 u106 106),(R Z4788 u90 90),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1484,(R Z5607 u127 127),Z1484,Z1484⟩,⟨(R u57 (R u50 Z2509 50) 57),Z6895,(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,⟨Z3735,(R Z7594 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z686,(R Z4953 u91 91),Z686,Z686⟩,⟨(R u65 Z1704 65),Z5830,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7021,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4010 u106 106),(R Z7788 u104 104),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4368 u91 91) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5335 u90 90),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z6450,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3341,(R (R Z7252 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z324 71),(R Z4596 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5455 u91 91) u107 107),Z1182,Z1182⟩,⟨Z2321,(R Z6790 u80 80),Z2321,Z2321⟩,⟨Z3575,(R Z7458 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4813,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1554,(R Z5646 u127 127),Z1554,Z1554⟩,⟨Z2644,Z6918,Z2644,Z2644⟩,⟨Z3780,(R Z7649 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z720 7),(R Z4990 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,Z5998,Z1787,Z1787⟩,⟨(R u121 Z2956 121),Z7054,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4235,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z783,(R Z5056 u127 127),Z783,Z783⟩,⟨(R u44 Z1833 44),Z6142,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z3071,Z7092,Z3071,Z3071⟩⟩,⟨⟨(R Z192 u84 84),(R Z4434 u107 107),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5363 u90 90) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2083,(R Z6594 u52 52),Z2083,Z2083⟩,⟨Z3417,Z7307,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1242 57),(R (R Z5508 u91 91) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2404,(R Z6840 u28 28),Z2404,Z2404⟩,⟨Z3642,Z7515,Z3642,Z3642⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4868 u107 107),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5733,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6968,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3859,(R Z7734 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4286 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5245,Z864,Z864⟩,⟨(R u117 Z1900 117),(R Z6302 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u126 Z3201 126),(R Z7158 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z285,(R Z4510 u127 127),Z285,Z285⟩,⟨Z1121,(R Z5390 u90 90),Z1121,Z1121⟩,⟨(R u44 Z2244 44),Z6717,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3470,(R Z7359 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z431 65),Z4746,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5558 u107 107) u127 127),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2454,(R Z6881 u52 52),Z2454,Z2454⟩,⟨Z3691,(R Z7558 u104 104),Z3691,Z3691⟩⟩,⟨⟨Z646,(R (R Z4937 u90 90) u91 91),Z646,Z646⟩,⟨(R u1 Z1666 1),(R (R Z5782 u106 106) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2825,(R Z6995 u28 28),Z2825,Z2825⟩,⟨Z3884,(R Z7756 u28 28),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4334 u91 91) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5315 u90 90) u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1957,(R Z6394 u52 52),Z1957,Z1957⟩,⟨(R u126 Z3303 126),(R Z7205 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4570 u106 106),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1148 7),(R Z5432 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2260 44),Z6756,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3528,(R (R Z7421 u52 52) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4792 u90 90),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R Z1495 u125 125),(R (R Z5616 u106 106) u127 127),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),Z6900,(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,⟨Z3741,Z7602,Z3741,Z3741⟩⟩,⟨⟨(R Z700 u80 80),(R Z4964 u91 91),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u50 Z1724 50),(R Z5846 u127 127),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u57 Z2941 57),(R Z7028 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4030,(R Z7798 u104 104),Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4383 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,(R Z5341 u90 90),Z1051,Z1051⟩,⟨(R u7 Z1992 7),(R Z6495 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3355,Z7258,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z328 71),(R Z4615 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1191 56),(R (R Z5463 u91 91) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2334,Z6795,Z2334,Z2334⟩,⟨Z3593,(R Z7465 u80 80),Z3593,Z3593⟩⟩,⟨⟨(R u44 Z550 44),Z4821,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1563,(R Z5665 u106 106),Z1563,Z1563⟩,⟨Z2648,Z6923,Z2648,Z2648⟩,⟨Z3786,(R Z7679 u104 104),Z3786,Z3786⟩⟩,⟨⟨(R u71 Z742 71),(R Z5013 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1794,(R Z6022 u52 52),Z1794,Z1794⟩,⟨(R u121 Z2963 121),Z7059,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4254 u90 90) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z5199 u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1854,Z6190,Z1854,Z1854⟩,⟨Z3106,(R Z7102 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4443,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R (R Z5372 u90 90) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z6634 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7318 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),Z4703,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5514,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2420,(R (R Z6846 u28 28) u52 52),Z2420,Z2420⟩,⟨Z3651,(R Z7524 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z620,(R (R Z4875 u107 107) u127 127),Z620,Z620⟩,⟨Z1639,(R Z5752 u127 127),Z1639,Z1639⟩,⟨(R u117 Z2757 117),Z6975,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3868,(R Z7741 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4296 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u50 (R u20 Z879 20) 50),(R Z5270 u106 106),(R u50 (R u20 Z879 20) 50),(R u50 (R u20 Z879 20) 50)⟩,⟨(R u117 Z1914 117),(R Z6322 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 Z3205 126),Z7176,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z290,Z4534,Z290,Z290⟩,⟨Z1126,(R Z5401 u90 90),Z1126,Z1126⟩,⟨(R u44 Z2248 44),Z6732,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3500,(R Z7383 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z456,Z4771,Z456,Z456⟩,⟨Z1459,(R Z5571 u127 127),Z1459,Z1459⟩,⟨(R u44 Z2472 44),Z6887,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3710,(R Z7578 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z652,(R (R Z4942 u90 90) u106 106),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z5797 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u56 Z2833 56),Z7002,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3983,(R (R (R Z7761 u28 28) u52 52) u104 104),Z3983,Z3983⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4340 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z969 u91 91),(R (R Z5319 u90 90) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1969,(R Z6411 u28 28),Z1969,Z1969⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),(R Z4584 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5436 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u44 Z2267 44),(R Z6764 u80 80),(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3534,(R (R Z7444 u28 28) u80 80),Z3534,Z3534⟩⟩,⟨⟨Z515,(R Z4799 u91 91),Z515,Z515⟩,⟨(R Z1499 u125 125),(R (R Z5624 u107 107) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2613,Z6905,Z2613,Z2613⟩,⟨Z3756,(R Z7624 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R Z704 u80 80),Z4971,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1739,(R Z5947 u52 52),Z1739,Z1739⟩,⟨(R u57 Z2946 57),(R Z7038 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4058 u90 90),(R Z7818 u104 104),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4388 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5345 u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),(R Z6514 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3375,(R Z7273 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z332 71),Z4623,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5471 u91 91) u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2344 u125 125),Z6807,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3613,(R (R Z7482 u80 80) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z557,Z4833,Z557,Z557⟩,⟨Z1581,(R Z5673 u107 107),Z1581,Z1581⟩,⟨Z2657,Z6929,Z2657,Z2657⟩,⟨Z3823,(R Z7691 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5020 u106 106) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1815 u107 107),(R Z6042 u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z3019 57),(R Z7070 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4120 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4263 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R Z5207 u90 90) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1867 u104 104),Z6206,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z3120 u108 108),(R Z7128 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4463,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1109,(R (R Z5377 u90 90) u106 106),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6678 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3445,Z7335,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z415 65),(R Z4732 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5541 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2426,(R Z6854 u52 52),Z2426,Z2426⟩,⟨Z3670,(R Z7530 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z628,Z4887,Z628,Z628⟩,⟨(R Z1653 u80 80),(R (R (R Z5760 u106 106) u107 107) u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6981,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3876,(R (R Z7746 u28 28) u52 52),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4315 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5283 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1928,Z6350,Z1928,Z1928⟩,⟨(R u126 Z3209 126),(R Z7189 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z294,(R Z4551 u127 127),Z294,Z294⟩,⟨(R u7 Z1132 7),(R (R Z5417 u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z2252 44),Z6737,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3512,(R Z7398 u80 80),Z3512,Z3512⟩⟩,⟨⟨Z464,(R (R Z4784 u90 90) u91 91),Z464,Z464⟩,⟨(R Z1471 u30 30),(R Z5589 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6891 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3727,(R Z7589 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z663,(R Z4947 u90 90),Z663,Z663⟩,⟨(R u65 Z1698 65),(R (R Z5810 u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2864 117),Z7016,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨(R Z3992 u91 91),(R (R Z7768 u28 28) u52 52),(R Z3992 u91 91),(R Z3992 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4350 u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5326 u90 90) u91 91) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1974 u104 104),(R Z6430 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3328,(R Z7238 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z319 71),(R Z4591 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R Z5444 u91 91) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2316 u46 46),(R Z6782 u80 80),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3568,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4804 u91 91) u107 107),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u126 Z1541 126),Z5633,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2635 u52 52),Z6911,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3763,(R Z7641 u52 52),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z713 7),(R Z4982 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5974,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u121 Z2951 121),(R Z7043 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4068,(R (R Z7846 u52 52) u104 104),Z4068,Z4068⟩⟩⟩,⟨⟨⟨Z163,Z4403,Z163,Z163⟩,⟨Z1076,(R Z5352 u90 90),Z1076,Z1076⟩,⟨(R u71 Z2021 71),(R Z6534 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3382,(R Z7293 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),Z4644,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),(R (R Z5479 u91 91) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2377 126),Z6815,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3617,(R Z7491 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z574,Z4842,Z574,Z574⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5686 u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2662,(R Z6934 u80 80),Z2662,Z2662⟩,⟨Z3827,(R Z7696 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z771,(R Z5027 u107 107),Z771,Z771⟩,⟨Z1819,Z6058,Z1819,Z1819⟩,⟨(R u57 Z3029 57),(R (R Z7077 u80 80) u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4219 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z780,(R Z5041 u127 127),Z780,Z780⟩,⟨(R u44 Z1827 44),Z6122,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u57 Z3034 57),Z7087,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z189,Z4427,Z189,Z189⟩,⟨(R Z1097 u30 30),(R Z5358 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2044 56),(R (R Z6562 u28 28) u52 52),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3390,(R Z7299 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z342 7),Z4655,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5493 u91 91) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2394 126),Z6832,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3635,(R Z7502 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4863 u106 106),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1614,(R Z5715 u106 106),Z1614,Z1614⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6949 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3833,Z7717,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4276 u90 90) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u53 53),(R Z6255 u28 28),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7140 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z269,(R Z4478 u107 107),Z269,Z269⟩,⟨Z1116,(R (R Z5385 u90 90) u107 107),Z1116,Z1116⟩,⟨(R u44 Z2198 44),Z6713,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3456,Z7350,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z427 65),(R Z4741 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5552 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2451 u127 127),(R Z6867 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3679,(R Z7547 u104 104),Z3679,Z3679⟩⟩,⟨⟨Z637,(R Z4927 u106 106),Z637,Z637⟩,⟨(R Z1658 u80 80),(R Z5772 u106 106),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6992 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,⟨Z3881,(R (R Z7752 u28 28) u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4328 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z924 20),(R Z5312 u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6374,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3234 u64 64),Z7202,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4559 u106 106),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z5426 u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u44 Z2257 44),Z6751,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3522,(R Z7412 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R (R Z4789 u90 90) u106 106),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨Z1485,(R Z5610 u106 106),Z1485,Z1485⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6896 u104 104),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3737,(R (R Z7595 u28 28) u52 52),Z3737,Z3737⟩⟩,⟨⟨Z687,(R (R Z4956 u91 91) u106 106),Z687,Z687⟩,⟨Z1706,(R Z5831 u127 127),Z1706,Z1706⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z7024,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨(R Z4012 u106 106),(R (R Z7789 u52 52) u104 104),(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩,⟨⟨⟨Z87,Z4371,Z87,Z87⟩,⟨Z1044,(R Z5338 u90 90),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R Z6455 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3351,(R Z7254 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z325 71),(R Z4602 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,(R Z5457 u91 91),Z1184,Z1184⟩,⟨Z2323,(R (R Z6791 u52 52) u80 80),Z2323,Z2323⟩,⟨Z3579,(R (R Z7459 u52 52) u80 80),Z3579,Z3579⟩⟩,⟨⟨Z546,(R Z4816 u106 106),Z546,Z546⟩,⟨Z1557,(R Z5652 u127 127),Z1557,Z1557⟩,⟨Z2645,Z6919,Z2645,Z2645⟩,⟨Z3782,(R (R Z7650 u28 28) u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u7 Z722 7),(R Z4992 u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨(R u121 Z2957 121),Z7055,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4247,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z784,(R (R Z5193 u90 90) u91 91),Z784,Z784⟩,⟨(R u44 Z1836 44),(R Z6162 u52 52),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7093 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z194,(R Z4435 u107 107),Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5364 u90 90) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2086 57),(R Z6610 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3422,Z7308,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z363 71),(R Z4670 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5510,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2407,(R Z6841 u28 28),Z2407,Z2407⟩,⟨Z3644,Z7519,Z3644,Z3644⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R Z4869 u107 107),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1633,Z5736,Z1633,Z1633⟩,⟨(R u117 Z2746 117),(R Z6969 u52 52),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3861,(R (R Z7736 u28 28) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u50 (R u20 Z868 20) 50),(R Z5246 u127 127),(R u50 (R u20 Z868 20) 50),(R u50 (R u20 Z868 20) 50)⟩,⟨(R u117 Z1903 117),(R Z6306 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u126 Z3202 126),(R Z7164 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z287,(R Z4519 u107 107),Z287,Z287⟩,⟨Z1123,(R Z5395 u90 90),Z1123,Z1123⟩,⟨(R u44 Z2245 44),Z6719,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3471,(R (R Z7360 u28 28) u52 52),Z3471,Z3471⟩⟩,⟨⟨Z440,Z4749,Z440,Z440⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z5564,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2459 44),Z6884,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3692,(R (R Z7559 u52 52) u104 104),Z3692,Z3692⟩⟩,⟨⟨Z647,(R Z4938 u90 90),Z647,Z647⟩,⟨(R u1 Z1672 1),(R (R Z5788 u106 106) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2830 56),(R (R Z6996 u28 28) u104 104),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3886,(R (R Z7757 u28 28) u52 52),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4335 u91 91) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R (R Z5316 u90 90) u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1959,Z6398,Z1959,Z1959⟩,⟨(R u126 Z3306 126),(R Z7210 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4571 u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),(R (R Z5433 u91 91) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2261 44),Z6757,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3530,(R (R Z7434 u28 28) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z493,(R Z4794 u90 90),Z493,Z493⟩,⟨(R Z1496 u125 125),(R Z5617 u107 107),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z6901,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,⟨Z3750,(R Z7603 u52 52),Z3750,Z3750⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z4965 u91 91) u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u50 Z1726 50),(R Z5852 u127 127),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R u57 Z2942 57),Z7035,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4042,(R Z7801 u52 52),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4384 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5342 u90 90) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1993 7),Z6502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4618 u107 107) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1193 20),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2336,(R Z6796 u28 28),Z2336,Z2336⟩,⟨Z3594,(R (R Z7469 u80 80) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z551,Z4824,Z551,Z551⟩,⟨Z1566,(R Z5670 u106 106),Z1566,Z1566⟩,⟨Z2649,Z6924,Z2649,Z2649⟩,⟨Z3787,(R Z7688 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u71 Z745 71),(R Z5014 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1797,Z6026,Z1797,Z1797⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7063 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4255 u90 90) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),(R Z5201 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1860,(R Z6194 u28 28),Z1860,Z1860⟩,⟨Z3115,(R Z7105 u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4450,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1106,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1106,Z1106⟩,⟨(R u121 Z2128 121),Z6642,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R Z7322 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u1 Z392 1),Z4704,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5516,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2422,(R Z6847 u28 28),Z2422,Z2422⟩,⟨Z3661,(R (R Z7526 u28 28) u104 104),Z3661,Z3661⟩⟩,⟨⟨Z621,Z4876,Z621,Z621⟩,⟨Z1641,(R (R Z5754 u106 106) u107 107),Z1641,Z1641⟩,⟨(R u117 Z2758 117),Z6976,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3873,(R Z7742 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4307 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u50 (R u20 Z880 20) 50),(R Z5275 u106 106),(R u50 (R u20 Z880 20) 50),(R u50 (R u20 Z880 20) 50)⟩,⟨Z1919,(R (R Z6330 u80 80) u104 104),Z1919,Z1919⟩,⟨(R u126 Z3206 126),(R Z7178 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z291,Z4535,Z291,Z291⟩,⟨Z1127,(R (R Z5402 u90 90) u127 127),Z1127,Z1127⟩,⟨(R u44 Z2249 44),(R Z6733 u80 80),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3501,(R Z7389 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z459,(R Z4774 u106 106),Z459,Z459⟩,⟨Z1461,Z5579,Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),Z6888,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3713,Z7581,Z3713,Z3713⟩⟩,⟨⟨Z653,(R (R Z4943 u90 90) u107 107),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z5800 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2834 56),Z7003,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R Z3986 u90 90),(R (R Z7762 u28 28) u104 104),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4342 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z971 20),(R (R Z5320 u90 90) u91 91),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1971 u104 104),Z6418,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3321,(R Z7222 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4586 u106 106) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5438 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2268 44),(R Z6774 u104 104),(R u44 Z2268 44),(R u44 Z2268 44)⟩,⟨Z3563,(R (R Z7445 u28 28) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z517,(R Z4800 u91 91),Z517,Z517⟩,⟨(R u126 Z1530 126),Z5625,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2630,Z6906,Z2630,Z2630⟩,⟨Z3757,(R (R Z7625 u52 52) u104 104),Z3757,Z3757⟩⟩,⟨⟨Z705,Z4977,Z705,Z705⟩,⟨Z1751,Z5954,Z1751,Z1751⟩,⟨(R u57 Z2947 57),Z7039,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4060 u90 90),(R Z7824 u104 104),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4391,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1064 117),(R Z5347 u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2016 71),(R Z6526 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3376,Z7277,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z333 71),Z4624,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R (R Z5472 u91 91) u106 106) u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R Z2345 u125 125),(R Z6808 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3614,(R (R Z7486 u52 52) u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u44 Z559 44),(R Z4837 u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1582,(R Z5678 u107 107),Z1582,Z1582⟩,⟨Z2658,Z6931,Z2658,Z2658⟩,⟨Z3824,(R (R Z7692 u28 28) u104 104),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z751 71),(R Z5021 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1816 u107 107),Z6046,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3020 57),(R Z7071 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4266 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R Z5209 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6214 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7132 u28 28) u104 104),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4466 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1110,(R (R Z5380 u90 90) u106 106),Z1110,Z1110⟩,⟨(R u44 Z2191 44),(R (R Z6682 u52 52) u104 104),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3446,Z7337,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z418 65),Z4734,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R (R Z5542 u106 106) u107 107),Z1355,Z1355⟩,⟨Z2429,Z6856,Z2429,Z2429⟩,⟨Z3671,(R Z7534 u104 104),Z3671,Z3671⟩⟩,⟨⟨Z629,(R Z4888 u127 127),Z629,Z629⟩,⟨Z1654,(R Z5761 u106 106),Z1654,Z1654⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6982 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3877,(R Z7747 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z35,(R Z4316 u91 91),Z35,Z35⟩,⟨(R (R Z913 u84 84) u114 114),Z5290,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1931,Z6358,Z1931,Z1931⟩,⟨(R u126 (R Z3210 u125 125) 126),(R (R Z7192 u28 28) u80 80),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z295,(R (R Z4553 u106 106) u107 107),Z295,Z295⟩,⟨(R u7 Z1135 7),(R Z5420 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u44 Z2253 44),Z6739,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3515,(R Z7400 u80 80),Z3515,Z3515⟩⟩,⟨⟨Z467,(R Z4785 u90 90),Z467,Z467⟩,⟨(R Z1472 u30 30),Z5591,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),Z6892,(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3729,(R Z7590 u28 28),Z3729,Z3729⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4950 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5816 u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7017 u104 104),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3996,(R Z7771 u104 104),Z3996,Z3996⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4364 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5327 u90 90),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1976 u104 104),Z6438,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3333,Z7247,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z320 71),(R Z4592 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5445 u91 91) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2318 u46 46),(R (R Z6783 u28 28) u80 80),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3569,(R (R Z7450 u28 28) u80 80),Z3569,Z3569⟩⟩,⟨⟨(R Z541 u107 107),(R Z4806 u91 91),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u126 Z1542 126),Z5636,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2637 u52 52),(R Z6912 u104 104),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,(R Z7643 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z714 7),Z4983,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5978,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u121 Z2952 121),Z7044,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4071,(R Z7852 u52 52),Z4071,Z4071⟩⟩⟩,⟨⟨⟨Z178,Z4415,Z178,Z178⟩,⟨Z1077,(R (R Z5353 u90 90) u106 106),Z1077,Z1077⟩,⟨(R u71 Z2022 71),(R Z6538 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3384,(R Z7294 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z338 7),(R Z4646 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5480 u91 91) u107 107) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),(R Z6816 u52 52),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3618,Z7492,Z3618,Z3618⟩⟩,⟨⟨Z575,(R Z4849 u106 106),Z575,Z575⟩,⟨(R Z1603 u127 127),Z5691,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2663,(R (R Z6936 u28 28) u80 80),Z2663,Z2663⟩,⟨Z3828,Z7699,Z3828,Z3828⟩⟩,⟨⟨Z773,(R (R Z5028 u107 107) u127 127),Z773,Z773⟩,⟨(R u44 Z1820 44),Z6079,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z3030 57),(R Z7079 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4223,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z781,Z5049,Z781,Z781⟩,⟨(R u44 Z1829 44),Z6126,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 Z3046 121),Z7088,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4430 u106 106),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5361 u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u56 Z2047 56),(R Z6566 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3413,(R (R Z7302 u80 80) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z343 7),Z4666,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R Z5501 u91 91),Z1235,Z1235⟩,⟨Z2401,(R Z6837 u52 52),Z2401,Z2401⟩,⟨Z3637,(R Z7510 u52 52),Z3637,Z3637⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4866 u106 106),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5720 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z6957 u52 52),(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3854,(R Z7724 u104 104),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4278 u90 90) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R Z5238 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1897 u53 53),Z6271,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7146,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨Z270,Z4486,Z270,Z270⟩,⟨Z1118,(R (R Z5388 u90 90) u107 107),Z1118,Z1118⟩,⟨Z2207,Z6715,Z2207,Z2207⟩,⟨Z3458,(R Z7354 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z428 65),(R Z4742 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1439,(R Z5554 u107 107),Z1439,Z1439⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6875 u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3689,(R Z7550 u52 52),Z3689,Z3689⟩⟩,⟨⟨Z641,Z4932,Z641,Z641⟩,⟨Z1659,(R (R Z5773 u106 106) u127 127),Z1659,Z1659⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6993 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3882,(R Z7753 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4330 u91 91) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z926 20),(R (R Z5313 u90 90) u91 91),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6382 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3235 u64 64),Z7203,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4562 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5429 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2258 44),Z6753,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3524,(R (R Z7413 u28 28) u80 80),Z3524,Z3524⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4790 u90 90) u107 107),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1487,(R Z5612 u106 106),Z1487,Z1487⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6898,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3738,(R Z7596 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z695,(R (R Z4957 u91 91) u107 107),Z695,Z695⟩,⟨Z1712,(R Z5837 u127 127),Z1712,Z1712⟩,⟨(R u57 Z2939 57),(R Z7025 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4014 u107 107),(R Z7794 u52 52),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4379,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),(R (R Z5339 u90 90) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),Z6471,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3352,(R (R Z7255 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z326 71),(R Z4603 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1187 20),(R Z5459 u91 91),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2325,Z6793,Z2325,Z2325⟩,⟨Z3589,(R Z7461 u80 80),Z3589,Z3589⟩⟩,⟨⟨Z547,(R Z4817 u107 107),Z547,Z547⟩,⟨Z1558,Z5661,Z1558,Z1558⟩,⟨Z2646,Z6920,Z2646,Z2646⟩,⟨Z3783,Z7654,Z3783,Z3783⟩⟩,⟨⟨(R u7 Z723 7),Z5010,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,Z6006,Z1790,Z1790⟩,⟨(R u121 Z2961 121),Z7056,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4248,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,(R Z5195 u90 90),Z811,Z811⟩,⟨Z1847,(R Z6174 u80 80),Z1847,Z1847⟩,⟨Z3102,Z7096,Z3102,Z3102⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4439,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5366 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R Z6622 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3424,Z7309,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z366 71),(R Z4671 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R Z5511 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2413,(R (R Z6843 u28 28) u104 104),Z2413,Z2413⟩,⟨Z3645,(R Z7520 u52 52),Z3645,Z3645⟩⟩,⟨⟨Z599,(R Z4871 u107 107),Z599,Z599⟩,⟨Z1634,Z5745,Z1634,Z1634⟩,⟨(R u117 Z2748 117),(R Z6972 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3862,(R Z7738 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4294 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z875 20),Z5266,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u117 Z1905 117),(R (R Z6310 u28 28) u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u126 Z3203 126),(R Z7173 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z288,Z4523,Z288,Z288⟩,⟨Z1124,(R (R Z5396 u90 90) u127 127),Z1124,Z1124⟩,⟨(R u44 Z2246 44),Z6720,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3472,(R Z7365 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z452,(R Z4750 u127 127),Z452,Z452⟩,⟨(R (R Z1446 u84 84) u90 90),Z5567,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u44 Z2461 44),Z6885,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3696,(R Z7564 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z649,(R Z4939 u90 90),Z649,Z649⟩,⟨(R u1 Z1674 1),(R Z5791 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u56 Z2831 56),(R (R Z6999 u28 28) u52 52),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3974,(R Z7758 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4336 u91 91) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R (R Z5317 u90 90) u91 91) u106 106),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1960,Z6406,Z1960,Z1960⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7213 u52 52),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4582 u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z5434 u91 91) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u44 Z2264 44),(R Z6759 u104 104),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3531,(R (R Z7439 u80 80) u104 104),Z3531,Z3531⟩⟩,⟨⟨Z503,(R Z4797 u90 90),Z503,Z503⟩,⟨(R Z1497 u125 125),(R Z5618 u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),(R Z6902 u80 80),(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,⟨Z3753,(R Z7607 u104 104),Z3753,Z3753⟩⟩,⟨⟨(R Z702 u80 80),Z4966,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u50 Z1729 50),(R Z5868 u127 127),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u57 Z2943 57),(R Z7036 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4046 u127 127),(R Z7809 u104 104),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4386 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,(R (R Z5343 u90 90) u107 107),Z1054,Z1054⟩,⟨(R u7 Z1995 7),Z6506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3372,Z7266,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4619 u107 107) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5466 u91 91) u106 106),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2339,Z6799,Z2339,Z2339⟩,⟨Z3595,(R (R Z7480 u80 80) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u44 Z553 44),(R Z4825 u127 127),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1569,(R (R Z5671 u106 106) u127 127),Z1569,Z1569⟩,⟨Z2651,Z6926,Z2651,Z2651⟩,⟨Z3789,(R Z7689 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u71 Z746 71),(R Z5016 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1813 u107 107),Z6030,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7068 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4259 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),(R Z5203 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6195 u28 28),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z3118 u108 108),(R Z7118 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4451,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1107,(R (R Z5374 u90 90) u106 106),Z1107,Z1107⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6646 u52 52),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3441,(R Z7327 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u1 Z398 1),(R Z4707 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5519,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2423,(R Z6851 u104 104),Z2423,Z2423⟩,⟨Z3663,(R Z7528 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z625,(R Z4882 u127 127),Z625,Z625⟩,⟨Z1643,(R (R Z5756 u106 106) u107 107),Z1643,Z1643⟩,⟨(R u117 Z2761 117),Z6979,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3874,(R (R Z7743 u28 28) u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4308 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u50 Z882 50),(R Z5278 u107 107),(R u50 Z882 50),(R u50 Z882 50)⟩,⟨Z1924,(R Z6338 u80 80),Z1924,Z1924⟩,⟨(R u126 Z3207 126),Z7179,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z292,Z4547,Z292,Z292⟩,⟨Z1128,(R Z5410 u90 90),Z1128,Z1128⟩,⟨(R u44 Z2250 44),Z6734,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3503,(R (R Z7390 u52 52) u104 104),Z3503,Z3503⟩⟩,⟨⟨Z462,Z4777,Z462,Z462⟩,⟨(R Z1469 u30 30),(R Z5580 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6889,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3725,(R Z7586 u52 52),Z3725,Z3725⟩⟩,⟨⟨Z654,(R Z4944 u90 90),Z654,Z654⟩,⟨(R u65 Z1694 65),(R (R Z5801 u107 107) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2851 u53 53),(R Z7004 u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨(R Z3988 u90 90),(R (R Z7766 u28 28) u52 52),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4343 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z973 20),(R (R Z5322 u90 90) u91 91),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1972 u104 104),Z6422,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3323,Z7224,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4587 u106 106) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5441 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R Z6779 u80 80),Z2295,Z2295⟩,⟨Z3564,(R (R Z7446 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z518,(R Z4802 u91 91),Z518,Z518⟩,⟨(R u126 Z1535 126),Z5627,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2632,Z6908,Z2632,Z2632⟩,⟨Z3759,(R Z7630 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z707 7),(R Z4978 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5959,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7040,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,⟨(R Z4064 u91 91),(R (R Z7825 u52 52) u104 104),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨Z141,Z4394,Z141,Z141⟩,⟨(R u117 Z1067 117),(R Z5350 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2018 71),(R Z6527 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3378,(R Z7278 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z334,Z4631,Z334,Z334⟩,⟨Z1210,(R (R Z5474 u91 91) u107 107),Z1210,Z1210⟩,⟨(R Z2346 u125 125),Z6811,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3615,(R (R Z7488 u52 52) u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u44 Z561 44),(R Z4839 u106 106),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1600 u91 91),(R (R Z5679 u107 107) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2660,(R Z6932 u80 80),Z2660,Z2660⟩,⟨Z3825,(R Z7694 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z765,(R Z5022 u107 107),Z765,Z765⟩,⟨(R Z1817 u107 107),Z6050,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3021 57),(R (R Z7072 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4195 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4271 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R Z5212 u91 91) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6222,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R Z3123 u108 108),(R Z7134 u28 28),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z247,(R Z4467 u127 127),Z247,Z247⟩,⟨Z1112,(R (R (R Z5381 u90 90) u106 106) u127 127),Z1112,Z1112⟩,⟨(R u44 Z2194 44),(R Z6686 u104 104),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3449,(R Z7338 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z421 65),(R Z4735 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5544 u106 106),Z1358,Z1358⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6858 u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3672,Z7536,Z3672,Z3672⟩⟩,⟨⟨Z631,(R Z4903 u127 127),Z631,Z631⟩,⟨(R Z1655 u80 80),(R Z5763 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6987 u104 104),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3878,(R Z7748 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4318 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5293,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1937,Z6359,Z1937,Z1937⟩,⟨Z3231,(R Z7193 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z296,(R (R Z4554 u106 106) u107 107),Z296,Z296⟩,⟨(R u7 Z1137 7),(R (R Z5421 u91 91) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u44 Z2254 44),Z6741,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3517,(R (R Z7401 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z477,(R Z4786 u90 90),Z477,Z477⟩,⟨Z1476,Z5601,Z1476,Z1476⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),Z6893,(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3732,(R Z7591 u28 28),Z3732,Z3732⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4951 u90 90) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1701 65),Z5818,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2888 56),Z7019,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z3999,(R Z7777 u104 104),Z3999,Z3999⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4366 u91 91) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5329 u90 90),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z1977,(R Z6442 u52 52),Z1977,Z1977⟩,⟨Z3335,(R Z7248 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z321 71),(R Z4594 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5447 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2319 u46 46),(R Z6786 u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3570,(R (R (R Z7451 u28 28) u52 52) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4808 u91 91),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u126 Z1546 126),(R Z5637 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2640,Z6914,Z2640,Z2640⟩,⟨Z3776,(R Z7645 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z716 7),Z4986,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5986,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u121 Z2953 121),Z7046,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4079⟩⟩,⟨⟨⟨Z182,Z4416,Z182,Z182⟩,⟨Z1079,(R (R Z5354 u90 90) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2023 71),(R Z6542 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3385,(R Z7295 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),(R Z4647 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5486 u91 91),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2384 126),Z6818,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3619,Z7494,Z3619,Z3619⟩⟩,⟨⟨Z580,(R (R Z4859 u106 106) u107 107),Z580,Z580⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5692 u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2664,(R Z6937 u80 80),Z2664,Z2664⟩,⟨Z3829,(R Z7700 u104 104),Z3829,Z3829⟩⟩,⟨⟨Z774,Z5034,Z774,Z774⟩,⟨Z1822,Z6098,Z1822,Z1822⟩,⟨(R u57 Z3031 57),Z7082,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4227,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z782,(R Z5050 u127 127),Z782,Z782⟩,⟨Z1831,(R Z6130 u28 28),Z1831,Z1831⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),(R Z7090 u104 104),(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4431 u106 106),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1099 u54 54),(R (R Z5362 u90 90) u127 127),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2052,Z6590,Z2052,Z2052⟩,⟨Z3415,(R Z7304 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z344 7),Z4667,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5502 u91 91) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,(R Z6839 u28 28),Z2402,Z2402⟩,⟨Z3641,(R Z7512 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4867 u106 106) u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5730,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6961 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3858,(R Z7733 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4283 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5242,Z859,Z859⟩,⟨Z1899,(R Z6294 u80 80),Z1899,Z1899⟩,⟨(R u126 Z3200 126),(R Z7147 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z271,Z4487,Z271,Z271⟩,⟨Z1119,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1119,Z1119⟩,⟨(R u44 Z2243 44),(R Z6716 u80 80),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3469,(R (R Z7357 u28 28) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z430 65),Z4744,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5557 u107 107),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6876 u52 52) u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3690,Z7554,Z3690,Z3690⟩⟩,⟨⟨Z644,Z4935,Z644,Z644⟩,⟨(R u1 Z1663 1),(R Z5781 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),(R Z6994 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3883,(R (R Z7754 u28 28) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4332 u91 91) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,(R (R Z5314 u90 90) u91 91),Z943,Z943⟩,⟨Z1955,Z6390,Z1955,Z1955⟩,⟨(R u126 Z3302 126),Z7204,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4563 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5430 u91 91) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2259 44),(R Z6754 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3527,(R (R Z7418 u80 80) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4791 u90 90),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1490,(R Z5615 u106 106),Z1490,Z1490⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6899 u52 52),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3739,(R Z7600 u104 104),Z3739,Z3739⟩⟩,⟨⟨(R Z699 u80 80),(R Z4961 u91 91),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1723,Z5845,Z1723,Z1723⟩,⟨(R u57 Z2940 57),Z7026,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4022,(R Z7796 u52 52),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4382 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5340 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),(R Z6494 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3353,(R Z7256 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5462 u91 91),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2330,Z6794,Z2330,Z2330⟩,⟨Z3591,(R (R Z7463 u80 80) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z548,Z4819,Z548,Z548⟩,⟨Z1560,(R (R Z5663 u106 106) u107 107),Z1560,Z1560⟩,⟨Z2647,(R Z6922 u28 28),Z2647,Z2647⟩,⟨Z3784,Z7657,Z3784,Z3784⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5012 u106 106) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1792,(R Z6010 u104 104),Z1792,Z1792⟩,⟨(R u121 Z2962 121),(R Z7058 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4251 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z5198 u90 90) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1848,Z6178,Z1848,Z1848⟩,⟨Z3104,(R Z7097 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4442,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,(R Z5371 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6626,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,(R Z7310 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z387,(R Z4672 u127 127),Z387,Z387⟩,⟨(R u121 Z1280 121),(R Z5512 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2415,(R Z6845 u28 28),Z2415,Z2415⟩,⟨Z3647,(R Z7522 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z609,(R Z4874 u107 107),Z609,Z609⟩,⟨Z1637,(R Z5746 u127 127),Z1637,Z1637⟩,⟨(R u117 Z2755 117),Z6973,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3866,(R Z7740 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4295 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u50 (R u20 Z877 20) 50),(R (R Z5268 u106 106) u107 107),(R u50 (R u20 Z877 20) 50),(R u50 (R u20 Z877 20) 50)⟩,⟨(R u117 Z1911 117),(R Z6318 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u126 Z3204 126),Z7174,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z289,Z4527,Z289,Z289⟩,⟨Z1125,(R Z5398 u90 90),Z1125,Z1125⟩,⟨(R u44 Z2247 44),Z6731,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3475,(R Z7378 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z453,(R Z4768 u90 90),Z453,Z453⟩,⟨Z1447,Z5570,Z1447,Z1447⟩,⟨Z2463,(R Z6886 u80 80),Z2463,Z2463⟩,⟨Z3707,(R Z7568 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z651,(R Z4941 u90 90),Z651,Z651⟩,⟨(R u1 Z1675 1),(R Z5794 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2832 56),Z7001,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3976,(R (R Z7760 u28 28) u104 104),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4339 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R (R Z5318 u90 90) u91 91) u107 107),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1968,(R Z6410 u28 28),Z1968,Z1968⟩,⟨Z3318,Z7216,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),(R Z4583 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R Z5435 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u44 Z2266 44),Z6761,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3533,(R (R Z7442 u52 52) u80 80),Z3533,Z3533⟩⟩,⟨⟨Z514,(R (R Z4798 u90 90) u127 127),Z514,Z514⟩,⟨(R Z1498 u125 125),(R Z5620 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z6903,(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,⟨Z3754,(R Z7613 u104 104),Z3754,Z3754⟩⟩,⟨⟨Z703,(R Z4970 u107 107),Z703,Z703⟩,⟨Z1734,Z5899,Z1734,Z1734⟩,⟨(R u57 Z2944 57),Z7037,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4048 u127 127),(R (R Z7810 u52 52) u104 104),(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4387 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5344 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),Z6510,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3373,(R Z7267 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4620 u107 107) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1197 56),(R (R Z5468 u91 91) u106 106),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2342 u125 125),(R Z6804 u52 52),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3596,(R (R (R Z7481 u52 52) u80 80) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u44 Z555 44),Z4831,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1571,(R Z5672 u107 107),Z1571,Z1571⟩,⟨Z2656,(R Z6927 u104 104),Z2656,Z2656⟩,⟨Z3818,(R Z7690 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u71 Z748 71),(R Z5019 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z6031,Z1814,Z1814⟩,⟨Z3018,(R Z7069 u80 80),Z3018,Z3018⟩,(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4260 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),(R Z5206 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6202,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z3119,(R Z7126 u52 52),Z3119,Z3119⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4462,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,(R (R Z5375 u90 90) u106 106),Z1108,Z1108⟩,⟨(R u44 Z2151 44),Z6650,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3443,(R Z7333 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z401 1),(R Z4731 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5540,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2425,Z6853,Z2425,Z2425⟩,⟨Z3665,(R (R Z7529 u28 28) u52 52),Z3665,Z3665⟩⟩,⟨⟨Z626,Z4884,Z626,Z626⟩,⟨Z1650,(R (R Z5759 u106 106) u107 107),Z1650,Z1650⟩,⟨(R u117 Z2764 117),(R Z6980 u52 52),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3875,(R Z7745 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4311 u90 90) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5280 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1925,(R (R Z6342 u52 52) u80 80),Z1925,Z1925⟩,⟨(R u126 Z3208 126),(R Z7183 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z293,Z4548,Z293,Z293⟩,⟨Z1129,(R (R Z5411 u90 90) u127 127),Z1129,Z1129⟩,⟨(R u44 Z2251 44),Z6735,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3509,Z7396,Z3509,Z3509⟩⟩,⟨⟨Z463,Z4782,Z463,Z463⟩,⟨(R Z1470 u30 30),(R Z5586 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z6890,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3726,(R Z7588 u28 28),Z3726,Z3726⟩⟩,⟨⟨Z657,(R Z4945 u90 90),Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5809 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u117 Z2863 117),Z7006,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨(R Z3990 u91 91),(R Z7767 u28 28),(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4344 u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z976 20),(R (R Z5325 u90 90) u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1973 u104 104),Z6426,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3327,Z7227,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z318 71),(R Z4590 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5442 u91 91) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,(R Z6780 u80 80),Z2310,Z2310⟩,⟨Z3566,(R (R Z7447 u28 28) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z519,(R (R Z4803 u91 91) u106 106),Z519,Z519⟩,⟨(R u126 Z1536 126),Z5630,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2634 u52 52),Z6909,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3762,(R Z7633 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R u7 Z710 7),Z4979,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u106 106),(R Z5970 u80 80),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2949 121),Z7041,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4067,(R Z7830 u52 52),Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4396,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1070,(R (R Z5351 u90 90) u127 127),Z1070,Z1070⟩,⟨(R u71 Z2019 71),Z6530,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3380,(R Z7284 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z335 7),Z4643,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1222,(R (R Z5476 u91 91) u107 107),Z1222,Z1222⟩,⟨(R Z2347 u125 125),(R Z6813 u104 104),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3616,Z7490,Z3616,Z3616⟩⟩,⟨⟨(R u44 Z564 44),(R Z4840 u107 107),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5680,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2661,(R Z6933 u80 80),Z2661,Z2661⟩,⟨Z3826,(R (R Z7695 u28 28) u52 52),Z3826,Z3826⟩⟩,⟨⟨Z770,(R Z5024 u107 107),Z770,Z770⟩,⟨Z1818,Z6054,Z1818,Z1818⟩,⟨(R u57 Z3022 57),(R Z7073 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4274 u90 90) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R Z5213 u91 91) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,(R Z6226 u52 52),Z1871,Z1871⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7135 u28 28) u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z267,Z4469,Z267,Z267⟩,⟨Z1114,(R (R Z5382 u90 90) u107 107),Z1114,Z1114⟩,⟨(R u44 Z2196 44),(R Z6702 u52 52),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3451,Z7340,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z422 65),(R Z4736 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5549 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),(R Z6861 u52 52),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3675,(R Z7537 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z632,(R Z4921 u90 90),Z632,Z632⟩,⟨(R Z1656 u80 80),(R Z5766 u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6989,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3879,(R (R Z7749 u28 28) u104 104),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4319 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z5296,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6362 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3232 u64 64),(R (R Z7197 u80 80) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z297,(R (R Z4555 u106 106) u107 107),Z297,Z297⟩,⟨(R u7 Z1139 7),(R (R Z5422 u91 91) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u44 Z2255 44),(R Z6749 u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3519,(R Z7408 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R Z487 u90 90),(R Z4787 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1479,Z5606,Z1479,Z1479⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,⟨Z3733,(R (R Z7592 u28 28) u104 104),Z3733,Z3733⟩⟩,⟨⟨Z683,(R Z4952 u91 91),Z683,Z683⟩,⟨(R u65 Z1703 65),Z5821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z7020 u52 52),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4002,Z7779,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4367 u91 91) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5333 u90 90),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z6446,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3339,(R Z7250 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z322 71),(R Z4595 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R (R Z5453 u91 91) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2320 u46 46),(R (R Z6788 u80 80) u104 104),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3572,(R (R Z7456 u80 80) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R (R Z4812 u91 91) u127 127),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1553,Z5645,Z1553,Z1553⟩,⟨Z2642,Z6916,Z2642,Z2642⟩,⟨Z3778,(R (R Z7647 u28 28) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z719 7),Z4989,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5990 u28 28),Z1765,Z1765⟩,⟨(R u121 Z2955 121),(R Z7048 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨Z185,(R Z4419 u127 127),Z185,Z185⟩,⟨Z1082,(R Z5355 u90 90),Z1082,Z1082⟩,⟨(R u56 Z2038 56),(R (R Z6550 u28 28) u104 104),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3386,(R (R Z7297 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z4648 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1232 u120 120),(R Z5489 u91 91),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2388 126),(R Z6829 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3620,Z7498,Z3620,Z3620⟩⟩,⟨⟨Z586,(R Z4860 u106 106),Z586,Z586⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5707 u127 127),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2665,(R Z6938 u80 80),Z2665,Z2665⟩,⟨Z3830,(R Z7703 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z777,Z5037,Z777,Z777⟩,⟨(R u44 Z1823 44),Z6114,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z3032 57),Z7084,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29635 ok29635)
