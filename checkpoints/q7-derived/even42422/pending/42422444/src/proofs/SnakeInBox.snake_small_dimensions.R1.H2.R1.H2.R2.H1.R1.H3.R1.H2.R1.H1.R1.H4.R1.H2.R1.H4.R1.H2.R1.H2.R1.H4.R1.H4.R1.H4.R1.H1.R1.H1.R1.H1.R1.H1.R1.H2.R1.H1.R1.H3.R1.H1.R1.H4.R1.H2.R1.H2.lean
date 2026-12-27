import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27981 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13690912779) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 125358956036148) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1130512369261789222) (lf 1728595) (lf 1728595)) (node (lf 3350935) (lf 8781397866791225835556) (lf 3350935) (lf 3350935))) (node (node (lf 6346382602072256233604) (lf 15302230040) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347856916) (lf 981894675970031688) (lf 169328347856916) (lf 169328347856916)) (node (lf 140202699612319) (lf 1130534361910591562) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211583) (lf 122060287705182) (lf 3211583) (lf 3211583))) (node (node (lf 10671546515) (lf 94568469659676) (lf 10671546515) (lf 10671546515)) (node (lf 35738356162593) (lf 15302606938) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076843046387410583718) (lf 7305604288900155785236) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359103)) (node (node (lf 4228112411) (lf 15302230068) (lf 4228112411) (lf 4228112411)) (node (lf 4899528773) (lf 138001058545686) (lf 4899528773) (lf 4899528773)) (node (lf 8523800663) (lf 8191102048734865047574) (lf 8523800663) (lf 8523800663)) (lf 11543412747))) (node (node (node (lf 1597575) (lf 119852807929867) (lf 1597575) (lf 1597575)) (node (lf 1342097980609806346) (lf 8486403096093294919738) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12618104422856248672278) (lf 1130525563669954602) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211535) (lf 828755801064947750) (lf 3211535) (lf 3211535))) (node (node (lf 1695879) (lf 981890277923356696) (lf 1695879) (lf 1695879)) (node (lf 1107986675349635222) (lf 1117018065336205384) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 15101321433) (lf 828743704692031500) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 1044953874094161990) (lf 3260743) (lf 3260743))) (node (node (lf 87421711769747) (lf 1026922980091314204) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695649) (lf 136354877866086) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117020816129425608) (lf 828752501322055700) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 102263909990424)) (node (node (lf 1318945) (lf 119858310889556) (lf 1318945) (lf 1318945)) (node (lf 1486237360290619402) (lf 1130496975293464602) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 141303956185305) (lf 8560289131788860375062) (lf 141303956185305) (lf 141303956185305)) (lf 13691314228))) (node (node (node (lf 4630814725) (lf 1144034161448697946) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580123812) (lf 9371927876426256826426) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122610379350171) (lf 138001461477438) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 8191246172719034187814) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 1671192) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029098) (lf 1144037464345657440) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504007363) (lf 7231817308207136849932) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 15944730714125) (lf 9371846795140289593372) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 1130514566540247052) (lf 13624729795) (lf 13624729795)) (node (lf 909417) (lf 882806691967041556) (lf 909417) (lf 909417)) (lf 196619)) (node (node (lf 123708011454621) (lf 1867948) (lf 123708011454621) (lf 123708011454621)) (node (lf 121509793800333) (lf 134702523744288) (lf 121509793800333) (lf 121509793800333)) (node (lf 2105565) (lf 891813891624452122) (lf 2105565) (lf 2105565)) (lf 864793392365174842))) (node (node (node (lf 221195) (lf 900805692213133336) (lf 221195) (lf 221195)) (node (lf 4362477615) (lf 125357211172928) (lf 4362477615) (lf 4362477615)) (node (lf 53332690034775) (lf 1130534361105285182) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309863) (lf 8191246178216592326704) (lf 3309863) (lf 3309863))) (node (node (lf 29139004497941) (lf 14630469656) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823216705567) (lf 1008926169741606998) (lf 69823216705567) (lf 69823216705567)) (node (lf 131407277777123) (lf 7305703363693911605260) (lf 131407277777123) (lf 131407277777123)) (lf 3457393)) (node (node (lf 103914654638229) (lf 1026940572277620764) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026932878649892996) (lf 1103490770289606676) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2023635) (lf 1071975468502990868) (lf 2023635) (lf 2023635)) (lf 85767544340491)) (node (node (lf 11476983971) (lf 13422362676) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 1130507971080994852) (lf 14966972615) (lf 14966972615)) (node (lf 9445881521099734106302) (lf 972874287273082912) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 900825487650652224)))) (node (node (node (node (lf 548875) (lf 9060401236) (lf 548875) (lf 548875)) (node (lf 126455045701766) (lf 15033172020) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107586627) (lf 1130525563401519142) (lf 6107586627) (lf 6107586627)) (node (lf 3383707) (lf 7231916400593078714404) (lf 3383707) (lf 3383707))) (node (node (lf 385041) (lf 109955995041816) (lf 385041) (lf 385041)) (node (lf 12416606375) (lf 981894675970048072) (lf 12416606375) (lf 12416606375)) (node (lf 9371954918371161129118) (lf 138004682965102) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3350935) (lf 1071978769453793374) (lf 3350935) (lf 3350935))) (node (node (lf 2214797335) (lf 11544002588) (lf 2214797335) (lf 2214797335)) (node (lf 175926222913568) (lf 9371981937213971415130) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121032807) (lf 6125039689778361270292) (lf 8121032807) (lf 8121032807)) (lf 3506559)) (node (node (lf 6375858207) (lf 102266124795962) (lf 6375858207) (lf 6375858207)) (node (lf 119310502125765) (lf 1103490770423824406) (lf 119310502125765) (lf 119310502125765)) (node (lf 2040055) (lf 8191147084731138834454) (lf 2040055) (lf 2040055)) (lf 1409159))) (node (node (node (lf 1335443) (lf 126452897726550) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 102260353433658) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16644833497) (lf 138001058758704) (lf 16644833497) (lf 16644833497)) (node (lf 3326223) (lf 8560081975002093977638) (lf 3326223) (lf 3326223))) (node (node (lf 139277) (lf 12885426200) (lf 139277) (lf 139277)) (node (lf 16644571321) (lf 139651399532616) (lf 16644571321) (lf 16644571321)) (node (lf 15101305049) (lf 7453151215494289850380) (lf 15101305049) (lf 15101305049)) (lf 3244363)) (node (node (lf 120407060603027) (lf 7379562406379015110684) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545760) (lf 1130484879725854732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 136355080077512) (lf 6494001592850987663380) (lf 136355080077512) (lf 136355080077512)) (lf 13690404875)) (node (node (lf 53328528777233) (lf 123156845822038) (lf 53328528777233) (lf 53328528777233)) (node (lf 8043708269824413548682) (lf 1130511268944838682) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9445854497302812360920) (lf 828750302701420570) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9060401204))) (node (node (node (lf 11074183301) (lf 1144037459715145824) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580074636) (lf 136351925076026) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9224371956933029675210) (lf 138002266783818) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 1044936280029069354) (lf 3391773) (lf 3391773))) (node (node (lf 5570224147) (lf 15301509144) (lf 5570224147) (lf 5570224147)) (node (lf 9224227823600260169882) (lf 704596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474425509) (lf 6272613637970259607564) (lf 128108474425509) (lf 128108474425509)) (lf 3318163)) (node (node (lf 1279039888305635340) (lf 85767679016988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15235375299) (lf 1103464382010146836) (lf 15235375299) (lf 15235375299)) (node (lf 974931) (lf 999900282278887444) (lf 974931) (lf 974931)) (lf 94568470077468)) (node (node (lf 1008911880453079196) (lf 16644407416) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6375989323) (lf 1130512368859136032) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 7305649331493499338784) (lf 1810621) (lf 1810621)) (lf 102263641784378))) (node (node (node (lf 1269899) (lf 1008892084880637976) (lf 1269899) (lf 1269899)) (node (lf 12886352044) (lf 119859653066816) (lf 12886352044) (lf 12886352044)) (node (lf 52232909938767) (lf 1103509465208782916) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 1071975470382039088) (lf 3260715) (lf 3260715))) (node (node (lf 46732801122309) (lf 15033171992) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953575611) (lf 1144034160575987798) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 6493929535256949604372) (lf 131407277777063) (lf 131407277777063)) (lf 3539315)) (node (node (lf 6936696433977169445004) (lf 123155772080156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12027664488512367419458) (lf 1130531059751780372) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 2056371) (lf 6493974572352735019030) (lf 2056371) (lf 2056371)) (lf 981870486713761803)) (node (node (lf 15235113123) (lf 1671220) (lf 15235113123) (lf 15235113123)) (node (lf 15101190349) (lf 1130514568150859812) (lf 15101190349) (lf 15101190349)) (node (lf 17249067201) (lf 1044936279357980704) (lf 17249067201) (lf 17249067201)) (lf 105562176667712)))) (node (node (node (node (lf 9518817198302440800260) (lf 123154631229524) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 860199) (lf 139653278580788) (lf 860199) (lf 860199)) (node (lf 119860928987282) (lf 1130534359494672422) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260681) (lf 8560081973902582349860) (lf 3260681) (lf 3260681))) (node (node (lf 9961593105864873607178) (lf 126450682724376) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 16577405095) (lf 8265123239698251857992) (lf 16577405095) (lf 16577405095)) (node (lf 23623114846) (lf 1130534363923857512) (lf 23623114846) (lf 23623114846)) (node (lf 3506497) (lf 972886383914434622) (lf 3506497) (lf 3506497))) (node (node (lf 32437539397651) (lf 981870486713958428) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691389089) (lf 15302656096) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121032777) (lf 7231844334202947633172) (lf 8121032777) (lf 8121032777)) (lf 85763786211339)) (node (node (lf 14966595743) (lf 981890283426496576) (lf 14966595743) (lf 14966595743)) (node (lf 14564270277) (lf 138003206029334) (lf 14564270277) (lf 14564270277)) (node (lf 2039929) (lf 999900282413105174) (lf 2039929) (lf 2039929)) (lf 139649520484363))) (node (node (node (lf 106501) (lf 139646433148939) (lf 106501) (lf 106501)) (node (lf 102266058326154) (lf 1144016568389894202) (lf 102266058326154) (lf 102266058326154)) (node (lf 1794139) (lf 1130512369932877872) (lf 1794139) (lf 1794139)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079))) (node (node (lf 401425) (lf 13422362648) (lf 401425) (lf 401425)) (node (lf 1414164371814629402) (lf 1671252) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101272225) (lf 8781316788803793485836) (lf 15101272225) (lf 15101272225)) (lf 3391829)) (node (node (lf 6862900449933387776138) (lf 1026926278626246684) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1597507) (lf 1130493675819008012) (lf 1597507) (lf 1597507)) (node (lf 8523735087) (lf 8191102047635353419796) (lf 8523735087) (lf 8523735087)) (lf 9060401176)) (node (node (lf 87045020344130017658339344) (lf 1008926174841929818) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 981897982089117834) (lf 1130525562596212762) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9445854496202495295672) (lf 6493992588950267789338) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 1105972))) (node (node (node (lf 1368199) (lf 15435874315) (lf 1368199) (lf 1368199)) (node (lf 7449485359) (lf 8265042170506912530496) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956382669815962) (lf 138004280049768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 891813893100847152) (lf 3178785) (lf 3178785))) (node (node (lf 14161191059) (lf 139646433132568) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 1117012562409111636) (lf 12953559213) (lf 12953559213)) (node (lf 1099004218327990436) (lf 7305631306099873546252) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 88521223397517) (lf 10469670940) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 1103469879568367636) (lf 125907840311491) (lf 125907840311491)) (node (lf 1666396739890462770) (lf 972885281584218132) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 85771235524636)) (node (node (lf 2885984291) (lf 981886979388424244) (lf 2885984291) (lf 2885984291)) (node (lf 7449862223) (lf 1130525562998865952) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640414) (lf 7231871362397781671968) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1008908580172857402))) (node (node (node (lf 9887580933094851559428) (lf 1116978477548142616) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466419) (lf 9371954901322555981888) (lf 1466419) (lf 1466419)) (node (lf 105785658228184424664121374) (lf 138003206422598) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 118760410644548) (lf 3424565) (lf 3424565))) (node (node (lf 10000416900) (lf 139653278580760) (lf 10000416900) (lf 10000416900)) (node (lf 17114341567) (lf 139653278580822) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 972859992816402452) (lf 131407143526599) (lf 131407143526599)) (lf 3424633)) (node (node (lf 8117414155484147122316) (lf 1144039660147687452) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 127007486189767) (lf 1130491477466808342) (lf 127007486189767) (lf 127007486189767)) (node (lf 9224480056518695862450) (lf 8191075027137100775446) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1144000075715018763)) (node (node (lf 125905692565667) (lf 126450682986548) (lf 125905692565667) (lf 125905692565667)) (node (lf 15101173905) (lf 1130534359360454692) (lf 15101173905) (lf 15101173905)) (node (lf 1157564758855778496) (lf 8191246169420499304480) (lf 1157564758855778496) (lf 1157564758855778496)) (lf 12886007872)))) (node (node (node (node (lf 1335429) (lf 136347495596043) (lf 1335429) (lf 1335429)) (node (lf 860209) (lf 864793388674187322) (lf 860209) (lf 860209)) (node (lf 186922681532436) (lf 1130511270018580522) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244301) (lf 118759605174308) (lf 3244301) (lf 3244301))) (node (node (lf 1695889) (lf 12482723864) (lf 1695889) (lf 1695889)) (node (lf 12819161239) (lf 8486511190180933402696) (lf 12819161239) (lf 12819161239)) (node (lf 193520556818464) (lf 6051198665889813790732) (lf 193520556818464) (lf 193520556818464)) (node (lf 3227973) (lf 999917877686157380) (lf 3227973) (lf 3227973))) (node (node (lf 85231410240267290920763402) (lf 1116978477548339228) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171361) (lf 139653010145376) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835916005) (lf 8560009907512451268628) (lf 136904835916005) (lf 136904835916005)) (lf 9060122648)) (node (node (lf 12819095703) (lf 1035937877001551944) (lf 12819095703) (lf 12819095703)) (node (lf 1044953874296258756) (lf 1130534358420930582) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 25233924200) (lf 8560172038198548529174) (lf 25233924200) (lf 25233924200)) (lf 105562176487476))) (node (node (node (lf 1409392645) (lf 14630871130) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1026940574290886714) (lf 95119232770189) (lf 95119232770189)) (node (lf 1558297154224209946) (lf 1130525564072607792) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522841) (lf 1071957877524906022) (lf 3522841) (lf 3522841))) (node (node (lf 1187981) (lf 119860458373144) (lf 1187981) (lf 1187981)) (node (lf 105016045559963) (lf 1008926176989413466) (lf 105016045559963) (lf 105016045559963)) (node (lf 1594330349826490402) (lf 8559964867118130970636) (lf 1594330349826490402) (lf 1594330349826490402)) (lf 3359063)) (node (node (lf 8043618172539877081226) (lf 8043681221830785957916) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 13356277955) (lf 138001058463756) (lf 13356277955) (lf 13356277955)) (node (lf 16040902862) (lf 7305703368091958116372) (lf 16040902862) (lf 16040902862)) (lf 123154362794008)) (node (node (lf 106113677910173) (lf 1144034163663290458) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713566560397) (lf 1130493677161185312) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105595) (lf 828755800259641370) (lf 2105595) (lf 2105595)) (lf 139647037456436))) (node (node (node (lf 598041) (lf 17046683659) (lf 598041) (lf 598041)) (node (lf 4228243495) (lf 1035940077366984768) (lf 4228243495) (lf 4228243495)) (node (lf 15101305037) (lf 1130514569895690302) (lf 15101305037) (lf 15101305037)) (node (lf 3293473) (lf 1071957878195994672) (lf 3293473) (lf 3293473))) (node (node (lf 12013756563) (lf 704536) (lf 12013756563) (lf 12013756563)) (node (lf 1564735) (lf 136354743648340) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 7305658327697637818380) (lf 61029942616103) (lf 61029942616103)) (lf 3424615)) (node (node (lf 103914386186389) (lf 1008892084881113116) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026932878649893058) (lf 1130494775867523092) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 2007251) (lf 8191246162823429537812) (lf 2007251) (lf 2007251)) (lf 864776894657298443)) (node (node (lf 11208532131) (lf 12885426228) (lf 11208532131) (lf 11208532131)) (node (lf 1958095) (lf 1130494776941264932) (lf 1958095) (lf 1958095)) (node (lf 141304358953151) (lf 8560036935707285307424) (lf 141304358953151) (lf 141304358953151)) (lf 1116994971229945914))) (node (node (node (lf 95118293082253) (lf 13691617304) (lf 95118293082253) (lf 95118293082253)) (node (lf 1466515) (lf 126456722931776) (lf 1466515) (lf 1466515)) (node (lf 123710025195679) (lf 1103512763877933126) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 118760544862278) (lf 3391803) (lf 3391803))) (node (node (lf 1252017190694215698) (lf 17046683672) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 140200551866527) (lf 1026943874973302874) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805726941351) (lf 6125012668180596998164) (lf 135805726941351) (lf 135805726941351)) (lf 3539321)) (node (node (lf 2214846487) (lf 109962706092084) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177416278150) (lf 1130494776001740822) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523817079) (lf 972867689532129302) (lf 8523817079) (lf 8523817079)) (lf 102266125246522)) (node (node (lf 1026915284114751620) (lf 119852807929908) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113263389507728) (lf 138001058676774) (lf 113263389507728) (lf 113263389507728)) (node (lf 3227907) (lf 828753601907441700) (lf 3227907) (lf 3227907)) (lf 109960223162440))))) (node (node (node (node (node (lf 548869) (lf 119860458774618) (lf 548869) (lf 548869)) (node (lf 3154436131) (lf 1035947767908483124) (lf 3154436131) (lf 3154436131)) (node (lf 5839167571) (lf 1130514568285077542) (lf 5839167571) (lf 5839167571)) (node (lf 3449251) (lf 6494019616045590200356) (lf 3449251) (lf 3449251))) (node (node (lf 7526974222789667537028) (lf 126455380754456) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1387137825643986964) (lf 1035937872303784008) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1144037465621479630) (lf 134705074339934) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244351) (lf 127557845844072) (lf 3244351) (lf 3244351))) (node (node (lf 86871553228934) (lf 94568469676060) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028272) (lf 1117018066544164954) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 972862191839690772) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3383707)) (node (node (lf 6375596059) (lf 126455380754484) (lf 6375596059) (lf 6375596059)) (node (lf 7047028807) (lf 1130507970141470742) (lf 7047028807) (lf 7047028807)) (node (lf 7986798679) (lf 828759098526138390) (lf 7986798679) (lf 7986798679)) (lf 11543830614))) (node (node (node (lf 1204363) (lf 123151745466379) (lf 1204363) (lf 1204363)) (node (lf 1342104577880973322) (lf 109963645616186) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 136904298930377) (lf 1130531061228175402) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244303) (lf 828759099599880230) (lf 3244303) (lf 3244303))) (node (node (lf 1695903) (lf 1008911876090232856) (lf 1695903) (lf 1695903)) (node (lf 1107989974287171734) (lf 126457259802696) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025179297) (lf 7010429357724455305228) (lf 123710025179297) (lf 123710025179297)) (node (lf 3342663) (lf 1071975471858434118) (lf 3342663) (lf 3342663))) (node (node (lf 102815008792731) (lf 8486340029205837201436) (lf 102815008792731) (lf 102815008792731)) (node (lf 141300197630113) (lf 139653412798566) (lf 141300197630113) (lf 141300197630113)) (node (lf 136355080093924) (lf 972867689397911572) (lf 136355080093924) (lf 136355080093924)) (lf 105562176487448)) (node (node (lf 53328528793625) (lf 15302230100) (lf 53328528793625) (lf 53328528793625)) (node (lf 12175256455500754599946) (lf 1130500273828397082) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 141303956185273) (lf 6051252716781923729434) (lf 141303956185273) (lf 141303956185273)) (lf 9060384820))) (node (node (node (lf 10000375941) (lf 15033491552) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 123157785346106) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610245066955) (lf 134703329247300) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293467) (lf 999917875672891430) (lf 3293467) (lf 3293467))) (node (node (lf 1543675923) (lf 139651667968024) (lf 1543675923) (lf 1543675923)) (node (lf 9224227824150620029082) (lf 1867980) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15504007331) (lf 7305604284502109274124) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 18143888187405) (lf 125358017052700) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 134704671064076) (lf 14161600707) (lf 14161600707)) (node (lf 909361) (lf 891813891221798932) (lf 909361) (lf 909361)) (lf 136348502523928)) (node (node (lf 123708011454609) (lf 136354744074360) (lf 123708011454609) (lf 123708011454609)) (node (lf 990904631520952460) (lf 138001058627616) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105533) (lf 1044953871141371930) (lf 2105533) (lf 2105533)) (lf 112162668757003))) (node (node (node (lf 352267) (lf 85767544340504) (lf 352267) (lf 352267)) (node (lf 532529) (lf 12885606464) (lf 532529) (lf 532529)) (node (lf 53332690034767) (lf 1103490773510832196) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457321) (lf 8560181059691454447664) (lf 3457321) (lf 3457321))) (node (node (lf 46731190542357) (lf 1144034160575987736) (lf 46731190542357) (lf 46731190542357)) (node (lf 11732417495893935505438) (lf 125358956036182) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 128108608643239) (lf 891813890684928012) (lf 128108608643239) (lf 128108608643239)) (lf 3482023)) (node (node (lf 121506840682637) (lf 119857237147676) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 134704671129620) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 8560289130689348747284) (lf 2023603) (lf 2023603)) (lf 85771235786780)) (node (node (lf 12013854883) (lf 1144024264971190324) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 1130511269615927332) (lf 16040714439) (lf 16040714439)) (node (lf 9445881521099733975230) (lf 8560081971703559094304) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 105562176651328)))) (node (node (node (node (lf 286739) (lf 5772050443) (lf 286739) (lf 286739)) (node (lf 3288653861) (lf 126459138850868) (lf 3288653861) (lf 3288653861)) (node (lf 6107586579) (lf 1103509463195516966) (lf 6107586579) (lf 6107586579)) (node (lf 3178761) (lf 7305703376888051138596) (lf 3178761) (lf 3178761))) (node (node (lf 647185) (lf 5771788312) (lf 647185) (lf 647185)) (node (lf 12819308711) (lf 1008916274136924232) (lf 12819308711) (lf 12819308711)) (node (lf 1144037465621381278) (lf 1103509466953613406) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375425) (lf 1071984267011932264) (lf 3375425) (lf 3375425))) (node (node (lf 2214797333) (lf 864776894657495068) (lf 2214797333) (lf 2214797333)) (node (lf 106115691421881) (lf 136354072559706) (lf 106115691421881) (lf 106115691421881)) (node (lf 7047274569) (lf 6272613642368306118676) (lf 7047274569) (lf 7047274569)) (lf 3539327)) (node (node (lf 10805829787) (lf 125356809224250) (lf 10805829787) (lf 10805829787)) (node (lf 14564270279) (lf 1130512368188047382) (lf 14564270279) (lf 14564270279)) (node (lf 17114783975) (lf 882806692101259286) (lf 17114783975) (lf 17114783975)) (lf 1409035))) (node (node (node (lf 1597587) (lf 704523) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 981886979388637242) (lf 94569476931722) (lf 94569476931722)) (node (lf 16644776136) (lf 1130507971886301232) (lf 16644776136) (lf 16644776136)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 2214731789) (lf 1144019866924613656) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 9372062992111659581512) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 972858892767887372) (lf 123709890961569) (lf 123709890961569)) (lf 3260747)) (node (node (lf 120409073885339) (lf 864776895999770652) (lf 120409073885339) (lf 120409073885339)) (node (lf 9445602264933595480224) (lf 1130485979237498892) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1957999) (lf 828753600833699860) (lf 1957999) (lf 1957999)) (lf 9060384792)) (node (node (lf 53330676293661) (lf 15302230102) (lf 53330676293661) (lf 53330676293661)) (node (lf 927853687049044106) (lf 1130512368456482842) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9445854497302812360888) (lf 7231844337501482516506) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 119852807651339))) (node (node (node (lf 13221666949) (lf 1144037459110920203) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 139650460008506) (lf 3288719403) (lf 3288719403)) (node (lf 9224371956933029675162) (lf 16443441336) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3440925) (lf 1044953872215113770) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 126450682986520) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 139646433149012) (lf 12953559227) (lf 12953559227)) (node (lf 128108474179749) (lf 6493974566855176880140) (lf 128108474179749) (lf 128108474179749)) (lf 3375457)) (node (node (lf 1279038238836817932) (lf 981870486714220572) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 1130485979774369812) (lf 1613893) (lf 1613893)) (node (lf 974899) (lf 1071957876316946452) (lf 974899) (lf 974899)) (lf 94568469200907)) (node (node (lf 1008911880453079184) (lf 17047060606) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449731147) (lf 1130514567882424352) (lf 7449731147) (lf 7449731147)) (node (lf 1153058959936684220) (lf 972867690203217952) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 102260353220619))) (node (node (node (lf 1400971) (lf 125354794778648) (lf 1400971) (lf 1400971)) (node (lf 11879678096) (lf 9371927879724791709760) (lf 11879678096) (lf 11879678096)) (node (lf 69825364451415) (lf 1130534361507938372) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 8781695110963702595632) (lf 3309867) (lf 3309867))) (node (node (lf 85771907383428) (lf 1144037459110920216) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 125359358738518) (lf 106115691405471) (lf 106115691405471)) (node (lf 135805324288199) (lf 828744804740546580) (lf 135805324288199) (lf 135805324288199)) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 9371954881531346681884) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106405347394) (lf 1130534358286712852) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 1859795) (lf 828750302432985110) (lf 1859795) (lf 1859795)) (lf 10469212171)) (node (node (lf 8338730055520019054755) (lf 136353133035572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101190345) (lf 134704671260708) (lf 15101190345) (lf 15101190345)) (node (lf 17249018081) (lf 1071957877122252832) (lf 17249018081) (lf 17249018081)) (lf 105562445103168)))) (node (node (node (node (lf 1106053) (lf 688139) (lf 1106053) (lf 1106053)) (node (lf 401445) (lf 15435874356) (lf 401445) (lf 401445)) (node (lf 186922681647172) (lf 1130500274902138922) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326217) (lf 8781442902787499622436) (lf 3326217) (lf 3326217))) (node (node (lf 1187979) (lf 426008) (lf 1187979) (lf 1187979)) (node (lf 12819259559) (lf 8486484168583169130568) (lf 12819259559) (lf 12819259559)) (node (lf 193520556818464) (lf 5534689831825006821388) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522881) (lf 999917877283504190) (lf 3522881) (lf 3522881))) (node (node (lf 50029725442067) (lf 125354794975260) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691323553) (lf 1144039664711090272) (lf 106115691323553) (lf 106115691323553)) (node (lf 991337) (lf 7305631310497920057364) (lf 991337) (lf 991337)) (lf 85771235328024)) (node (node (lf 10671579287) (lf 125357211877440) (lf 10671579287) (lf 10671579287)) (node (lf 15638012101) (lf 1130525562327777302) (lf 15638012101) (lf 15638012101)) (node (lf 206716307161192) (lf 1044936278686892054) (lf 206716307161192) (lf 206716307161192)) (lf 139649520590974))) (node (node (node (lf 172037) (lf 1008926169741606923) (lf 172037) (lf 172037)) (node (lf 97318390292645) (lf 125356808519738) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293463) (lf 118759605190694) (lf 3293463) (lf 3293463))) (node (node (lf 3288604689) (lf 1144024264971190296) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814563866) (lf 136353133035604) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821409) (lf 6124994649384040972300) (lf 17248821409) (lf 17248821409)) (lf 3424597)) (node (node (lf 8043492070650799079562) (lf 105563585773596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 1130494775330652172) (lf 4765294659) (lf 4765294659)) (node (lf 13503584176538181550126) (lf 8560036929110215540756) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 9328836632)) (node (node (lf 87046200935750735069642768) (lf 125358956707930) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758980293) (lf 1130531060154433562) (lf 13758980293) (lf 13758980293)) (node (lf 2089211) (lf 6272640667264605274138) (lf 2089211) (lf 2089211)) (lf 1138740))) (node (node (node (lf 1630343) (lf 1117019160485757030) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 8486403099391829803072) (lf 3154468903) (lf 3154468903)) (node (lf 15101305051) (lf 138004682702958) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 118759605272624) (lf 3211553) (lf 3211553))) (node (node (lf 10403111059) (lf 119852807929880) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 15033172052) (lf 12953559197) (lf 12953559197)) (node (lf 1099005867796758692) (lf 972865489837752332) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3514795)) (node (node (lf 103914654638235) (lf 1116978477548601372) (lf 103914654638235) (lf 103914654638235)) (node (lf 125907840344261) (lf 1130491477332590612) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023669) (lf 8191237155624174780436) (lf 2023669) (lf 2023669)) (lf 837755301658050588)) (node (node (lf 2886000675) (lf 12482723892) (lf 2886000675) (lf 2886000675)) (node (lf 1695947) (lf 1103509462792863776) (lf 1695947) (lf 1695947)) (node (lf 1720444884563640382) (lf 7305658338692754096160) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1008908580441292858))) (node (node (node (lf 9887580933094851559428) (lf 1144000075715018776) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3959857203) (lf 1035953271506518080) (lf 3959857203) (lf 3959857203)) (node (lf 105785658223678075989245982) (lf 1130525565549002822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3506485) (lf 999906881764573252) (lf 3506485) (lf 3506485))) (node (node (lf 85771907383428) (lf 15435874328) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117023) (lf 15435874390) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526567) (lf 8191029990041315360788) (lf 131407143526567) (lf 131407143526567)) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 126454307012636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 927851487757353094) (lf 1103472078725873686) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040053) (lf 8560009908611962896406) (lf 2040053) (lf 2040053)) (lf 11543830580)) (node (node (lf 125905692565637) (lf 688180) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101141137) (lf 1130496976098770982) (lf 15101141137) (lf 15101141137)) (node (lf 3187075) (lf 999917875270238240) (lf 3187075) (lf 3187075)) (lf 12885426187)))) (node (node (node (node (lf 1597573) (lf 139647037456468) (lf 1597573) (lf 1597573)) (node (lf 1333122667527847972) (lf 8043645209526441345082) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 47834326425623) (lf 1130512369530224682) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293453) (lf 1044936279626416164) (lf 3293453) (lf 3293453))) (node (node (lf 1302667) (lf 1144016568389681176) (lf 1302667) (lf 1302667)) (node (lf 855785096216887446) (lf 123158724870216) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 23623114784) (lf 6124985642184786214924) (lf 23623114784) (lf 23623114784)) (node (lf 3162439) (lf 1044953873959944260) (lf 3162439) (lf 3162439))) (node (node (lf 85232590831888008332066826) (lf 1144000075715215388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 1117019166726881382) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608659657) (lf 8781370836397368541204) (lf 128108608659657) (lf 128108608659657)) (lf 9328558104)) (node (node (lf 14966579351) (lf 13423181896) (lf 14966579351) (lf 14966579351)) (node (lf 1663051) (lf 1130491477735243802) (lf 1663051) (lf 1663051)) (node (lf 141303956300009) (lf 8191246163922941165590) (lf 141303956300009) (lf 141303956300009)) (lf 105557411659787))) (node (node (node (lf 2483134469) (lf 1117012562409111563) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 8486484160886587736122) (lf 103915728511141) (lf 103915728511141)) (node (lf 1558295504352788506) (lf 1103509463866605616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162395) (lf 972885282792177702) (lf 3162395) (lf 3162395))) (node (node (lf 11879587985) (lf 123158993305624) (lf 11879587985) (lf 11879587985)) (node (lf 105015911276715) (lf 125358956970074) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504023779) (lf 6051225687487578062860) (lf 15504023779) (lf 15504023779)) (lf 3424599)) (node (node (lf 1286173) (lf 8265042150715703230492) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 1130507969470382092) (lf 13624713411) (lf 13624713411)) (node (lf 17047609550) (lf 972874286467776532) (lf 17047609550) (lf 17047609550)) (lf 123154631229464)) (node (node (lf 123705863954589) (lf 125359359361120) (lf 123705863954589) (lf 123705863954589)) (node (lf 14832738501) (lf 1130494776672829472) (lf 14832738501) (lf 14832738501)) (node (lf 2056413) (lf 7010528444612839030810) (lf 2056413) (lf 2056413)) (lf 139646432870411))) (node (node (node (lf 1188989885655154692) (lf 1144050653854679160) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 7449468967) (lf 13691781184) (lf 7449468967) (lf 7449468967)) (node (lf 15101304989) (lf 138003206357054) (lf 15101304989) (lf 15101304989)) (node (lf 3211559) (lf 972885283463266352) (lf 3211559) (lf 3211559))) (node (node (lf 14161240211) (lf 139646433148952) (lf 14161240211) (lf 14161240211)) (node (lf 35738356244527) (lf 15435874388) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 828755799320117260) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 103914386186381) (lf 10469687324) (lf 103914386186381) (lf 103914386186381)) (node (lf 918844288368394372) (lf 134702523645972) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2007219) (lf 8560199058696801173524) (lf 2007219) (lf 2007219)) (lf 864776899690758172)) (node (node (lf 11476967587) (lf 109956800512052) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 1130496975964553252) (lf 13893198023) (lf 13893198023)) (node (lf 141304358756543) (lf 7305676353091263610912) (lf 141304358756543) (lf 141304358756543)) (lf 1144016568994218042))) (node (node (node (lf 112710479126669) (lf 11543412760) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550824099) (lf 136352327729216) (lf 12550824099) (lf 12550824099)) (node (lf 140202833862863) (lf 1130534361642156102) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440955) (lf 999907981276201030) (lf 3440955) (lf 3440955))) (node (node (lf 10256777031044749778962) (lf 94568469397532) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 17114325151) (lf 123159932829786) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 6272586620770541846548) (lf 131407143297191) (lf 131407143297191)) (lf 3187075)) (node (node (lf 4228128799) (lf 11543412788) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 1130496975025029142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121147495) (lf 828753600967917590) (lf 8121147495) (lf 8121147495)) (lf 105564659515403)) (node (node (lf 125355399856260) (lf 15301525556) (lf 125355399856260) (lf 125355399856260)) (node (lf 123159128408208) (lf 1130507971215212582) (lf 123159128408208) (lf 123159128408208)) (node (lf 3252619) (lf 7305658340891777351716) (lf 3252619) (lf 3252619)) (lf 109960223178824))))) (node (node (node (node (node (lf 155659) (lf 1671179) (lf 155659) (lf 155659)) (node (lf 1324114368627269666) (lf 14630469684) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 6107603027) (lf 134704671277094) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 828759099465662500) (lf 3482023) (lf 3482023))) (node (node (lf 7527046280383705464964) (lf 1409048) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 169328347742228) (lf 13422461000) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008928926708908190) (lf 138003609223262) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277119) (lf 130856380727406) (lf 3277119) (lf 3277119))) (node (node (lf 18143619768341) (lf 125355869569052) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926223028256) (lf 1144039664308437082) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 8559982885914686996500) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408255)) (node (node (lf 4228112407) (lf 1409076) (lf 4228112407) (lf 4228112407)) (node (lf 7047028805) (lf 1103489670912180246) (lf 7047028805) (lf 7047028805)) (node (lf 17114800375) (lf 7231916392896497319958) (lf 17114800375) (lf 17114800375)) (lf 11543429131))) (node (node (node (lf 1335435) (lf 123154631229526) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 981896881435787322) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 136354476007624) (lf 1130534359763107882) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260687) (lf 7305703377987562766374) (lf 3260687) (lf 3260687))) (node (node (lf 927828394321723526) (lf 125357210992664) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1107989973884518550) (lf 9371981927318366765128) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 17248821471) (lf 7231790286609372577804) (lf 17248821471) (lf 17248821471)) (node (lf 3162443) (lf 1071984269159415912) (lf 3162443) (lf 3162443))) (node (node (lf 120407194837147) (lf 102265050841116) (lf 120407194837147) (lf 120407194837147)) (node (lf 7121298999747529801888) (lf 139654620758136) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108541542600) (lf 8191093040436098662420) (lf 128108541542600) (lf 128108541542600)) (lf 105562444922904)) (node (node (lf 35736342732825) (lf 1409108) (lf 35736342732825) (lf 35736342732825)) (node (lf 120410416455883) (lf 138001058578458) (lf 120410416455883) (lf 120410416455883)) (node (lf 141303956054201) (lf 6272613645666841002010) (lf 141303956054201) (lf 141303956054201)) (lf 5637570571))) (node (node (node (lf 11074117765) (lf 15033171979) (lf 11074117765) (lf 11074117765)) (node (lf 846773498580123788) (lf 15302344762) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122610245066907) (lf 134703463465030) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326235) (lf 1044953871946678310) (lf 3326235) (lf 3326235))) (node (node (lf 1812111379) (lf 5772050456) (lf 1812111379) (lf 1812111379)) (node (lf 9224227824150619963546) (lf 139653279219838) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1035953273856082082) (lf 972862191302819852) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539291)) (node (node (lf 10477894764999764770828) (lf 1035940074951065628) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235342531) (lf 1130525561656688652) (lf 15235342531) (lf 15235342531)) (node (lf 7449944113) (lf 909828289731313684) (lf 7449944113) (lf 7449944113)) (lf 136347495104523)) (node (node (lf 864779649745649808) (lf 139653278957694) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1695823) (lf 1130507970812559392) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 6125057710773940551712) (lf 2007261) (lf 2007261)) (lf 102263641767994))) (node (node (node (lf 614411) (lf 85767678558232) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 8265123235300205346880) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701915) (lf 134704671522884) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 999917876343980080) (lf 3195179) (lf 3195179))) (node (node (lf 46732801155093) (lf 125359358738456) (lf 46732801155093) (lf 46732801155093)) (node (lf 11732696719620923834398) (lf 14630469718) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 135805726957799) (lf 6051207677487115059220) (lf 135805726957799) (lf 135805726957799)) (lf 3359091)) (node (node (lf 103914386137229) (lf 9371927859933582409756) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 1130525562193559572) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 7305604289999667413014) (lf 2056419) (lf 2056419)) (lf 85770967367708)) (node (node (lf 15235080355) (lf 15302492212) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 1103490771363348516) (lf 16040845519) (lf 16040845519)) (node (lf 17249067257) (lf 891813892027105312) (lf 17249067257) (lf 17249067257)) (lf 105558753935371)))) (node (node (node (node (lf 548883) (lf 119852807913483) (lf 548883) (lf 548883)) (node (lf 319525) (lf 1867828) (lf 319525) (lf 319525)) (node (lf 14698569923) (lf 1130531060959739942) (lf 14698569923) (lf 14698569923)) (node (lf 3211529) (lf 7453277329477995986980) (lf 3211529) (lf 3211529))) (node (node (lf 647199) (lf 119852807651352) (lf 647199) (lf 647199)) (node (lf 12819308695) (lf 13422477384) (lf 12819308695) (lf 12819308695)) (node (lf 1144036915530023070) (lf 1130534363252768862) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408193) (lf 972885284402790462) (lf 3408193) (lf 3408193))) (node (node (lf 1261025489527685140) (lf 900805692213329948) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691421857) (lf 139652607492186) (lf 106115691421857) (lf 106115691421857)) (node (lf 860263) (lf 6493974571253223391252) (lf 860263) (lf 860263)) (lf 9059893259)) (node (node (lf 10805829783) (lf 12483657786) (lf 10805829783) (lf 10805829783)) (node (lf 15638012103) (lf 1130514567211335702) (lf 15638012103) (lf 15638012103)) (node (lf 2089207) (lf 891813891356016662) (lf 2089207) (lf 2089207)) (lf 1409163))) (node (node (node (lf 1597603) (lf 136348502523990) (lf 1597603) (lf 1597603)) (node (lf 102266125508746) (lf 1035930175722389562) (lf 102266125508746) (lf 102266125508746)) (node (lf 136354476007624) (lf 1103489672657010736) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543))) (node (node (lf 3288473613) (lf 109956800512024) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 15302492244) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101304993) (lf 8191020978444014092300) (lf 15101304993) (lf 15101304993)) (lf 3342667)) (node (node (lf 120409073901723) (lf 864776896133988380) (lf 120409073901723) (lf 120409073901723)) (node (lf 9445602264933327044768) (lf 1130488178260787212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523735143) (lf 7305658332095684329492) (lf 8523735143) (lf 8523735143)) (lf 5637341195)) (node (node (lf 53328528744465) (lf 1409110) (lf 53328528744465) (lf 53328528744465)) (node (lf 981897982156300426) (lf 1130514567479771162) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9445854497302812229816) (lf 7305631313796454940698) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 123154362794036))) (node (node (node (lf 13221798021) (lf 1867787) (lf 13221798021) (lf 13221798021)) (node (lf 3288719399) (lf 900825484228100160) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956933029609626) (lf 138003608961118) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3490077) (lf 855785096081817648) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 688152) (lf 10403094675) (lf 10403094675)) (node (lf 12685107373) (lf 125358956036180) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867797004484) (lf 828750301761896460) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3408225)) (node (node (lf 1279039888305586188) (lf 125354795237404) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1459205866317692932) (lf 1103466581033435156) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 811059) (lf 7305766418486741418004) (lf 811059) (lf 811059)) (lf 85770967089180)) (node (node (lf 1008911880453062800) (lf 900822184887795764) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6375989319) (lf 134704671227936) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 6494001599448057430048) (lf 2089087) (lf 2089087)) (lf 981886979388424203))) (node (node (node (lf 1663115) (lf 1035913683047514136) (lf 1663115) (lf 1663115)) (node (lf 105564995944592) (lf 1026943873228472384) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825364451407) (lf 1130514570432561222) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 1044939579503476798) (lf 3375413) (lf 3375413))) (node (node (lf 85771907383428) (lf 126459138850840) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117051) (lf 15033172054) (lf 140200686117051) (lf 140200686117051)) (node (lf 135805324288167) (lf 7231799298206673846292) (lf 135805324288167) (lf 135805324288167)) (lf 3375481)) (node (node (lf 8117414157133615939732) (lf 15302098972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12027736550504854519879) (lf 1130488178931875862) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1859763) (lf 7305631311597431685142) (lf 1859763) (lf 1859763)) (lf 1116978478555529244)) (node (node (lf 1351717) (lf 119852807913524) (lf 1351717) (lf 1351717)) (node (lf 15101173961) (lf 1130525563267301412) (lf 15101173961) (lf 15101173961)) (node (lf 17249018049) (lf 7305766425083811184672) (lf 17249018049) (lf 17249018049)) (lf 981890277923356683)))) (node (node (node (node (lf 1138821) (lf 1138772) (lf 1138821) (lf 1138821)) (node (lf 7046832165) (lf 16643981364) (lf 7046832165) (lf 7046832165)) (node (lf 186922681647124) (lf 138001058709546) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178765) (lf 855785095276511268) (lf 3178765) (lf 3178765))) (node (node (lf 1187975) (lf 136347495333912) (lf 1187975) (lf 1187975)) (node (lf 12819259543) (lf 119860189937736) (lf 12819259543) (lf 12819259543)) (node (lf 193520556818464) (lf 5682263784414951669772) (lf 193520556818464) (lf 193520556818464)) (node (lf 3547567) (lf 1044953873557291070) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 1035913683047710748) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744801) (lf 126458870415456) (lf 141300197744801) (lf 141300197744801)) (node (lf 860233) (lf 972865490374623252) (lf 860233) (lf 860233)) (lf 11543830552)) (node (node (lf 12819095707) (lf 1035933478955040832) (lf 12819095707) (lf 12819095707)) (node (lf 128107668906181) (lf 1103509462121775126) (lf 128107668906181) (lf 128107668906181)) (node (lf 206716307161192) (lf 7305766419586253045782) (lf 206716307161192) (lf 206716307161192)) (lf 102263641554996))) (node (node (node (lf 303109) (lf 125358956437594) (lf 303109) (lf 303109)) (node (lf 97318390292621) (lf 12482953274) (lf 97318390292621) (lf 97318390292621)) (node (lf 1558297154224275530) (lf 134704671359024) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326231) (lf 999900283486847014) (lf 3326231) (lf 3326231))) (node (node (lf 10805715085) (lf 13690896408) (lf 10805715085) (lf 10805715085)) (node (lf 1414162721943142426) (lf 119860458373206) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9445746397716005191840) (lf 6272568601973985820684) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3490133)) (node (node (lf 8043618172539944263818) (lf 9371810766343270563868) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 5033730115) (lf 1130496974353940492) (lf 5033730115) (lf 5033730115)) (node (lf 140203773452495) (lf 828759098391920660) (lf 140203773452495) (lf 140203773452495)) (lf 119855827861528)) (node (node (lf 87046201075363972919820304) (lf 14631141466) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14832738507) (lf 1130534358689366042) (lf 14832738507) (lf 14832738507)) (node (lf 2056411) (lf 828753601236353050) (lf 2056411) (lf 2056411)) (lf 136348502523956))) (node (node (node (lf 204817) (lf 16643981323) (lf 204817) (lf 204817)) (node (lf 4228243499) (lf 109964048269376) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 1130511271360757822) (lf 14832853197) (lf 14832853197)) (node (lf 3244321) (lf 999900284157935664) (lf 3244321) (lf 3244321))) (node (node (lf 12013723795) (lf 123151745466392) (lf 12013723795) (lf 12013723795)) (node (lf 12684992669) (lf 126459138850900) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (lf 3539297)) (node (node (lf 121506840682651) (lf 1144000075715477532) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571875973) (lf 1130493676355878932) (lf 125907571875973) (lf 125907571875973)) (node (lf 2056437) (lf 7453376399873705295892) (lf 2056437) (lf 2056437)) (lf 837755296490422283)) (node (node (lf 3422871587) (lf 900825483422728244) (lf 3422871587) (lf 3422871587)) (node (lf 1695943) (lf 1130531060557086752) (lf 1695943) (lf 1695943)) (node (lf 1720444884563509310) (lf 972868789714862112) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 12482723851))) (node (node (node (lf 1206973497100812292) (lf 11543150616) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1532083) (lf 15302393920) (lf 1532083) (lf 1532083)) (node (lf 123710025195727) (lf 1103509465343000646) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522869) (lf 1071964475802632260) (lf 3522869) (lf 3522869))) (node (node (lf 10470203524) (lf 1144040757645852696) (lf 10470203524) (lf 10470203524)) (node (lf 12819325087) (lf 16643981398) (lf 12819325087) (lf 12819325087)) (node (lf 127008828350631) (lf 8559964871516177481748) (lf 127008828350631) (lf 127008828350631)) (lf 3473785)) (node (node (lf 1302559) (lf 136349911810076) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 1130493676490096662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007269) (lf 6493992586751244533782) (lf 2007269) (lf 2007269)) (lf 11543150603)) (node (node (lf 94569074278532) (lf 136347495596084) (lf 94569074278532) (lf 94569074278532)) (node (lf 123159128408264) (lf 1130500274633703462) (lf 123159128408264) (lf 123159128408264)) (node (lf 3195139) (lf 1044953871544025120) (lf 3195139) (lf 3195139)) (lf 1144019867529101376)))) (node (node (node (node (lf 1204359) (lf 139646433132555) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 900822185693216826) (lf 1400875) (lf 1400875)) (node (lf 52232641372183) (lf 1130514568553513002) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 1071957877390688292) (lf 3326221) (lf 3326221))) (node (node (lf 1695883) (lf 105558753935384) (lf 1695883) (lf 1695883)) (node (lf 1107989974287270054) (lf 9371954905720602493000) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123710025212121) (lf 6272559594774731063308) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211591) (lf 1071975471724216388) (lf 3211591) (lf 3211591))) (node (node (lf 85232590957989897477251082) (lf 7379535384781250838556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288670369) (lf 1144040764491153510) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915977) (lf 6125057704176870785044) (lf 136904835915977) (lf 136904835915977)) (lf 102263641554968)) (node (node (lf 14966841503) (lf 13691617364) (lf 14966841503) (lf 14966841503)) (node (lf 12175256455500754599946) (lf 1130493676758532122) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905775456473) (lf 999917874599149590) (lf 136905775456473) (lf 136905775456473)) (lf 105562444922932))) (node (node (node (lf 4630618117) (lf 1144034161180262490) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 119859250413626) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765570287405265141786) (lf 1130531061630828592) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3195163) (lf 8191237165519779430438) (lf 3195163) (lf 3195163))) (node (node (lf 1319057) (lf 15302492184) (lf 1319057) (lf 1319057)) (node (lf 105015911211163) (lf 1035947774753685594) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 6272586616372495335436) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 18143888236565) (lf 8486403079600620503068) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161584323) (lf 1130511268005314572) (lf 14161584323) (lf 14161584323)) (node (lf 139654017630414) (lf 8560081965106489327636) (lf 139654017630414) (lf 139654017630414)) (lf 15301926936)) (node (node (lf 106113677893777) (lf 15033794656) (lf 106113677893777) (lf 106113677893777)) (node (lf 13758931085) (lf 1130496975696117792) (lf 13758931085) (lf 13758931085)) (node (lf 2056381) (lf 7453250302382673575962) (lf 2056381) (lf 2056381)) (lf 864793392096739386))) (node (node (node (lf 1138699) (lf 94568469200920) (lf 1138699) (lf 1138699)) (node (lf 7449600047) (lf 12885590080) (lf 7449600047) (lf 7449600047)) (node (lf 14832738461) (lf 1130525565012131902) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 8191237171017337569328) (lf 3227943) (lf 3227943))) (node (node (lf 7748434236364146507923) (lf 1008926169741606936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 16643981396) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 7453250294686092181516) (lf 61029808136231) (lf 61029808136231)) (lf 3309935)) (node (node (lf 121506572230797) (lf 1144000075715493916) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026930679425286276) (lf 138001058529300) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2056439) (lf 999917874464931860) (lf 2056439) (lf 2056439)) (lf 112160655245323)) (node (node (lf 12013838499) (lf 981894675969933364) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 1130500274499485732) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 7231916398394055458848) (lf 140203773386943) (lf 140203773386943)) (lf 1144016568389681163))) (node (node (node (lf 112710479093893) (lf 11543429144) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550824083) (lf 139650862661696) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862815) (lf 138003206455370) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506491) (lf 1071965575314260038) (lf 3506491) (lf 3506491))) (node (node (lf 1252047977422454807) (lf 864785696924631068) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1144019871287689374) (lf 9150593986731289870426) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 9076870068535266394310) (lf 828747003763834900) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3219847)) (node (node (lf 6375612447) (lf 11543429172) (lf 6375612447) (lf 6375612447)) (node (lf 1646665) (lf 1130500273559961622) (lf 1646665) (lf 1646665)) (node (lf 8121147479) (lf 7231871356900223533078) (lf 8121147479) (lf 8121147479)) (lf 105564660129856)) (node (node (lf 1026915284114751620) (lf 704564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 123159128375440) (lf 1130511269750145062) (lf 123159128375440) (lf 123159128375440)) (node (lf 3293443) (lf 972868789983297572) (lf 3293443) (lf 3293443)) (lf 13422878792))))) (node (node (node (node (node (lf 286731) (lf 136353133158520) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 1117012562409111604) (lf 15503515811) (lf 15503515811)) (node (lf 6107619411) (lf 138003206160422) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 7010555471708161441828) (lf 3514795) (lf 3514795))) (node (node (lf 253969) (lf 139649520484376) (lf 253969) (lf 253969)) (node (lf 12819308723) (lf 1144024264971288648) (lf 12819308723) (lf 12819308723)) (node (lf 1144037465621479582) (lf 134705745428584) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3309887) (lf 1044957171689521246) (lf 3309887) (lf 3309887))) (node (node (lf 1677910037) (lf 1035922482765021212) (lf 1677910037) (lf 1677910037)) (node (lf 1441187619047604256) (lf 126458467762266) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1908841) (lf 6051252713483388846100) (lf 1908841) (lf 1908841)) (lf 3441023)) (node (node (lf 6375596055) (lf 864793394579767354) (lf 6375596055) (lf 6375596055)) (node (lf 13490512069) (lf 1130511268676403222) (lf 13490512069) (lf 13490512069)) (node (lf 16712130791) (lf 972874286601994262) (lf 16712130791) (lf 16712130791)) (lf 123156845821963))) (node (node (node (lf 1597579) (lf 15301926998) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 13691732026) (lf 102815948431523) (lf 102815948431523)) (node (lf 15034163400) (lf 134702523875376) (lf 15034163400) (lf 15034163400)) (node (lf 3293455) (lf 972874287675736102) (lf 3293455) (lf 3293455))) (node (node (lf 1187857) (lf 1035933474257109016) (lf 1187857) (lf 1187857)) (node (lf 16711688377) (lf 136352864600136) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 7305577262904345001996) (lf 15101321377) (lf 15101321377)) (node (lf 3195211) (lf 8781695136252470034526) (lf 3195211) (lf 3195211))) (node (node (lf 102814874558611) (lf 9371783744745506291740) (lf 102814874558611) (lf 102814874558611)) (node (lf 9445602264933595545776) (lf 1103463281961631756) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136355080093896) (lf 8560027921910960783380) (lf 136355080093896) (lf 136355080093896)) (lf 109960223064088)) (node (node (lf 53328528777241) (lf 119858310889558) (lf 53328528777241) (lf 53328528777241)) (node (lf 120410282221763) (lf 1130507970409906202) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835801273) (lf 6493974574551758274586) (lf 136904835801273) (lf 136904835801273)) (lf 9328820276))) (node (node (node (lf 13221601413) (lf 1117015860944044043) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 1117018064396681274) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 122610245001371) (lf 138001998348358) (lf 122610245001371) (lf 122610245001371)) (node (lf 3375389) (lf 8781695105466144456742) (lf 3375389) (lf 3375389))) (node (node (lf 1812127763) (lf 119852807913496) (lf 1812127763) (lf 1812127763)) (node (lf 9224218816401005428890) (lf 16644669560) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 128108474425541) (lf 6051252709085342334988) (lf 128108474425541) (lf 128108474425541)) (lf 3277151)) (node (node (lf 1279039888305635348) (lf 13691486236) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 14161633475) (lf 1130534357749841932) (lf 14161633475) (lf 14161633475)) (node (lf 202317522337840) (lf 118759605043220) (lf 202317522337840) (lf 202317522337840)) (lf 139647037456408)) (node (node (lf 1008894837821505680) (lf 15436447846) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 5302214727) (lf 1130511269347491872) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 6493992592248802672672) (lf 2007229) (lf 2007229)) (lf 102260219002891))) (node (node (node (lf 1155211) (lf 981870486713761816) (lf 1155211) (lf 1155211)) (node (lf 105564995944592) (lf 1026940574693539904) (lf 105564995944592) (lf 105564995944592)) (node (lf 69825498701911) (lf 1130525565414785092) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244331) (lf 1044953872617766960) (lf 3244331) (lf 3244331))) (node (node (lf 46732801187861) (lf 1035951066443415576) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732696719070832476190) (lf 1117012562409111638) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 131407277777095) (lf 6124994653782087483412) (lf 131407277777095) (lf 131407277777095)) (lf 3391859)) (node (node (lf 121506572181645) (lf 1026943870812553244) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883331) (lf 1103509461987557396) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056403) (lf 6125039690877872898070) (lf 2056403) (lf 2056403)) (lf 85771235803164)) (node (node (lf 12013887651) (lf 126457528238132) (lf 12013887651) (lf 12013887651)) (node (lf 13893214409) (lf 1130512369127571492) (lf 13893214409) (lf 13893214409)) (node (lf 17249067233) (lf 999900283084193824) (lf 17249067233) (lf 17249067233)) (lf 105562445086784)))) (node (node (node (node (lf 548899) (lf 123154362794068) (lf 548899) (lf 548899)) (node (lf 401447) (lf 136354743648308) (lf 401447) (lf 401447)) (node (lf 14698569875) (lf 1103512761730449446) (lf 14698569875) (lf 14698569875)) (node (lf 3227913) (lf 972874287541518372) (lf 3227913) (lf 3227913))) (node (node (lf 647215) (lf 15301247000) (lf 647215) (lf 647215)) (node (lf 12416508055) (lf 1144024264971305032) (lf 12416508055) (lf 12416508055)) (node (lf 1843297) (lf 1103512766159634536) (lf 1843297) (lf 1843297)) (node (lf 3440961) (lf 8191237178713918963774) (lf 3440961) (lf 3440961))) (node (node (lf 1269787) (lf 112160655441948) (lf 1269787) (lf 1269787)) (node (lf 106115691389105) (lf 1035953273654001760) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032807) (lf 828750302298767380) (lf 8121032807) (lf 8121032807)) (lf 85770966892568)) (node (node (lf 12819112095) (lf 105564659695680) (lf 12819112095) (lf 12819112095)) (node (lf 128107668906183) (lf 134704671146006) (lf 128107668906183) (lf 128107668906183)) (node (lf 2023655) (lf 118759605059606) (lf 2023655) (lf 2023655)) (lf 139649520558206))) (node (node (node (lf 7158066364012550996100) (lf 139647037456470) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 12482936890) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 136354476007624) (lf 1130511270421233712) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227927) (lf 891813892429758502) (lf 3227927) (lf 3227927))) (node (node (lf 270353) (lf 981894675969933336) (lf 270353) (lf 270353)) (node (lf 1414164371814629418) (lf 126457528238164) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821465) (lf 8559955859918876213260) (lf 17248821465) (lf 17248821465)) (lf 3375445)) (node (node (lf 120409073868947) (lf 8043645193033766928412) (lf 120409073868947) (lf 120409073868947)) (node (lf 9445602263833815416992) (lf 1130491476795719692) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 8523735119) (lf 972868788909555732) (lf 8523735119) (lf 8523735119)) (lf 9328820248)) (node (node (lf 53330676293657) (lf 139649520484438) (lf 53330676293657) (lf 53330676293657)) (node (lf 981896882577490058) (lf 138003206062106) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9187586568371679461560) (lf 972865490777276442) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 126452897726516))) (node (node (node (lf 1237127) (lf 139653278654590) (lf 1237127) (lf 1237127)) (node (lf 4228259887) (lf 8043681241621995257920) (lf 4228259887) (lf 4228259887)) (node (lf 9224362949183415074970) (lf 134705745166440) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 882806693846089776) (lf 3522845) (lf 3522845))) (node (node (lf 12013707411) (lf 136347495596056) (lf 12013707411) (lf 12013707411)) (node (lf 12685107357) (lf 14630469716) (lf 12685107357) (lf 12685107357)) (node (lf 1099005867797004452) (lf 7231844329804901122060) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3440993)) (node (node (lf 88521223397525) (lf 1035913683047972892) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907571876035) (lf 1130488178797658132) (lf 125907571876035) (lf 125907571876035)) (node (lf 679987) (lf 8560145015501272629268) (lf 679987) (lf 679987)) (lf 85765396856843)) (node (node (lf 1335331) (lf 102260353220660) (lf 1335331) (lf 1335331)) (node (lf 7449731143) (lf 138003206111264) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 828753601639006240) (lf 69826438225983) (lf 69826438225983)) (lf 981886982677020730))) (node (node (node (lf 1155085) (lf 10469212184) (lf 1155085) (lf 1155085)) (node (lf 12886352016) (lf 123158187999296) (lf 12886352016) (lf 12886352016)) (node (lf 69825364418639) (lf 134704671539270) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391797) (lf 909834889216999492) (lf 3391797) (lf 3391797))) (node (node (lf 10470203538) (lf 1867800) (lf 10470203538) (lf 10470203538)) (node (lf 12953575583) (lf 1867862) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 7305586274501646270484) (lf 128108608413863) (lf 128108608413863)) (lf 3408249)) (node (node (lf 8117414157133615939724) (lf 1117018062383415324) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12027736550504854511682) (lf 1103469879702585366) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1728691) (lf 972865490508840982) (lf 1728691) (lf 1728691)) (lf 1144000076319801372)) (node (node (lf 3557072931) (lf 15301509172) (lf 3557072931) (lf 3557072931)) (node (lf 13758963857) (lf 1103509463061299236) (lf 13758963857) (lf 13758963857)) (node (lf 17248821441) (lf 8560172043696106668064) (lf 17248821441) (lf 17248821441)) (lf 1008911878707740736)))) (node (node (node (node (lf 1204357) (lf 136348502523988) (lf 1204357) (lf 1204357)) (node (lf 860197) (lf 17046683700) (lf 860197) (lf 860197)) (node (lf 1531270608053633044) (lf 1130507971483648042) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195149) (lf 891813892295540772) (lf 3195149) (lf 3195149))) (node (node (lf 1302673) (lf 139646432870424) (lf 1302673) (lf 1302673)) (node (lf 12013854871) (lf 9371927884122838220872) (lf 12013854871) (lf 12013854871)) (node (lf 193520556818464) (lf 5903624713299868942348) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195205) (lf 972886384317087812) (lf 3195205) (lf 3195205))) (node (node (lf 50031738707987) (lf 10469408796) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115557171377) (lf 136354475212896) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032777) (lf 8191075026037589147668) (lf 8121032777) (lf 8121032777)) (lf 11542921227)) (node (node (lf 14966579355) (lf 12886310976) (lf 14966579355) (lf 14966579355)) (node (lf 15638143177) (lf 1130531059885998102) (lf 15638143177) (lf 15638143177)) (node (lf 25233924214) (lf 972885281718435862) (lf 25233924214) (lf 25233924214)) (lf 102263909990452))) (node (node (node (lf 565253) (lf 14630469643) (lf 565253) (lf 565253)) (node (lf 103915460059301) (lf 1144016568389910586) (lf 103915460059301) (lf 103915460059301)) (node (lf 1558297154224275482) (lf 138003206242352) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408153) (lf 1044936279760633894) (lf 3408153) (lf 3408153))) (node (node (lf 11879456909) (lf 13690912792) (lf 11879456909) (lf 11879456909)) (node (lf 105016045559979) (lf 1671254) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859683) (lf 6493929530858903093260) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 8043618171440365453450) (lf 900805693018800156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5033746499) (lf 1130500272888872972) (lf 5033746499) (lf 5033746499)) (node (lf 17047609574) (lf 7010555462912068419604) (lf 17047609574) (lf 17047609574)) (lf 119852807421963)) (node (node (lf 87046201075363972919787536) (lf 1117012565899018330) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758980237) (lf 1103472079396962336) (lf 13758980237) (lf 13758980237)) (node (lf 2056379) (lf 6494019610548032061466) (lf 2056379) (lf 2056379)) (lf 136347495333899))) (node (node (node (lf 598033) (lf 16644137080) (lf 598033) (lf 598033)) (node (lf 7449468971) (lf 112163071623232) (lf 7449468971) (lf 7449468971)) (node (lf 14832853149) (lf 1130512370872401982) (lf 14832853149) (lf 14832853149)) (node (lf 3277089) (lf 1044936280431722544) (lf 3277089) (lf 3277089))) (node (node (lf 14161207443) (lf 15301525528) (lf 14161207443) (lf 14161207443)) (node (lf 864795044787617948) (lf 1867860) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 61029942616135) (lf 828753600296828940) (lf 61029942616135) (lf 61029942616135)) (lf 3228003)) (node (node (lf 86322065875085) (lf 981870486714236956) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311429) (lf 1103473178103300116) (lf 125907840311429) (lf 125907840311429)) (node (lf 2007267) (lf 972886381095862292) (lf 2007267) (lf 2007267)) (lf 837755301926486044)) (node (node (lf 6644097059) (lf 981890277923356724) (lf 6644097059) (lf 6644097059)) (node (lf 1827023) (lf 1130534359092019232) (lf 1827023) (lf 1827023)) (node (lf 1720444884026638398) (lf 8191102054232423186464) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 12483387450))) (node (node (node (lf 1206980094371930122) (lf 105564659515416) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1466531) (lf 1144039662563606592) (lf 1466531) (lf 1466531)) (node (lf 140202833862875) (lf 1130531063107223622) (lf 140202833862875) (lf 140202833862875)) (node (lf 3359035) (lf 909835988728627270) (lf 3359035) (lf 3359035))) (node (node (lf 1237015) (lf 16643981336) (lf 1237015) (lf 1237015)) (node (lf 17114325179) (lf 17046683734) (lf 17114325179) (lf 17114325179)) (node (lf 135805726941383) (lf 6051225691885624573972) (lf 135805726941383) (lf 135805726941383)) (lf 3506553)) (node (node (lf 2214846491) (lf 139648446742556) (lf 2214846491) (lf 2214846491)) (node (lf 1035937878814244998) (lf 1103473178237517846) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2023543) (lf 828752501456273430) (lf 2023543) (lf 2023543)) (lf 102266124582923)) (node (node (lf 125355869642914) (lf 139646433132596) (lf 125355869642914) (lf 125355869642914)) (node (lf 1008919579920498832) (lf 134702523793446) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3219847) (lf 6494001601647080685604) (lf 3219847) (lf 3219847)) (lf 1144019866924613643)))) (node (node (node (node (lf 1335431) (lf 119855827861590) (lf 1335431) (lf 1335431)) (node (lf 10994520702000933650442) (lf 8043681238323460374586) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248672326) (lf 138003206193194) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3162383) (lf 8781695104366632828964) (lf 3162383) (lf 3162383))) (node (node (lf 1302663) (lf 105558888153112) (lf 1302663) (lf 1302663)) (node (lf 1107989974287270038) (lf 15302459464) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 15101321437) (lf 6493920523659648335884) (lf 15101321437) (lf 15101321437)) (node (lf 3227975) (lf 999917877820375110) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897410068490) (lf 8043618171436002656284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197695665) (lf 16644866168) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835899593) (lf 6493992585651732906004) (lf 136904835899593) (lf 136904835899593)) (lf 102258473893899)) (node (node (lf 8191210140627843104918) (lf 1671340) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1486230763019452426) (lf 1130494776270176282) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 136905775325369) (lf 1044953870872936470) (lf 136905775325369) (lf 136905775325369)) (lf 109960223064116))) (node (node (node (lf 4630683653) (lf 1144034160575987723) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 9150566947541339553850) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610379350227) (lf 1130534360165761072) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244315) (lf 972886382303821862) (lf 3244315) (lf 3244315))) (node (node (lf 1450129) (lf 126457528238104) (lf 1450129) (lf 1450129)) (node (lf 102816351084699) (lf 1117012568046501978) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 828747003226963980) (lf 15369789603) (lf 15369789603)) (lf 3359067)) (node (node (lf 18143888236557) (lf 109961632350236) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235326147) (lf 1130512367516958732) (lf 15235326147) (lf 15235326147)) (node (lf 139654017630414) (lf 855785094202769428) (lf 139654017630414) (lf 139654017630414)) (lf 126452897726488)) (node (node (lf 123705863938193) (lf 1144037462198173792) (lf 123705863938193) (lf 123705863938193)) (node (lf 14832738445) (lf 1130500274231050272) (lf 14832738445) (lf 14832738445)) (node (lf 2105589) (lf 882806692369694746) (lf 2105589) (lf 2105589)) (lf 864793387331960843))) (node (node (node (lf 106507) (lf 864776894657298456) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 981890277923536960) (lf 1450033) (lf 1450033)) (node (lf 1826911) (lf 1130531062570352702) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 972886382974910512) (lf 3260711) (lf 3260711))) (node (node (lf 1220629) (lf 125358956036120) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 17046683732) (lf 69823216705583) (lf 69823216705583)) (node (lf 108203214782563847118798886) (lf 7231916387398939181068) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375473)) (node (node (lf 88521223348365) (lf 8265123215508996046876) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 1103489670777962516) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2023651) (lf 1044953870738718740) (lf 2023651) (lf 2023651)) (lf 85770967351324)) (node (node (lf 15235063971) (lf 1035937872303685684) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 138001058660388) (lf 16040714443) (lf 16040714443)) (node (lf 9445881521099734106334) (lf 7305703374689027883040) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1144016569262653498))) (node (node (node (lf 112711552966797) (lf 119858310889496) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347856932) (lf 13691846728) (lf 169328347856932) (lf 169328347856932)) (node (lf 140202699612367) (lf 1130525565817438282) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522875) (lf 1044946176573243466) (lf 3522875) (lf 3522875))) (node (node (lf 1252047977422446610) (lf 900814493943660572) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1581121) (lf 1035953273251348570) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394278) (lf 7231817312605183361044) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3416479)) (node (node (lf 2080595991) (lf 119858310889524) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 134702523662358) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523800679) (lf 972868789043773462) (lf 8523800679) (lf 8523800679)) (lf 109962706608200)) (node (node (lf 125355869642884) (lf 139646433148980) (lf 125355869642884) (lf 125355869642884)) (node (lf 123158994157712) (lf 1103490771497566246) (lf 123158994157712) (lf 123158994157712)) (node (lf 3318163) (lf 8560036937906308562980) (lf 3318163) (lf 3318163)) (lf 1117002667811340360))))))
set_option maxRecDepth 524288 in
private def p27981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c42da85b316f217ec0bc818717763b046044f5f8b6e01740308063173e2fcc0ca8f9a8bf731445bc85f31f92094404886230bf618bc7e68f5f17753f360848fbf01f13f2e08481b09f9316d41e583cf1f8f300c7788c009f8b02447c480fe9f7f03040638fbe83cb09fc0f282b09f871c0c33b4fc1817a12c40e54fbf9eb22e7a7dec5b500da3bc41d683b7167d3eee0bc817f17353ee62b4855d1ebe0a8230bc6fd0c2d3ede02280809f6b1bf43324fb383820cba7d8c3e11f393ebe0bb813f012201cc30f86fb0c2919861e986609f5b0f2c1e78c6c8c031a8c04886010c513eae2fd8fa98c4602427d3c09106d6188c7d2c6eb0d3d3e8e0e782308cc3019c2da86609f4315a42ae82a09f3f0cdc20e836e9f3b16d42d9848c9f373cf401482309f3316d41e583cf18663bc46184f97866e3d9621983a283ff01a40ff4f519de231ca628cc511eee3d441458f6518293e5631780f89f2716d42d983d11d8230827bdc0c1018e3d645d04f658be60a2c2de85b90b6e16cc0318f931eca0cbc17e829902ea06740ca8f7a9ecb3e4c2f98c5105163ddc0c7829916722e040288f6502fe031c056825700c61e3405e80a5078a024431185fb0c5e03fc1eb83d5189a10746234f65974a3cf400b802903ea3d927c9c28b18513e460368f7f87a60292628c28b0be631440ba819d033206540c78f7e9f1f3e240484f379e6e02427c6c6eb0c5d3dfe03386e11efe30a27c4c62f0dd6188a7bfcf871ef72e0412880b117862e947bf8109018e3cde3128edf01f1314679b8f7b03b2019c37080510be616f42dc85b70b660bf4052832f05323d347c382091f122e946148f8d043231427c6c251078a13bc5c080c70162024462386230bf618bc07f841d07ae31327c5c41d15c93e265c0817f17493e1e030806317413e1602281f49f071bec3154f81883a03fa7bfcc4d07a202427bec28b1829190636d86409ef70a2c7b2cbdf1e8f084c61449c78a5a271a79bc5bd0b7216dc2d98097016a3d1a5f1cbe307022f9a370c5b703c208c22f9cf370be501060e88063077a0edc6358c8100820cd400845f38be62fc41068c108be717cc370823d187e3cdc7ad4f5382fe03e27a6c1511ec917de1078c3e8be72d1c3708f771ed22f5c055805f0b7a16ec7a9819d033206546468b99176a05bc09f8109018e3d342d980f90c5618b42f985f70ca218f40d9811b08ca25da7a9c6e11eee16dc2d98f5305f93de637e863c9eef16f47bac5b7048a09247b8c06b1ee13dce1248f7183b608c234dc6fb0d353dbe37e86209edb046c31e85f71ed718840484f69831e16dc2d9831305f93d9e32881b29e873d0c3284f658b6e16d47b1c06902692dae5b5813f00ce2d1a7b0c5690aba013c02882a09ebf16dc2d9818f06220bf27aec0c70122187c31086230be617dc2fd86510c7a18bc0d9811b08c203ea7adc20f18213d660ca8f3c9eaf18c436d865e9eab18ac37d860a9ea70c3c6294f518b6e3d3e035822c8cc30edc1d645ff8bfe19827a4c0b704d507fe2db85b51e9107de0fb801903fd3d360ba85b70b6a05dc0bc8bb517323d2e0348f4981a604e27a1c6fb0c3d2dae09d813d027e2dac5a38043010132462da83cd0792322663d8ef119011b8637085b90aba15546448c910b560a2c1088c1099131b8464485a718a53ac602881d904111b867a18eb11391181630286e09e8f0cbc17e4eb18a0e0b6475885b313953d1675785929e8727242898c909e83006c79fc02d03e93cf62db85b51e7701a409c4f3987c21232758c5791d613cde1458c529e2f028c17e41e59e2e19da0f1c1e303ca15c2781c2d308ba3c0a303c6070ded3cd60d384949e6715e42ea4f3185023cbe3778f2d8dfe19ba301c6f10c061a3c1814f2b88061052794c58306ca107a793c19d05f93c962c485730bda0a9c2d64f2383be00ba790c1af09291826304868a9e3f125420186cf1e3b1acc20a4f1b835e0c1278cc6b10dfe1b32338c671060a180c3474f178e0619b278ac64b0d671bcc35946bf8d7e1c0c3234f138b6616142f04f118d5e3c3e38186be8d731c0c35c4f0d8b6e0b0c162827b04553c2e37986709e1300a401584c49e0f117403d81bf02dd3c160f4822a9e0706f403d816e9e030b4c2e546df8e021c0c36f4eff8b263bf624883ff8de21bcc36743f587ea02641ff4efb8bca16aa77cc40308253bde00b802b06b53bd6777806b03b608aa779c2ed05853bc603683db06820ec2163c5b7059a0b1a777c5b7058d3bb604b809909093bae0cd84849dd316cc2f48ee785a2172a772c0990146071a771c05306e53b863508edf8db618c276ec09d014200ba0efc1dd03be15c276dc05307b60dca76cc5a7085d3b5e1f280a49dab03442084ed387ae06442424ed18b0e16ba767c02b01e5073623284968393073404b81c88b6315cc2d84ecd8ae616142d64ecb894e3b261eb83fc9d8f16cc2db8a4a9d8b02ec761c31d04dd12ce25984ad0b953afe252849f0b95121e036833b1d7d120e24380a309053b060c884a707ae122275fc3b307a60ea22b3c5670ab23af622e8ebb85aa172a75cc5670ab20b4c75bc45d0b953ad622c85ca88db11b421e83cb0ba10fae1f583f301493ace2bc85010a0a141c2958eb18b2a174c757c6ed1d5b1c0c3804eab8afa165a754c0db026510d623084070869) (q (ReplayFast.packedGroup 6 0x28c0ba8195032e0a9437080c900aa12e458688590a1e042c0848b4b1ffa2e4c5bd80cd04aa04dc172813b0d0e1b2431386590122118c0da450f83fe01a42da85b716e22f145e88bbd020e09545a982e5019a1a1c09b86c90276189c30d809107920f347e78bca897306540cb80a30b6612e45e28bd10b9e14ec5eb44b9832a04245e78ffc81931b8c28b8197032a05d45c88555054e0bfc0ff85b311f2224c47b867701923ff45c985cf1fc62e62064c0af0b6623e42bc85b7113209cc37180690b6a1d04060800d0016032406181371fee04ec33a81b10d2a195437c86e90dd616542a886d70a1e12e23a0c0af0b6a23842db85b311f21b8c03480f90c561bec3288bb3036e04ec2328137019a40545b246778b6623e45e28bd10b9e3f8c5eb45179722155415382ff0dc607fc03485b50ad215742d985b7026a3cf409d80c1019a19dc47c88990e82224c47b8273175e2ecc5a98bd501f218c428b86db011202c43348bbf061e403c1528bb903de1b841108bbc97ab061c0c28f3305621c14337c6ff0cf1145e01982730c5618c437d86db0c1619a402d85170b2a1bbc37f866f0cf209fc15882b503de0b7c1104bb3815e05e40d880f91f1a19525d7cb910aaa1b8c33b88930e8216dc44c85b311f207fc2de85b916e202bc5d78b7d0656084c16c81e4975f1b8c0ff8b7100d216d42db813502760bfc2b4855d061e403c1528ffd16ea05ec16f81ef0dc206c45bd90050cad19de2de80690b6a16dc09a85bb1e7a03340b9806f03fe19da2aacb910dc607fc03485bd0b7616d42b4855d0b7216dc197829f1fb2065409a900f02e601bc2aa86779fca2d2c0858b708aab15a42ae86e303fe0a7c7b082a11eb200a410485b70aaa0b642d985b911f222644498273056219dc38186ed175e23dc2d5851911dd2ebe2ca821717bd2e4637181ff0ad215742d985b717220a7c5cbc19505f92e463718b91203622a45cb83030426408c4494b978b6e22642d988f90d1a1a4c37f86950cf21c2c158854b200617525c8c1ff00d216f42da85690aba16dc57b8b91021604245a58ffb16fa3f9c06682a50272025c37082672056091a5c8c1ff00d216d42db8bbf16e2041c5a980cd02722cb604b826e95ef2e4410c8af720662f5257bc10920662e5a371c5bd0b721b8c5d18af71736083c5d28b9f05160a3c5d3832b16da042480d4af78dc62e8c5d28fd504322ecc2d985b7175e169c5968a3515ea2bdc4fe8b9d8b2a2d3e1398f30965b1b8c5d1821917662e945d785a7041e2e7c1478b6d0b6a16cc5968483085a2ec41c7841d17552cb63718ba3174a3f545a78213173a08645d985a7055201240e080f48dc72cb47f88b2d1faa15a42ae85b30b6e1b8c5b6829f054e0c745cd810911f2226447b889304e60a0433a86950df24072371cb2d1faa2d3c06585bd0b7615a42ae9031053a2e7c18e820d173a0124075816f016e1b8a596cbaf165a40bc81885690aba0a745cf8211176640ce2d382a8a0630a3c5d2502f965a40bc5b68109203e2e6a596d0310b6a16cc2db8f6917360bf459680af02ea06640ce8b6d1762042402d860b0df618ac35280fd01f21074002800d17563bc45d683c9074611ac47c50318b6616dc02c902f05fa06748018bb0a05f2e9c80dc5b30b6e406a816c05307aa0ce41b9502b809203c2814c66b0d92186a596c031006a2cb4813cb9d204b02dc11e8266a03f02ec13750058db619a41104fb780ce02dc11e8fb69fab3f545d246f18de21a3a7ead01f1faa16cc2db89d3142e276444982dd020e40145d3501f974a407c7ea82a92046041c5b68baf051e169c5cf82111765408e2d985b711f22264454902185ba079280fcfd50b6616dc5d2820d173e0a2c1478ba716da041c80dc8f911320b744544fd5974a0a9c06f85b30b6e406c47c88990e82224c47b8fd50dfe1bbc80ec5130b293f56139866f0cf209fc15882b503de083416f82e104422e7c333828f0dd62db43178fd4a037041c0858b6d17360a3c18e9019973e083c5d15017a02a224c4f980e3122d405680a80e101ca254280ac8cd01ce21ba809c48f090517f633580110d9217f25e7c1ff0b66404a371c23d04d5198e371866297232e440848bcea027028c0cb8b930b9e404629d8b988c0f181c35a4925924a039c51745958af21652807c0690b6a16dc09c81350b7a16ec0148017019a07d411e8172a01b17ec5fa500b8e0a402637f86c0a00f16d4502846b13f940161468b6ca00716d42d988f911c211ac46c500184c60c0a378c6f30de13ffe31380909ffb2e9c0ff8b829eef3da47bb4ffb96da3f645a54ff98d7a1b4c38446b18dfe1ac27fbc27305013fd61188c169fe715a42ae82a49fe30c3c5d246098606182433b4fef8b02119c2ea4fed84e609fa7f5cc59079631827f4c0690b6e08b20ffc19303fd3f9e03485b50b6e03340ab81369fcb04240838b531e9a2ca27f1c5b31fc30f6429d4fdf8e061c047994fdd87b202927bdcc2118363dec7c0c1871f013f1e1e683c91f8d3f6e2d9853a9fb303347ac4fd79fae3f64594813d16593f660a1813f169d3f5e5a98b9b02822cba0f2c27303c93eee7dd8b6d02ee2dc27eac0f9018e030c5a74f6f844202447b786649fa7018c1104fd18b6a30747788c1a9f9f3ef401880729f9b19547cdc6eb0c1d17ee1468c511ebe) (ReplayFast.packedGroup 6 0x1c40cc85650aba0d8c2828f5f1f2e300a7b7c33707453d7e1e8817500c2024430f86fb0c2a13747af8741045e083479e8b309ebf16d42d98c17183a173c2198b089e8f028c04d85b50b6e0e6c1d8802d06620cec1188c1917e63d1c7e84b5587a22d4c0ba80610122189436d86850c421bf4332807103322d527a3c4dd1fcd2d56030817517362fec5aa82209737173c5bcc2ad05cd2d2e2da85b716962f125a9c071031a06645f190070b6a16dc05780b101522e6c5e28bd1177e2cbc3a08661177a2d2e5e582ad086628f2038c071013616dc5bc8b4b16f608c40ed820d16e92d2e03880a30b6640440388b7904a62f8c5c98f4716a6401c5b6806102ea16d42d98b4b171a10cc58685cf17063ee45b880af1edd2d2e5a9900716da01840ba80a3013616d477883b1171600ac00d8331067613745c3803707020dac34e869f0dfa1bac2fa86230022024406280af01522d2c5b88b2b02be03b25f1c5690aba06740cd82a496a7026c2db81cf03a608c45bd45fb8b6a0f2c1e78f7680e33fcc07b80710bf63ee404b820f17862d4c5df4ba5832206745e246e78dfe1b9c2a846d78962197e1c583fc8bf701c407b85690aba2eec7dc82a480e317ec0388ff30cbe06746048fc71f7e3d7c8038b9f021202bc0ba80a30b66118c5d98631027e1b6c59986250e8202445f982570dad17ee7f980710cbe03dc05185b317ea3e8429d85fa96730ce41ad4663809203aa32fd007041e197c5d18ba5061e2f8a32fc175041e04240578061018e118c5d98631027604fc36d8be30c4a197c1068663061e2ce47db8bde9fe703dc7f9501381463f6a7fac0c700c218fc08c4b55813616dc0e781d31fe91ba607b9007033e16d42d984830942316a31fc5b50b6618f437e86530c57404c0d9407185fe0424057900702ea18fc5f18b9f00c2118c31586310df61b6c30a86250dd2024480a8bd9006a084c5fa8bf916aa01c45995015a00e2e7c03080af04c22fd47db8b331e7b00c40384be3a00e025c1078be304de2e8a5f1c175041e0424057806108c618c436d86250cbe2cb4106866280e304fc0384bdb984a08bc5f8466382ea028c2d98bdd03a6094c04882051f32135429f8c3e8c7f0bfc0d090070b7a16ec0b79015203601842de85bb0342401c0b7810902ea406c231820d041e18bc375863f018e04ec5f1811b023210cc5ed8bdd187208740ce866297b71d048128bed17b6067479e8be0a037401c107820d20452f8e09d8109015e401c0ba85b50b662f8c36d86310cae118c07e81b3175a123c7788483175610745d84be383420424057861120362f8a811d0271745406e2de85bb0342401c0b78661006a2fa4107901a97c716f42dd900702de05b402d820f041a2f8c5f4901ba04a30ca5f1c0430146026c2da8ef1075a0ec41dc8be300fe3cfa80ac5bd0b760684803816f0276042407b8175173e018406384630c5e1bac31f811b202a198460150158ad215742198c09033a0a92807c255049630aa803c10f0191401605185b3078e0f2c6398c8d200713ec29f4ffd806e0e1402d4fc78b6a3f1a7fdc25d18493fc620e8a3698ef13ec7ea8be7042e31da7f3c38106d53f9626a82089fb30bfc1374fd5814616cc274853e9f9f0f446484f7797963bc45e44f598db61a127a6cbbd045e2ee27a1c0911e8606da7a3c5b507920f345c68ef117153cf6063817f00c60ab408c84631f1a18fa335c6c90cd53cc62b4855d021604245ae8b810196013c081819905392f762db8bdd1ee2304a797c0cb17a92f3e5e78bb4845f076c1174bd5809e066c0814bcf855a3092321c18100c2190a5b2c04f01962d9234cc6eb0d312ebe0ed82449723013c5b2c18d02051a8e34486a296ab02dc3a08bf304aa2fec5a9c30f04dd1d0603385b7046a08b2374c5b30dd11c0606580f08dd30f147e486d78a763042321c2e302321a1c36486428d8316547978fec8cf3011411c81db03e919de18e82a88cc7304c1568c2a8cb301ac37046098de20c222aac13b027e3edc59c422f8b6e01ac119822e8a2f0a2c195450f855a046225cc0a900e2016c236cf9b0c31118e06380f888170ab410f4409880e118421b42e588c22c4a0ffc53b187d04d6031821e81931b8c09a81ff0191086e10d86630de907fe0ff80690b7a15a42ae818b1e9a3ddc172829e83df3cf409cc0cd02e504d637181ff03de04e45ba80c900d216d42db818b026a053c5aa8107110904e6371813903ea07fc2b4855d005207647ac82a4827301a42de85bb0b6a16dc00b8049008a04dc09c818b02e50b9615286e11d8a09120f7c6e300d216cc0f681ef0192062c79e8f4d005211b44e541ef83de0322170c2dd060507be371806903da062c7a68f3d005211b42da85b7042e0b942ca86ed0e061c0437786ff0d8219e42bc8035130a26d43c5898d03de09cc15882b505c20b7c110840900aa2212172c21303da1b8c0ff80690b6616dc06481a103163cf47a680290816118c23689cb131a272417282a7132d11b62de85b70462091a231c5b30b6e285c50a89d3200e0a9c4ec830905ba1a3434986ff0d2a19e438582b10a961752205c5690aba0a7c7b48f4685cb0b7417244098cce199437586fd0bf21884048846d0812102c00842e584e6079415882130c11032637181ff00d216d42b4855d0b6616dc5c882ff0a2e))) (q (q (ReplayFast.packedGroup 6 0x3ddc7cb8fa100e2028c04f809b0b6a2e4c2198b8d076216ec19d8b869f2f0e6c7d09013200e01c432c8f8702ea03dc0cc8f51182e318412b80910c421bf43538c551f2e316262ad00700e219647c38fa102ea0e6c8098c61182e095c04880a3013e026c2da83b10b760cec62a4111873616d408a81111f5a06840c6818f17463ebe7c58b829f5b2bdc0ce901315ee17cc0cc80710cb216d45f08f6584ae2dec7c58c2097c32bdc0cc807105163e8480386591f0e05d404886230dd618bc5e18b8108c610746264af782760e6c7d0901303fe401c03886591f0e05d460b8c61178a095c09f8091167618847db86fd17c2199457b4c6ba00e01c432c8f870445002e005811898cf0ab45eec11f0017002c10f4b7596f62dd45d8c1d1043d118e08480fa8737401c03886591f0e3e840ba9013075a024431286db0d8e188c375862f0c421bf4353839b01922ec46128c1d066e118c5de8b6d1eca30825d8d01301920ab480380710cb23e1c7d08175075a024431286db0d0a07fc04b8659075a3f641714ba9812e09aa51bc5b50b6616dc5208a37086610745c64b6da00e01c432c8ba102ea066c59ecf7716f5118e0ba818d03222dec610841d0b9e10cc23943ad84aa3fea1cdcfa12026401c03886591f0e05d4051809f013616d41cd83ad07620ecc3308463184a306412e85bb0121118e00d802b005a3e84809900700e219647c38175013e095404884630b7631ac5d48b3d0b9e0ab40188b6d1f5e06345e34b6d8b6616dc7f88b868b77188c375869f066200b41c08fe506d5118e80380710cb23e1c7d0817504aa024431186eb0d3e027c23181911fca2f72231d00700e219647c38fa102ea0954048861f0df618542de85bb02de118c5e38b2f006e01cc0768fd688c709547d0900700e219647c3846303362ec46338fad1689118e12a8fa1200e01c432c8f8708c62e1c5958b6d1f5b00dc7d74463a00e01c432c8f871f4205d412a80910c461bac317861f0df6182c0848463175200dc1c0805a9f43404c1b180710cb2401c0ba83cf079a3d7c5da8c250be632343308c610322066c5a382ad17ae2e6409f8f9382123fd25d1cba518ba063c5e84b7d85163132110c28b170107fe038900702ea028c2d98221174607fc615818f033206746288bbf16fa30e429f8fd518a6042406384d5187a30c41c183cd083a03ec648cee106d907fe11080a30b6632447cc81fe992301c432c8221182609548038ba3055a29ae7c3817514d5314e2d99002979f0954156800f04492e6e12a8b9a8dc710742e78a368443028c2d9853b044117ee1e585fa8d07024431286db0d0a0b8a110c0710cb231445f18683200e3e1c0ba80a3013616d411086e3176a2f5c5e7818d03222e6464680c71922024431086230dfa1bac31e869f023e10cc6408ef1076231ec198833b083a0da41c08c6a8dc7401c038868318a219645f186e304412f76051809b0b6a31fc77883b118e60cc419d8bdc8bf716d42fd83d118a52e9e04886250db61a1417346e39f0e05d42da85b30dc62e9c5de8f93031a06445bd8c21018e3f142e7841d161a10cc7e84ba782ea16d41568ec70b9e2e9c11186650dfa188404885fb18a70f3c0c88f4698833bc463f4ba7879629ae04886210dfa199411142218cb23e1c0ba8ba5178a2e9c60b8c5d031a29ac5c18091018e188437e86650d4e310421983a3001e0882620c17514d616d462c8ef118ae10747e24af780e2196460b90071f0e0744110468384c601c405185b30a7631442dc85bd03420cac32c8be318822bdc0388659200e2f3c5da817518a60a3c1718b990d0604240638f958dd63e5257bd00700e219647c381751f42024431286db0d0a187c37d8651034216d417186e314d20ab408a8c1503620a3c57b4c41a00e01c432c8f8702ea2e9c6308fa1188202427d0c5b30a5e29f25d9c109176531063118c410dd62e0c3178f778212118a7afcfad18f60f1c6404f5198ba066c5c14f4d8c3e024279ec66118b1261e18082ad130d31061478c4097c7403c1278c1680e3028c2d9853b00e129ae2da83c9079a31647788c5680e301c40cc8a6b16a72d4c12d825d17f52d4e608825918c129ae5a9807103322f8c04d85b714d630446308c8d1e7a309411881db041a2fc279ed007176a01840ba8c910122188437e866517770ab40e9821e94d72d4c038819917c6401c2da8a6b181231745d88bbb18420ab479e83cb079e3d1e7a88c7e9e7b2eec61081d3200e2ec403081750122188437e866504492f767f38c669777026c2db823116ab076c1068bec94d72d4c038818d033205d42de85b50b6616e41e88f3d06562d547a680610122188c375869f1e8e2f745dd8bfb18062fd42e78a6a97bb083c1068bdc94d70c042198a6a9e9b401c80c4b559e7a401c5aa90189e7b0324038818d16aa3cf45dd820d1e993cf61e88b5302ea018404886230dd61a7c5aa8f470c4a1b6c363861f0df61854038818d0332401c7af8f771f72173c7d08433183a1d0479e8b409f73018460b87411e7a2cea7d0c071031a05d4051809708e2123c7d08c1b0cbe307a7d0d0070b7a16ec2da85b30e8208bc0b78965027e2cc61068b309eef16f42dd85b50b662fec6018bf30b9e10cc3a0816f166604fc4b24f5f87a22d4c0ba80610122188c375869f16aa3d1c31086fd0d4e) (ReplayFast.packedGroup 6 0x31cc64280a30bf3025c36b43a189620ff2088c1130322063c0c680710cb216d42db90130222089411185b51f5e3172112c5b50b66305c5bd8c21184a10742e78ae88223404c0898191031a063c00580a9016201c432c8221044a0e7415685f9074210cc0888c388bf3118c2fc85fd8cc22d122fcc5b30b6e1b8a231c661168d0e866408c7f0b9e28da088c0710cb2002c0548113032208840c7839d055a063411280c70112401c7c3833708662d140888bed1f6e06e4812439d98ba2cec2198f3c844b01043308b2a8443308459a843303ff198460e4113801602bc038811305162f0a089c00b015e02a45978661179601c432c8bbd0b6e2f1408982ad066a2f1c1de8a268227002c05780a9165e19840388659177a02c45df8089200e3e1c5e28b4b055a2f440cd8b71018e04445dc81d9047a3e12088c03503a217f4112400b8192044480380710cb23e1c0ba80a30016044c0c6818f0322118c53580910c421bf431e86650d4e07fc62985b503fe3bc4110860f018e047c15683a0844316d42d98c171842309410fc5cf161907fe5c58c1b18ae031c156811e8227002c088900700e219647c38175014616d42db8221033a066c231901303fe044c778821f073a18f437e86210c5202421cec11b023a031c1568b82843f028c0388111033a118c80386591f0e05d459f821f012107fe8098221033a002c08880a30b6a16dc1ce81ff0bf23bc4314c2231fd517e65e48f5f027e3ef20ffc39d014601c40888221033a118c0cd800b03fe401c32c8f8702ea16d404886210dfa18f433286a70bf23bc430780c7023e0ab4374460f97062e342fdcbcf074517e662b82ad16790e7680980a300e20444110819d08c6066c32c8b3f15ed088603886590442404c051811108c617cc12b8f7c8443404c038811114d6002c80386591f0e05d40488221051606641ce8bc30b6a3bc480380710cb23e1c0ba80910c421bf4353861f0df6182c0058b81021217e41d18c488bf3028c04f833100060dcc1be805a873b044462342218c4a1b6c36386210dfa1a9c31e8f8702ea16d4110811d023600341ce82ad18ae3bc41d18c58873b188437e86a7073a3f42110c1750b6a0884287c50f18ae3bc41d0c3a118b1143e2da85b704470ab451e42218b6a16cc60b8bbd184230942e78471034e238a0cfc6290121002e088900700e219647c381750146002c0c781910442118c08b8a6b0122188437e8665011f0ab41114041972610cc5c6400b822201c40ba80a30b6a067c0ce819b0082118c005850f02263bc46298feb055a17e47c9808e8bf32e641e58b8c8227066c0ce8111200e01c432c8f8702ea2f245c58113021218fa287c6591836314c59f446388c6095412b8c5718a63182231c659182e306c62983ac801701040cf900700e219647c381750122188437e863d0cca087c005819f0082087c30f86fb0ca2067422f81750b6a16cc156862b1789087e31186eb0c5e01c432c8b6d1779044e5c58c1b18ae031c2874041833e066c23190130082023e2fd8bd6808301c432c8111167e023c0898115027607fc8038f870146025c04f813f00820f2c7de8b8d168231b40848fb717d200d40e8821f0cce1bac2fc860f0022016c198837d06e5010609f808f022604542db8b6b168e08f4513822317e2010433386eb0bf12cfe7e883cb1849118e0cf819d00e219642318b3f0c630eb43184b3f833e066c08a811103fe401c03886591f0e05d42da80910c42188c37e86eb0cca1a9c3178af7167a3bc459f8ba517962f3c1cf4b3f822a04ec0cd81ff200e01c432c8f8702ea04fc7bb8b2b1f6e2dd259ec13b179204fc59f8fb717622f9a57bd00700e219647c381750122188c375862f167a2ef2231c13b022207fc03880a30b6614fc6298bc9027e2cfc7db8c76833f044480380710cb23e1c0ba811714d6118c0cf8af70be6095c04886230dd618bc5c38b931eee2f425c3cb8700e219640888117200e118c0cf8af70be6095c5358f8702ea16d42198be11de22f2c5d18b8c97c3044480380710cb23e1c0ba8bc917162e8e0848f5c970f045480380710cb23e1c0888a6b02ea045c231819f15ee17cc12b80910c421bf43328c6a95ef01c4803819f051604440518c53188d118e038811108c629ae05185b51fb63f3c63990051881118e03886590222045c0cc822104aa0ab48038a6a873716d464442218b6a315c62e8ef10866316208bcfd108663082088c0c90b6a16dc08b8111147a045c0888f97073605d41108463033a2e947c98b8288c7045c7cb8fa12026401c03886591f0e05d40cf85f315ee024412b8463018e2dea57bc117170d088608b8f971f42404c0898af7033a118c5f041179f2e0e6c2da81a1031e2e8c62a8b83083a31642198ae4822304447cb839b1f42404c80380710cb23e1c0ba8117044202447d685b5033e3d942f942219f2e0e6c80380710cb23e1c0ba86210dfa18f408d80c704422e0a08bc1111f2e0e6c7d09013200e01c432c8f8702ea045c7a8809108c63eb60ce8631982e095c630446380e2196480381750146026c2da819f0be6095c5de8b7b184210742198463183a18c41d886db06620cec3508369070230627a8c39b02ea16d42d9861f0df619445c3845f033a2e94315cf51021218aa5c3c6230dd618bc7cb8071200e05d40cf828b1786)) (q (ReplayFast.packedGroup 6 0x16dc00585b305fa0c3c5fc800b0b6608bc2db82fd061e0bfc7b4806104b6024430f820d0df62f0c5ef86511e6215540d8422f845e02fc020800b0cba3f6c34f8c5700a602942da88388d3f183c5fd86858b6a15942ae83630d3d19761178bfb008216d42b2855d07aa0f6436b8c56845f010400585b50b6608bc1e2848d0cb912262da83c50b66002c24484a118e119762da839b1f9e32341e783cb18821ba21cdc3c51fb508be1d68041001616d42d9822f1fb60e6c6048c110b9e02fc41e884101490e6e1178fdb16a601042da85b70cba0d8c1cd822300a6002c3428c21113702fc3a0468580a6010400585b50b66173c42085fb817e02921cdc18100c2024431086fd0d4e199402083730bf60e6a32ec0410b6a15942ae85050dd21a1444d422f87b22d4c32e83d5045d19760c080610122189436d86c7008216d42b2855d0b660d8c282865d18123044239c5cf08e62c241b284d7180e2a5c1cb8c0c8cbb060403080910c461bac32e809d008216d42d985b71136137451d8b09055a173c6108fa30409226e02085b50b6e088c1b947df8dfa1a9a3a0c06b01491ba62da85b318e6087c63d44738b9e11ca117c0410b6a16cc2db8c73180231ec2e78a41055a306c106822f17cd1b765fd86850c1d1b5e307869f8a0a1a1626e8b068ccf3f6c307463f81223e2407d462b8122187c31186fb0dd6182c34f805b00060da2313c5b50b663b045e245fd821e05dc7dd8299178917e62da85b31d810ec603683b08b7701440524533813209aa231c00b1f3901061d68040875f002c2da85b31e7230020e7c06b0c421bf42fa80610b6e08c400c8029039e076c5ec8035002203140788b58875b002c2da85b307ae12321cec3d7094212221b9cc2500d61b84608820d17b5023e1f2848c80833f8c020808f06e601c462e8117822e0eb2038c39d00c20604038439d815217f2038cc8d04ae16d47788c73079e024430f86fb0c2a198403843738082023c610806d06e5023e020808f015e02c45e88c391d8a3132047c04118fe023c62e839d075b2df4604439d8082045e1ce800b0b6616dc36b82fc811f3f8c0208c8d079601840c0825d0122188437e8665022e19640478c20822f3f8c0208c8d079601840c0825d0122188437e86651812045c5dd8c20822f01046048fe3191a0f2c030818104ba024408b839d841e30e208bc61f0df6185402080610e8201c63718b4480833f8c0058041022e0ebc03883ad01520e741108c50875b045c7f18041075e01c430782571f9e060c03080910c3e1bec30a83ad18a21b8c1ce40718306018415685330152118c2e780708a6714cc2e78ec68a673f3c12a80910c3e1bec30a86e308c50ebe020800b075e08842dd43af822e3f8c1d7860f04ae16d40208ef11f9e060c03080910c461bac1d6862b0bf23f3c03081830c1e095c04886270d921b7431f84dd0a6518fe5fd8629a01a2fe22fcc06d0b6a121c1e983b1066214b431f43ad875a0102110c06d0b6a08821d7cfe30082045c2d985b7055a0ebc2e78a4a875f0ebc1d6c5b500da002c110c3d3017e17e41d841179fc6002c2d985b7075a088432c8117182e0bf4628829905fe3da45bd8bbd018e10745d981151469088611080410b6a01b42db8231005a0f4c1d8460f8be63182110c3ad0b6a01047788fe31f9e060c0308c2517e6305c12d82211f5618bc7bd8b7b051a30522fbc0910c3e1bec30a80748b77198433343af8bee30421d6c04100da3f8c7e7818300c216d411083af00a2196408b83ad0122121c1e98c190b760ec2110c06d001616dc05380a9044208c400f8f7e875f3f8c16c8b530b6a01040368fcf030601842d985b70122187c37d86150c1e173c314822d046200b40ed83af0d0a045452546e3806201d2342c0910c3e1bec30a85b300ee1a1403f89768d0b2cc459946298b9e3f8c2ae85b500823bc42b285050b66045c5f984dd1645183e03680610b6a16dc6128231005a076c1d78bf1076e00d403a8b4680e316cc2db8055113501067f1843319023f3c0c18061001601c460e82570dc6183c62c86290122188c31286eb0db618bc3428041130d18a605780b10c522f2a307cc1d0b6616dc15685cf0fbe1f6c05280bf0c1d1b8e7f18433190201c460e82571f9e060c03080990dc6024405780b1179630cc137831d18911b8e7f1843300e230740c1800b0b6616dc31186eb0c5e1b8c62c82fd0dd2010460146e38c4a1b6c34286e2944f02641374071886601c2371c6e31901010662882991ed201047bb8bca930f002c2d985b718061b8c62c86e905f901c62db80708dd3083c624830f18651b8e0c18b9a8daf0c3c62643738b6e0dca333c0b101522cda31fc69f06d60e045fe820f185d18ae600820f186118a67b48c328c1f30cc60e82d90b7a16e42db80bd01722f2c1958245130d17e601080a486e71b841188b551811044e2db806b046200b42da83df0761044605a80a480e301ac37082311806076c1068be88017032400585b50b6e28f40388113031e0ab462d8113031e028c0888071055a17e462b4071814601c40888fdb0016044c0c8818f0cb2027c2da85b3182e306c6108c250b9e307c1c58a9706e60de419c84ef18320e14611400b801602a405181111f7a183c63e81110226028c00580a91f7a183c2fc8c6c8c1f044408981910866) (ReplayFast.packedGroup 6 0x3e0c30f46c79f2a186235ec4cb03ed1aee32b8304867f0cfc19e85708d6b179476646ad8c761242353c0bd07ed1a9606581028d3f0e3c1bc46978212187a151c0430e010a6e14d856305451a560328f6c8d27006c76745f780be17da205c06308151a260328f6e8d0f0f247cf44b980be12e2112c1790449045e02981168d0b017c371467f809207d233ac5b71de50466030811880eb017c03a411b80c2046a08fc061023d0e7e032839e823b018408e407380be01ca03bc05f00ed0e8e03283a28ccf1bcc36c46658de61aea324c6ff0c91198637d8f4c8cbb1bec35246578d2a1a4a327c6950cfd193634a86748c7b1a5432746398d2a18e231dc6d30da118be36986bc8c531b4c35a46278da619322a8c7030aa1189636d86c68c471b6c32b40118dfa00422fac6fd0d2d15463728550802317d40084621855a060412a82e28c3f031c7a9460f80d63c122fec5731df517e62b98ed08be702f476543a980da0ea2042c0670109133e2ba84ce875701b41d5420980a20822118c06b046108a60358228845701ac11545e18b661782161c5b70585177e2d985de8bc716cc2f145a98ae616a2225c5b5089511362da844c889f16d422744498b6a11221bac05306e9020e03380828103019c0404103809e040a266c5750999134e2ba84d289a315d426845ab8ae616aa2d7c5730b5d16b62b985ac859316dc16442c58b6e0b12160c5b7058116f60348ea8826701a4099413180d204c209bc069026d11462da845086ef014c1bb437980a60de22aac3411db5143e2f385ca82d70ef41fc416982d617240b44489894e3b4a239c4b1039111a62358469174d118e0af804301e90ebe0c884a3038d0eb625181c886f7014c1bd439d89460e6e0c8848a86e73b94245432d8d921a1a192c32d0b860c9214cc467134d08be34486ac845b1bec31d42258186041407c4223816e09ba110c18d0149087e0ec81fa839f01ac2de85b71ee608b2048c6250121045e05f83d50149032605f805587ae0292005c00b0191010634d860a8017010400585b500aa2382038cf790d39002e08b80710016073c2f98c510442083c7e4400b808216d42db800b044601c40e78fcf0b6a3fac3078c5d1de20f3c244400b80e2045c00581cf1f9e088411283cf0796087c2da8f46844b309403586e11eb508867cc8c3e839f0e6c038c11700e2073c7f18c510bf9073e0388117008201842da8221039e19645f180910c421bf435382250a1e08840308071022e073c32c8be30122188437e86a70c3e1bec30a8041045e3dbc62c86610dc62cea117c225044201840388117039e19645f180910c421bf4332863d0082319a112c22f00e2073c32c8041184a305411286e918360a642a28c22853301441c684ef06f1089614c81cf045e010400586590b6a16cc147848d04490a660e7865904420184038811717c6024431086fd0d4e01041e98f6f183908be110806100e2045c0e7865917c6024431086fd0cca18f42d98299045e0f6429f84e90432317a14cc6590b660f6429f84e90432308a0e7c0710532073c7f18041073a30441d788391811073e03881cf06e601042da85b71479073e2ae8fe30aca0d8c28280410b6a1b740208fe30aba15941b18505044201845a980910c4a1b6c36385b50b660e746088bf3039e118c2398c08839f0f4c0e7833718050e761078070844306040bb86270aa901c608b80410b6a01c41108c5117ea0e746188211187a0e3454a805911c10e766288bf50d0a30fa110c07105b214ac1ec866680e3045c7f1807118620f546158c3f0082118c41c8c3880e3045c615818100c23f8c61f825d0122188437e86a70082002c2da85b3075a1964609822100e20e7461b43ad875a17e22fec20f0c5108be156822e8bf30d8c2ae85650a0a16d42d98c2b17ea30fc61c85cf09ba2c221b9c2ad0533083c5fd422f808201845ee422198560dcc61f41178082002c2da822f00a2045c1e2865c843f3ec42444117845e045c0c085fd1ed217e42aa4117845e19640288041001616d408b869f1ed20a6432e8061043e088412b80910c461bac31783d510811a7e08b822f0cb20144020800b0d3e1ba61eb821f04421ba41b98a348dd30f5462b43738b6a16cc2db82ad0b9e2902110c3d907aa31ea10fc3d51835045e020800b0b6a16cc10f86e91fb617cc1108373091a045a374c21f00820f642f9822106e60f5c08b4221843e08bc00582990cb201040308b7b0442095c5c6863181223dbc3ef862086e716d47c5421f845e1964020806100160dcc7ed86310122188437e86a70dd2261c11783731fb60144020800b0b6a16dc10f82ad0f9e17ea1b9c22f0cb201841b983d90c62024451b83d718b928de31086fd0d4e0f64117865907ae01c21b9c22f0cb20104030800b07b218c404886210dfa1a9c1b986e984421ba21b9c0410b6a16dc111821f808216d42d9821f06e528d62da85b7044630824c3c6210dfa1a9c1178659001616d42d9848d00e301040308c2100e23dbc63f484197163ddc5e448398b6a16cc10f46e99ede316236bc04b01d915560c0818318b908be005822f0aaa0f147ed85f31f9e0f2c1108f5f1f6231fa2aac22f008215542db800b0b660bf41878f610d3f16d432ec0bf107202922aac22f001616cc2db82fd061e3da42aa8177178515561ec822f0be6)))) (q (q (q (ReplayFast.packedGroup 6 0x140e28182a70e45140e028804f0a060b6416e82a504ea1c72281c05300a2098c181868b1d5a17542eb857f0a56140c39f47a385aa2f72249c4931ed11e567bb835c89273e242d3839109251dce04a826e8ebf084410c8dcc892717942c28573054e124a39cc2cb065512663af8ee68927007400980f1013e02540e58f8f0fde3e2c24c84931f2e1f8a24cc7c50f2a039438e4493803a004c0788f8b09261e8c40784990d9a1b5479686571fda084c18444938ee61ce438c8f9909251dce2d980a1013e1d7c07287ad09261b5432b830505b21dcc2f182d5090a3e7622b85ca9f17014468c82111a111fbe00e801301e202540288f8b1f3a1fbc3d6873901ca09bc1318f9f9a7a08446944f9d9f2e06bc38c871d09223e663668f2d1fda07b4269873c9f2f1fa439187990f7a3e560728f651f2731647fb4f8f80a2013c17b827505493e2e395880f035e1f8a7c4c5850bfa0e5c2134f8780a6013c6c681091bc93e1639f872706ca1cc27bec0511c46084c6fc4f7b841e08347024f7780a601447b9c4bb0a01385e029820d1c2d3dbe029820f1ca13db6009801f03f53da6050809507f93d9e028804f05e20a6a7b2c0e51e5531362e38c4c968b05ec5a24f61846208ac7afc2751ebb0b341614f5b8326040a7a9c45702e51a6634c86a89dbb3b741ba4f5187c60dd26f1c4ef1d6137666f1820f1bb13d36051809903953d1e2c685e09e7b111479d4f39859e3ada798c433023d3c161a485709df7094c1024ef38d661a3a5efc2d502de2d040668f3a93df0f7c1a483aa92270b2c5ef488f911e244c43580e51299244e07080e71191223e447891301c627ba773c70f0e56039c38c475f9dc21d34072875e9dc3038c07087a29db70144104802501493b4e35f81489da316dc16585ca9d9f162c2ef4c5d8bde3b9a2a5c5890a4a16a22a4c5490a963172629c58d05e2314a766c18f0e81322625d8c88978b133c266804d17893b2e16a807f04893b061a78355005d3aa673a83811cf9342e71683811c5d33ee2c38cd38bda16aa646c0e31e55322628d84cc990b027404983fc9903019c011801500d231fe078817098fb343c67e813f194131ae2298c6a98f73cb47fb4c77850231ce32686f90b2d31c6033806b0489319e169806700d2319a636cd07027e3262635c06d00d211dc2264c4980d63124635813f0282342a635cc4900ce01ac64e813d1991319e22d81c102dd3186072828118b2317e20284148f4f317c3d3871b01ce1cba3d3c0e301c21e9a62fc7130ea203943b14c5d882a316e1408c598c9a1ada62bc0670046005403480f102d1315600a802503e9314e2f485e298a313842b84c4d9646091a624c06700d601a465e8da5028633ea623c2451883024c1374c3f802a00940fd4c3d88ca10da236c03100b611b434246078c0e105261cc09304d530de2e4832e986705046694c3183c20822617cffd1eaa03e20f3c1e703d215c2615cbc705aa020a612c09707f5308e03283c90cc1308610c8e36983f09640c48fa8810b010c05b8235010930760ca82bd0261306e2bf85d29833063c0524c17817630560c880a4982712c42134c1187c60de2606c3d507f108a611981db045130267ef86ec980f1d0405280691ddd300e30286f4967b2cf41b44c01a01610da5fec43307452fee0bf80c70231121e2438ca897eb030c0638c9497e7036479d4bf1809a00ba5f6c5e70bbd2fa62c7857087b70f3c26b836a86c30f6c1b04be782f23e3c07e4be3816e02125f0cf0b0d1d2f7e174827505812f7622e807f02e5283e2898a0e97b71abc5eccead0ba12f5e2338bd19fde12545e7c63b0e112f2e359870681eb17b42e540ef81ea005c0774bc981720fea1b0c34106e90d661ac801b06c12f1e05c8084978b0cec1ad443d88d610f25e1c4030d62104a5dfc2dd05650cf62b584cf099a013419e835a977b19ec7858ff697770b641614ba788ae2e9a5dcc6b108ce2ec63668490974f04ac2254ba5897e00ba21cc46508712e8e37b8596973701840328b6d1733101478e86c2972715d42e54b8d835e126a5c5c4bf097a00ba5c3c2cd0b952e0e2be859717031bc41824b7d837e06ec0524b7b81ce052a5bacfc30c8d0ad613982b496e3018402f81ab02912db6202843a8223019c0884b6b802e07d25acc45d1e060b4c052806702dd2d56023808296a701240fd469d8c2e1a725a5c191017a01525a3c41d0d0e3b8407f4b45849e0c041714b238aea07ea341c24f06021a0a056c0ad164517de056803d0bed2d0622d8172967f00dc1c0836b167b010402d4b3b9cbe2cde1c08e5a96670f6429c4b318326034c0984b2f888a16f2595c18501f12c8e01e8074961304c47b180db08912c1e02180f095ef10c42424ae987ae122a27bc4f109ee15c2535c42305510d161a283430ae10c8e1878a4086370c8c18d85ca948302fc1374a3b894e072a364c0490d9219fa51bc3170b9508860278220946b0c4c80f4987862609ba420c2ad0302046241cc33306d11f3e0cc804f1fb91c0e0d986ff80e6185c32946fd87c20dea37dc3e106f11bce1f08ee28dd700a407842af84e60aba374c02d03f51b961ea8ee28dc73d5c102423f847e172a0b3c0b902ce0efc04146e18cc23d9a36ec4a107f91b6e00f81f48db3177424646d3805207f2368c4cb06b91b2601480f28c3f) (ReplayFast.packedGroup 6 0x1445f28bff16c238fa5f2cc450216002c06f837d01420254107820d17ca2d8438783f9012a014c3d183bd04d62cea5b0c4a916c12f960298013003e2c8c5f2465381e6042c06f86531682339c387465381e602bc01986530c2e33b40398cd899c33a3c6bc820d1c151b6e00986da99b317242e38053001601446718cd9041e05846704ced813e02540298051003a04ec0a18cc319b204c410782cb059a33b2682c48f01e6042c0578ce7036533b61338ce099cf03cc622c13b09312e160a18b849807018c0e98010970b02ac039470382861c0a5b0c4af0b95058618f8a4081e7014c028816101e6345c69640f382c2002c07980530da212a42578b611a8631142e58f8f0026007c16a81f51c2d2d8625480531a2e300c5b0800b063e2e12601c05314822e161078d388d8f12c47b4426d897613320b0c05902c1075e601854682c31b1c1be80f302c20e041c181d704da2d7e20e873084db002c0508095009e00740098d8b170a33b46cc85a70e860ff42cc8459095e1bbc79680eb0e323fdc38e82cf0b95075e1be80a1012a0fe20b0c37d0042004c1ad801d002603c43638b5f079a05841be8d5301e6117c04f809500a2002c368845919ce061c20e8d4d070634cc1d983bd096212bc6ad8caf1a32172c03280a90212075c1078fa11a0a34f46a782b9063e09b43d18b089a9b03cc0b08d4d0da135461078c9e9a9b0df46a984590b4e28dc1be852909963534028820f042634726a6c0511a52083468f4a37801628da673c45900160df46a9804f095e172c673831719d1339e0278051041e339a51bc773063f0c7c51b4cfd8b4e0df42154b5f81e61b1c1be86d11a2e12a4029800b1aa612bc2e584b10042004c6898b5f06b533be04f801d1e760b3c0994b5f80a6013c6778109015e061c247845f013e0ecc1de8d55194e01941e4803103ae34045af8b0902761c0a5afc053015e025415582cb059a0ae41368d4d0d0634e20ebc109015e075a0b0c37d1aa603cc36380a1012a014c0278021002605841ad83bd16be350c6c68ce3030e33f41fe4d2f8c9a0a1267ec0530152013c6c6800b096212bc7c38de50b963db40eb8dc096bf345c1be80f30d8e028404a804f19d610741fe84b11bf61cc21fbc43319f905861be802100260eec1ad40f382c20df4010801d00260fdc22c845b06b603cc69743f782c20df4050809507ee0eec5af8d2f80a6355c1c08d5096bf05841be80a1012a3ef41fb41d7818e075a0b0cb5f0d8e0df402786d11fa20e041c18d2f02c21e0e1078d8682c30df43638b5f0da23f441c083831a5e399c3638fd106fa2d7c3688381070634bc0b0820f1a75058620e837d08be028404a816107f21e0c59bc20f166d34be22f80a1012a01440278d2f1afe38ec7228161083a3ec27e8c05300a238fc5af8053041e397a7d8c78307f13a86719820f1ca51e0e00f8fb1077a09243c141618b86058425a43198bde172c18c84b496bf345c005837d012a3a841c08b5f1ed2290462e826a9d43014c6ab4e979d2e0e147504e9b87020e0c74d4fcf9f9239c451b8a409ccf083c7334fc99aa631927c7c01d002603ca747c25f041e35e272ecc090b29058600e801302c203aa6b1c021002611641ad4317862e29026acc5850b51354e01080130aea0d72698c09504d534962c68f8e8d8f345c3634c7398e63fda691ce8f06463972363c0530d8e356436884a11aad1b461be8f688d8f0df4050809507061b1c6af86dd1ac51b1e1be8f6906fa0e0436384a11aa201443688d228d8f01446988d530da2083469241d7827e1b1a0eac1d703aa15427e3c6a11f4a3b7c7d4800501f53efe25d84ce9f7b0074009845d01e53eee29485271f7312ec2684fb189962d4a7d7cf2d05092d7e01080130aea0d745af4fad9cf20e0c74146d18042004c3684f7d9ef63df27b6c01d002605640794dad89963db2363c0310d8e01ca661ccc31b5a05046684cc3828604f46614fab80a6013c6b681071a253e8e2bc85d09f4309645f34f998622072a7cbc2dd1e653dde3778f2d04fd2d3e5a785989e53027c04a81cb1bf517f62c285fc9c4b100c7944dfb809e35c234ec69d00e5334e2c482a719a5348e697820d1a4537d67968de78d1a372e1318308967f0ccc59f4d7980a601446fd82131c49124e6f384931af2372c106820f042237d4009801f14823ddc0fd8e0e9beb02541378e669b970254028873d1eee391410c826f1c4d35e604f8de7012a072c2498d791f12372c7bb82111be9372e027810904223ddc6cf4d799bce027c04a81cb0926004c00f81fb1f1208340278d790212372a7c4c051009e35fc0848dd49eef028404a851f07f93d5e5208e649bcf0a9c2498e810142027c6f385e50915379e050809f0b5a16142454d719ae204240858cea9ae3343c0838d6a81ff08147ab80fe9a2f007400980f099e70a9c0e5449389263da25eec1091bcd140e04f809503960b4c0e3449389260e5c5ee8493013e02842458503012a013c00e80131a2e0a9c0e58d71021603c46794d178926027c050848b0a06027c04a801d0026041c08482a7039603c468b45038a060e5c7b44bd997b21b2a773c0531cf5140e249850317bb027c028804f053616241508cd304ea0bf2407c6ad0ba91fbe29685d08a07124c3a3859f0a051ab635687088f5b0c0c2ebc6570e15)) (q (ReplayFast.packedGroup 6 0x40245d84d998056006c0784d9787de02926cac5730bd6172a304c6090b2d364e06f810f02e1363605e816e9b17179c76741e983d2076c2674d89846200b41d84d858a22164a6c0c353191135f614f8d798326034c0994d6d8b2e2f7e3778f2d0d622f7a62ccc59082935967888f2a9ac702f41fe4d5b9eee16626abc2d90ba51fbe28c84bb1aad09b628c826c89bf15fc3f7420b8416137a6acc2f5053d355e2c384fc94f314b453c4d558a5a2b6a6a9c0e701ca21ca6a6cfaf0ddd352e07380e510bd34fe5f083089a733c3c3654d31803607ea696c5530b95348e132824881eb15cc07a43ff87fe1662604cc090b2d34160ed84d097a3119c16e81ab17a133f60738f2a99df0d4c2684ced86ae07cc2684ce79a7e352c2e78d48983714b460d4ce389b604d2670c0110f3d337e0d388a499b3316414247f980221fe2668c1ab028d33160f0823099670e342828522985716142f14bdf882a2ed62a78280975b116c5ef475f8ebe37625a3c187168d2de612a8b78966f15b459b4bab9d363a5a5d0c1831e6110f6203843c881709542054689878e1a225cfc03109712e1622b8cb2807300e45c2485181a63d6a33ac0b9185519661658674822701842da8065175a3bc45d58063174219645cf8113176a15942ae8850967b17a459e41f9832e07e265cc5e51ab12cbe0cb8b2e82cf010c0b34cb78bca3c4a659c12b0899318e095844b0ade3bba622c06100c60ad2428c4dd0a0a21420a5c14b01ce204a619cb6d1025300e28c85ab051613fa5d1c27505392d7e2be8592967b0bc47a3462b8052005c0fd40018c5600040048b3c966f0b0c16482cd0c1d2a862b782a08f073d5402d470383a63bea368c5e70bc51b1e6018c331b5d167e554852d15450c662c784bb09f908de77782331de9080e28a8513154107e606d8f3c836f15c419f816b898600ba09ac5791e8a1742079c1e104550086265804d03f214a411b85a116c2172c1dd83f48023013c0088051004204d46bf837d00160e046cb82030f0500463688021002204d40798383094212c41be8051009e05ac0db817d1b4236045d1820f1b1106de0278051036d05ae1c184b1009e0df4028816b036f359c6b98ba3041e35a20b5c38307020df4028804f036e05ac6be8d991746083c6c2416b809e01440b58cb919662e8c1078cb6836f042c0578033091e1c0a010c31906fa1b1c0798107026a0c641be859f01e6041c09a83830702008418c80c300220df4028848f095e12842548c45015e2d7c71e820f166e06da5afc0f3020e2d7c09a4c4580a237446f78ba3041e37722cfc59f0859008618c801119fa00823cac4050825008607981070041167e5af849280430c64008813506fa00840098c450b3e1e547c24c4586fa10ac18c4c438ba23abc2cb4c2d96c20ff25f2c1f509a12e8e00580a1012a169c52083fd0a5209ac2548b2b8aea31720dbc17901862cac7c68655036606dc0a182ff1482337a59bc48f02f202bc0058095002605ac5958f8d0caa06cc0db820d02760bfc040826f185a08fc7044b2b8c322cac69144a5882215c218cc6d101e6041c09a8b5f0632127c252838100160df40288b37026a1b44079810717ca2d7c18c837d07023f24005805102d63afc5d18c431baa29041078de09887041c6218c450e3a0b3c24c4c45813e0074155813105aa1c52621c0df02d21c3c601c143027a33125d1c2d309310c661be813507023f2400580111d32358c18c8ba297cb1b441be813507023f2407981070016004425684a706321cc420e8ba2966f38ec7e78b3697470144721820f1ead2e2631d849a930f0c2436dc49b0cd718ec348462f8ac215bc152401181e60044083862f009e363a317c0f301be00446fd837d0d8d05ae050809502d5004602b81350702002c1be80a1012a01440088e71188638b41078e4f04d629041fe84a918b90046005837d0022080c6d68f7c8407354c050809514820fe41fe826b07763172008c37d026a0e0c0508095002239fc1d983f8802304d41c180f300a238dc1078e57041a386c0278d930186014c7d6803306fa01941e38337002218b436382251bd100460278d9300a238dc04a80111806080c7248f37046605e40c282671bd20c4c7364619830e107407d41358c3218bc30c81350cd602544c3466b809e014414d465385b20a6a30cc13500a618643358e5f0ca619ae1be86c7026912ae2558c5c8ca7014c028820f1c7d186e11d86da8c330c743b942b9870a318a09ac0f300a6014415c8de51ba6194c6ef81351a6208f4335413580a600cc66880a9026a186c30c80728cd708346e4461b80a6013c6b680c301be3eac7c68b2b064637b209ac05319a2013c6b680c300a2374c06f8fab013e025400e813b198604c4155861b1bda061412c8b2b0c6608341968dc905c60bfc13382330269186e00e809f02620aac0298c1d026b376c02880531ba6074c12980a9026a19ac30d86848ca70ae40298051041e374a317c05300a23dbc717430b8afa107c3178ba285730df4050809f012a014c027865302f205dc0bd817d1b1a35946ca8d9b171233bc18582b905fa11dc1fe4b898ca605e4027805302fa366c5c4800b1d7e1b42329c37d014202541fe80f30216037c04a80131a0a194c6228be518561c3c04a80530026007c3d1826b03ea33825f2c0530016) (ReplayFast.packedGroup 6 0xa45b5433b867600ba678cd6f1a2a04246785055800a1982829c0c301f535be083810b1add19c6338827e9d270b741824e659be63a4c1808e649d0b3a042e78e84824b049422550518ac213fa827c58f203615c2820c03300b53dee8208f7b1bf14136150904b81ae15c2824c09705f9406e13b90489373014480d49af937e26e423089aea083084c820504984f200ba621ce4b1d2a0ab46e148498af2310a41ec849107a118441750479cae083c71b50458ade0a72469c8d311ba11ac46a48e391c6410e23088daa0833dec711503f809603c281ec589206940ee22d8d94819f033c0688570a07303946f650378a32161c280503584f20a72818c18f05f940be10c82111c45409e22e83c2a04b072c0b447d18fa2119c3e4502385ba306a80dc04f013e0bf414d4bad96fa029403c8bac8fc3004413187e0a033103c2254fdb85523f6a3bfc0110efd3c1e2c08ff90ba13bbe2eb85d29a0b161c6824475859e04ac16182f508e934162f58423180314742d44b858b0211ac2038c010ba111d61678d0500fa04ac7778f07003e02941d284751709405616782f902460b0a809c3f107d202925dccbb91d5505ae260816aa02304ac16149a988d626a25ddc46b17753fe67fc8420a01f10145ddc6ef0dda40247568bbb086d2ee637786ed0dee1ac435c863b177130262bc8c08a01b04ac724500b8cba1852803cf6f014940162c0840708d630042ea4c2b8bca30ac7fa8484a007109c65c4ffb821e05b2369c0490da501f603e89c097b32f6424a429988ca0a62469c46508ce234a5c4c1af17113fd62f28cb707ca30aa375c0190dd53fce1ee84849b2f0f9c6cb4ff182563f3a7f5c46109293f9e1a2837a9fcb05b4583816e9faf133402681f48c1f16dc3074f3f8a3e32e2601c4bb18053cf61f2848498ff02f40e580a307f52ee679584210bb3041424a43b997723be20dbc46709bd01f60db8c7f036e3cf403e4047808e05c203ec07d02560b3c0db84570bb209d41dc8f1e97cb3b04266435b9e7e0d6a03ecfd7137a01f40db479581e609f614582c080fb267c167827517ca043c03e8d05134a272c4da84650bb6124c361827d0d6613341a587949fa33f442274fd7933e06dc1348f5b0b42168c4cb82631ca53ec6014802d0821316e0728c5a8773103c777801907713cf617b8f3c9f0b0f741d54f6981ca317a0dbc1b7133d3c3622f85e29deb06bc1844c3d9dfa165a5f4c019005a0d6a5f2c5d91dea133a3fec57509762fa22edc405187909f625f84bd04f901f622e801b00fa0d5c6ee45d98ada12fc77743b981e23f3a0dbcf5b059e06dc09583b90bb2176c162806b1e19176616781b702560ee4574809b1ed10ee61dc8b84836f3d6c2ba85b717ca0d441a983571fae3e1476a8c850ffa09ec13e85d9005207a40db85269f0b2f941a987fd059e11747d88fd717ca0d5c1a8827d0b1a3e122ecc2cf04f609f416085d91f093f7e00887269f0b00a42088f849fb309ec1604fd79fae2f941a98e491226048c09380f31e26163c115852703d13f5e2f88f5a9a0b01a40128eee97cb3f645f28d251eb60b3c7eb85630bb234141604fd788ba37747eb806700fa3e1413e4fdb82060a6a7eccf5b0be234144894fd7859e15ac2b7841109a2049c77a4be5805a006c25e8be49b4310242308da09fab0f741ef8e6c9fa30f742454fcf859e3eac1618fc9831e05b2288c51113c13ef616182c500d609ea7ddc06900d60b1213ec2cf04f600bc0938eee84f709ec13e802e9f6301a403381709f5f072c0b746598cb23e1a7d6c2ed06513eae0b68171016a072a6eecddd07853e861e18f8f81720ff2786c12b059e3d6c2ed8f0c8c1f0b0430785709f0f17a417685e29f0b15d42db827b097e15c25dacbb5086d16be28c85ae9eef119c3568fa29edf06f41954f6d8f5a174a789c2e904ea3c4a27fc50109fe0f8c7714f69833a3c327adc5751d9d3d5e0ef81f49e7b162413a82cf1e793d5613a82f705853d1613a82f705813cf616182c10246049c0798f12836f162c0db414d92260ba40a64f3988ce3cd2736c5e51cd935366a685989e673fbc5724f31834e051a6eac4651ba93bbe1158eee97773ccc0878bba9e3f15cc2db82750b1215c2682cd0504553c4e08182a48c07180c2c94f119dfa1652782c275059139fe12f8e7e9df7039420a4d05897e3412767c5b71e713b362358aea9d5f03946b6489781c6225a71dc5530aae13f263fc27512260ba42c482a701e60a72631c4670ba131662018c58974b134c267835717490ee616784551c760e940958c63089615ac2b78ef5058613441dc8357045605bc63f801f1d993a6e13a8e978b1e0a82747c4270b512186072886098ff01ec63f414d81e62e8a037c06f0299316e62d8f649cff06841844e6d8b0a177a631c457059e318a733c3471e093926165827505d20b0a722c401082938fe0738d6c9c7b01140414d6d8a9235b271dc40f025e112a32cc5630cb1385e1e983aa9c130bdc2c685e29bdf2ed420b4ded88ce3c7a35dc6bb0e1537a60738b9a970f16dc5c34de587a60ff26f0c1ab034a23926efcd4d0b2d37761e983b099bf337c4984ddb835621ba6ecc02b076137562338ae29ba30b4407a4dc98bca30aa3ffc0110ffd1ff600887fc9b5f3eec2694dad805208c26c4c0a31b1119ae33583089b43))) (q (q (ReplayFast.packedGroup 6 0x1744391804f1ad6084415485a71ae51b6e3cc81af0e6a1b6c10783088ecb107408380f11a251cd60298051009e359c20e8dd28e47314c04f8095009e007400981cb0dcf03c467846e38afa31ca2e8c01103aa1c643938d250e3a174433d87431e7e1cf233dc2730afa3aac3778f2d0d623fb439581ed08063be4373834b096e134439e45d19086075419084610e6a19ec2148d250e3a1c6462987230bca372416c83050d1a3cb47fb849908ae174233dcc530e46210c230873503561c3c22b84290bca17462b9800b1d761c52190c1d509260c843a187191d563494377871d1e5a3fb42148051041a390a190c1d5056a027c04a804f08363a046ce81091be6072c19083110bc5106e2498428856302bc11280330f0507560ea82b10b2210a2158cd1708361cc420d87a91b36106c4168493103e1ea441781d50142027c24582b50926210c04f80950562169c15387e9039606bc7c542b1813e0254028804f003a37ec794829b0542071c2e88f1305b215bc22b87d10896043c5de82b08837210c20d87b50f72119c249441b9a2e106c0ea82b5107a028404f848b10860254249881f08ce19ec0e587f51e5206bc2d38f8b01ca206a33dc8430926119c04f8095054e37ec0e384570dc619ec3598df08dc70144027829b05420b642b7827508961f6c087884e88371b8c42141d58142027c24588431a2e075420d46e38e86423c249441b809e351c8478e8083ab345c050809f0916210c0298051009e1d943b78579203a1bb4756878f08ce3fbc74f8e431b3a357412c841b19c6030c0c2810701f20754371478f8ede1d9480e86ef0d6215e468b80a1013e122c04a804f0f521e3c40f88090e6233c407281c718e6105409d84011f991e3e008805300a2013c74f8e431b3a35744248c0919c60f3c1b680c3030a041c3508edf01f51dbe3b28d170142027c245804f0ede20b43988cf1013e0254679476f9086013c23384931b3a357408387428ecb345c3dc882f013e0254027874719e2072c1538e4110b5174604f8051003a09cc78987d08aef175c74942b58b1a15dc24982b5107a1ed22bbc589056a210c2c6908a856b174415a8dd710861fa4233858d0fe90ad66eb82b50b1a207a15ac78f1bae1744421876f08ae15dc2cb86ef0cde3cb415a8e3f1012119c2c6881a856b117c15a87648edf210c3c78dd708be17442b0844b021e36440d5884308be15dc2cb86ef0cde3cb47ed82b588ce15842c6876f174e0ad44dc4fdb8ac23f6c4278fcc9fb715847f882dd1f9b1d945d387c89b2315dc2cb86f90cae372a3c7cdd7108616347e687a8856b154c2b08ba708ae1f6c2258fed021e07b43c782b505aa087451b824097bb2f746c84dd79bae027c2e8859100a2007460482d91fb53fc62c6882e9baf174404a809f0396210c2bb80a100a216343fa848b0e8e06bc6eb820f0c113b9e22b8ff097730b3c16147af8cde213a2e8c0a1013e163424587af108617445dc858f0b22014c028804f003a004c07884291c86367474f8d5d020e338c39f4bb98aee20bc40d840317721d1a6efc11508111ebe2c687ae909f09cc15847af8f5e210c2e88577109e20bc6ef87d104e6423c63bcd9b18ed377e427881f08be1ebc2e885770ac22e9c3b28843013e0254028801d0026423c07581c701c2069c6ef8e61841a3422427c84308ce17443d7855f1d561bbc79686b11cc21f6c7f681ed10363be41a584d1109d39862e888431d561bbc3588467103e117c3d78561174e1dbc7308f2b10353986073881a9c833aac37786b11be33d9440d4d9b81ca20223d7c58d10861ea4050809f00a60144027848b0f72119c3d78d9b1c821c6477381091be20c741078e608f5f210c3d487b908ce17442c887af10861ea43dc846700a2028404f848b0852390a3d7cce30b1e1eba671c4dd19c5174642185d10f6a1ea424985851f9b119c3dc45d18b1a1742429c0af03623f3402d483d9086422c050809f0916205c00e80130e8603c421480e51ab91746421858910b6422c050809f0916205c416805300a220f47218e9f0ba21c143588f650e8517462bb85d109ba163c429483d8b1210a240fc843107a119c232881ea11f1d1c2338730a11b14b4744508b90b6119c41650898016027c00e8ed10b960b4c098508780a60144717841d1c694216028804f210715b42af82a08aa309cc2a846078c0e164a840c05300a2013c2c790690ada0a9281bc4bb00a6014481b507f89f608225bcc18116f141f6082907c9f5b17a47d6502780fe409a80cc457203100861c980208d0705ec3414c038b0e300a83ec17920a534fe69f8ff6a0f70994052507981ce3fda83bc3a5089141d660b832685e70bcc0524fad85963eb26c7c1ab0929351e6a381071b1d41ce11882469a4701e46914faf80d2019c7d7507180ce01b41e1502580d2019c049809b204941be2b0856301b941b62b6855f053d41ae7bc860c89f313e42b84b4185a607045a050698b1e1402833c4bf03e2133a0f4c1e9046141960c58f3aa0c705cc0b79061819a40aa82fc18f02d1049e01781271f793a761398e9ca0bb063c82481ca9d333a647464faf8126026c7d7433b80da0cea82dc19d05853a7616e82b09d333a642e78e9ca03304a480c41ef8b9607bc0b75059891611327ebc04d099907762b681dd1fad415e0ca8f3a96d7) (ReplayFast.packedGroup 6 0x217607080e312f50f8e43d885d01ce21d2092c45702490f6e19983da86f70f8c83f84fb005a0dea44bc429189511b6054846c909315cc1548b5a904b0f8c1bd48119022136426d8c789023303c26b8bfe8fd730c475882468fcf00341b447d78fa6386c1068e368fa7084410b8df88f8321b44a780e512291e9e81790468f3b354c44b891a83bb07740fb471b9f3e1c6c1078d328f2f340c5e4466b835e19ac24a476385a603ba3adcbc506b107f61ae802d03f91c0602587008eaf101407184148d8f1b1c42447138a261c4a3a8c2a9053d1cee22f8c528e271c4c42b4733804e008c208472f813a026c036806920b11c962e085c31f5d1c6e10882191a511c4e2838cd30e5e1c6c04d809303961c9438987b304e61f5a392c79d0fd61c943f38f950f811c4e0338069002a008c07881690f4e1ecc14086731e5a189c34687130e661cec3e988111f2a2092389c7130ece1d8c7ca87568e6706ac6248cd1060a0ab43eb472f99861e3238dc71b013a009c42b8ee31a0a0dea390c5630ada13f238dc09310ae342438d872104de31c2390cd090126099c10b821900da019c02e801500d6009403481f51a4a38147068db11c1633547018209051e0a2c1e38337070602a426a8d751c0e0dac0bf82550c011c6e10b82190b123424049801500d6009403485070b8616ac390871b04ce07d46928db11c060a2c1568e068e37162428385c30b560864108809b0126019c011801500d20b5407581c50e6608ec3ad872f0e361d440d28d0d199605046d3472f842e08647f686730c521e5c00a802301d61cbc67bc1a501c234323adc09b0126071400a802301d6019c034879d0eb61c9407088531a1a0a3c19047338136024c0e28015004603ac10b806700d21ccc3ce875b0e4a0384636cc6d19ed1cce00a802301d6085c03380690e661c6c3a881a5198f331c6d181411a0d1cce10b8fed0ce618a439987978e261d9c7b287628e67005401180eb0f2e1cbe39987a71e561cba3cbc1a501c2341a390c2170432026c0498023002a359c66182d50f821e5c39080eb038a1d5c0d280e11a1a08ec6834d6780d601a4692828b1e0a1f5a692c093002a009413381f51a0534262838cd29a07084410c82171bed3406203843699f332141a99070998701ac0348275058d210e661884299e704fc0d942c580d601a416682c499d30b2c16240718d0e01c45d04ce384de090a48cc2d51231143e2d9850e999f0b3466782271fb1333e017812f1f79333615f857099830b747778e928dd30134374835c96ab15d44d149538aea15cc2944919a0f6401a020c0410af51f661db80b90fb1238e1de8b54918b254c07289189117222c43280e71189234e46988e311d532fe2c782a4997b314c60b8b3c8cb306440c5865898ef0bb47fa8dc9059617a463b460f857e2cbc3074c77a0ea3eb2221c34708860ec2639c29d05420664826810298b3089c1634c038bca300c65b4c1787ca305a604c19720b52f265e4820f041a38425e4cdff042638a25a9c1d916a52f1e2be84611dfd2e9e2c08ff90ba929c6229845b026520be2e482448d331a641a6482994e220a44174b1b876e010c5e34a71828620ba49ac561208924b629b853907ca178a44fc3d506f10bce2f482f30bc5216e42d8141027a333a42dccc1028636aa421c843194d214e41e8c9a909332ac681813f1a29210e689813f1a0120f667c813f1a1120be666813d197d20a60a08da8904f144c2868b1a903f083c6bf481b84120a440f140fb818e03ea3fac2d302dd1fa60bc810910a51f8e26581fc8fb7164429447d987a60fe23e8c38720591f2619b83c706d51f16018805a8f7b018c0308cbc8f7312ec28c84ce8f5f3eac0c6816c8f5b306c13187ac8f331e640d781ab10c91e6644f81a712591e3e3c78a711156069c49a478f8f1e25ac0d288ea8f1f06bc0d588728f07289c29e41fd809a07f23b7c20703e91d962c485aa869315ac225844f06923e12237c46f01211cd61db8bc88e4717ac21185a88dcf10cc6da46e3859e0b0c2ad8ece8db7062c03480bd1efd19ee01980c5027a02bc08d906b00b5174614482911fcd15ee1e3833706d1124e062817702350c3618a830d0b950c86085810919d10ad63d7868c83ab075419087a9092620b415a87310a0e16643778f2d1b363fdc69287c8856b0ad419087310926013c68b84291a8d0ad61908731092620b43d481d5056a014402785d105e20a948408271105215ec63b45d18552124e19087a90e62075415a88430926179422f85e30cf6345c40480e50db617f42e88f8b08be06bc62987e88db7169c7b38f288cf7075419080110ff63cfc41345d1813e02547cc450398b23fda20dc2d91e190c860ea809f012a0c8422f84930836072c21485031a4a1742281c04f003a004c373441b8642117c04f80a1090a075420d85e909260ad4421800b00a2013c69282f1054a156c2e885030f6a3aac37b863b1e6a1d341698f9c8a0734942e885030fb23aac37786b11eca1f12281cd250ba20ad4028804f05e20a942ad85e91f2a205c005809f012a013c3718d6f0a063e740e345d18e321d0c33d871c88370c8422f841a8643075462981d506421744421809f012a072c36d8723035e34943de8f950fc51c8e1908095013e072c2e88053003a004c3b28321012a027c0e5873503aa)) (q (ReplayFast.packedGroup 6 0x8a47ff819f1e6e17fc3518205001e01641b5422981aa329c0458c93018200740118001014e02941eb83d3195a2d1c6544119823208da0d4c3d70942121208ccbc50116043c83781190162327c5208279053e0c740578c96823306a465784e901aa329c65883cf0116324c0bf806100e2030400e802300023f1420e8cad0232032464f4119994606a465784e91962035465383cf052e327411480d5194e022c649806102fe03040388fc5195610746568fff065a3dac7bc868305c6046464b82ff02760eb214bc0d5194e022c649806102fe03040388fc5195610746568fff065a3dac7bc8841055a188409d868305fe0eb464b41a999460074011800103520f1427c80a48353022c06a810f0a0e06a408f84f3192605fc0308ca700e203040158017003a008c0008b29164e3ffc048832d1dbe3e0465683e5052e17345f3848c852f2de41738c9d04530aac66241a9a0de1c8427e856b01b9046e27d829681ab0f540158ee30236327c655838f01a9046e0118001022d035610c8cae8117022c6a98ca28117034c64a80d5018200a416c808b0352190411483e507be046c656422981162f2464d80d701aa2ca4593847109ca08a2238c08b01a6325406a81a91eb20b64014822b0a7e32742e68b78823732a45d082ad023506a601580d501ae022c0698c95030201840388bc91936047c0488023003a00040d48cad019235420d4cb29164e0f3465384f71a523d4208fc01d004600040538fdc8117034c64a81810182007401180011962047c05380a507aa0f5c1e98ca7195a32a42e7843301161aac344411b84563272045c3d7195a0f4c654843301161904312811b08e204ec24781a91dca325a08fccb101a632540c082d91792326c06a8029045632740e982ad0816018403880c10cd23ed43208f6b023e0f3c1e58431194e3bc4654422b84623d7411544f9817e35aa11bc029041101c611b80710ba232c2038c3d9046e00a40388231193a09542fa40718046007411b802b002e00a45948b2704f601c410482b789e613e2038c02b0046007400b827b055608dc06080290002035c20780db19260ec464a8ca9056e135427d8ca7113601c436c8cac91373d7407982c8856f14fc17b8f611e0908de0158017003a008c64d8259049a094c6518c9f193a226c13d82bd056e08dc1068c989137326c1298dad1939096e12d8cb100020f6444d4be7881e413a34fc0a504de0f9462944f5993e086465784e91d6213d2276c0010205121e6288c96872b095c7e9431784de09ac16887ea852f15146584229842232ba0f3c20f1935015e1cb8caa8003000464d8057195e2ca45938cab194235441cb80a3012e0ff418b8b6081fb079c1184057800200361088c9a80130e2c44f400198e200041ca810900b232c464b8487031606440ec8eb117ea32b483f84d5194e3e0420e83cd192100060008eb11932084c63e8c9f1926015c5204001800232bc26a84e909de13b46588ca7079e0024649818d192e02bc59f8ca5013e026c5948b27040e31f414b810117e23262004c001195e13a465884ef194e0f3c0048cad033a064400640579942084c64f831d061e00361148c968013329c20e8cb109aa05d407e86350d460db41b780570012003479b85d184ba17d2000c0970432328464f828f0516324c0008ec3192d121e64c8217090e32ba1caccab072a2f9c64b43958212324c6508c7901462ffc2e88caf0212324c65085a71aea329c05781750332328c12e8193192a01847d48fa50d3e10ac1be8395181e0daa6bac38f08551a7e26a84dd0d3e329a5f3cbe70ba317446504bff9aea32aa2e8c211193617445ff4d75879e0f2c6538ca9185f0e2c2aa45d18212325c65085d119550db620e836c8ba317445f3ccaf0146025c1cb83a08ba3025c2a28ec3193d08a60008caf015e328c0518b29164e32842438cb10452329c27785d0890f028c2748538845305d412e83cf045210746568197192a2fd40308f3684533f1c5f380630007002464e836f09aa30c2000c0af194605d404f809b16522c9c1148cb1042e326465081d91d6235d4148828909aa13cc6538571070600046568197192a2fd434b8c2f0c6a3b7c65286a30c222fc402d840f00060dac1e384869ad7086464f44f584263262114c0af1ad632540cb8cad07a208a46518175013e026c5948b27042e326465081d900023ac41488289194e13d42b880db17e232947fe8c2f20aa182a6bac4fb1d6100060578175012e0e0c20e83cd0002093c12a8c9f193a35be119826a9ad708a46b78ca7079e35aa6b7c0c7045235ac1e58ca9068205d40518c2f194a0e1c7714d6b818e01840ba8f368453095c12e8251193a328c64f8229042e3262114c2f5045117d65e28ca2869b093c12e8c9f196202fc1ec85ba844317d41a640ff81760882003c005000e03fa6b3c0d52095354e1468ca09a530e2c6554d258d423b7c07e4d09846609a2681c4a119553356155813b0261334603182551f51226e1268253193e226c64e4ccb87b21774250848a98fb08346508c79851e326a5f8c33f17e131c65ff8ca098a3407c624c31d1941303e1998ca497ff0a3c6494bc9851e3282221c3dd08852f161458ca092372ef442744e589ca314248ac2d500f205ca47dc82918f921d60578fca90bb1e7446843e387c6217448080e511f5) (ReplayFast.packedGroup 6 0x14b45098e5d05b216542db827502c228344c287fd165e3d720b0c275059e0b0c095816114090c1e2028c5f086e075e06f8ffa82c303044fe411793d2283418385e7142e17ac50a85790bde27640b08d811426045c296826303ae165a0b0c3070bd6285428889e10bce285c2bc8d850dea1be43028657095e0c1c2f38a170bd628542bc85ef13b217042df85b904c618242a38303034214ac16c85cf1d0a058473244af895e0c1e4fe8307142a224c30d8a1700162614506857513d211645c389d30c023af44ec85fb122d1a1e8318248860f1a0c4ec861b142e27f42c089f30ae6224c4c289e908b22e1c4e982dd00163af448b81a501c63cac35786b71d5a195c1834683801618065068575130a180462e467b8a262852334c34b1911196e2ba8eb48c6711645c346258a322832310c511022e360450643078ba6150c183461b8f621ecc30d8a151b9227a417d90128c3727f4449851313e616cc5af86ef0d622834795898513d215d40718ebd122d181e1ec8c188c0311644f445ff880627f22fdc1a51d561bc474945f58a32334a2e8c50d127914fe07381468a1314b459044fb88aa0e9c1a883c289f3130c11844f789621a9a27ac68d05c113b60f182a089bb373c0848d7a864f0c9c2f1448d85da0c9c7c344878cae3a4a238c9fd13b2274c20cc2dd1fdd0f7e201857d0c0d0f6e085867a875b0384072892a872b162c23d85350bbd0c9e2f48329064e305c2f04137826204dc0cb844886eb012c6cc835c868b0d14771436b8f820dac07180e711210dae46580e113e10d362f78ed0863f162c2f1431787922ff2173c0a31849010e0218082852f0d141bb429188ca2f6212dc25b042608346e6425b9b8e083c6e2425387b60f3c30042118422391c1068e1e8423084410b8e00849b09d46ac4237834a038469f423585aa05b2114c229129603844f6422981c6039448841e780da0f7460a41d3832e3fca0cfc1971e75047e2b0856f053d046e2c4811990a20a7a08bc5091425022e028808a81f302fc76440d581ce3e4c20c40c1880e2eea02bc19d0915003e2b6855f053900360778d70800f0b4c1954005832a417a001c0b7046a09aa000c0030002326c126825904a6083464f8ca3193a3264650830f1a1100060018007012600045e2834d1945000e001800500ae326a002c007000a003c6538de3195e0764104800d0236327a007c3cf079a32c40078cac801b02fc003400380ae326c5e280031945001664c80bf0426327a001c007001a03040308c95000a03546498185000e000c00080bd192e042418080f9176618cc09d832d033d030606a8c93030a001c05386611f5219447c680d51926061400380a70006000405e80bf192e327c34b83010d06325466a8874811707645f84057800e083c006c0bf193d001e00681e700a2003405880011f2232a40328057194e0f1c19b8219042632bc0038c99194232c4758828b051e094426a8ca3192606147d48fa506d61a1c1be8cad1956340c76c405780a200041ea80a5004e1c4c65784ef071a0dda006cc9f00020034657805707aa022c64d80530e8232740e9800719620304381865b1f6a0e52045c4ef1db5015e0068caf011609bc02b8119022d032608c8c5d07f9022e653822904de030408f8c9b1892325c05783c501420274001800101920f4c12d8cad195205f40328fa91f4a1a1c045411f84d6172400680c1078a32bc3f58487015e17240018001040e047c59f8ca507260eec1fa8a711c920d642659072845309bc08bcb29164e0c7c65040c1801a030464d84d5195e00040038cb109ba329c1ea8117071a009c1ba40c189aa0c5a006c00d09aa08a2006c0c100a20032060c713000600045948b270422085c64d8c99194216ec0ec8291078a0a240608bf1194a0f546538b3f023e3b1464b41e383c60822114c211042e326c7588c98840b163c27e419f82620aac5a2411f821231c2003c007195e0f645948b27017e015c08c8161194104661fc845907f9035600184ec818302bc64b80b118a2327a045c103192501c60be8c2280ab02fc7ee400f80aa003c64f8053194e0f1c65480511936328404a83c516522c9c1068c990c3628dc75f83b507f5015602a80010192001a02ac003004a0054013806d0e2632a465783c7194e139c1c68edc801f01440f34007993e083c27a8c9a800700ac06a8ca7001e325400183c5079a0f1c6568ca9088e0ec2001c003195a001c0078c950116324c03880c1003a008c0008b4b07ae325c0bc81091956128424284471952019479b4007803a008c00080a700a9000e0038c9b0006022c649818701aa329c20e800f192a01c406081191f8a018c64e82bd1989046601481188007001c64d80290006046611484d50411000e651800301aa329c060808b1926061c20e800f192a03640388fc5023232c414f858d0b9e20c2001c0d5194e03040458c931f0218d43518f8d000e326c0c3841d00e2047c7e28cd10005047e0078c9501b62ca4593881b09aa08a2003c0d5194e047c65884dd0116324c0c3841d00e2030411480071f89047e0458c93030e0354653841d00e2030408f8fc50233003c64a802b0052018c0328c9d19520f7c118812f0761003e08c8c9b1aa2007401180010bf6003c1ec8cb0801f035465383cf0232326c26e808b192605fc03080710182))))) (q (q (q (ReplayFast.packedGroup 6 0x1e5a0e2c051012a09bc050808d0fe2013c13182a9038a1d7c68b8320838b002c04f8095039602cc0e240a18e7a07540468fdf0c1202843a38f3f055102863f8860904c602541378511206e028439f4609811a29ac7ef451185520232238c5890e4510860b6867502d103a616a807f049102ce16a903a810f021c02d40a181421734296853d1cd102363d4872b011a1ea438c408d8f521e7c23887f10f6a075407480e706fa0144027848f0e861cc42be8eab08061be432b80b308be144404690871af5023602d86110c461c34210808d0366194c1824511815e02c4304442180b618447cd8623183e0c140be81b281673aac37c86570dda1ae42be848f0842194c182830302f202cc28881b28ca7014402786528f6b35b423887430f5311c43f88053009e007400987ff01e2351c6b88f2909461ea43da882d01ca20266758d43083a35223d4ceaf009e004c00e80f11ae2068402887a88fff1fc4028804f003a004c3ff80f11ae2068440b88088f531ea440bc29b1d560b645c047ff88e2205a3cfc79f0ce2037c23887ff19c235b43fc479f809e014414d82d903421fc423887ff00222e0c3fd4671809e35c47ef447180a2013c23890851e3e26e435a804b1fbe00444f4879f0fe216240278051054209c414d82d9012a09bc7be826303da360c084867093d3013c0288471210a3c7c4dc86b51a2e108c794404b88460752023c04b008d123616582ed1f7612324f0cc31174527661a984cc93a712fc0ec84ce930b2614636496b92be2564235896a930f170c0b64985998e050c09e8cba92d3114c208436d9f7e0d720c3c187083a34941b642c1859a0b02110c2210c5925561e78fa68d0306045bc82ad0d023de408e493b8b6a15c4207c40f127508d622d82349277103401746078bce1b4430384b49257198c36b84d0925301140fd492580d63b5a064c0bf04d60f64064826e922f025c05183fc92233b3458948e388ca118454748cf97aa0a92463c1691ea6189210fc04d043d231605f83fc8a13142459246bb8d76306a15ac10f0569225628d8fbe88371b3434681af1e36106c24a42b5856a0c12449c0670485217616682d105f91e763ce885d12aa03844fb488d98f61a32114c229118e039c4464147828e192c3238f0b1e1e2ed2448cf9318bd21c643888c501c603844fa4871919e21c4073889490eb346410c8d0c908334640838d72901f15b427647eb8ada09e45f247c59b6e083c6d947c185ba1eb23dec925022d096612c82551c410f9e1f38a6f12d2069447447b3925206bc49d47b183da40823abc9ef08911d0609e8e928e6b158c2ad85690ade03f20bfc17702fd181e05e860687b705dc1ed4703833a332a1b6c3cd06d91bc62c08c628dbf0b4c7b746d9832228ea367c2d31a45165e2b585968d97083c61043ff8aae0ffa355c0bf04cd1a9e0c68fc08d2f02a43e2467b87a61cd2249c13d09250e562f383948cd7017c3de462583263d2a30dc0b911c5076e65985288043076c0104127859e049a300c279209917fe16890728b2f1034828444795122a5c2338a9083a7111c0e9450b80923c8a0bfc0ab19e503ee0bf80fa88e3158455043ff8abe15b42b2829687cf0f9c0d381af12650f9e6ed88a887730ffc79a41178772068408b43b98b2e142a08bc9f3130a17fc1dc8a15022e28244f9847107ce166437786b113b2165c28581ab122e105406f87a313d1165e23883b907fe2852285c11709362822243c1ab130d11c633d83b9890e179450b8a0d0772278428f8601142614dc296850d0c363a2a1dcc5e5142e0f9c4ec811714120ee450985370a1614b42bf89fd08ce11c42cb8ea68c3716942d18ea48773045c50485e5142e09b41a583b8890f121c4f445d788ce203a243ca0d0bae224c08b8a091eb6274c2b983e713b206bc4c28ebd0b6616d450b8a05039a121c36a45d78c36175c08b83e70392224c4ec8a09122e06ac4f980ef01c6345230dc893022e28241f389d913fa186c310c2630cd50f9e08b8a0913fa0f9c50b84670c4a28544f486211e21189615386970c4a33ea34bc9fd022e28241f38a170b02119c2388a130a6e42322ebc117084d0f9e4f483e7142a15cc3d887b30d2e117422a8917140a27cc35385d713a51a9e4fe81171412377c36186b30eae224a288c6551f1a08921f3cb3d13fa045c50483e70a2227a45068bc70aea261450284551dd10f9e1f389e88d2f3ba44c243278bd20c9a1dcc9f3077227f2341c2091d6212fc267461b822e282422f8467142e39b41f3ca0d1b020f9c29c4601941a36044f445fb8a3a33ea238c471022e0f5c24580971d9111c608b89fd0906285c2fd8a1508e227ca1b9c19106e511c620181171412224c24886cd0d9e1b2c35886651d5a3cac20f81b718c6037c0718363142614ac48b851d19a61c8477384708bf7045c5048efd1d55165e28385191426098c26f852d0dbe151a0f5c20703d5045e08b8a150c0227842fd85970e45180602c88928bf7045c2c48a148baf0a9c63b45978a3e2832257c2f1000d10de2c082dd05c2175c2ea416188b2143a09ac58d1eaa09d417b8d7c822f261408b8135142e11dc50289fd080e15f42f385b308be144c2c986ef201210dc50689e90aea11645c38ebd13a6045448b41358a26045c22f8e5d026a274c16e868313b104d608b845f026a) (q (ReplayFast.packedGroup 6 0x355456f4a8b8b6a3e72544c5eb0b5924962da8924918b0e04748485b85ca2c122cfcfd1089514ce29988c48423167c29b821090832104085810919e9210e421838110b60004544813f19fd2a2668883811a2513b6015835c89b712ec27644d99512136426d8e7c951338bc26b8e3894e329c4106820f1c1d29c671382131bf907f626581fc94db02ac7a14a6b9ca20e0472748e3913e2eaa3f5c3d51189111e3f5844711c62a7251dc0330062000251bc0bf04d51bee37d8c111cd9285e28c8cfa942b3b946b14a138b6a115c5c947419d3a1d047fb4a099212039c4d24a0580d6019c623424780d6019c12349f788ee362a4b3c7a3113b407c0744747911e343a1d6cd4b075a22720eac1d50e8e2432255c4ab1bc2337c53647a985ea1ea2304c71d0c111b6605e86d89277179c49d471d897a27da15dc2bb0e69046e153811a858b0b1438e44ab926221ac0d7896685f30be425549fd85da1e223fac1c108b62d0406687f4847b08f45f140518b160142488cdd5122120960cd81990bc51d5e229855f0ad611dc3ab804e8dfb0b545c945df904a1bf42ef49f786a213324facb6b1e8207d420881de93e716344678c5283871c340e182d1065527c606b829e867312ec7b9833909fd27be2c6878893db116c2f78f00881f103c22444ed8abe15b42b2856b0aea13b40658103033227b2288c7130a0e144438a84cc93db12fc104800e93d338fc54349b98b1a3d140798816930b3c24067493b8b1a0bec23e85e2924b114c2e54919823e078a488c91115f1226e0dc832891132f0c382448b8916065c227486184ea2e8c08c889a90a7214459b483d87aa0d12416c19d0149207e62983e51679205e2f3827505ee3824152847d10a2040c16480291ec10146229805088f3114c25a8479062120262358407053a0a8416c80f7174d201e7f68be105c11ffe42882a48ff7081c83447f987ca1c9a3f8c535014915062a08f768143117405047eb888e11942358a8a8fc30b543dac07f08ba05ba3d7c5ef0382001a3d4c2750336065c44d82a48f4335e4152460f85da0b2c2c68c530c1e244a3cfced308751e2649685e0891b162c246416b8b1605ac2b8423784c608da3bfcd83042635da3b9d0571e7611f4368404b809605c23b6cf3b0fe91d7e167827505ee40548088c2a8ea7037c3a9475184ea0bdc7aa88510ea1181e2c286071cd91d4e3d18e7f01d11d3642887ae8e9306547e4474783aa21823a1c2ed0bd23e1c79e85e080230044492473f802224ea207c011081d1236008848c8c0f0044303450b8022142a39ec0110fd50c9e008832683cf00440f3416b802205aa398c0111f211cae0088bf080ab004402a469f80221a7a393c01112311c760088cce8e330044827471580222e2a387c01119790bce00882f28e1b004483d46db80221b6a360c011182d049e00881268677004419d46758022404a338c0112035198e0088bac8ca700446cb427b802209ea304c011174914460088ec08957004460341118022044224cc01116f9102e0088b5887d700445a540a580220292188c01107d500be008802e86070b347aa42678356372a10eccd91ec9075607380e3111107460d2830881d70b3c81d40a1802201fc3d190270db605c204fc303043a097c765409585a20cba046c0b907f1014e28c900280a3004423b8c6b0c0e013e23b8bec809741940b9403b8076074403990290815007e05f85ba8027359c081401180260234153801100263c9404640118022004c02580a10e4d00762f782d31f65004e0ea80eb00a6013c38a80eb00a6013c00f801303ea0254135801d0e9203c4028808d0382096c16985ef02da14448444053811a027c00e8a7108b639243b6874d0ea612642898b4e809f023413385ef0016014c028804f095631742ad85530aae15d468b82a505b20c4418782f104b61e5c29185110e863acc3a3451180a2013c1908109041e2dda255c08d05a2002c009801f1646172a133c08d0bde002c133851105a2172c28880eb08b61c3c25586088a2302540288013003e09ac0fa8f7a84cf0144027855b0aa60a82075c6530f12198c133873d0f12194c04686630026007409d80eb009e3b84338851119ca0c740848d068ce3004c046801d027603ac00580510ce231741068b568ce30234168813b013e0254028801d002629c422c808304920c7433842678026007409d80eb011a0b44005809f012a01442ba8c5d093229c422c80830492000418e82668ce3083442946638026023409d87890016007c0f68b2318ba126422c87a1100e144c6a64653811a0144027865303da3d9c14d82e90cc61d0c38e87470a261b0438c46638ca61e2409d84ab803e004c591808d0016013c00e80eb1ae212ac6a34653827618267be80510fae141c046804f003a004c7b3829b06260ba40758d710e861c7438c874709322e72288c0511a3a083c68f4267907a08344c241c588463c92050c7f900221fec046809500a6013c00e801301e233840ea86711a8e03940e083af1011023604681c520661444050820f0ee6099a050c0a100a23e246fe901f0426389a288c01f0a22004c0fd81c5011a147c154451183aa1dcc3bf80a1011a002c00e8511020e1f841338d3b0cc602cc154451180a2013c40f8d8684cf0144707820d1c4d071600f8013038a014404a826703ea) (ReplayFast.packedGroup 6 0x134c7df9067001615d406a82cd0412196c050901f07ce03a206acfbf09a6024c077834b01aa3efc693820d0d0634ca06ac5150a1a17445418a2101aa277a074ce611a0d02862e583c10491024e2ba8093013b002c75e40938126028407885b9013a1e8c16a87b5019a01a403f857501d221a41a884fb204e399c15f8d8917e503a60748093148103c62dc809d0f460b543da80cd00d215d42b0855f19da03c430484d10b360d4c1a887190a4d03c6078809d0f460b543da80cd00d201fc434835109f6409c0938d891e75049e04e87a305aa1ed4066806910d21c742cd855f19da158c2b080930aea048c33a86530be205ac29340f1812602865208eca813b027416a8575001612ca04ec0931e9a049c05083b10126117467c86d920320272050c02b00360d4407880a0824f02f40f4409d90d22272049c093013a049c265902707a6073c0de81b90149073e09382d50f4641843da412788ba03a409387a305aa1ed4066807f08ba2eb45cf84bf025641ca093c57503e50276049807f08ba0b54833871d181e073c00b85ff09a61fd409383151759024e0368093013a319c0f441cf8e3a0b5460781cf0f4603343da41cf88ba15d40e78ecb03e7002c18d41cf80fe1c740f9906708ba08cc0e741e9a04e0d4c1fe41cf8aea073c0f4830d024d0abe0f686570ea5027e15a80df1fee19b47968fc30d1a027c15742b588ba01fc16a87a302e2068415a47b185ba01fc3d8868d1e5a19bc7fb8d93109d1ec674982e10342097c3da80e9021e1ec249cc3b306b11b8605786e08de32a044ee80e712711ab623386ad0de131c619a8317201601ca416c3d7105903762b5856d01b931b62188482828f069c2328146968f16445a3880e96eb2dd45bd4c6385a615d42d985e91d6d16be2c385ae98a333f45464c178b0e305a3b7c1af2071106e072841b0aef3cb4358876e864f0a9c19344198aee10623b7c2810a9e3bea27fc27504fa1ffa1b6c58f09761c74266835709fe1dbc1b64c4984c6264a488c39512760292444c6570c9a193c3a0486983e607c401748658b120aa242dcd71103723ec434886510e62224431480790360a2415b466580ca0f1c7d4441f899218aa1b3c85b12222bc2112c263100d0886201857f08ce1bc44448f070e0a1c1c38486b10cca18ec795841f092a00fc11283670441176623384030de23c1c38287090d6218ec2ec8f2a988f17bc32d4c1189ce30423f3cf830d3610741e687e70c31216e488885a986f098c43b4191831e06446e448fd84c623f24c7c263131d13b600b84ec94a33d346b148418642086442047b38f66069c0d28a50951316245444c2b9a860e046a048b3916623d41b288da984b0f647364c2387b214f2610c58d05e21db4629459f88ae167a60fc5c1186d306e71783cd1c6930663ce852d06d5305e28c85aa83d7089c0f5468785aa1a1a5f2c2d500fe2f9260ac5391cd90dfe232837e981f419c01781f30c11301e28f8cd2897f12fc0f884d097ff16d422a8dd097fb073478c8c5e97eb15cc5fa49f193e215c25fac5b30bca3af25f8c5890bd616aa206c5e917950c9e1698326874f0e9c2064bed88ca2f3a5f3c467179f12445e784de823309d408c82c297cb11740f74be386a20d5c338440d881a1154574844897c325d40738adc8813102469c8fea952f2a5c1fa4bdf89c6420a48cc5890ae6246414d4b05805209dc582474d8d4a1d325ecc115109d2f2e1788788823709d4174811b1c912f26428859e91370b4c177889a978f16242b9856b0ade31ca444c8890de12f1617b87889787155481683c289f313e46629068977724ec33a45698ad2156c75e4027802a009c1ae9070823f0bf408f489380d6224a0ebcf2d0cde075a5d6c07f05aa11743d18bad02dd2ed623f90769767376479d47f98bd20bb480a8f870ff217825d6c0cd207d2e7e6cc903f1bb92d0e5cf8b428abb15746964bab81963f925d3c02d1a61075e7fb81d7109d2d2e484854913490dfe2338956843b039410e40a185aa028213cc279169507ae26181ea8387024c0e1425386fe094a4f9c2f113e5183e3078e4881933f8c06445d78b02175a39ec2770e79044640f8c530b1a0b4466187a90e1a04441244ba59d5e2b5a5d1d0791559284e034806d08991e4e1698a8a8efb0b5450947798f261de416e877c881f0b3c7a2433b8676103a5d0ceed00211ffe13a87ff05852e2e215852715630aa474149e18b1a0b3417b89e11e8915462018550845308a4433480f9562045c75788c08acb15ac2b2880e96b317a4629881f16b212125c1c52d12ed2e063588413156124ae067892a83d709dc0f547f58aea133c2b285ca8edb40d45ea829a8b27070422d87f50ed90c9e178858d064d1526073854917be164a32cce190426394a088c5e905da0cac772865902212df62e4824896f3065c05247a18f423d7213ecc3104f924962f7892496ef114c225407980f236325a5c58d16952d7e03580670126338a5acc58d05f61e225abc2fb01492d2e17d8101054905ae2d9816a968f0d446d7423d808a08f25a2c5b301f92cde202840312ad2ca678a8c8c964f0cfc2684b058b1a0a7c5ea85e295433d8c0ca81970bc51296240812486430c8468681071ad10cfe19f84a490f721fc62f887a953b2f2c62f48c5918a3a3254bcde507850e767a6839c951f))) (q (q (ReplayFast.packedGroup 6 0x2bc02d860b0fce0312056c041006e38c40188d2b08660f6a041c0311a5604ec0a1861b19ad01067198e3500420f5c36e839106fa00dc71880411c5e0f1c03280311a56008471683d7072e38dc38980a5032e066c6da8d7b027a0542020c0210081010e245848280830f84250865e806f38cc617803719ae01046e780311a56050c0218e2d007e00ec68584b8806f0edc0208dcf006e38ca020ce330042020c66b83d3076e0102054c4310761020e021808306fa155468540838062010c69586db1b6a0504716803f007612e203bc619083a18d4351883880e7034c5c840439c660f4c1c88042809300c4695818d03260afc6e7403d896200f46e74043876600dc27b8dce808312c41fd403787a600c46958021015e00dc3088623008204ec0a18cd70106006c1d5404187a600841fd803d8076123c25081b302fa38d201bc0af006234ac01983d30076008402d837d07f100c6077803119ae059401b4031806236d40ac8037806e2fdc5fc8b611c6500c601e8dcf006202a401b813b091e00ec37f817e807b04ec0a78db5056a00f4054861500ed00f601d861e806f00ec08e837d024a38b401b80410276010c1db8cd7007a12e2021c0ad006d010601b802100820edc0214041823a0df466b803b08d900de08e8041019638cc1cb803701da01243eb4037824a38b401b811d06fa00ec09d80730972335a039ce331c6204741c58e2f078e0e5c71b81251c5a00ec0af8dcf015e143459f4041823a01041cb8e32808335ec7188e33023a0df401d838b1c5e04fc020857b19ae1a843d387d71dbe01cc7db413f823a0e2c71783c71c6e01940928e2d06fa107471a83d7027e04ec0a88dcf073617f4214415187ae00dc71787130076008405781790fd23ff459f860b09b208b433087031c56029416d819717f636d209fc11d071638bc71b837d027e182c34d87c909aa2ccc26c413f80761a5c3d387d71f6e335a092c11d072238ca039c15700e504762138e32815b008405640fb8076120c4698e34815b0f4c1fd409b87ae0fea039c0fb1b6901060208696807738cc04d8cd70152017c01d8dcf004212c403981c7075e05d40c7818d1c6a38ac6bd80ad06fa0e5c1c583911c6e38bc60d8e2d083a0ccc1b48fa51f52093c12c8e231ade1f4a056c03b1b9e00842588073122e071a039c03b1b9e12c404d8cd7006202a4010813b015a0ff41e283d507a638bc7188073066e185432e839e818b1f4471740ad872238b41c58e2f06660e5c71b871306fa00ec6e784b10136335c054805f00421b2c71187d3203e28d40628d6f037238ac6da825900aa053c0aa8e391a56094c08381891af602b471a40c58e2638bc04d8cd70152017c01d8dcf203e28d40dc8e2b00aa060471c84d904ba255204dc13f076e38c4092803b1b9e026c0a88db502be34ac062816302762fdc5fc81071af638cc353811d015a0c3418d8e351c56388c1e48433049e02c434a413f824a0fd47198397027e08f43eb413f9c660e5c3d34125807604946e7409b8076373c010809b038e04962588e32813700ec6e7818d1af6041c04d40ad831a2f5406b8c210159047601d8dcf004206340e58183030238d47158bd505e2035c056cbc90905026e2318d2a807700ec0d08e330352042c69584dd013602b407781990276028c6da8e35019602bc81f8e2d006e24d414e81250b12366458384290856335c1f68c71075238c2056c1a10465026e0d0885109b900ee0d081a91c6a042c69584dd019602bc2b785630546335c018829504ea09dc715903f1c5a0ab401d8e2f183602b471a817d015e04fc7158e3502f608c47108259023900ee0658bf717f2040c428809b1b6a04fc6388e310682142c6fc823100763882156c0cb207e38b4018837d1a16155437288511c621a4c6da813b18e105ee0bd80310d3a20e2151c1a1021634ac15184dc823b0ab40308469055a018408e86810c8211ba18ace2b0576388215fc3db1b6906a60d48dce856b2d946bd417ba07e38b20bbc7df073d02b64288db480eb132c3744021814e2fdc5fc80bf017202f47118cd71b9e017c01880ad1c7205dc03a821300b637e41be817b0d963a8415a8e2f1a161a1426580210c2e388449c824b1c620f1c7b542b5815a38e405f8e230172335c0bb80750d9600c4053805b06fa30420bdce3302fa05ec71a87031c5505de05e8dcf012e08ca056c0b919ae00c405e8dcf014e05dc15a8e35015a342c03a805b035313740858f2f1a5502b671982b51c6a05dc71680bf1c4602e466b8099012e0e2c77181a90aaa0cc42188e3107960e8c117861d01590ad605e8dcf02fa02e466b83d1017e388c12881770bee38b2119c4dd021608ca03ac60d0c2e02e466b8031014e01d2157c2bd1c4105de3e88e2f079e02fc71182510172335c02f80a702ee3dac30b868484671a946954177817a373c0bb81791b6a21446bd421196d22d9c2e541f38b1a233c6e440f18a3203c20f4c5751d6d075e29b8e8a83ab09cc2cc8b4f1ab60abc37c41cf8e0a06840eb416b8b4e397a023c04709a1049e0c881ca81e316242b985b504da360425d835717c615c439f89d30b2d03a62c385a881ab0754456893701c2276a050c093202e024c07784cf0abe134c7df9067001615d405082d10b9608241e085ff13fa084428a8d27041a34ca050c09301de) (ReplayFast.packedGroup 6 0x290a128c9af053226a44d8424f88c22592125c263114908f627386f31cd908ee1318996832306447e04221844208ec58081151b41088611d8221048a2c7c5e88a7517fe270211dc24508ce2f9c24886cd1e5a08ec08b90791fda07b43dc8ada84773cb408b907915b9088611d8bd1044108ee23384910d9a3cb45d189e48443092c09d822114b608ec2c38519091e17b474742218496088411e8c0717a2296211ec24b049e09447f787090c7608f2128c2dd180e295a127c46717621ac43348ef88497091423384910d9a3cb44f590791565091623385411e2108861be852d036e1c2431d8221047b3ce445a423b8476119c5f384910d9a3cb44f39079155d08ee5f389448467161c600422f884617ac28f85a910ca16c2116c45b0df908a62118f3e80870f9402141fd835e10620ebc107056106362af818c80f30b5403c417f8bde05fa0e5c04f0ee5071e26187fa838715d459341b380be29b20d8c37d11c506a68388652831f163440b418d8aae15920c4ca130675060e144827c830301340fe417f812e070a0bdc0e11e61034e28c80d282f32aac4f4894082ef18ac09941758a922b4a0b2c5e50b0a2f120b1c5fd03ad057e2ba8ee882af0b2c176858b091a09d40aac7950ffd05465978ccc80a30874569404f98d624ec1888151009e10ac0284151809e01440a8851913ee13a42d3893b0b6a31ac2298675072a11dc05280bf178e112470b8ba71ef5054602784770bce24ec63586750eae01442118573063e162c2da85fd050e0a2c41e8500809f163402783d90a72013a0a7cc75070231a20a1ccd9082d05061d6890a827f16341668750827b17f42f2828b13dd04962c282f704ea047442982a4823b3c7c17b82750c5e035c0f940e98a3203a207dcc21160a0822076c4bb1f7e026c4fa40d39806161439185fd127615cc2d9826d0672201c3998675067903162f382f713dd02b606a836b06ca222a055c35b01373f5c267409184ea1e82044c23b00162e4a043c57f1ed9020e25e84d0810339641098e1c80ef0bac39c401b8aea11541a68e4905d204bc096801b074e0b1200dc01b19da303c32984bb0a4d01ce049827508e901c608b805b974a23ba024c5130b31010622c8d94807f231474c83811d3e173c751403d85ee1ffa01dcc49007609a41548e571ca60e5c294403b8a26270a019c45d0bd23ae48388bb5094a00cc01cc1bd014900de2148c86806717a422e9071006600dc1698a3705e20caa01bc5e9204e1b3c2b384a50e6100ce63182d30bd211740fb807f204e159c2b4855d074a12943fc870d1ee20912018cd21042634d2010c0210432084c70f40219cd6085c70940039c66000c1c58030800700cc0018dcf00420e84719403387aa00c671980390006373c01980371c6200c4695803b00422e4403980d7075e36d471a8451086608a201cc0031b9e00cc0c68e33172201cc06b84b10006373c01081cb1842167c07d40339af638bc01b8e31006234ac01d8033007a00fc01c857a807f00c46958d7b018600dc7188e2f066e0f1c01d837d007e38d430c81770c5900fe00185f31b9d00f601f8d7b1c5e000c6e7841d1c6a38cc01e837d0be500f671780031b9e00dc718803b091200f421883bd0d12335c3548f9b0d2d00fe0188d2b006635ec06180371c6238bc19b83c70006373c01d8e2d1a1601dc71a848908621a64344403d8006373c2518021013500e635086a31dbe184c0439052800701040be80371c6200c4695803b000638b401f803d1c6600e41be838b00b638ba01cc03d008200dc71880311a56012466b80ab007201c430a4049800601247178d0b0105012604080491c65020e01e80311a56000c716803f008205f401b8e310076016e05786651f36016a024c03700422fdc5fc86e50686006c01583d5181a0efc61685c302b60122040c0371c62000c7168335008200c46958db50866124c322822f062d012609b8b87010100f604480311a56000c716803f006e38c402083c9007600f41be805b0c1602447178b3f0fce38cc6bd83970106012471b8e230e26015426c403d800638b45fb8bf9007a0e146858e3707aa0de427384eb1c720d1412e8257062900f60018e33011200c46958e2d007e00ec02d86110c46109c01e813b01a9012601b8e3103261b9c0244091871638ca041c021049e092c1288e2b1c4238e403587ce800701040be80311a5600ec04180031af6024483e8f8d0caa02b404480ec815b01040018d7b012200c469580c3006e38c41e4817d00ca00ec057863e812310740624003815a0df404180371c6201041e4817d00ca00ec5fb80af012236d40c9811d1c6e38cc3e880031c5e10c419b8d790c4a034c3708665091e11847d2836f09aa149c2d08ecf07e9034e0348021014a0f6471c825d04ae0abc71540038fa238bc0488db50342000c01b8e31015e01041e4817d00ca18c2001c0d3032601a40188021014a0f6471c825104ba095c7118e2b1c42290415e8c1d05a6000c463411d87060312048c0af006234ac04180371c6201041e4817d00ca00ec21984930c8208b4048865101db06c417f82611482388a056c083015a36d403480ed032600dc7188041079205f40188d2b0076008401980af00b6182c308869b0cba188c0d980a507aa38bc19b857b08c20e8a076c041006234ac01d8d7b0066)) (q (ReplayFast.packedGroup 6 0x2a7c2f28a4f0bea0bc415380fa8293098c4c841459dea2e24348413581ca15da097cfe501dd048e369902a8227144c43840b58a4633bc293408588aa172a03bccef101d01ce7c3874305963022031c3d716f1018616982eb024601dc0b6816f0dc60214674405f92762cf41788c53103e0b2c489801102fe26e202ec1cf1981006e031801b109a216480e86ef00be201200dc0b50dde19bc02e884d0aea02d4377864900361e2c16680610a1e21145b8876b01262012032c2751e8a103c16485c3165e0c7a00dc06300360122030d00900c220dc22a880480c301840328c3280bf204c032806120122db441b866f0c92017c08b805d16f601cc3b5401b80361fca02ec12f022d006e08b86ef109a15d4804866f188a044c09a82cb0f16006c422892502b9006e2e6900900c6164402e806100ca10e4402801b106d04d6337812f988a1f52089cec70faa15d402e82751226392417488590bd22cf42c68c53125a12ec3c587f902a102d6024806382b2018c3ba81d300c6018402f8717034a03840a286270d22372a031c117016a04bc42a806302260bb409a814901ce37a418d87cc8293203456987e5062a1afc5b840b580c604bc42a8113016a018403287690ec22db4362864f188a1d5409ac5e504ad04be0308065025e191c7878fc31866215403185e50b0a044c2b980b500161eac62287cd059a04d47aa8f451c12063c5978807056104be08980b500c2017c0a4812f0ed21eac5bd880c829302d4176806100be1d640a5879a825f02d4030805f025e052418b81a50e5904be3a7876106621c42031c113016a0184032805f00c620fc3b8881d16da1b1431e81fe80c704bc03181d302262b4c419806100ca017c5b686c50c7a0c42031c11300c605760308065106e10f44154063909a1b1432788550bd6002c176806100c61fcc5df87d5059a196c402412f816a1dac176811300c2019402f812f107e1fdc0d5879f080e20c2097c11300c201940978b710c8e3c3c21c8836825f044c176806100ca017c3cd87ed08721b1431e814a8227045c089812f05da1fdc180815d10962dc4325881d0d66039c795883082bb057408987dd059a2154005815a825f057442a8573016a002c02785850bca0acc52182cd1eaa3d1417b82751c1204bc2228151056207cc279878885670c040ae82ed05661efc3e38b7101ce192c35982da856721542f2857305650c060ae811310aa15cc05a87710eaa1794159c2cd170e079e7aa84411c1105760ae81d3816a1daa0aec15d00c2017c0f3804f022e074c56941e78226018402f881d03ce19f431381ff96f61eea0f3c11303fd0576089815d10aa01840318b710c8e3f0c62282b305b21eec5b8863d0daa372422f8d8e82bb02d4176806100be05743ac41d396ea31120aec79b188a19f4313814b96f61f92089c2ed022602d4030805f00c61dac3ea87f3177e19f4313814b022d044e089880482b7114c6ca415985da1fca089c2ed0fe6215422a80b500160b346ca81130ed621140d58b710c7a1b5424b411388aa215400582cd1b2a2114233882a816b215417681130169054e2db85710586399c06d8410820b039456940b5816a0ccc03e40b5820a02d4199806100c6054c3c88bbf0cde1a347498787035e1c5a0a9c3330eed0416199877a816b0ccc0ae8fd5020a02d46e48f4f05f60174052806100c619ac6dc80b705161f1205ac10502ba0ccc03080631e9e19ac0a981591b4a02d40f3415980c601846dd806100c609a46db83010ef5054e082833302ba3d3c335819d1faa16142d9805d090a115c0a9834900f602920a9c4430ae601840318571050e36e2082c3331e9e05740ad833303a63f542f2857300be018c6e4819519b60a3465a8bb3151605640a980011992041438b415d86660184032806302ba3d3c6de415d86660cd40adc5e50b6615cc0ad815d0b950cd6032805f00c63d3c66e4333900a024c42641ff988a1eea089c113001602ca089c06500be018c19981131fd207fc59a4333a0760b3c3c087750e2e039418d877685db0bb442a833305a6002c81d433385da2154199811700160cd419d8336866b018402f874b0e2e0cd43c2433b88b2374219bc06100be1d743948801066b2ca45bd433390aa1e94396876101c20c6c199431780c2017c188cb7b022d0bb61768311062e1d1418882ed062e20ec3db8819066303945cd4317862e0cc43d283150d8a193c622833382361f1a198c11700ca01845b686c50c9e1b0c3598b9b0bda15cc7b480e7188a1c7c3888ecf0e510c5e18b882086372ef462243178e6e1eac4068f9502361f3218ac06100ca2db421a880a86230bb442388331046101c03080650876045c362864f188a046c52142ed90aa046c176877717fe1f0a176c5ed0ae6204c3c9811700c2017c622867d0c4e2dec176430d89d20822176c75d17fe1d2a16dcf2b0f9507360d781cc858b34d40838d82857f045c7fb889884a7094c08b42bd975e092215acb1111de0ee44b6427b805e09ec62c42b1968a0bdc2f042af83f6091a156c5131cba272a151c9a51d5e221214ecb1f158e024c4e442998372001a14ac517065d09f65ad8b5d0b9507660ec8928849f25ac233824e84ef03bc815809d16d50986315902a84b32bc451982dd14c1095e2c682cd1eaa0bdc7a28e09032e2e842f042539fee) (ReplayFast.packedGroup 6 0x102c03d8139033d031e0d08494807300e4063803316b100e609e8038818f0bc42f480c7063e11f422f85130569031e2c585e90bc2270416880b70fe2162c2f485e10a6a0c7c019817f090900e659e8039103e14e201cc9c100720e5416882f1127605fc05280b7804a005415740398b161f6c01985910bd20bfc1788c53167a117c01c81111542031c1bd8cbf0e6a02da063c5e900661f6c088803918a60bc417f80c68223314c2c581570f5205dc08840c788be162c2c88aa109f202de21685131d2a367c6e18c431c96031c521889904aa0ee4321403998a6207c77580338066013c2c88039101e1154774842901de405c5b1403982c22702019c2d30386314c240847f00661c3401c85e9095d00ce2f48033016e0bc436f40b785a6070c629848108fe0292019c2d303861c3c169880f0066115c13580b71e0605cc094903e8387115c6404179805e149a0b0c5750bd21e4c0278591085203bc0b081ed009e15d42f485b3038605e42e490170a2601242c681e718a6357c377845f087e1324796857104a60afc13883b90506243a0bcc15f07c6144c0af816103da05e20e1c16103da15d422a8ee90a260f8c0bccd4d12f60f7c4be4161809e1644289880f18c603bc0b08353085e05e480b8d5e82f30584263880f02eb164401780b482c313440aac55f097610320a9c5830aa1053628f872281830b3c6ca408b84720b8a03bc2fb04f207ca032c5b31ead00be407803f00ee0db42c782b3011616441548591005e0192045c155029900fe2c784bb055a0acc661857504ea030439f82cd0b6e01dc08b880f012600fc623816108b205d404582f50ce9022e66182cd0b6e09d42b881531eba0b0404880db0cf2022c1e14175812609d42db85750ae2100402486f90cae1bbc358851309a2070c1a580db1ebe0b640ba817908262b7a0bcce5d08d62b3c2a49001125d05d6209824f129103060f881ea807f164421285b70126094413a82cd0092144c16480c1007e05e40ba824f1292255c1bf900e849f1524564417582ea25620bcc95d1c7e2b2a01fc4830b6e024c1288513007e2c340bc879d1ab905e62308178807f120c0498513007e119c0bcc175049d00fe2be85b70aea09d42b8840100921bb4756830b0baa3e8c1b182d90a563d7406d833f007d03062418591084a2a3422381791aba030437842c981260b342db857504ea15c47aa89170b790b1e169800b188d0ace08b880f0566024c16380490dde3cb47f684bb03da13441a586b1134a3be44d642c78566203c049898c8567203c08b82b3102a0b1c1648a2f05b62694174c45900162caa16dcbbb009229743778f2d0df2195c337874115bd0b26163804905661be432b8ad3059228a4133857d048a30f450c873b14610b2608b80490dde0acc79682c71fee038446642c792a20ace25d82b103da13441ab834b00ee2d1c08b80490dde1ac42898549097615d42098ef908022cdc3b385b50e310ac608b80490dde3cb47f687bd0509055613a82e90596055203bc51b097613341a5811700ee01243778f2d03da09fc2a78d8117010ab6676880e84730cb411c42518aea24aa00dc01b1e6d08e600d8ffe840f0f942ee805681e712ec28d84cd112a03cc389851b1b0212ec2ba858f06960d3c1aa867100161ff412881c70632144429580d701b627c4067820719a61c8c2fe85ab0b82170c5b582ad058e3f3c11c81c910b50ab682482fd20621d246b88e3d1035081e1a780f30e260d54338858f0aea12ec28d8251038e144c00587fd0a220e44103425181e61c4c28d858f0aea12ec28983890bf22254005834f06aa19c43fe820710d22722103c0d7019e351c47b40f38976146c7418391099901962c784bb04ea16dc2ba8c72805f163c0a6827512a613bc134899b005e0ac4079402f8f1a14a44e4880f1b5e0d5c2718b470b6e09d42c78953040e00bc39f89f105ea0b6440780650cea094415642b189d213bc4a9858f04ea16dc5b58c550116150c75440f398aa0ac2032c5b704ea1ff417b80f300c90ac66148b6b011629aa12bc1c91be507fe2c7853b09f907560ca81971b9103f607e8fb1046105ae0b58e6282970a9c178814a83a7045c5728acf11c23e5451e41cf940e2b9c51f8ad11f2a23da0accacd1c7e258202dc9b502b2016c0c7c117101e024c0aec9631c7e2b3a09ec3ed101d016e58689b502b22a7c09e805a81330264331413d87da2aea02dca9f00b6045c5338abb15c6057441a8eab0dee18ec0c782750279063e57c89610356126a0aeca39159a38fc4b08abb0a26075202dc11700b6057408b81cf031e247c0498a24839f045c54a81cf03da3fb432686f90091073e2f4889500ee157c5e5418f9c7e28aa0bbc1771c91057602f85e904ad056658680fb161504f680a8652824b15d402f807d0c1d03ee08b80fb02ba2b3c47085e50b0a106c0c784d5024a2b8c7ca8165147104962f28585083608a428f813d024a0564521418f82da08a457d416d95fe341457c415d81f605b407d88a102ba108c792822914cd05760ae816d14bd0576567815d02db0bc466982a70a3a052a0aecf950bca286c12b899082b317942c2841b1f2a2b8207dc5e513ba161407d8a81115e106c5488a9f01a603ec4ee8a81115e17942c2841b15222a347ca80c5143d052e2f285850bc62c14104876c81f7)))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc796851317a62cb42e285c70b7e018407f8fe503262e5408481d7057d03fe2898bd30aea203c09081010fc22e54084888081db144c62740d58146154c2ad80ec8157154c2ad80ab01462cb406a80ed863a0c4c07f829e81ab02ac0888b2d0ae623dc2e385bf01aa0ca40cc809a81ab15d42b988f7104e2cb42ad830f01da32fc10b80d481db15cc2ba8ad911ee283c07285c50aa6171c2ac828f0326066c08087ff1fca112c52380ef01da2d3408a81ce822315cc47b85c50b8e16fc5e98109172a064c0808fe501de21c410840ab8ae6025c2ba80a504de207c05580bb86e20f6471d40978ae615d404b80bb022209944e185c50aea203c0d488810a2617142e385bf17a6042c08482110e022e52088c0bb012e15cc1548c4f0222144c47b41118ae60aa45e0810b01361a9442440f18a02209a076c5750ae625ba055c827015503562ba80d516de2edc0838b5316a103562ba810b02122d241308b728137026c5bf40c591ee086c02440b78aea262a055c5730a6e1424647409b82122f02042c573104d010e1478b6e808302dc0218573010a031404d80ed11622a3402080d51fee19cc31480ab1506323449e40ab810a02ac05b40ed816e021408d811101aa22c4546809b0082288448e8a1d191a1adc0768d2e818b002c4f6408591622a3406280f1010a026c09e80ed043904f602180b7126e030450e40c5810a04f4062809b01da089209ec09b010a22c40768fed0ce618a45468f65149903c652a809b010a22c407081a501da37d414240ed816e07b43dc8a9e8183116c06040c5808622c404d804101da03c45418aa501ca013c0628a9311222882078c043016e17ac60b8a9e81db02dc15380431162026c2f5804101da294c55285b3153e03145108237127a116c37e899881db2a3454f80b7008622c404d87b904da07b41a580d3150e03942018142813702dc021804113be026c4f18a9f01a7013c069409b8136275405b804113be02ae2fa8a9e8137010c04d845914fd026e1318a8d13b622c404d890d191a3bcc0e8409b816e010c54680c1139a10dc23589dd0b6a056c16a897880a7119c3104043953e010c02080b700a62a644ef8a83152622c47b480e50d6222443668a2102ca046c55281cd14a5014e05b8053084e16ba029c8b1016e014c28c826d0bea010c2c48573084e03a42dc8339088e120c076828f1b3a026c0848256808702dc0218a9f0bca02ac21380e88157010c54f80b70bca02ac3be80411532277c541814b02ca24f45298a2101ce06ac1318d3e8157010c21380b7153e179402080e91331010e09f8043027a02dc22b872f153e09b43dc8519097603c40554043827a02dc02185b50ae604fc16a8a8b0b462a7c04dc0b70ae609b425d809301362ce419e87ef100e41a209fc13d016e010c45882a701de072406a87b3153e14645208874827b02dc02188b1054e010454c89df1506294c09cc1af024b04d46f34043816e2a7c042826d0f72146425d8c17009a170439780f117d22ce477b833d0eb61fbc0218188810b2a8c020ca7f016e2a7c0208117022224fc4cd82d10bda04942b9800b05d2021454d8a95150a11940738a9d09bd01060888125133602dc08b893f14aa031c51185b7059a29fc0208a9b0f5a099c16c868d1ebe1924087817b116104464cd811114fd04960928aa88253074409a868c81d716dc075807c824b049452a80b709aa29fc094868d133605945fa88b104c60744486891d04e62a3462d89368253266c53f80b709aa059408b80b717ea3cb449f8a2320f22a12092c0b709aa052a060c5b7018104460498a9e80bb14b42bf805c818f408c444870a80bb0b7402e9022816f2a9c4cd8117153e29fc02486ef0d62024c49f8c51150902d62f7800b0459012e16a87b0807302d40258039013338fc08b404b80921be432b804b000e297401c826715a500e602f811712a2017c2898b4b00be163402486ed0dde026401c82cd13c2060c01e40399e5a35b405b81ed007212dc3de897302a6256a05bcfed0f7902d602f896d022e38fc00380490df2195c0258ad304ce297204cc02f00e1017e05b80710126203a025c5b30bce02d422d80b705aa1bf4063893b0096194c561404b816a02dc2d9845b0bce1bf454f80b5016e0df42d9845b0bce1bf4027805f01320b542768359207e01fc0254099816a02dc16a80c7009e24ec04c891106fa16cc05a845b0bce02dc37e85910a4210ac0d840c788b6320205bc2a3022d02d6038813d0bce001c05a85b3101e196c16b8e0908be00bc02486ed0d72144c05b80c712f2260c712897c818f152448389031c4a23fa05bc9a5016b001c289859100e200fc09e8b8a80f710ac558402788b20fb4013405f800e164409f40338296314c0198cd309d22cf2019c2a705e20a6c81e8bd4800f001c01985e90b1a0bc401f87888073164440780b5099d00ce003899f006600e40ba84ce80730554003403383da00cc003899f18c60ac2019c125000d00462f183e50bc1001e01c8033103e0bc4629800718ce07043d7805f12761c3403d880e800f00e41698007016e001c01c8c53018e06e459e81bd00221b04765880e818f001c01c8c5305e2207c2f48c570e4e065c3f0880e800f012437b863b18a6117c01c82f1103e00cc2f4880f00fa26ec063800700f711741698ba904d6) (ReplayFast.packedGroup 6 0x54767409d802a2e1a04dc01516c1025e00a8c5c811f005411f4085802a077a03cc0151d7d01ae00a84b280c700542e54061802a15c202dc6cd1e7225d2026cbc307aa3e3a01dc455000d009600a89ec803b00542f7809c800f001c012803b00160b4c2f6804d03d2046c153889b003a016c4018ab9064e2c345f38ab480b7001c012803b0016334c2f682d3009a07a428c8abc803b00742c980b31e9100ee01d8a68809b00ec0128a6715c6237c5668a011f2a046c51c403b822e00942c4803b16020534020804d00b221fa026c03b004a001c05985b703a500ee0038b01007601340498ab9161a001c04988b9000e024c567876f1569013658689b110fe26843b789a680772c0417f803b136205240a2887e8077009407d837d000e024c1fa4025960226d40c78abf000e2c0c04989b6800f2384003880f004a016401d400780b2001c0268041004a11c428f89b280ab147c238400780b20104012804d000e08bc4b08007004a01640208d050846016c02a89d7140606942bf852d0d76330416c89d1059a1624544818301210156003802500b2010411785eb00b6123c0b68a67018e28e401a8aba809b009402c8abf00770fb40204025804a001c01d89d7125e286c52e80e70a06297a01dc03b009200ec131814510cd012613184868077001c53280251486257c08b823711b900964b1803b15f600940248b0d160226d402682d91616005413a82c1044e3d746bc8cc3059a16dc2c48091053e060c3dc87fd04da036c395404d83560c143458ead1e65012600a858d05ee009413a85b7009a2bf465b8dc9009226c2026c0250076258c0d58b0b002a163417b82750b6e001c65b8dc908be125c36a865706120524024c303058202440b284f302a100ee0038a68804b001c57d8a6900921bdc31d849b0356258a003c025000e25fa01ac0150c65001e01d80351616001c021c2e9101d00ee01d8a00800f001c57d403b806a05645854007800e009601a815d1615001e01a8b0b000e00945864037826a1b3201ac03701de045c66982a71e4a109c019851f0906237c01a83671a9100de0e2804100b2237c45c82e910fd00d607080e51295009612289f8802b010c01a85750ae6080c01280150b8e0e2c01b803b009a0f6402a8249048202e47f085530ab6171c2df85e305f2331202ac04d07b214ec2ba85730072270a026c38b006a141c2ba85570aa615cc026403b871600d428385750aae154c2b9803b009b13f4413403b871600dc01a8713004a00542ba855b0b8e16fc2b9870307d60cac01d8249048202e40f08063045500de01a85070aea155c2a9857301e100d601a8043072e00da01ac025002a15d42b985290069010e0128beb002a084c61a4037804a005401acc3b04262fba012c043006e141c01a85750aae154c026806b004a01542808b53019501560308036804b00dc02680250a0e01541cc406b8e26141c00a85750aae154c2df8573104e044c71d850107b20a2c15486df05320292030c5750109015607b85730a2623dc083810900c2015407740618ae62d44258842880ab144c38985070b8a15d42ab85530ab615cc5a9902b0246140415280cd00f22c8440883d916ae14f2026c037004a00541c58219186900de0128037071a0e2c6434037804a0df401a85c50b8e16fc026839900c2084401b8b95051e005402a8c3a80c3005461d857516a601561078c0a806f005461d80b118ea041c820860b0fce322c2508036809b00941be8035002a15d42ab85530ab6171c2df8573072e30fc315852309aa0134154902b00aa0fac14a832b0a0a27cc177820708f2023a02acc6f16c6041c0c38c82809b00d40128397171e00541478c05041e30d2012c04112a600942ba83d5174e3b8a021c04d002a15d42e381f7174e2c8c1af83bd057900d62ba8573006a313c2948397189500d600a8219184d0056021801512a61f4401a4043802a254c00a8573008610ac6434043802a01042b98383085631ba01ac015008215cc2158c65070a321a012c14f07060ae200ac035002a01ac0128067189a30e201ac5c50b8e16fc01a804301de407c18e901704f9010e01a901f0ae60c7404b403580c200d402185750ae62c7a021c57300860aa44078055022e012437786b10072141c2ba809b16aa27140728c5f173a26cc80680b681370e5c3d18bcd017604245c7405582760df42ba857311ee2204407839700fe2d0a021c5750ae6010c03888f68087026c055403581de0184283837d0aea0154021888f022e15cc47b820104be17142ba85c70b7e2d4413e8849051e0bfc0628b49006a1fa42a488c8808703bc2e285c70b7e010c5a8827d0212032e1478b488087041c0858043178101562b9805511ee15d4038405581de15cc02a8429179a042c5b1405581de01842e285750aae154c2df8573072e12d4678819b00aa076a05dc5c50b8e21445d5409b978217142e385bf0136042c0c9827d019604ba055cbc10b8a171c2df809b02161a9413e40378ae600da030c57300c219dc07680aa812f070444b4061815603b403080ab012e15cc1be85530ab6171c154830f0a2601245e986ef1e5a03545ca82a501fe04242dd82bf017613fa06ac575051e040c605862b041a2fba030c0ab06fa17142ba85c70b7e2cb406a851300c203bc447821081ff075c5ca40618092)) (q (ReplayFast.packedGroup 6 0x2b72041c02510ad01ce0128af480cf0094524405f804a2c9202cc02500d2016402f8b1680b3009403d805880bf009402d82e9163d01664ba80591492013c02f8b2480b700945634059804a045c2db805b000e01a40278b251c92043c47b806712ea01cc58b8059158d01ce070814680cf009447b8e49021e0aac034801d162e009402d800705fe013c5928af500ce10245c281ad034614bc298808a80b7009458f8025158e009403481170126016c4ba4071804a024c5f0405b804a01a416880ff162e01c4724810f11ee009409d804f164a05ec324805b15e901c6012806905a2013c524807b12ea03fc038404f804a01ec0478a7b0106292407680250122023c53d815f010629242c682cb009e17a413a81e700e5020e01280828123009458f408f804a045c04782f704ea01a47ae810f00f625d40278b1703562b7429f86270d22099a034c0251391013e012808f00f6272417b80691276179c02782750b1a16cc7ae80910b7a03343c4408f804a2924041c11700f62b745f0850315e901ee012829c80e300945928b1700bf088457a404386a2020a01fcb77000d00e680c8006805f098c4ca4025805e00e40128ad315be0914564402f80be045c80b8d6c804b00e401289cb101e0094038803901262b7c04c8976804b01c4012802f0b22267c1f68178804b009401785130b2201ec1f6899e804b00bc0128513007e263408b8a09173900fe01780710b6e0b2c623899e805f01c402180250a26165437c8657005e29744a8826303a22332017c071004a00fc2898117005e1524499402f822e009428985950dea181401c82631c7e25cc5c18546804b203c0388093004a116c16380070a26165437c86570dda3ab437790090d6200bc11d89a5132e0c247cb81a1131a0b3c183402f805e173c28985950dea181411d8546805f144c2bc823b0c06265a012c3ed00e216440bc80710b6a144c2c8807b188e00943b180710072144c2c8802f0856149c29b8ea51832357a046cc3f16bd01e6080800680d7112400340698bce3d1a00ec0b50039019e592900515e9007600e8ac280cb039c48d405988b2025a01ec0051186108c016c0590081009e7398e6f086636fa00cc0dd0e29001601e8027009e16142d984a10da201ac0028d991daa0064058806120560a1c1498f7a8033161401e84a10da2013c0028d991daa009c736806b07b216cc2b68019005a138406681f70f2d00b601e84a11cda0f6460a40198ada16cc3fe8c14800b006401e84a10b0a1b4425880050b0a00f42508e6d07b2006401680270da201ac2588423009e17ac0908e0902d218940e58ef700ca21e4624832080cb09b460a4005800a019c5dd400582d200140348674805b319c17980b916810066013804f07c600b40f68019022e336443d40198b0a009c00c803d09421b4403585fd051a12c4420402d804e00f42508e6d07b217ac032888113562b5c4c08f951c12262a00cc03d094239b421180270b4e304400c802c80d70bc4355402d80820f8c6154019807a12842d38e6d07b2108c013802d030200641ae80658f72305200cc03d0b4e1284736842300320192016ce6d005a1f8c032c0c9061a3dea01ec0271e4a09a449d803d0bd61ad465c8a7105160a2404689ee807b009c65c86b503ee08a40208f2504d2132c2f580e91e8216142d983771676019403c806b20761b44364828d0079019665c80271e4a07dc13482290082132c7a085eb01d20ddc59d8b6b18aa013c2c285b30b92181c23e8489020600f476a80ce807b33c461b40278b6617ac01e802700ce048c0474027807a009c069862b016e39b465b819d009e122424f81030c5603f403240d3816e39b424f847b196e009c65c803d0996034c1f8907116ad034e05b803d1cda127c2d985eb0b0a08b4027809d154208a4020802701d2227c65c84cb091203bc4218946816f009c2f580b701d22cca05bc0d5093e11f40698027007a013c2f5862b020602dc032c13300c902de16a80b681ab034c01383d91e4a16142f586d1096a172450280d507e62d5a06ac02701a617ac25a8cb90d6a16143688323007a03545d3862b105e16cc29282bb12d2032a06ac0270bd60f640748c1481a7009c1ec803d0bd6129c2568607187e03a429c4027894239b41ec80d3007a12c425485b30bd6023c07e80ef009e108c250858501aa010409780271c122a844218942825f0d64013c027177503f616a906281ab39b437d87d10dca304427884cd174d034e0698c14807b00f405f803d01aa3c9413740d5807a03542e4849d048e39b407e80a30d3d03f62e482470b0a0bcc59680a481ab0354137408d8b0a16cc65b84e109d2004c65f403d807a2df4121804f0b0a16cc2f5809d01f9019607786c719e221ba01ec0650b921164120808d009e161461885b3007a03f2091c5850172127c3688e6d07b22d5a046cd05072a0232032c89317760194090c423094202e461283f880cb224c303847d08f602e40524015802a019207ec01501f9044e00a89848223005413b410b802a201a084c01517c9041e00a81e2820300543c940ff802a249207dc015168903c600a829681db00543074013802a004a06ac0151dd1032600a80c8819f005428540cd802a0ada065c01509c9031e00a8718818b005475e40bb802a180205bc01503dd02c600a80ce8157) (ReplayFast.packedGroup 6 0x920e1c0011659047e000811e838316bc01241bf8002259a0decbf1004906e660b8024836f00043a641b5923200920d9c0010ef106c60008a04835b000481241a9800222720d3c0010759017e02f80248347000481840b3816600920d0c0010d4d067e0008724833b00043c1419b8f7200920cbc0010f1d064e0008798831f1c8c0124189800241220c3c001172d060e0008f4c83033fd4012417f9faa00920becf3f004905ee736802482f337240124177800229e20bac0011f8105ce2fe802482db32e401241658a9600920b0c0011481057e0008f2682bb32dc012415b8bf200920acc4230049055e2d4802482ab168c01241538bca00920a8c5eb0049053e2c38024829b000453a414b800229720a4c0011261051e00082fc828b00040e441438002217a09fc001114504f600088a8826f00044554133800229ba098c001114d04be0008a72825b1464012412b8a3a0092093c51f0049048e2d38024824316b4012411b8002264a08ac00110ed04160008a7681f3000453e40f58b4a0092064c0011891031e00084aa80c70b5403140bf95e2119457540b188d60b92057c001203d0266006894c812f0034431409580020e72038c2751772043c2ed8070811f000453140578b120092003c00700f60f7402b4049a07e0dd4012859d098e02c2021ca89004900ce000802504d2393c2d38e5a803b26fc0498ac0801b000452e800d00922b4a006c8cd005a009402a83ed1559000601282a7004a3c940008099084e301c0214001804a023c00e80010066045c04a8403012e00b40e284151f2a1abc35b8ead0c720034086811b1486069c49381b712450036012801d01de02bc6a18097005a0714047803301ee10746a48373001902be0128f25012e00b41c78cd2812f009404780950806105435b864d02360afa04ac025011e007407780011e4a025446580af038a025c0048d42815f0094019809511a20074431808f15a6046c1108898812b00946698025005a147c56b408f804a04840128f25084e00b446b887d05d222da021c01d111d000601285fb018e00040128f250962007450a4001804a00cc00e81171e4a0bfc021848f0132128425480ef1a1e35240be808f1a8602d41e6861b000202540878b31001a33ac44c81b3083a246c16f88da812b009400e80ef01323c9430d8a3b0002343c05784a11a9205f424782ff11f61bfc0da408f9a9215543728d4500560d0c09b83f700d5010e01283f500860eec64283bd122e00742c48cd30016374404784c717c6018404a80db0261023e00e84ed0262023a04ac01d011e131c12888fb1211023e00e84ed0dae23ec4824043804a010c29987eb05a2023c07a4043804a010c50b80330bda025419282d9138a26ec2eb89aa8087010c1ea87eb06c2307c0644043804a1624012808f020a245c1fa8033003a17b42d5852507862a5c1e980bf012a010c05480f909a215ac0c68b3115d2001a07cc025003a17b404a86c916d602d409888291211023e48b83f5003a0ed401d8c1f011e03e40134105922e0fd400e83bf0cf602e40648ec907aa2c2407fc027010500ce0198024803b0094019802502360072067c0ff0a5a033a03cc57f0b022bca00ec01d034201e40918115024e04ac08289a4825700940958aac822b048c03c8025025a23bc08a8a1708ca2f3c45f412d820a221203cc8f91496009403c812b980e00b203cc025022e09cc2f68ad718c201e2091c01d0382290c00e81c1024600740e088bb003a070408289bc824700942f6812300f1049e01281170bda03945fe80788247045c07f889115a5007601281231e4a049c00e8426824f009416985ed146e0cba091c02502433c941cb8cd281db03b45ee40f5801603d208ac0250bda01e2083c0971a85041601285ed0203002c06240ff820a045a076c9c508ca26ea064cfa107e9009e064802681d301c45dc40e195a604d43468dcb14dd035606a904311d5035623580d481bb38541098e4c8193010406440d588ca2352069ce71008239e2067c58117b63caa066c1bf1229004657b801118d9032673d8dc1086639da026c04d07e902d605a8d40818f046c01240478cae3bd2021cf41008500e60348071059e031c01c800700da15ac1a3827b10d2011a063c07100d2020a05bce75008239f205ac0411a85027e60c83790a7a39f401680ac8133405c169845b0bde002c03140418702010204bc3650081024628a8040811f10c47b1408b88623cea003c44b000d020e226800680f7113c0034073887e001a038c12b000d01a622b80068097117402540678a3a08f2032c005024d017e002875e80b7031c083405989fe0462027c0e71bd900960348065000e0164047804f00be01c402d809100f617c422a8025013a0b74033407180f6016c0328007010601c40338091004a0b647af812d0ce900960458059011e013c02f80b51e161acc08b80991bde0a141a581ed1f721eb40124071822e013c02f8059011e025c045809911121adc795807280cb01a403280670116016c0488117080a01c404f8f1d016b0164047868f2001027e03882cd04ea0b64161810f00e6013c02f846b1aca3402032c065012e013c02f8059011e0b7402d809f022d0196045804f00be016404782dd022a019408b4025804a2c8204cc02517c1025e0128974811f009453d408b804a))) (q (q (ReplayFast.packedGroup 6 0xa2c085815c802300340088017034a0c2434686b11e5604a44fd4017803628da008c011002e006e45e800502a2116404e8899057e3cb427a88f0802f0044077800d002e0694184868d1e5a0a145064017834a07b4184868d0c9201bc5be8d0d000a054404e830903461a3469b86b11e56077a008c00d11020694184868d0d623cac4d54007824e2762000c00102e6001c1cb8042801f00440bc4009800a109a003c001000a036a001c3d902f50006004800301be00040de804302b2001c292801b17be003c1f480168037010c0ac88511722006c01688808037037c010400f800e000c06f8001001e006c00e801f030e068c010c235111d007e00380030002010c0ac829b003e076460984a901fa223a00fc001000e000c06f8027002d007606f88811ae206ec447401b80ae0932007c043000205640de80070a4a000c06f8151001e3a6c00f8017006a220406482c4802f010c0ac8c130035003e021800102b206f400385250016000c06f8057023e018400784e90526007400b801f83d2007a00ec04302b230fc6098675003735c445e4017810203743bf8017112606ca00bc0070006037c00080a5014e005c22d8499019a35c444040178006030c0c2825d0f3a1ef429782dd0036052c0718024801f051c14d400780160024000804302b2054402b81b9000e003c1bc80f1014609d4009801c801f00040a881b90016000c0de804302b2003c2658017045a306401081cf013d008629b8080802f00040de800f099605440dc8003146e14dc0408a8f002e039408b4017946e00040218159039239444e388b2801f00040a881b90016000c06f81bd00860564609800f1ae2005c0598a370392056c01940178086000400180df02b2304c0078d71022e306405681a7016e098c0ce8e50801f000402181590952304c250800301be214407f87d9184605a4017400782a206e40de804302b215ac1ff818d097a131c4288bd5000e00fa004c00301be00040de804302b2054400b802b001600240dc837700420634263800f10a230642508c13095205a407f83b7084100860148057041202ea007c02b008600040ac8151000600240dc8377037a131c29b80b6801318ac00481611ef5002602181590c5606f42928017001600ac01180df00ae138c02d80d7182635c401c88bc8007010c0008009001e023400180ef00160b5404d4003808605640de80d31a4200c410681cf0386007c0014009801e00040de804302b205440dc800b045a03bc01680091a8602d445984cb006214dc250809b03862174673400f800206f4021815902a2003c0dc800b0042012437584db0cfe1342017cc19016d008651b804302b234d4004802f020e072a007c1bd0086056451b80c9185234d40248d991c9e01043728e508003000406d80f3008e036c7f08021000204ac021805707161c8414f81a110a204ac00781ee8043000406d812b03de170c2e080f3004207ac0c481db02be0fec0a38199032a1d240b787e11636017404140218086036c000812b03de067c2e185c101e609d417a865302ea06dc5748e9702c201e42b584c109e6385c03e806b0d0e076404a80d50242008204ac00101e62f7405880be80f30004021838b02563f84102405d81da2202023c0ef028a080201cc881004f06fc447401d83d606d2007c5c10b862eac2e08986800f21440818027014602a2000c0010072001c0078117003a1dbc54786ac803b052c0bb85d8801f2f9c479400791f2000401c811715be011c07c4001819e045c00388eb000200740cb40078072033c0218427024e07bc2e0804d02c61c4c39e805d09a61334758856b00ae0a84007880910a2001a02ec391008500e60678aed011e00e446d89ff035e0494565403980f22bcc04780570086109c09381ef0b82170c01c8117012a064c02e889902320b643d640958a5a015c35d8cc105b2218444c40398086109c03c8af3011e015c0d7803901ee14b435d8cc105b22184514403980f22bcc04780430a5a0a4466089cf0a6e37ac0a28095007203aa07bc08f035e049c07281350c6e1a340868305156e03dc16c906d13b1033e5778203025e117c06788f11626041456b80371421033e5f380ce8407080c10384671621081e4788b13020a2b5c0238a10819f2b4c06788e48407036c0218397025e080c73d8e8709ae14dc74442038012010a097caf314162c3c0978b1d11da1dbc56a4201818e1d1a0e0cbb901d2043c204415b80823942090ce550a8a3a1a01bc0371e41011e7b2821d0d6e084c023404f8356013a06dc4270085034e5d380750dca02d2026c52d1629010e02180db029e07040ad8121025617040b0804d01a63a8410f865881b705847508eb10cb1036606d80d900c107ce51b81c902d7396c020816a828300b444240e1801a253a000c00101c100960008140800b0014012405580aa0092046c001011900be000802e83e3000447e403d807a00920f7c76500490306060802481d703ac012407780ee00920eac1d5004907ae0008f1683d3000462041e7800211ca0b5c16b0049019e0338024832300040c8802483c7000412541e1846600920efc00104b1058e0b18024823b04740124065804a000403241db800241720ebc00118fd074e0008a5083a3000411141cf8002289a0e6cbf50049072e000898e8393000461b41c5982a) (ReplayFast.packedGroup 6 0x9401680e704c6001c00581ab00222392005c1170132039c00b800f01de3452004c00d029a0004004801300420034001800b01661bf4034802d026e2fb409f4013802e003c009800d00061354082852d01de052c08b814901ce006a009c0030026045c006814b01ce005c007802109aa03bc00d852d005a04da009c021001a00b40a1400d8032015c0068009003a000c4b884d50f5a0b6416e8013124100765618001020100660048021001a00b4001801910e6024c461401980021eb416e8899013a21bc22e88c0801b045c26a813b001a039c00b800f01de000c1318019004234ec0ce8d61005a14b447c401984c6000c09d80ef001a045c07384d5002205140638d0d033a346c296801911e10026013802b003a00240f88017001e28dc07783e31a75002600e8009002e003c51b811701ce03bc1318d3a804f00740048117120a039c08d80c9146e03bc4408011028a33da00ec003003a27140148886803b0004296802f003a0084131808705ba00b444c8f5b10f100760178027022e00c416c82dd110203944c5801d018226ea018c52d0afe021c2e987050e0e2204796866701ca0a04142854d042a082a017c11b00570454014c0210059009e013899d131200047ad89a2804f1f040a540018002005a012c525002d008e09580168043049c00b401b8a6e358200bc01700060084011802502a2006c443805700aa055c048803d04c6024c22c80a102221e740448d3c8037005c44280250036002c0599016803700840128023002e000c02a82630122002c05980ef1a7a070c00d8899028e0b746a740258006005c47c8025002e2212012c017022e008c01088cd11b223a4027886f01262302011c0170279008600b88ee803f09d40e04017802e045a00dc15100ae055c2db82cd0135005e00d8016803b09d40748b9900e1005e00e814b003e005c09a86cd0922119c047401f8266007600d801f003a005c4de8aed0b0201447ca813503da290c38282cd0042066c588402180ae01640268d56803f007400d8ad2803b005c09c80531591005e00b800315bd005e00b80030032006e02b818f0059006609a86cd171a2c6200bc00301f100560a8803480270b3402c400182aa0002007c123000100260068900800f0024096800711dd0026000800f001203d40f380130156304c057838b09f23b2c4e040139586003e004800f030612ec0018013002a0e240ff40159912004e0048427001f003c004800101ea053c22d818f0282002c37e400f83ce0026004814f02ae05442e185c10362051400780130352024c03f826102e2062c3294013829e055c0a881d6801f053c0ab815103a500260a7815702a2074c00781c7073200244e0400f870e32244e0400986aa07d40cd4007825600b2001c00300320024003801d19e1001e0008007000605b40a985b300ae0a34412815d09c2004a004c1610012000c003816d025a003c0e688bc801f000400a8005000e000c0a981e102da04b40078507028a031c12d8ba700ce078c0b540158006003c0108a708013000c003816d025a2202003c0150036001c00c800302da054c2d98057146e070c0e8800900c60b54034808b0052036420f9072802b000400a800302da141c00f80230d7a07dc7a08127002e07ca011c005000e000c0b681cd0046005445e401f801e000c5384015802a007605e8064802b001c00c800f000633c4428800914e20004146817902a6015c412800302da16cc5ea841f0025001e000801d051a000c0028145003233c400e81170036226413982d9003e07b413f866d1e5a3f0c346801517b2001c01d8024800f007416c811700362264139801f03da09fc3368fc31e5a1a3400a8bd90ce618a4003810f012e009c0738e4500f5009e000806d003a05fc5ab828700ae16cc00f800302da054c01283ef02ca0714264844300c10096001816d000a22f4011c12707e90086001816d072601d200fc00f00060584538401d82a627ba00dc00f000605b42d9827505ee04740c0815d0ad6032c29c4019800600640be826102a607846cc86eb001e16cc02b84c502260474583823100360584121401b800600640be8a37001e09845384019800a003c001815302c20fd40888a70802f000c0b6815300ae019c2ef4015a002050a007c0010516015c001816d02ba13a40a987888007000c0028391084d002605781d102d1001e08b81e51131000e0008123000a054c2d980570322058400180ef00be001c06282d505ce00243cb902b04c2034437e80fb02ce20ba004c00101de017c02b828b002e05e400780d103f201cc7f2400780021bac0b081230cfe1e5c1048fb91381000e000816100120644002815300060a2c00b818102f215ac00a805f03f205a405c83fb0ace001c4e04015800200240b08003002e15ac0918005099a031c00081610322048c4478874800700040c881230f2e1c6c0f68003202e00040918797032200142d9805700be06b400c8181002a05a442881d5054a003c03480fd03b900560028057017201141fd81cd002900660008057010a07b416c8287051a01844208117113207940878169008a00640fd40038e3600142d980570ad615bc08e807700262104317811711320b647f681e51e5a043c346801b035a05a432980b907f620b4001401ba002069a007c00502a6003a00bc0010b66)) (q (ReplayFast.packedGroup 3 0xe0048003000e2bcc005800d000a2c3a006c00508ce045c01b814c8017052c0708ad3035e07f45eb8a2d05b2007a003c009000d000e004800500062c72003c8ed000b0084000c007000a000400b812d022e0024016813111ea098c00588bf002a024c44c836b0021002e0048882800f000400b812d0012001c01688e6800f000400b812d0012001c0168130800f000400b812d0012098c2438141005a21b404988be8003000c01280070016045c0a689c105aa003c562800d000201fc0e18f74801f2b0c007804b1489004644682e080030004084400f800202aa006c0010189002e005802d10d5002e08b814d0132) (ReplayFast.packedGroup 0 0x80230002001400183ed1585))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27981 : (runProg 6 (evenMask 217) (s27981,get4 s27981 0) p27981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h87 h90 h91 h104 h106 h107 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s27981 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4519 u38 38) u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,(R (R Z5391 u50 50) u90 90),Z917,Z917⟩,⟨Z2083,Z6424,Z2083,Z2083⟩,⟨Z3328,Z7500,Z3328,Z3328⟩⟩,⟨⟨Z294,(R (R (R Z4778 u22 22) u50 50) u76 76),Z294,Z294⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5664 u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2443,Z6672,Z2443,Z2443⟩,⟨Z3608,(R (R Z7763 u28 28) u44 44),Z3608,Z3608⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4927 u22 22) u106 106),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1614,(R (R (R Z5824 u50 50) u53 53) u117 117),Z1614,Z1614⟩,⟨Z2663,Z7061,Z2663,Z2663⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5202 u22 22) u50 50) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u4 Z1822 4),(R Z6196 u28 28),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z3030 57),Z7224,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4215 u22 22) u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4591 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1046 u22 22) u53 53),Z5527,(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z2212 u44 44),Z6484,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3384,(R Z7568 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z329 71),(R Z4830 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1391 91),(R Z5696 u50 50),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u104 Z2485 104),(R Z6891 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3647,(R Z7828 u44 44),Z3647,Z3647⟩⟩,⟨⟨Z626,(R Z4973 u50 50),Z626,Z626⟩,⟨Z1651,(R (R Z5864 u53 53) u117 117),Z1651,Z1651⟩,⟨(R Z2713 u120 120),(R Z7085 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R Z3996 u76 76)⟩,⟨⟨Z758,(R (R Z5269 u22 22) u106 106),Z758,Z758⟩,⟨(R (R Z1895 u38 38) u53 53),Z6248,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨Z3114,Z7290,Z3114,Z3114⟩,(R (R Z4270 u38 38) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4648,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1124 u118 118),Z5565,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2325,(R Z6536 u28 28),Z2325,Z2325⟩,⟨Z3446,Z7615,Z3446,Z3446⟩⟩,⟨⟨Z387,(R (R (R (R Z4855 u38 38) u53 53) u76 76) u117 117),Z387,Z387⟩,⟨Z1495,(R Z5737 u38 38),Z1495,Z1495⟩,⟨(R u121 Z2547 121),Z6924,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨Z657,Z5001,Z657,Z657⟩,⟨(R u65 Z1698 65),Z6080,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 (R u54 Z2879 54) 56),(R Z7129 u28 28),(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩,(R (R (R Z4035 u53 53) u76 76) u117 117)⟩,⟨⟨Z800,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z800,Z800⟩,⟨Z1968,(R Z6310 u28 28),Z1968,Z1968⟩,⟨(R u126 Z3202 126),(R Z7355 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,Z4372⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4739 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1187 20),(R (R Z5619 u50 50) u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2402,Z6600,Z2402,Z2402⟩,⟨Z3505,Z7715,Z3505,Z3505⟩⟩,⟨⟨Z452,(R (R (R Z4879 u53 53) u76 76) u117 117),Z452,Z452⟩,⟨Z1569,(R Z5789 u107 107),Z1569,Z1569⟩,⟨Z2640,Z6985,Z2640,Z2640⟩,Z3829⟩,⟨⟨Z690,(R Z5030 u50 50),Z690,Z690⟩,⟨(R Z1764 u106 106),Z6142,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u121 Z2956 121),(R Z7169 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5359 u53 53) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z6368,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3259,(R Z7440 u44 44),Z3259,Z3259⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4554 u106 106) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5399 u53 53) u90 90) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2100 57),Z6440,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3341,Z7514,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4787 u76 76) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u91 Z1369 91),(R Z5672 u107 107),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2451,(R Z6700 u44 44),Z2451,Z2451⟩,⟨Z3613,(R Z7767 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4933 u22 22) u53 53) u117 117),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5831,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z7069,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3885⟩,⟨⟨(R u7 Z725 7),(R (R Z5225 u22 22) u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1846,Z6206,Z1846,Z1846⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7245,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R (R Z4238 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4602 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u87 87),(R (R Z5542 u106 106) u107 107),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z6496 u28 28),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3390,Z7586,Z3390,Z3390⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4834 u53 53) u76 76) u117 117),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5704 u53 53) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u104 Z2491 104),Z6895,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3665⟩,⟨⟨Z632,Z4979,Z632,Z632⟩,⟨Z1655,Z6032,Z1655,Z1655⟩,⟨(R (R Z2718 u84 84) u120 120),Z7096,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4007 u38 38) u76 76)⟩,⟨⟨Z773,(R (R Z5278 u22 22) u107 107),Z773,Z773⟩,⟨Z1919,Z6264,Z1919,Z1919⟩,⟨Z3118,(R Z7297 u28 28),Z3118,Z3118⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1128 u118 118),(R (R Z5582 u53 53) u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2342,(R Z6548 u28 28),Z2342,Z2342⟩,⟨Z3452,(R Z7650 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4862 u50 50) u76 76) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1499,(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),Z1499,Z1499⟩,⟨Z2590,Z6934,Z2590,Z2590⟩,Z3756⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5012 u106 106) u107 107),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z6102,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2940 57),(R Z7134 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4054 u22 22)⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5308 u22 22) u53 53) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1992 7),Z6324,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),Z7404,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4386 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4744 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R Z5628 u53 53) u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨Z2412,Z6622,Z2412,Z2412⟩,⟨Z3522,(R Z7729 u44 44),Z3522,Z3522⟩⟩,⟨⟨Z460,(R (R (R Z4885 u53 53) u76 76) u117 117),Z460,Z460⟩,⟨(R u91 Z1580 91),(R Z5795 u107 107),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,Z7042,Z2646,Z2646⟩,Z3841⟩,⟨⟨Z699,(R (R Z5038 u53 53) u117 117),Z699,Z699⟩,⟨(R Z1787 u3 3),Z6164,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u121 Z2960 121),Z7191,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4091⟩,⟨⟨(R u65 Z856 65),(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z2058 104),Z6380,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u126 Z3294 126),(R Z7451 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4564 u106 106),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R Z5407 u50 50) u90 90),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6448,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3355,Z7520,Z3355,Z3355⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4794 u76 76) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u91 Z1376 91),Z5680,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z6712,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3618,(R Z7778 u44 44),Z3618,Z3618⟩⟩,⟨⟨Z605,(R Z4944 u90 90),Z605,Z605⟩,⟨Z1638,(R (R (R Z5839 u50 50) u53 53) u117 117),Z1638,Z1638⟩,⟨(R u56 Z2683 56),Z7074,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z5239 u22 22),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1855 104),(R Z6220 u44 44),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3071,(R Z7254 u28 28),Z3071,Z3071⟩,(R Z4251 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4619 u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5550 u106 106),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨Z2295,Z6508,Z2295,Z2295⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4845 u53 53) u76 76) u117 117),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R (R Z5713 u38 38) u53 53) u106 106) u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u104 Z2498 104),Z6900,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3708⟩,⟨⟨Z646,(R Z4985 u50 50),Z646,Z646⟩,⟨Z1659,Z6048,Z1659,Z1659⟩,⟨(R u56 Z2834 56),Z7104,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z779,(R Z5285 u22 22),Z779,Z779⟩,⟨(R Z1923 u117 117),Z6284,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3123,Z7309,Z3123,Z3123⟩,(R (R (R Z4298 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4695 u53 53) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1139 7),Z5591,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2347,(R Z6564 u28 28),Z2347,Z2347⟩,⟨Z3469,(R Z7690 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4867 u76 76) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R Z5766 u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2611 u118 118),Z6939,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3762⟩,⟨⟨Z680,(R (R (R Z5017 u53 53) u106 106) u117 117),Z680,Z680⟩,⟨Z1744,Z6110,Z1744,Z1744⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7148 u44 44),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4060 u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5332 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1997 7),Z6340,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7415,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4394⟩⟩,⟨⟨⟨(R Z268 u22 22),(R Z4749 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1235,Z5637,Z1235,Z1235⟩,⟨Z2425,(R Z6640 u44 44),Z2425,Z2425⟩,⟨Z3566,(R (R Z7744 u28 28) u44 44),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4893 u50 50) u76 76),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1586 91),(R (R Z5806 u50 50) u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2651,(R Z7049 u44 44),Z2651,Z2651⟩,Z3860⟩,⟨⟨Z703,(R Z5046 u50 50),Z703,Z703⟩,⟨Z1797,Z6176,Z1797,Z1797⟩,⟨(R u121 Z2964 121),Z7199,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4119⟩,⟨⟨Z897,(R (R Z5377 u90 90) u106 106),Z897,Z897⟩,⟨(R u104 Z2071 104),Z6400,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3315 u120 120),Z7471,(R Z3315 u120 120),(R Z3315 u120 120)⟩,(R (R Z4454 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4583 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 (R u4 Z989 4) 20),(R Z5511 u106 106),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6464,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3375,(R (R Z7527 u28 28) u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4822 u53 53) u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1384 91),Z5688,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z6887,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3635,(R Z7812 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z620,(R Z4950 u90 90),Z620,Z620⟩,⟨Z1644,(R (R Z5849 u53 53) u117 117),Z1644,Z1644⟩,⟨Z2694,Z7080,Z2694,Z2694⟩,(R (R Z3986 u76 76) u90 90)⟩,⟨⟨(R u71 Z748 71),(R Z5253 u22 22),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1868 u68 68),Z6232,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7270,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4636 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,(R Z5560 u50 50),Z1108,Z1108⟩,⟨(R (R Z2319 u46 46) u61 61),Z6524,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3439,(R Z7596 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4851 u38 38) u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1476,(R Z5725 u38 38),Z1476,Z1476⟩,⟨(R (R Z2530 u50 50) u53 53),Z6915,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,Z3716⟩,⟨⟨Z651,Z4994,Z651,Z651⟩,⟨(R u65 Z1689 65),(R Z6064 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7121,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4022 u76 76)⟩,⟨⟨Z787,(R Z5291 u22 22),Z787,Z787⟩,⟨Z1957,Z6296,Z1957,Z1957⟩,⟨(R u126 Z3195 126),(R Z7333 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),(R (R Z4719 u53 53) u117 117),(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R u7 Z1146 7),(R Z5603 u38 38),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2388 126),Z6580,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3473,(R Z7696 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4872 u53 53) u76 76) u107 107) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1553,(R (R Z5777 u50 50) u106 106),Z1553,Z1553⟩,⟨Z2620,Z6964,Z2620,Z2620⟩,Z3787⟩,⟨⟨Z684,(R Z5022 u107 107),Z684,Z684⟩,⟨(R Z1759 u106 106),Z6120,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u121 Z2952 121),Z7155,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4071⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5348 u53 53) u90 90) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6352,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3244,Z7421,Z3244,Z3244⟩,Z4414⟩⟩,⟨⟨⟨Z287,(R (R (R Z4773 u22 22) u38 38) u76 76),Z287,Z287⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5643 u53 53) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2431,Z6650,Z2431,Z2431⟩,⟨Z3591,(R (R Z7750 u28 28) u44 44),Z3591,Z3591⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R (R (R Z4900 u53 53) u76 76) u117 117),(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1595,(R Z5817 u50 50),Z1595,Z1595⟩,⟨Z2657,Z7055,Z2657,Z2657⟩,Z3864⟩,⟨⟨(R u7 Z710 7),(R (R Z5196 u22 22) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u107 107),Z6184,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z3019 57),(R Z7211 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4200 u22 22)⟩,⟨⟨(R Z913 u84 84),(R (R Z5382 u90 90) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u104 Z2079 104) u120 120),(R Z6412 u28 28),(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z3321,(R Z7491 u28 28),Z3321,Z3321⟩,(R Z4474 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4524 u38 38),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z918 20),(R Z5392 u90 90),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u57 Z2086 57),Z6428,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3333,Z7501,Z3333,Z3333⟩⟩,⟨⟨Z295,(R (R Z4779 u22 22) u76 76),Z295,Z295⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5667 u106 106),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2448 u107 107),(R Z6690 u44 44),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3609,(R (R Z7764 u28 28) u44 44),Z3609,Z3609⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4928 u22 22) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5826 u50 50),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2664,(R Z7064 u44 44),Z2664,Z2664⟩,Z3881⟩,⟨⟨(R u7 Z720 7),(R (R Z5203 u22 22) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1828 4),Z6200,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z3032 57),(R Z7238 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4218 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4595 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5528 u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z2285,Z6488,Z2285,Z2285⟩,⟨Z3385,(R Z7578 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z331 71),(R Z4831 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1392 91),(R (R Z5698 u53 53) u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2487,Z6892,Z2487,Z2487⟩,⟨Z3651,(R Z7829 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z628,Z4974,Z628,Z628⟩,⟨Z1652,(R (R Z5865 u53 53) u117 117),Z1652,Z1652⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7091 u44 44),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,(R Z3998 u76 76)⟩,⟨⟨Z765,(R (R (R Z5271 u22 22) u50 50) u106 106),Z765,Z765⟩,⟨(R Z1897 u53 53),Z6252,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3115,Z7293,Z3115,Z3115⟩,(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4658 u53 53) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1125 u118 118),(R (R Z5568 u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2332,(R Z6538 u28 28),Z2332,Z2332⟩,⟨Z3447,(R Z7627 u44 44),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4858 u38 38) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1496,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),Z1496,Z1496⟩,⟨(R u121 Z2548 121),Z6925,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨Z663,(R (R Z5006 u38 38) u50 50),Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z6086 u44 44),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7130 u28 28),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩,(R Z4042 u76 76)⟩,⟨⟨Z804,(R (R Z5301 u22 22) u50 50),Z804,Z804⟩,⟨(R Z1975 u118 118),(R Z6312 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3203 126),(R Z7393 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4379 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4741 u76 76) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R (R Z5621 u53 53) u107 107) u117 117),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2403,Z6602,Z2403,Z2403⟩,⟨Z3512,Z7716,Z3512,Z3512⟩⟩,⟨⟨Z453,(R Z4882 u76 76),Z453,Z453⟩,⟨(R Z1574 u27 27),(R (R Z5790 u50 50) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2643,(R Z6994 u28 28),Z2643,Z2643⟩,Z3830⟩,⟨⟨Z693,(R (R Z5032 u53 53) u117 117),Z693,Z693⟩,⟨Z1765,(R Z6154 u44 44),Z1765,Z1765⟩,⟨(R u121 Z2957 121),Z7170,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4084 u106 106)⟩,⟨⟨(R u65 Z851 65),(R Z5362 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z6372,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3260,Z7442,Z3260,Z3260⟩,(R Z4430 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4555 u106 106) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z971 20),(R (R Z5403 u50 50) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2102 57),Z6442,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3351,Z7515,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1372 91),(R Z5673 u107 107),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2452 u107 107),Z6702,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3614,(R Z7768 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u4 Z557 4),(R Z4939 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1633,(R (R Z5833 u53 53) u117 117),Z1633,Z1633⟩,⟨(R u56 Z2672 56),Z7070,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3886⟩,⟨⟨(R u71 Z733 71),(R (R Z5229 u22 22) u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1849 104),Z6208,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3055 121),(R Z7249 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4607 u53 53) u107 107) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5543 u106 106),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6500,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z336 7),(R Z4837 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,Z5707,Z1447,Z1447⟩,⟨Z2493,(R Z6897 u44 44),Z2493,Z2493⟩,Z3666⟩,⟨⟨Z635,(R Z4981 u106 106),Z635,Z635⟩,⟨Z1656,Z6036,Z1656,Z1656⟩,⟨Z2825,(R Z7097 u28 28),Z2825,Z2825⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨Z774,(R (R (R Z5279 u22 22) u50 50) u107 107),Z774,Z774⟩,⟨(R Z1920 u117 117),Z6268,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3119,Z7299,Z3119,Z3119⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4671,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R (R Z5583 u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2344,(R (R Z6554 u28 28) u44 44),Z2344,Z2344⟩,⟨Z3454,(R Z7683 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4863 u76 76) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1530 126),(R (R Z5760 u106 106) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2602,Z6935,Z2602,Z2602⟩,Z3758⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5013 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z6104,Z1712,Z1712⟩,⟨(R u57 Z2941 57),(R Z7136 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4055 u22 22)⟩,⟨⟨(R Z809 u76 76),(R (R (R Z5309 u22 22) u53 53) u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1993 7),Z6328,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7407 u44 44),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4745 u50 50) u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5631,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨Z2413,Z6628,Z2413,Z2413⟩,⟨Z3524,Z7732,Z3524,Z3524⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4888 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1582,(R (R Z5796 u50 50) u107 107),Z1582,Z1582⟩,⟨Z2647,(R Z7043 u28 28),Z2647,Z2647⟩,Z3854⟩,⟨⟨Z700,Z5041,Z700,Z700⟩,⟨(R Z1788 u3 3),Z6168,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u121 Z2961 121),(R Z7192 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4107 u53 53) u117 117)⟩,⟨⟨Z859,(R (R Z5371 u38 38) u90 90),Z859,Z859⟩,⟨(R u104 Z2061 104),(R Z6386 u44 44),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u126 Z3302 126),(R Z7452 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4436 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4575 u53 53) u106 106) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R (R Z5408 u53 53) u90 90) u117 117),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6452,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3359,Z7521,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4795 u53 53) u76 76) u90 90) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1378 91),Z5682,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z6884,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3619,(R Z7791 u44 44),Z3619,Z3619⟩⟩,⟨⟨Z606,(R (R Z4946 u50 50) u90 90),Z606,Z606⟩,⟨Z1640,(R Z5842 u50 50),Z1640,Z1640⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7075,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z5241 u22 22) u50 50),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1856 104),Z6224,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7255 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4252 u22 22)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4623,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1103,(R (R Z5553 u50 50) u107 107),Z1103,Z1103⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨Z3428,(R (R Z7593 u28 28) u44 44),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z342 7),(R Z4848 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5715 u38 38) u106 106),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u104 Z2500 104),Z6904,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3710⟩,⟨⟨Z647,(R (R Z4987 u53 53) u117 117),Z647,Z647⟩,⟨(R u1 Z1663 1),Z6052,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2851 u53 53),Z7105,(R Z2851 u53 53),(R Z2851 u53 53)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z780,(R (R Z5286 u22 22) u50 50),Z780,Z780⟩,⟨(R u104 Z1951 104),Z6288,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7320,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R (R Z4300 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4702,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),Z5593,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2377 126),(R Z6568 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,(R (R Z7693 u28 28) u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4868 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2612 u118 118),(R Z6942 u44 44),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3763⟩,⟨⟨Z681,(R Z5019 u106 106),Z681,Z681⟩,⟨Z1750,Z6112,Z1750,Z1750⟩,⟨(R u121 Z2949 121),Z7149,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4066⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5336 u53 53) u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6342,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7416,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4396⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4750 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1242 57),(R Z5638 u50 50),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2427,Z6644,Z2427,Z2427⟩,⟨Z3569,(R Z7745 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4894 u53 53) u76 76) u117 117),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1589,(R (R (R Z5807 u53 53) u107 107) u117 117),Z1589,Z1589⟩,⟨Z2652,Z7050,Z2652,Z2652⟩,Z3861⟩,⟨⟨Z704,(R (R Z5047 u53 53) u117 117),Z704,Z704⟩,⟨(R Z1813 u107 107),Z6178,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7200,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4190 u22 22) u90 90)⟩,⟨⟨Z909,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117),Z909,Z909⟩,⟨(R u104 Z2074 104),Z6404,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3318,(R Z7483 u44 44),Z3318,Z3318⟩,(R (R Z4455 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4586 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z992 20) u28 28),Z5513,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2204,Z6468,Z2204,Z2204⟩,⟨Z3378,(R Z7529 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z324 71),(R Z4825 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u91 Z1388 91),(R (R Z5689 u53 53) u117 117),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z6888,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3642,(R Z7813 u44 44),Z3642,Z3642⟩⟩,⟨⟨Z621,(R Z4951 u90 90),Z621,Z621⟩,⟨Z1646,(R Z5855 u50 50),Z1646,Z1646⟩,⟨Z2695,Z7081,Z2695,Z2695⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1871,Z6236,Z1871,Z1871⟩,⟨Z3102,Z7275,Z3102,Z3102⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4643,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z5561,Z1113,Z1113⟩,⟨(R (R Z2320 u46 46) u61 61),Z6526,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3441,(R Z7608 u44 44),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4852 u38 38) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1484,(R (R Z5726 u38 38) u50 50),Z1484,Z1484⟩,⟨(R u121 Z2535 121),Z6918,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3719⟩,⟨⟨Z652,Z4995,Z652,Z652⟩,⟨(R u65 Z1692 65),Z6068,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z7124 u44 44),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,(R Z4024 u76 76)⟩,⟨⟨Z788,(R (R Z5292 u22 22) u50 50),Z788,Z788⟩,⟨(R u104 Z1961 104),Z6300,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z3198 126),Z7334,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z4730,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R u7 Z1148 7),(R (R (R Z5604 u38 38) u53 53) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2390 126),(R Z6588 u44 44),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3500,(R Z7708 u44 44),Z3500,Z3500⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4875 u76 76) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1555,(R (R (R Z5779 u53 53) u106 106) u117 117),Z1555,Z1555⟩,⟨Z2623,(R Z6972 u28 28),Z2623,Z2623⟩,Z3823⟩,⟨⟨Z686,(R (R (R Z5025 u53 53) u107 107) u117 117),Z686,Z686⟩,⟨(R Z1760 u106 106),(R Z6130 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u121 Z2953 121),Z7161,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4072⟩,⟨⟨(R u65 Z843 65),(R (R Z5353 u90 90) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z6356,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3247,Z7427,Z3247,Z3247⟩,Z4418⟩⟩,⟨⟨⟨Z288,(R (R (R Z4774 u22 22) u76 76) u106 106),Z288,Z288⟩,⟨(R u121 Z1279 121),(R (R Z5648 u53 53) u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2435,Z6652,Z2435,Z2435⟩,⟨Z3593,(R Z7751 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4921 u22 22) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u91 Z1598 91),(R (R Z5819 u53 53) u117 117),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,Z7056,Z2658,Z2658⟩,Z3866⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5198 u22 22) u90 90) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1817 u107 107),Z6188,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3020 57),(R Z7217 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4203 u22 22)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5384 u50 50) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u104 Z2080 104) u120 120),Z6416,(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z3322,Z7494,Z3322,Z3322⟩,(R Z4478 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4539 u38 38) u53 53) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R (R Z5393 u53 53) u90 90) u117 117),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u57 Z2089 57),(R Z6434 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,(R Z7512 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z296,(R (R (R (R Z4780 u22 22) u53 53) u76 76) u117 117),Z296,Z296⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5668 u53 53) u106 106) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2449 u107 107),(R Z6692 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3610,(R (R Z7765 u28 28) u44 44),Z3610,Z3610⟩⟩,⟨⟨Z547,(R (R Z4931 u22 22) u50 50),Z547,Z547⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5827 u50 50),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z7066,Z2665,Z2665⟩,Z3882⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u4 Z1834 4),Z6202,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z3045 121),Z7240,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4219 u22 22) u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4596 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),(R Z5534 u38 38),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6492,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3386,Z7581,Z3386,Z3386⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z4832 u50 50) u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u91 Z1393 91),Z5701,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u104 Z2488 104),Z6893,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3661,(R Z7851 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z629,(R (R Z4975 u53 53) u117 117),Z629,Z629⟩,⟨Z1653,(R (R Z5871 u53 53) u117 117),Z1653,Z1653⟩,⟨(R (R Z2715 u84 84) u120 120),Z7092,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z4000 u76 76)⟩,⟨⟨Z770,(R (R (R (R Z5273 u22 22) u53 53) u106 106) u117 117),Z770,Z770⟩,⟨Z1899,(R Z6256 u28 28),Z1899,Z1899⟩,⟨Z3116,Z7295,Z3116,Z3116⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4659 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1126 u118 118),(R (R (R Z5573 u50 50) u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2334,(R Z6542 u28 28),Z2334,Z2334⟩,⟨Z3449,(R Z7628 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1497,(R (R Z5742 u38 38) u50 50),Z1497,Z1497⟩,⟨(R Z2556 u117 117),(R Z6928 u44 44),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3741⟩,⟨⟨(R Z673 u30 30),(R Z5007 u38 38),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1701 65),Z6092,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2885 56),(R Z7131 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z805 u76 76),(R (R Z5302 u22 22) u50 50),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1977,Z6316,Z1977,Z1977⟩,⟨(R u126 Z3205 126),Z7398,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4382 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4742 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,Z5625,Z1222,Z1222⟩,⟨Z2404,(R Z6614 u44 44),Z2404,Z2404⟩,⟨Z3519,(R Z7727 u44 44),Z3519,Z3519⟩⟩,⟨⟨Z456,(R (R Z4883 u50 50) u76 76),Z456,Z456⟩,⟨(R Z1578 u27 27),(R (R (R Z5792 u53 53) u107 107) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2644,Z7039,Z2644,Z2644⟩,Z3833⟩,⟨⟨Z695,Z5035,Z695,Z695⟩,⟨Z1773,Z6160,Z1773,Z1773⟩,⟨(R u121 Z2958 121),Z7181,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5367 u38 38) u50 50) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z6374,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3291 126),(R Z7446 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4431 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4559 u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 (R u4 Z973 4) 20),(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨(R u121 Z2126 121),Z6444,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3352,Z7516,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4791 u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1373 91),(R (R (R Z5676 u53 53) u107 107) u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2453 u107 107),Z6708,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3615,(R Z7772 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4940 u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1635,(R (R Z5834 u53 53) u117 117),Z1635,Z1635⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7071,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 Z1850 104),Z6212,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7250 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4614 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u87 87) u117 117),(R Z5546 u106 106),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6502,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4839 u76 76) u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,(R (R (R Z5711 u38 38) u50 50) u106 106),Z1461,Z1461⟩,⟨(R u104 Z2495 104),Z6898,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3670⟩,⟨⟨Z641,(R Z4982 u107 107),Z641,Z641⟩,⟨Z1657,Z6040,Z1657,Z1657⟩,⟨(R u56 Z2830 56),Z7100,(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨Z776,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117),Z776,Z776⟩,⟨(R Z1921 u117 117),Z6272,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z3120,Z7300,Z3120,Z3120⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4679 u50 50) u53 53) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R Z5588 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2345,(R Z6560 u28 28),Z2345,Z2345⟩,⟨Z3456,(R Z7688 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4864 u53 53) u76 76) u106 106) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1535 126),(R (R Z5762 u50 50) u106 106),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2607 u118 118),(R Z6936 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3759⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5015 u50 50) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6106,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u57 Z2946 57),Z7138,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4058 u90 90)⟩,⟨⟨(R Z810 u76 76),(R Z5328 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1995 7),(R Z6334 u44 44),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,Z7412,Z3211,Z3211⟩,Z4391⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4746 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5632 u50 50),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2415,Z6632,Z2415,Z2415⟩,⟨Z3563,(R Z7739 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4889 u50 50) u76 76),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1583,(R (R (R Z5798 u53 53) u107 107) u117 117),Z1583,Z1583⟩,⟨Z2648,Z7045,Z2648,Z2648⟩,Z3858⟩,⟨⟨Z701,(R (R (R Z5043 u50 50) u53 53) u117 117),Z701,Z701⟩,⟨(R Z1790 u3 3),Z6172,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u121 Z2962 121),Z7195,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4114⟩,⟨⟨Z864,(R (R Z5374 u90 90) u106 106),Z864,Z864⟩,⟨(R u104 Z2067 104),Z6392,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3303 126),Z7454,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4576 u53 53) u106 106) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5413 u53 53) u90 90) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6456 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3372,(R Z7522 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4797 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1379 91),(R (R Z5683 u53 53) u117 117),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3620,(R Z7792 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z609,(R Z4947 u90 90),Z609,Z609⟩,⟨Z1642,(R (R Z5843 u53 53) u117 117),Z1642,Z1642⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z7078 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,(R (R Z3982 u22 22) u76 76)⟩,⟨⟨(R u71 Z745 71),(R Z5242 u22 22),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1858,Z6226,Z1858,Z1858⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7258,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4628 u50 50),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1105,(R (R (R Z5555 u53 53) u107 107) u117 117),Z1105,Z1105⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6518 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3430,(R Z7594 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4849 u38 38) u76 76) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5717 u38 38) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2503,Z6905,Z2503,Z2503⟩,Z3713⟩,⟨⟨Z649,Z4990,Z649,Z649⟩,⟨(R u1 Z1666 1),Z6056,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2868,(R Z7118 u28 28),Z2868,Z2868⟩,(R Z4018 u76 76)⟩,⟨⟨Z782,(R (R (R Z5288 u22 22) u53 53) u117 117),Z782,Z782⟩,⟨(R u104 Z1952 104),Z6292,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u20 (R u4 Z158 4) 20),(R (R Z4715 u53 53) u117 117),(R u20 (R u4 Z158 4) 20),(R u20 (R u4 Z158 4) 20)⟩,⟨(R u7 Z1143 7),(R (R Z5594 u53 53) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),Z6572,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3471,(R Z7694 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4869 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R Z5774 u50 50) u106 106),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z6948,Z2613,Z2613⟩,Z3764⟩,⟨⟨Z682,(R Z5020 u106 106),Z682,Z682⟩,⟨Z1754,Z6116,Z1754,Z1754⟩,⟨(R u121 Z2950 121),Z7152,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4067⟩,⟨⟨(R u1 Z825 1),(R Z5340 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6344,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7419 u44 44),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R (R (R Z4768 u22 22) u76 76) u90 90),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2429,Z6646,Z2429,Z2429⟩,⟨Z3570,(R Z7747 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4897 u76 76),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1591 91),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2655,Z7051,Z2655,Z2655⟩,Z3862⟩,⟨⟨Z705,(R (R Z5052 u53 53) u117 117),Z705,Z705⟩,⟨Z1814,Z6180,Z1814,Z1814⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7204,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5380 u90 90) u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u104 Z2077 104) u120 120),Z6408,(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z3319,(R Z7484 u44 44),Z3319,Z3319⟩,Z4466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4587 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R Z5522 u106 106),Z1023,Z1023⟩,⟨Z2207,Z6472,Z2207,Z2207⟩,⟨Z3380,(R Z7530 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4828 u76 76) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1389 91),Z5692,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2481,Z6889,Z2481,Z2481⟩,⟨Z3644,(R Z7814 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z623,Z4967,Z623,Z623⟩,⟨Z1649,(R Z5856 u50 50),Z1649,Z1649⟩,⟨Z2700,Z7082,Z2700,Z2700⟩,(R Z3994 u76 76)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5258 u22 22) u38 38) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1893 u38 38),Z6240,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3105,(R Z7287 u44 44),Z3105,Z3105⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4646,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,(R (R Z5562 u53 53) u117 117),Z1114,Z1114⟩,⟨(R Z2321 u61 61),Z6528,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3443,Z7609,Z3443,Z3443⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z4853 u38 38) u50 50) u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1487,(R Z5727 u38 38),Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z6920,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨Z653,Z4997,Z653,Z653⟩,⟨(R u65 Z1694 65),Z6072,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2876 u87 87) u120 120),Z7126,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R (R Z4026 u50 50) u76 76)⟩,⟨⟨Z798,(R (R (R Z5294 u22 22) u53 53) u117 117),Z798,Z798⟩,⟨(R u104 Z1963 104),Z6304,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 Z3199 126),Z7337,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4370⟩⟩,⟨⟨⟨Z194,(R (R Z4734 u22 22) u76 76),Z194,Z194⟩,⟨(R u7 Z1149 7),(R (R (R Z5613 u53 53) u106 106) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2394 126),Z6592,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,Z7709,Z3501,Z3501⟩⟩,⟨⟨Z436,(R Z4876 u76 76),Z436,Z436⟩,⟨Z1557,(R (R (R Z5784 u53 53) u106 106) u117 117),Z1557,Z1557⟩,⟨Z2632,Z6976,Z2632,Z2632⟩,Z3824⟩,⟨⟨Z687,(R Z5028 u107 107),Z687,Z687⟩,⟨(R Z1762 u106 106),(R Z6132 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 Z2954 121),(R Z7167 u44 44),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4079 u38 38)⟩,⟨⟨(R u65 Z845 65),(R Z5355 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z6360,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,Z7436,Z3257,Z3257⟩,Z4419⟩⟩,⟨⟨⟨Z291,(R (R (R Z4775 u22 22) u76 76) u107 107),Z291,Z291⟩,⟨(R u121 Z1280 121),(R (R Z5649 u53 53) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2437,(R Z6660 u44 44),Z2437,Z2437⟩,⟨Z3595,(R Z7753 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),(R Z4924 u22 22),(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨(R Z1603 u87 87),Z5821,(R Z1603 u87 87),(R Z1603 u87 87)⟩,⟨Z2660,(R Z7058 u28 28),Z2660,Z2660⟩,Z3868⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5199 u22 22) u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1818,Z6192,Z1818,Z1818⟩,⟨(R u57 Z3021 57),Z7219,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4204 u22 22)⟩,⟨⟨(R Z915 u90 90),(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u104 Z2081 104) u120 120),Z6420,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨Z3325,(R Z7497 u44 44),Z3325,Z3325⟩,(R (R Z4498 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4546 u38 38),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z958 91),(R Z5395 u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u57 Z2095 57),(R Z6436 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,Z7513,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4783 u22 22) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u91 Z1368 91),(R Z5671 u106 106),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2450 u107 107),(R Z6694 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3611,(R Z7766 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u4 Z548 4),(R Z4932 u22 22),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5828 u53 53) u117 117),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2666,Z7068,Z2666,Z2666⟩,Z3883⟩,⟨⟨(R u7 Z723 7),(R Z5222 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1845 104),Z6204,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3046 121),(R Z7244 u44 44),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4598 u50 50) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R (R (R Z5538 u38 38) u53 53) u117 117),Z1054,Z1054⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6494 u28 28),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3388,(R Z7584 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z334,(R Z4833 u76 76),Z334,Z334⟩,⟨(R u91 Z1427 91),(R (R Z5703 u53 53) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 Z2489 104),Z6894,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3663,Z7852,Z3663,Z3663⟩⟩,⟨⟨Z631,Z4978,Z631,Z631⟩,⟨Z1654,Z6030,Z1654,Z1654⟩,⟨(R (R Z2717 u84 84) u120 120),Z7093,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4002 u76 76)⟩,⟨⟨Z771,(R (R Z5277 u22 22) u107 107),Z771,Z771⟩,⟨Z1902,Z6260,Z1902,Z1902⟩,⟨Z3117,Z7296,Z3117,Z3117⟩,(R (R Z4276 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4667,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1127 u118 118),(R Z5575 u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2336,(R Z6544 u28 28),Z2336,Z2336⟩,⟨Z3451,Z7632,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4860 u76 76) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1498,(R (R (R Z5748 u38 38) u53 53) u117 117),Z1498,Z1498⟩,⟨Z2589,Z6932,Z2589,Z2589⟩,Z3754⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5008 u38 38) u53 53) u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z6100,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R Z7133 u28 28) u44 44),(R (R u56 (R Z2903 u40 40) 56) u64 64),(R (R u56 (R Z2903 u40 40) 56) u64 64)⟩,(R Z4046 u76 76)⟩,⟨⟨(R Z806 u76 76),(R (R (R Z5303 u22 22) u53 53) u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1990 7),Z6320,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),Z7400,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4383 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4743 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5626 u50 50),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2407,Z6620,Z2407,Z2407⟩,⟨Z3521,(R Z7728 u44 44),Z3521,Z3521⟩⟩,⟨⟨Z459,(R Z4884 u76 76),Z459,Z459⟩,⟨(R Z1579 u27 27),(R Z5794 u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2645,Z7040,Z2645,Z2645⟩,Z3835⟩,⟨⟨Z696,(R Z5036 u50 50),Z696,Z696⟩,⟨Z1779,Z6162,Z1779,Z1779⟩,⟨(R u121 Z2959 121),Z7189,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z5368 u38 38) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z2057 104),Z6376,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u126 Z3293 126),(R Z7450 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4432 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4562 u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 (R u4 Z976 4) 20),(R (R Z5406 u50 50) u90 90),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨(R u121 Z2128 121),Z6446,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3353,(R Z7518 u44 44),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4793 u50 50) u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1375 91),(R Z5679 u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2454,Z6710,Z2454,Z2454⟩,⟨Z3616,Z7773,Z3616,Z3616⟩⟩,⟨⟨Z599,(R (R Z4941 u38 38) u90 90),Z599,Z599⟩,⟨Z1637,(R Z5838 u50 50),Z1637,Z1637⟩,⟨(R u20 Z2675 20),(R Z7072 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z739 71),(R (R Z5238 u22 22) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1852,(R Z6218 u44 44),Z1852,Z1852⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7253 u28 28) u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4250 u22 22)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4618 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),(R (R (R Z5547 u53 53) u106 106) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6504,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3425,(R Z7590 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z4841 u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5712 u38 38) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u104 Z2497 104),Z6899,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3707⟩,⟨⟨Z644,Z4983,Z644,Z644⟩,⟨Z1658,Z6044,Z1658,Z1658⟩,⟨(R u56 Z2833 56),(R Z7103 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨Z777,(R (R Z5284 u22 22) u107 107),Z777,Z777⟩,⟨(R Z1922 u117 117),(R Z6280 u44 44),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3121,(R Z7303 u44 44),Z3121,Z3121⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4690 u50 50),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1137 7),Z5590,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2346,(R Z6562 u28 28),Z2346,Z2346⟩,⟨Z3458,(R Z7689 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4866 u76 76) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1536 126),(R (R (R Z5764 u53 53) u106 106) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2608 u118 118),Z6938,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3760⟩,⟨⟨Z679,(R Z5016 u106 106),Z679,Z679⟩,⟨Z1741,Z6108,Z1741,Z1741⟩,⟨(R u57 Z2947 57),Z7143,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4059 u90 90)⟩,⟨⟨Z811,(R (R Z5331 u90 90) u107 107),Z811,Z811⟩,⟨(R u7 Z1996 7),(R Z6336 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,(R Z7413 u28 28),Z3231,Z3231⟩,Z4392⟩⟩,⟨⟨⟨Z247,(R (R (R Z4747 u53 53) u76 76) u117 117),Z247,Z247⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R Z5634 u53 53) u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨Z2418,(R Z6638 u44 44),Z2418,Z2418⟩,⟨Z3564,(R Z7742 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R (R Z4890 u50 50) u53 53) u76 76) u117 117),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u91 Z1585 91),(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2649,Z7046,Z2649,Z2649⟩,Z3859⟩,⟨⟨Z702,(R Z5045 u50 50),Z702,Z702⟩,⟨(R Z1791 u3 3),Z6174,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u121 Z2963 121),(R Z7198 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4118⟩,⟨⟨(R u20 Z866 20),(R (R (R Z5376 u50 50) u90 90) u106 106),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u104 Z2069 104),Z6394,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u126 Z3306 126),Z7466,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4582 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R (R Z5414 u53 53) u90 90) u117 117),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6460,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3373,(R Z7524 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4798 u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1381 91),Z5686,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6886,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3633,(R Z7799 u44 44),Z3633,Z3633⟩⟩,⟨⟨Z618,(R (R (R Z4948 u53 53) u90 90) u117 117),Z618,Z618⟩,⟨Z1643,(R (R Z5848 u53 53) u117 117),Z1643,Z1643⟩,⟨(R u20 Z2686 20),Z7079,(R u20 Z2686 20),(R u20 Z2686 20)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1861 104),Z6228,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7268 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4260 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4635 u53 53) u117 117),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1107,(R Z5558 u107 107),Z1107,Z1107⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6520 u44 44),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3433,(R Z7595 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4850 u38 38) u76 76) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1475,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117),Z1475,Z1475⟩,⟨Z2507,Z6906,Z2507,Z2507⟩,Z3715⟩,⟨⟨Z650,(R Z4992 u106 106),Z650,Z650⟩,⟨(R u1 Z1672 1),Z6060,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z7119,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,(R Z4019 u76 76)⟩,⟨⟨Z783,(R Z5290 u22 22),Z783,Z783⟩,⟨(R u104 Z1954 104),Z6294,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7332,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),(R (R Z4716 u53 53) u117 117),(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R u7 Z1145 7),(R (R Z5598 u38 38) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2384 126),Z6576,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3472,(R Z7695 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4870 u50 50) u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1547 u90 90),(R (R (R (R Z5775 u50 50) u53 53) u106 106) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2619,(R Z6961 u28 28),Z2619,Z2619⟩,Z3769⟩,⟨⟨Z683,(R Z5021 u107 107),Z683,Z683⟩,⟨Z1757,Z6118,Z1757,Z1757⟩,⟨(R u121 Z2951 121),(R Z7154 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4068⟩,⟨⟨(R u1 Z827 1),(R Z5344 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6348,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7420,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4771 u22 22) u76 76),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5642 u50 50),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2430,Z6648,Z2430,Z2430⟩,⟨Z3589,(R Z7748 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z493,(R (R (R Z4899 u53 53) u76 76) u117 117),Z493,Z493⟩,⟨(R u91 Z1592 91),(R (R (R Z5813 u53 53) u107 107) u117 117),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2656,Z7054,Z2656,Z2656⟩,Z3863⟩,⟨⟨(R u7 Z707 7),(R (R Z5053 u53 53) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u107 107),Z6182,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3018,(R Z7205 u28 28),Z3018,Z3018⟩,(R Z4199 u22 22)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5381 u90 90) u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z2078 104),(R Z6410 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3320,Z7490,Z3320,Z3320⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4590 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1044 u22 22),Z5524,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2210 u44 44),(R Z6480 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3382,Z7566,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4829 u76 76) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1390 91),(R (R (R Z5694 u50 50) u53 53) u117 117),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u104 Z2482 104),Z6890,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3645,(R Z7827 u44 44),Z3645,Z3645⟩⟩,⟨⟨Z625,Z4971,Z625,Z625⟩,⟨Z1650,(R (R (R Z5858 u50 50) u53 53) u117 117),Z1650,Z1650⟩,⟨Z2706,Z7084,Z2706,Z2706⟩,(R Z3995 u76 76)⟩,⟨⟨Z754,(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),Z754,Z754⟩,⟨(R (R Z1894 u38 38) u53 53),Z6244,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3107,(R Z7288 u44 44),Z3107,Z3107⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1119,Z5564,Z1119,Z1119⟩,⟨Z2322,Z6532,Z2322,Z2322⟩,⟨Z3445,(R Z7614 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4854 u38 38) u76 76),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1490,(R Z5730 u38 38),Z1490,Z1490⟩,⟨(R u121 Z2542 121),(R Z6922 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩,⟨⟨Z654,(R (R Z4998 u53 53) u117 117),Z654,Z654⟩,⟨(R u65 Z1695 65),Z6076,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2877 u87 87) u117 117),(R Z7128 u28 28),(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R Z4030 u76 76)⟩,⟨⟨Z799,(R Z5297 u22 22),Z799,Z799⟩,⟨(R u104 Z1965 104),Z6308,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u126 Z3200 126),(R Z7354 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4371⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4738 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1182,(R Z5617 u107 107),Z1182,Z1182⟩,⟨Z2401,Z6596,Z2401,Z2401⟩,⟨Z3503,(R Z7714 u44 44),Z3503,Z3503⟩⟩,⟨⟨Z440,(R (R Z4877 u50 50) u76 76),Z440,Z440⟩,⟨Z1568,(R (R (R Z5785 u53 53) u106 106) u117 117),Z1568,Z1568⟩,⟨Z2635,Z6984,Z2635,Z2635⟩,Z3826⟩,⟨⟨Z689,Z5029,Z689,Z689⟩,⟨(R Z1763 u106 106),Z6138,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2955 121),(R Z7168 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4082 u106 106)⟩,⟨⟨(R u65 Z847 65),(R Z5358 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),(R Z6364 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3258,Z7437,Z3258,Z3258⟩,Z4420⟩⟩,⟨⟨⟨Z293,(R (R Z4776 u22 22) u76 76),Z293,Z293⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5659 u38 38) u53 53) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2441,Z6664,Z2441,Z2441⟩,⟨Z3596,(R Z7757 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R Z4925 u22 22),(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1606,(R Z5823 u50 50),Z1606,Z1606⟩,⟨Z2661,Z7060,Z2661,Z2661⟩,Z3875⟩,⟨⟨(R u7 Z716 7),(R (R Z5200 u22 22) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R Z6194 u28 28),Z1821,Z1821⟩,⟨(R u57 Z3029 57),(R Z7223 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4206 u22 22)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5389 u90 90) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6422,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3326,Z7499,Z3326,Z3326⟩,Z4506⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27981 ok27981)
