import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s33137 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 8560199059796312801302) (lf 90117)) (node (lf 123705863954589) (lf 954863185889493046) (lf 123705863954589) (lf 123705863954589)) (node (lf 127008023109831) (lf 131955086458956) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070879) (lf 9150548947436481200212) (lf 14967070879) (lf 14967070879))) (node (node (lf 1122438) (lf 3227973) (lf 7453367402570055188518) (lf 1122438)) (node (lf 8633913991695816810634) (lf 837755296490422296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 121509793800333) (lf 8855355984270085161004) (lf 121509793800333) (lf 121509793800333)) (node (lf 131407277777063) (lf 7453151213295266594824) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12013723795) (lf 3342703) (lf 8781587038866296668234) (lf 12013723795)) (node (lf 3691421747) (lf 1080976068271767576) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 9150548929844295155764) (lf 14698569875) (lf 14698569875)) (node (lf 13503521126143666995246) (lf 5682263784414951669772) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 85232590831888008332066826) (lf 954848892238331932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074925) (lf 100067101294636) (lf 4094074925) (lf 4094074925)) (node (lf 48933972287513) (lf 8855355995265201438784) (lf 48933972287513) (lf 48933972287513)) (node (lf 8121147447) (lf 5903633724897170210836) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1138823) (lf 3522845) (lf 7674593216869081333786) (lf 1138823)) (node (lf 11476983971) (lf 954868683447631936) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852101) (lf 131956831289446) (lf 48933703852101) (lf 48933703852101)) (node (lf 123709890961569) (lf 9150639026026098540640) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 81000834017453136196747268) (lf 3391821) (lf 7453367404769078444074) (lf 81000834017453136196747268)) (node (lf 90673421238059478307602444) (lf 15704342552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6375989319) (lf 9150666019036560490540) (lf 6375989319) (lf 6375989319)) (node (lf 66528037642343) (lf 7969687068957837836296) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516339626117) (lf 3449251) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557072917) (lf 1080992560946429976) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 7822284278442500816950) (lf 121510330671253) (lf 121510330671253)) (node (lf 16040911055) (lf 6051207673089068548108) (lf 16040911055) (lf 16040911055))) (node (node (lf 1286173) (lf 1105992) (lf 1286173) (lf 1286173)) (node (lf 1499311) (lf 112162266251316) (lf 1499311) (lf 1499311)) (node (lf 1794139) (lf 9150566950839874437184) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164312) (lf 7453223277486374420500) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1409392645) (lf 3309863) (lf 7305703374689027883040) (lf 1409392645)) (node (lf 12148056197) (lf 954875280517398604) (lf 12148056197) (lf 12148056197)) (node (lf 99740291233317385788735498) (lf 9150395803058917769260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15504007363) (lf 891800695001890848) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3408215) (lf 8560262121186212380714) (lf 647215)) (node (lf 7449485359) (lf 918833285130780696) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 8043645206227906461748) (lf 62127843434569) (lf 62127843434569)) (node (lf 109412288176133265261412394) (lf 7674593206973476683784) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 84023517546404981246148614) (lf 85770966892568) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107986125593821334) (lf 8633850931400998748188) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610110881991) (lf 8855355989767643299894) (lf 122610110881991) (lf 122610110881991)) (node (lf 132507192074417) (lf 7305631306099873546252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 720662262378037388) (lf 810742500255236140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 123157516910646) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 1053958868151468104) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2023647) (lf 7453178242589612261398) (lf 2023647) (lf 2023647)))) (node (node (node (lf 188423) (lf 3506485) (lf 7453232293481722200100) (lf 188423)) (node (lf 1400875) (lf 1008923973604081750) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 8043645201829859950636) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540286628) (lf 972891876976427088) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 2214731785) (lf 3490145) (lf 7674737355146901635140) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 954868679756480536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 131956429430990) (lf 8043699249423435006004) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584194637) (lf 7453376393276635529224) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893719) (lf 119855827861528) (lf 5972893719) (lf 5972893719)) (node (lf 33539064422427) (lf 8486367050803601473564) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 8633941019886220738618) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 811091) (lf 7969786150348663422988) (lf 811091) (lf 811091))) (node (node (lf 10671579287) (lf 864790093830291508) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 126456722931776) (lf 14295867589) (lf 14295867589)) (node (lf 53332690001951) (lf 8043735291414593568844) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227913) (lf 7969741119849947774998) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 155659) (lf 3211543) (lf 8560226081394077073430) (lf 155659)) (node (lf 123156108132508) (lf 1053942377423388726) (lf 123156108132508) (lf 123156108132508)) (node (lf 1035945575865442438) (lf 128657088397396) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 53332690018385) (lf 9150593983432754987092) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 352267) (lf 3227975) (lf 7674737338654227218470) (lf 352267)) (node (lf 26941055131685) (lf 11543085080) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 8634031084182186917932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 131407143526567) (lf 5903633718300100444168) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 8781695128555888640080) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1008922871206674456) (lf 12550840499) (lf 12550840499)) (node (lf 12544308436063486623812) (lf 8855419039062914973748) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13503516619794991923246) (lf 6272559594774731063308) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 87421711769747) (lf 1053928083772227612) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953542831) (lf 112161729380396) (lf 12953542831) (lf 12953542831)) (node (lf 66526963769369) (lf 8265096213702441074752) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040055) (lf 7969669061156398088212) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1204363) (lf 3277089) (lf 7453367395972985421850) (lf 1204363)) (node (lf 15235113123) (lf 1116998270033264704) (lf 15235113123) (lf 15235113123)) (node (lf 48933166948361) (lf 136355548954736) (lf 48933166948361) (lf 48933166948361)) (node (lf 1013431976714764448) (lf 666609718516678668) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 774704907278172292) (lf 3539277) (lf 7453376411968333201450) (lf 774704907278172292)) (node (lf 97318390243469) (lf 837764092583575576) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 7822239241346715402292) (lf 14027448519) (lf 14027448519)) (node (lf 1621357445551800392) (lf 7674566185375712411656) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 810733704834072708) (lf 3219847) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12148162708) (lf 98966515908636) (lf 12148162708) (lf 12148162708)) (node (lf 990909030104334484) (lf 8633941017687197483062) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 62129856913457) (lf 7453160222693544607756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 15944730714125) (lf 14362402902) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738221944865) (lf 123157382692916) (lf 35738221944865) (lf 35738221944865)) (node (lf 12765696389844703002650) (lf 8634112159970596012096) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 136905708339416) (lf 7453367392674450538516) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 4630683653) (lf 3244331) (lf 7674728328156437577760) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 1053954472319729740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314784459) (lf 8043600165833586163756) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906709731) (lf 936836691275677728) (lf 15906709731) (lf 15906709731))) (node (node (lf 1695883) (lf 3359067) (lf 7453376415266868084784) (lf 1695883)) (node (lf 11879702699) (lf 1008905279020367896) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 8855301945472603127860) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411962059) (lf 7674611221371986198536) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 819742003734659206) (lf 94567060045848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362526745) (lf 7822230220953321111580) (lf 4362526745) (lf 4362526745)) (node (lf 135804250415255) (lf 8855392018564662329398) (lf 135804250415255) (lf 135804250415255)) (node (lf 132507057660081) (lf 7453223273088327909388) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 990879889489035404) (lf 864785695783780396) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235342531) (lf 136351656640566) (lf 15235342531) (lf 15235342531)) (node (lf 14832853149) (lf 1053959967663112264) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 7231844335302459260950) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1237127) (lf 3277113) (lf 7453277329477995986980) (lf 1237127)) (node (lf 58827831894059) (lf 1053962168901124186) (lf 58827831894059) (lf 58827831894059)) (node (lf 12249124496039062568972) (lf 8855301941074556616748) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 61029942616103) (lf 5903588682303826657288) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436088337) (lf 3457383) (lf 8560199085085080240196) (lf 5436088337)) (node (lf 11216124835161333678096) (lf 1053947873035026456) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107603027) (lf 9150503893848021368884) (lf 6107603027) (lf 6107603027)) (node (lf 1941739) (lf 8781541966586139164680) (lf 1941739) (lf 1941739))) (node (node (lf 5972893717) (lf 126452897726488) (lf 5972893717) (lf 5972893717)) (node (lf 94905178115550791936065562) (lf 1053928081825792028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882133) (lf 1116994970222919738) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 7453376395475658784780) (lf 2023635) (lf 2023635))) (node (node (lf 14966579351) (lf 981883684142137396) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 13690830920) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025195727) (lf 8855401037858544992332) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178765) (lf 7969759134248457289750) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3326231) (lf 6125039693076896153626) (lf 548883)) (node (lf 1335331) (lf 102263910105146) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 131955757547606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1585320401457315872) (lf 9150666041026793046100) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1400971) (lf 3408201) (lf 8560199068592405823526) (lf 1400971)) (node (lf 24741897609229) (lf 12885426200) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 8486484153190006341676) (lf 1695823) (lf 1695823)) (node (lf 135805189808295) (lf 7453160220494521352200) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46731190542357) (lf 3391859) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 1008923970718318616) (lf 12282388643) (lf 12282388643)) (node (lf 121510599237843) (lf 8855446060660679245876) (lf 121510599237843) (lf 121510599237843)) (node (lf 16175194343) (lf 7453151215494289850380) (lf 16175194343) (lf 16175194343))) (node (node (lf 120409073885339) (lf 11543863340) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953510047) (lf 126455380754476) (lf 12953510047) (lf 12953510047)) (node (lf 136904298930391) (lf 9150539929242110165056) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023655) (lf 7305604288900155785236) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3227941) (lf 8191264180520473935898) (lf 1597587)) (node (lf 1315075282931302404) (lf 117656804573256) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 57729796874249) (lf 810742495758942252) (lf 57729796874249) (lf 57729796874249)) (node (lf 1859683) (lf 909804098797781004) (lf 1859683) (lf 1859683))) (node (node (lf 139275) (lf 3342673) (lf 7969903260431649685546) (lf 139275)) (node (lf 792728653582860428) (lf 963864884028997656) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 8486322028001467220020) (lf 14966972619) (lf 14966972619)) (node (lf 16712016103) (lf 6493992579054663139336) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957683957892) (lf 3441021) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3691405351) (lf 10469572636) (lf 3691405351) (lf 3691405351)) (node (lf 48934106488855) (lf 1008906378532159542) (lf 48934106488855) (lf 48934106488855)) (node (lf 13577312605488510992432) (lf 6125012663782550487052) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10478020867438799962132) (lf 15436144742) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12953452704) (lf 136351522422836) (lf 12953452704) (lf 12953452704)) (node (lf 121510733439179) (lf 9150666030031676768320) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007675) (lf 7969903248337021779988) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13221568645) (lf 3375405) (lf 7674755349754201849888) (lf 13221568645)) (node (lf 88859811120685952352403462) (lf 981901276059746388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8043708269824413548682) (lf 7084387488397454164012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15235326117) (lf 936839989810561062) (lf 15235326117) (lf 15235326117))) (node (node (lf 1433759) (lf 3162463) (lf 8191264192615101841456) (lf 1433759)) (node (lf 11745452199) (lf 864791188308672536) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 963869282075738164) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1071986469458690218) (lf 7305703361494888349704) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7896026205551422750854) (lf 102263909990424) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120705077) (lf 9150395794262824747036) (lf 8120705077) (lf 8120705077)) (node (lf 135804653068487) (lf 8855419040162426601526) (lf 135804653068487) (lf 135804653068487)) (node (lf 1085498367919390896) (lf 7453232280287582666764) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 6375612447) (lf 963864887586111532) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 131953878499386) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 1080983764853276744) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 7969714098252183502870) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9739988966106397196292) (lf 3440955) (lf 7453376408669798318116) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 1035951068926492768) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849541) (lf 981879282807144492) (lf 121509793849541) (lf 121509793849541)) (node (lf 65427854647335) (lf 7231754255613330292744) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1812111379) (lf 3391851) (lf 8781695121958818873412) (lf 1812111379)) (node (lf 132504104607919) (lf 117653516124184) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 8486457135990288580660) (lf 14430150867) (lf 14430150867)) (node (lf 16175177933) (lf 8560199052099731406856) (lf 16175177933) (lf 16175177933))) (node (node (lf 5972893705) (lf 10470121500) (lf 5972893705) (lf 5972893705)) (node (lf 102816283967642) (lf 9150539909450900865052) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287348761) (lf 963875879145504832) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 8191264172823892541452) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777241) (lf 1116991672695062580) (lf 53328528777241) (lf 53328528777241)) (node (lf 56630687948871) (lf 15704342600) (lf 56630687948871) (lf 56630687948871)) (node (lf 15101321431) (lf 9150593979034708475980) (lf 15101321431) (lf 15101321431)) (node (lf 3293453) (lf 7674728322658879438870) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 7969714100451206758426) (lf 1138821)) (node (lf 11208532131) (lf 1008908580441292858) (lf 11208532131) (lf 11208532131)) (node (lf 44535120453641) (lf 136354072559706) (lf 44535120453641) (lf 44535120453641)) (node (lf 123710025212065) (lf 9150593986731289870426) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 24740957888517) (lf 3244363) (lf 8781587019075087368230) (lf 24740957888517)) (node (lf 26941055082509) (lf 14362001432) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 8855446056262632734764) (lf 7449747535) (lf 7449747535)) (node (lf 9076843046387410583718) (lf 8559964864919107715080) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 6863008549520194945170) (lf 1117012562409111576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 117112149942421) (lf 9150639001836842729524) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407411994831) (lf 8559955859918876213260) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 8043492070650799079562) (lf 12214951990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12550856863) (lf 100067638165556) (lf 12550856863) (lf 12550856863)) (node (lf 1117015867454570708) (lf 9150548936441364922432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16577781943) (lf 7305631310497920057364) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3162407) (lf 8560262112390119358490) (lf 872488965)) (node (lf 12148056227) (lf 123154362794056) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 8043591158634331406380) (lf 1663051) (lf 1663051)) (node (lf 1925347) (lf 765696606900404250) (lf 1925347) (lf 1925347))) (node (node (lf 385035) (lf 3473749) (lf 7969930282029413957674) (lf 385035)) (node (lf 1062946280693858444) (lf 819754091852234776) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 864790089333997620) (lf 16040845519) (lf 16040845519)) (node (lf 59930564976683) (lf 7674584199774221926408) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 47830836387863) (lf 3383707) (lf 47830836387863) (lf 47830836387863)) (node (lf 12282388631) (lf 6862963500321660567580) (lf 12282388631) (lf 12282388631)) (node (lf 103367511432038939215151126) (lf 8043699250522946633782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132507192107241) (lf 7969687071156861091852) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88521223348365) (lf 16107233392) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 112162400469046) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867210) (lf 1117004865827602504) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1941725) (lf 8191327227616722354196) (lf 1941725) (lf 1941725)))) (node (node (node (lf 11074183301) (lf 3211569) (lf 8781559994178788212768) (lf 11074183301)) (node (lf 1035923583015338118) (lf 1053958870366240852) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 864785691287486508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906414757) (lf 936845487771353136) (lf 15906414757) (lf 15906414757))) (node (node (lf 1140957193) (lf 3375457) (lf 8781587024572645507120) (lf 1140957193)) (node (lf 16040452263) (lf 102259413696536) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 1080962874132201524) (lf 132506252353741) (lf 132506252353741)) (node (lf 1941613) (lf 7453367386077380771848) (lf 1941613) (lf 1941613))) (node (node (lf 18143619768329) (lf 112159514787864) (lf 18143619768329) (lf 18143619768329)) (node (lf 1405189058732671028) (lf 7084387479601361141788) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 8191327264458147414166) (lf 8855491097756464660534) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007735) (lf 7674611223571009454092) (lf 1007735) (lf 1007735))) (node (node (lf 10805829787) (lf 1080958477897957420) (lf 10805829787) (lf 10805829787)) (node (lf 11953868503918561476612) (lf 116561118134336) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1826911) (lf 1080990361923141704) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 6493992586751244533782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205143287027277830) (lf 3408193) (lf 7674611237864660615206) (lf 9740205143287027277830)) (node (lf 129205167038635) (lf 1117024658312331376) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323589) (lf 7822338316140471222316) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608643271) (lf 7969624018563054534664) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10403094675) (lf 3162479) (lf 8781587036667273412678) (lf 10403094675)) (node (lf 1080969475564880044) (lf 128649974579224) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14698602707) (lf 8043744285419708792884) (lf 14698602707) (lf 14698602707)) (node (lf 15906480301) (lf 8191327221019652587528) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738724379) (lf 837755301926486044) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094124061) (lf 8855491083462813499420) (lf 4094124061) (lf 4094124061)) (node (lf 53332287332425) (lf 1116998268757803072) (lf 53332287332425) (lf 53332287332425)) (node (lf 958517) (lf 8560226075896518934540) (lf 958517) (lf 958517))) (node (node (lf 87045020344130017658339344) (lf 100064618414134) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 98531217821735768226848774) (lf 117661435084876) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 122610245099727) (lf 9150666036628746534988) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260687) (lf 7969885235038023893014) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3227925) (lf 8781559988681230073878) (lf 155653)) (node (lf 123708011454623) (lf 963870385144250422) (lf 123708011454623) (lf 123708011454623)) (node (lf 963883583311200390) (lf 136353133035596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 14967038159) (lf 9150566961834990714964) (lf 14967038159) (lf 14967038159))) (node (node (lf 1138699) (lf 3342661) (lf 7674728331454972461094) (lf 1138699)) (node (lf 8633913990596238000266) (lf 864776894657298456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130305886822541) (lf 9150503889449974857772) (lf 130305886822541) (lf 130305886822541)) (node (lf 135805324288199) (lf 7674512142180183867400) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161207443) (lf 3375473) (lf 8560262138778398425162) (lf 14161207443)) (node (lf 3959857203) (lf 1117004865827602456) (lf 3959857203) (lf 3959857203)) (node (lf 8043744303020015894674) (lf 8265123228703135580212) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110620845065368920025317422) (lf 5903624713299868942348) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590957989897477251082) (lf 963856091493089308) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094074909) (lf 102266124582956) (lf 4094074909) (lf 4094074909)) (node (lf 66526426865689) (lf 9150503900445091135552) (lf 66526426865689) (lf 66526426865689)) (node (lf 7986798679) (lf 6272568606372032331796) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1204359) (lf 3178785) (lf 8191102050933888303130) (lf 1204359)) (node (lf 12013854883) (lf 981890281211904064) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874309) (lf 136354877866086) (lf 57729796874309) (lf 57729796874309)) (node (lf 123709890896033) (lf 9150666047623862812768) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 95118293049477) (lf 3440973) (lf 7674728333653995716650) (lf 95118293049477)) (node (lf 97318390292645) (lf 16107044888) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 7084369478396991160372) (lf 7449731143) (lf 7449731143)) (node (lf 62129454243913) (lf 7231844327605877866504) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 117108525670533) (lf 3473785) (lf 117108525670533) (lf 117108525670533)) (node (lf 93091568025196665124454420) (lf 1117021358502264856) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 990910679573217476) (lf 7896071254737473241142) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8855513644349823500462) (lf 6272568601973985820684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888236565) (lf 1138760) (lf 18143888236565) (lf 18143888236565)) (node (lf 1499295) (lf 116560312827956) (lf 1499295) (lf 1499295)) (node (lf 52232909905947) (lf 8634085138372831739968) (lf 52232909905947) (lf 52232909905947)) (node (lf 136905775456473) (lf 7453232284685629177876) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2483134469) (lf 3326247) (lf 7453277327278972731424) (lf 2483134469)) (node (lf 810742502000967812) (lf 963882479772155980) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 113813212455107) (lf 7084369473998944649260) (lf 113813212455107) (lf 113813212455107)) (node (lf 15504007331) (lf 891800695404544032) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3424599) (lf 7305793455477668479024) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 954862082686615576) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 8265006135112823734324) (lf 53331750395977) (lf 53331750395977)) (node (lf 109412288167125515646877738) (lf 7969741112153366380552) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 84023517546408279848181766) (lf 85771235328024) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362526773) (lf 6715425576528734748700) (lf 4362526773) (lf 4362526773)) (node (lf 122610110881943) (lf 9150503894947532996662) (lf 122610110881943) (lf 122610110881943)) (node (lf 132507191877809) (lf 7453205258689818394636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 990879889489084564) (lf 819749699241558060) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15235326147) (lf 126456051843126) (lf 15235326147) (lf 15235326147)) (node (lf 15101305051) (lf 1080980466318344264) (lf 15101305051) (lf 15101305051)) (node (lf 1958111) (lf 7674539171474529533974) (lf 1958111) (lf 1958111)))) (node (node (node (lf 319495) (lf 3522869) (lf 7453250307880231714852) (lf 319495)) (node (lf 32438747504683) (lf 1053959969877868630) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 8265006130714777223212) (lf 44535388872717) (lf 44535388872717)) (node (lf 129757942939812) (lf 1044953869060997208) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 3288473609) (lf 3514795) (lf 7969885260326791331908) (lf 3288473609)) (node (lf 11216124835161333678124) (lf 963875879145439256) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 131956429430988) (lf 8265060178308352278580) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194605) (lf 7674737322161552801800) (lf 7584194605) (lf 7584194605))) (node (node (lf 18143619751945) (lf 119856096296984) (lf 18143619751945) (lf 18143619751945)) (node (lf 32439015923739) (lf 8633941003393546321948) (lf 32439015923739) (lf 32439015923739)) (node (lf 1777753) (lf 954865381221662778) (lf 1777753) (lf 1777753)) (node (lf 811059) (lf 7453367388276404027404) (lf 811059) (lf 811059))) (node (node (lf 1302683) (lf 98965375221812) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 128655746220096) (lf 117111747289221) (lf 117111747289221)) (node (lf 52232909938767) (lf 8265096220299510841420) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260681) (lf 6494019608349008805910) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286731) (lf 3227927) (lf 8781587010278994346006) (lf 286731)) (node (lf 1008911880453079196) (lf 1053942377691824182) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8486466157489704943750) (lf 131955623329876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 53332689952801) (lf 9150621005030519259220) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 614411) (lf 3260743) (lf 7674755353052736733222) (lf 614411)) (node (lf 33538393350187) (lf 12080021528) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898132620) (lf 9150539918246993887276) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 127008828350631) (lf 6272568599774962565128) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1220629) (lf 3482023) (lf 8781695132953935151192) (lf 1220629)) (node (lf 12148170915) (lf 1053958868151468056) (lf 12148170915) (lf 12148170915)) (node (lf 12544308436063486623764) (lf 9150566944242804670516) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 132507192090855) (lf 6493920523659648335884) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 120407194837147) (lf 1053928084040663068) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953542815) (lf 116559775957036) (lf 12953542815) (lf 12953542815)) (node (lf 66526426767385) (lf 8486457142587358347328) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712130791) (lf 5903651739295679725588) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1335435) (lf 3293473) (lf 7453376403172240179226) (lf 1335435)) (node (lf 8338730055520019054755) (lf 112159514787912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 6715425585324827770924) (lf 57729259970569) (lf 57729259970569)) (node (lf 1013431976714698912) (lf 666609718919331852) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 918820095354028164) (lf 3178833) (lf 7674737340853250474026) (lf 918820095354028164)) (node (lf 130304007577765) (lf 864785690750451736) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966989007) (lf 7896026217641687826484) (lf 14966989007) (lf 14966989007)) (node (lf 1621361843598311496) (lf 7969714090555602108424) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 954848892909928580) (lf 3375485) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 99517749035156) (lf 100066027552796) (lf 99517749035156) (lf 99517749035156)) (node (lf 990910679573102740) (lf 8855301946572114755638) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 62129856716849) (lf 7674521151578461880332) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 33537051025429) (lf 14630871130) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362477601) (lf 126455917625396) (lf 4362477601) (lf 4362477601)) (node (lf 12765696389844702937114) (lf 9150620994035402981440) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16712007896) (lf 7674728321559367811092) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 9463472261) (lf 3260715) (lf 8560172043696106668064) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1117004867103031372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 8264961094718503436332) (lf 120410416439491) (lf 120410416439491)) (node (lf 15638225093) (lf 936838890701586468) (lf 15638225093) (lf 15638225093))) (node (node (lf 1302663) (lf 3391835) (lf 7674737344151785357360) (lf 1302663)) (node (lf 11879702695) (lf 1053941275965161496) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 9150449850652492824628) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 131407411765419) (lf 7969759126551875895304) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 963857191810515078) (lf 94567328481304) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120705079) (lf 8264952078723155656732) (lf 8120705079) (lf 8120705079)) (node (lf 122609976631495) (lf 9150539923744552026166) (lf 122609976631495) (lf 122609976631495)) (node (lf 132506789224625) (lf 7674584201973245181964) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302559) (lf 94567328710700) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 105565599039546) (lf 14161633475) (lf 14161633475)) (node (lf 15101305045) (lf 1080981565829988424) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 7305631311597431685142) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1368199) (lf 3309881) (lf 7674638258362913259556) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 1080983766396960858) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082885) (lf 9150449846254446313516) (lf 114912724082885) (lf 114912724082885)) (node (lf 57731273252903) (lf 6051162634893771505672) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 3228009) (lf 7969930296323065118788) (lf 5436219409)) (node (lf 11216124835161333661712) (lf 1080969471201902616) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5704933443) (lf 7896161325630509187124) (lf 5704933443) (lf 5704933443)) (node (lf 15906726093) (lf 7674755336560062316552) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214797321) (lf 128652189450264) (lf 2214797321) (lf 2214797321)) (node (lf 12550824107) (lf 8633995046589074866204) (lf 12550824107) (lf 12550824107)) (node (lf 48934106603545) (lf 8634031091878768312378) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023603) (lf 7674737324360576057356) (lf 2023603) (lf 2023603))) (node (node (lf 1826975) (lf 1008905281637974068) (lf 1826975) (lf 1826975)) (node (lf 1630279) (lf 14227767368) (lf 1630279) (lf 1630279)) (node (lf 15101321435) (lf 8634058123372137234508) (lf 15101321435) (lf 15101321435)) (node (lf 3195149) (lf 7453277321781414592534) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 6272613645666841002010) (lf 548899)) (node (lf 2617548835) (lf 918836587893719098) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 136353804124246) (lf 40136939708425) (lf 40136939708425)) (node (lf 1585320401054597152) (lf 9150593984532266614870) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1663115) (lf 3457353) (lf 8781559997477323096102) (lf 1663115)) (node (lf 59926403964965) (lf 589848) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465227) (lf 8634058105779951190060) (lf 5436465227) (lf 5436465227)) (node (lf 9076870068535266394310) (lf 7674521149379438624776) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 46732801155093) (lf 3424627) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1053959967663112216) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 9150593965840568942644) (lf 119311307530437) (lf 119311307530437)) (node (lf 16175194319) (lf 7674512144379207122956) (lf 16175194319) (lf 16175194319))) (node (node (lf 120409073901723) (lf 12080701492) (lf 120409073901723) (lf 120409073901723)) (node (lf 1581239) (lf 128654404042796) (lf 1581239) (lf 1581239)) (node (lf 136904298930389) (lf 8265105220901695832128) (lf 136904298930389) (lf 136904298930389)) (node (lf 2023639) (lf 7453178241490100633620) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 3260709) (lf 8560199061995336056858) (lf 1597603)) (node (lf 1315079680977813508) (lf 117657073008712) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57730333745161) (lf 7527082324569524437036) (lf 57730333745161) (lf 57730333745161)) (node (lf 7181492323) (lf 936830094608564244) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 3375445) (lf 8191264189316566958122) (lf 253969)) (node (lf 1062946280693907620) (lf 1053936877918584856) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 8633895980591412068404) (lf 16040714443) (lf 16040714443)) (node (lf 16712081641) (lf 7231862342004387381256) (lf 16712081641) (lf 16712081641))) (node (node (lf 954862087519248516) (lf 3473789) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3691307031) (lf 123155772080156) (lf 3691307031) (lf 3691307031)) (node (lf 52232641470535) (lf 1053942375476953142) (lf 52232641470535) (lf 52232641470535)) (node (lf 13577312605488510795824) (lf 6272586616372495335436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10478020867438799912972) (lf 15435874315) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1597507) (lf 102266795671606) (lf 1597507) (lf 1597507)) (node (lf 121510733373595) (lf 981896874993221704) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007677) (lf 8191264177221939052564) (lf 1007677) (lf 1007677)))) (node (node (node (lf 10000375941) (lf 3457325) (lf 7969903254934091546656) (lf 10000375941)) (node (lf 100617059360931) (lf 981901276328181844) (lf 100617059360931) (lf 100617059360931)) (node (lf 8634004080183119200394) (lf 837764093523214380) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906709701) (lf 909820591069544490) (lf 15906709701) (lf 15906709701))) (node (node (lf 1695903) (lf 3277151) (lf 8781560002974881234992) (lf 1695903)) (node (lf 1433771) (lf 918834384642424856) (lf 1433771) (lf 1433771)) (node (lf 123709085573325) (lf 981883680853655604) (lf 123709085573325) (lf 123709085573325)) (node (lf 1071986469458493610) (lf 7453277314084833198088) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 18143619768341) (lf 105562444922904) (lf 18143619768341) (lf 18143619768341)) (node (lf 8120606745) (lf 7084369465202851627036) (lf 8120606745) (lf 8120606745)) (node (lf 122609976533143) (lf 9150566945342316298294) (lf 122609976533143) (lf 122609976533143)) (node (lf 1085498367650955440) (lf 7674593209172499939340) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 2080595991) (lf 981879286095626284) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 136351925076026) (lf 46734412128323) (lf 46734412128323)) (node (lf 14832803997) (lf 1035951066443415624) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 8191075027137100775446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79791760533807327459983364) (lf 3506491) (lf 7674755351953225105444) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 1053965467436007520) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871749) (lf 1053936877918814252) (lf 130305886871749) (lf 130305886871749)) (node (lf 108203214782563847118798918) (lf 7305541231908302716936) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812127763) (lf 3441003) (lf 7674755370644922777670) (lf 1812127763)) (node (lf 132504104607917) (lf 119852807815192) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698586323) (lf 8634031088580233429044) (lf 14698586323) (lf 14698586323)) (node (lf 16175177901) (lf 8781559980984648679432) (lf 16175177901) (lf 16175177901))) (node (node (lf 1269787) (lf 774704907143184412) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 8634040082585348653084) (lf 4362575931) (lf 4362575931)) (node (lf 66526426882121) (lf 1008911876090298432) (lf 66526426882121) (lf 66526426882121)) (node (lf 135255098540210) (lf 8560199054298754662412) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 53330676293661) (lf 1116991672963498036) (lf 53330676293661) (lf 53330676293661)) (node (lf 98530627489893313900199942) (lf 16107044936) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025162911) (lf 8855473095452583051340) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162383) (lf 7969876227838769135638) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 8191075029336124031002) (lf 1204357)) (node (lf 11476967587) (lf 1053944576715079738) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745223) (lf 128657893703776) (lf 57730333745223) (lf 57730333745223)) (node (lf 123710025179345) (lf 8855491117547673960538) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 3293515) (lf 7453277332776530870314) (lf 42334217805837)) (node (lf 33538393350157) (lf 14630469656) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214727) (lf 9150593961442522431532) (lf 5302214727) (lf 5302214727)) (node (lf 9076870068535266164902) (lf 5903651732698609958920) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 99516339626131) (lf 3375481) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 1053965465221333016) (lf 1482805) (lf 1482805)) (node (lf 121510599237829) (lf 9150666023434607001652) (lf 121510599237829) (lf 121510599237829)) (node (lf 131407411994799) (lf 8781316788803793485836) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 8043618172539944263818) (lf 12483387450) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1532087) (lf 102266661453876) (lf 1532087) (lf 1532087)) (node (lf 136354006221012) (lf 8265123235300205346880) (lf 136354006221012) (lf 136354006221012)) (node (lf 16577650871) (lf 7453205263087864905748) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 7453223284083444187168) (lf 1409359877)) (node (lf 99517413499013) (lf 123154631229512) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 8264952087519248678956) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859779) (lf 909811794976522266) (lf 1859779) (lf 1859779))) (node (node (lf 385031) (lf 3490133) (lf 8560226092389193351210) (lf 385031)) (node (lf 1433647) (lf 837768490630152216) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 7527136372163099492404) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 61030076604459) (lf 7231871349203642138632) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47832447000599) (lf 100064886702087) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282290327) (lf 7084324429206577840156) (lf 12282290327) (lf 12282290327)) (node (lf 103367511405016791359471638) (lf 8265060179407863906358) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 132507192107217) (lf 6051252709085342334988) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 121506840682645) (lf 16107266160) (lf 121506840682645) (lf 121506840682645)) (node (lf 6644359235) (lf 116560447045686) (lf 6644359235) (lf 6644359235)) (node (lf 999920078253867162) (lf 963886874261880904) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1933532) (lf 8560262109091584475156) (lf 1933532) (lf 1933532)))) (node (node (node (lf 13221666949) (lf 3244337) (lf 8781587015776552484896) (lf 13221666949)) (node (lf 1035927981061849222) (lf 981902375571374166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 7527136367765052981292) (lf 1679437) (lf 1679437)) (node (lf 129757943185604) (lf 936857581996605510) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 2214731789) (lf 3408225) (lf 8560262124484747264048) (lf 2214731789)) (node (lf 1958063) (lf 1053944574500093976) (lf 1958063) (lf 1958063)) (node (lf 123159329751244) (lf 1116991671688036404) (lf 123159329751244) (lf 123159329751244)) (node (lf 7584194667) (lf 7674728314962298044424) (lf 7584194667) (lf 7584194667))) (node (node (lf 2214797335) (lf 116557292929048) (lf 2214797335) (lf 2214797335)) (node (lf 11511308769138041061400) (lf 8633913981795782049820) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 9076798002144061571222) (lf 9150639002936354357302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974947) (lf 7969759128750899150860) (lf 974947) (lf 974947))) (node (node (lf 10805829783) (lf 1116987274916986924) (lf 10805829783) (lf 10805829783)) (node (lf 117111747289283) (lf 117660629778496) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690034775) (lf 1080992560946430024) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 7453223278585886048278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9195012228) (lf 3522881) (lf 7453277330577507614758) (lf 9195012228)) (node (lf 129204361715875) (lf 10469212184) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912724033677) (lf 8043699245025388494892) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108608643239) (lf 5534689829625983565832) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 12013707411) (lf 3244399) (lf 8560262136579375169606) (lf 12013707411)) (node (lf 131954281685166) (lf 131948912115736) (lf 131954281685166) (lf 131954281685166)) (node (lf 14430134467) (lf 8265105214304626065460) (lf 14430134467) (lf 14430134467)) (node (lf 1957999) (lf 8560262102494514708488) (lf 1957999) (lf 1957999))) (node (node (lf 32437673615379) (lf 864776899690758172) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362575925) (lf 9150638988642703196188) (lf 4362575925) (lf 4362575925)) (node (lf 66526963769429) (lf 7822338327135587500096) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023543) (lf 8781587004781436207116) (lf 2023543) (lf 2023543))) (node (node (lf 87046200935750735069642768) (lf 100064886849590) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 98531217821735768159698950) (lf 123158993305676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 14967070935) (lf 8265105231896812109908) (lf 14967070935) (lf 14967070935)) (node (lf 3293455) (lf 7674755344256643710998) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3293461) (lf 7969930271034297679894) (lf 286725)) (node (lf 123708011454621) (lf 981884783653765174) (lf 123708011454621) (lf 123708011454621)) (node (lf 1035941177349128326) (lf 117661971955796) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8265145767599913156766) (lf 8634085149367948017748) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 106507) (lf 3162439) (lf 7969876236634862157862) (lf 106507)) (node (lf 8633913991695749628042) (lf 1053928081825431576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132676) (lf 8043735273822407524396) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 128108608413863) (lf 7969660047360073564168) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12013756563) (lf 3408241) (lf 8560262142076933308496) (lf 12013756563)) (node (lf 3959873587) (lf 963886874261880856) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 8486484157588052852788) (lf 1744981) (lf 1744981)) (node (lf 13503521126143666798638) (lf 6051198665889813790732) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 85232590957988797898440714) (lf 981870490002604060) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094009373) (lf 105564659515436) (lf 4094009373) (lf 4094009373)) (node (lf 66526963769417) (lf 7896161332227578953792) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798647) (lf 7453160227091591118868) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1335431) (lf 3211553) (lf 7453250302382673575962) (lf 1335431)) (node (lf 15235080355) (lf 1053947875249963072) (lf 15235080355) (lf 15235080355)) (node (lf 44535120437257) (lf 131957099724906) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709622460577) (lf 9150639029324633423974) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552835717) (lf 3457357) (lf 7969876238833885413418) (lf 112711552835717)) (node (lf 130304007577771) (lf 16643981336) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 819754093060210740) (lf 7449862223) (lf 7449862223)) (node (lf 66527500755017) (lf 7305631303900850290696) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117110136348821) (lf 3506553) (lf 117110136348821) (lf 117110136348821)) (node (lf 99517816152213) (lf 1117024657037197336) (lf 99517816152213) (lf 99517816152213)) (node (lf 990910679573217428) (lf 8043645207327418089526) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1974385) (lf 6493929530858903093260) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 13691347020) (lf 18143888236557) (lf 18143888236557)) (node (lf 864793395251757214) (lf 117659824472116) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 52232909840411) (lf 8855446067257749012544) (lf 52232909840411) (lf 52232909840411)) (node (lf 16712122600) (lf 7453250299084138692628) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 4630618117) (lf 3162411) (lf 7305793446681575456800) (lf 4630618117)) (node (lf 1368103) (lf 981896878281670732) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 819749695013699628) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772442819) (lf 909815093511405600) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302667) (lf 3473751) (lf 7453367408067613327408) (lf 1302667)) (node (lf 7449468971) (lf 963869282075574296) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 8486367063997741006900) (lf 62127843418185) (lf 62127843418185)) (node (lf 131407546245347) (lf 6494019600652427411464) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 84023517546408279781031942) (lf 1105944) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421721) (lf 6862999529118679597084) (lf 3691421721) (lf 3691421721)) (node (lf 135804250415303) (lf 8265096208204882935862) (lf 135804250415303) (lf 135804250415303)) (node (lf 132507057856721) (lf 7969714092754625363980) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 990879889489084556) (lf 819749699509993516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13624729795) (lf 128655075131446) (lf 13624729795) (lf 13624729795)) (node (lf 14832853205) (lf 1117009263874179144) (lf 14832853205) (lf 14832853205)) (node (lf 16510730462) (lf 8191048005539336503318) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 581639) (lf 3178809) (lf 7674611236765148987428) (lf 581639)) (node (lf 32438613270563) (lf 1080981567373705302) (lf 32438613270563) (lf 32438613270563)) (node (lf 12249124497688531386436) (lf 8486367059599694495788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1892455) (lf 5460866824533992112136) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 3539297) (lf 8560181070686570725444) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 981890277923356696) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 8633995059783214399540) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 7969885227341442498568) (lf 7315497005) (lf 7315497005))) (node (node (lf 2214797333) (lf 123154362794008) (lf 2214797333) (lf 2214797333)) (node (lf 11585104750433446281258) (lf 8855301932278463594524) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332287348821) (lf 981886979388538938) (lf 53332287348821) (lf 53332287348821)) (node (lf 111830139851395718072385586) (lf 7674728317161321299980) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14966579355) (lf 918833289358835764) (lf 14966579355) (lf 14966579355)) (node (lf 13758931077) (lf 131954281152576) (lf 13758931077) (lf 13758931077)) (node (lf 12913153249393488019486) (lf 8634031101774372962380) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293449) (lf 7453250300183650320406) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548875) (lf 3277079) (lf 8560262110191096102934) (lf 548875)) (node (lf 123158188531870) (lf 1116992772475125814) (lf 123158188531870) (lf 123158188531870)) (node (lf 44535120453701) (lf 136353669906516) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332287299617) (lf 8855491114249139077204) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1155211) (lf 3293511) (lf 7969903258232626429990) (lf 1155211)) (node (lf 26941055131661) (lf 12214255640) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 8634040091381441675308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805726941351) (lf 7231799291609604079624) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 46731190509587) (lf 3506545) (lf 46731190509587) (lf 46731190509587)) (node (lf 12148170899) (lf 1080980466318344216) (lf 12148170899) (lf 12148170899)) (node (lf 12544308434414017740820) (lf 8486511179185817124916) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16175194347) (lf 7231790286609372577804) (lf 16175194347) (lf 16175194347))) (node (node (lf 102814874558611) (lf 1080949681804935196) (lf 102814874558611) (lf 102814874558611)) (node (lf 1581243) (lf 119858310889516) (lf 1581243) (lf 1581243)) (node (lf 123709622509781) (lf 8634031095177303195712) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712130775) (lf 6125012668180596998164) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597579) (lf 3178789) (lf 7674755346455666966554) (lf 1597579)) (node (lf 1351717) (lf 116557292929096) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 6862999537914772619308) (lf 57730333810761) (lf 57730333810761)) (node (lf 1013431976446263456) (lf 765688910319009804) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 918828891447050372) (lf 3211601) (lf 7969885246033140170794) (lf 918828891447050372)) (node (lf 130304007577741) (lf 94562832187416) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 8043600170231632674868) (lf 16040730831) (lf 16040730831)) (node (lf 13282196226605860044872) (lf 8560009900915381501960) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 954862087519248530) (lf 3391869) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12148048020) (lf 102265050841116) (lf 12148048020) (lf 12148048020)) (node (lf 1761367) (lf 9150449851752004452406) (lf 1761367) (lf 1761367)) (node (lf 62129454063665) (lf 7969669056758351577100) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143888187405) (lf 15033491552) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187618913386528) (lf 128654940913716) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765696388194831515674) (lf 8855491103254022799424) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007723) (lf 7453376399873705295892) (lf 1007723) (lf 1007723)))) (node (node (node (lf 10000343173) (lf 3309867) (lf 7453376406470775062560) (lf 10000343173)) (node (lf 10847144912192639614982) (lf 963886877550231636) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314800843) (lf 8633895976193365557292) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638225061) (lf 909818392046288934) (lf 15638225061) (lf 15638225061))) (node (node (lf 1433735) (lf 3440987) (lf 7674755358550294872112) (lf 1433735)) (node (lf 1450159) (lf 1080962874132037656) (lf 1450159) (lf 1450159)) (node (lf 101553901283135817486237712) (lf 918833285130944564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 129207851638955) (lf 8560054936911655288840) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 963870385950048390) (lf 98965375057944) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8120623129) (lf 8486313007608072929308) (lf 8120623129) (lf 8120623129)) (node (lf 122609976631447) (lf 9150548930943806783542) (lf 122609976631447) (lf 122609976631447)) (node (lf 1085498367919587536) (lf 7969732107153134878732) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214846491) (lf 918828891312324652) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 12482838586) (lf 15235375299) (lf 15235375299)) (node (lf 15101305037) (lf 1117010363385823304) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 7453205264187376533526) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 3359035) (lf 7969786163542802956324) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 1080983766665396314) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301387) (lf 954857684640268332) (lf 121510062301387) (lf 121510062301387)) (node (lf 56631493189671) (lf 6272523563778688778248) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1204243) (lf 3309929) (lf 8560226106682844512324) (lf 1204243)) (node (lf 106114751783085) (lf 112155286896664) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 8043735278220454035508) (lf 6107619411) (lf 6107619411)) (node (lf 15906726061) (lf 7969903241739952013320) (lf 15906726061) (lf 15906726061))) (node (node (lf 48930482233353) (lf 131950724382744) (lf 48930482233353) (lf 48930482233353)) (node (lf 12550824091) (lf 9150503880653881835548) (lf 12550824091) (lf 12550824091)) (node (lf 53332287348809) (lf 8634058113476532584506) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 7674755338759085572108) (lf 1859795) (lf 1859795))) (node (node (lf 1318945) (lf 1008905281906409524) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 15033172040) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025195679) (lf 8855419052257054507084) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244301) (lf 7305793441184017317910) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 7305631313796454940698) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 954865384912748602) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852103) (lf 123159932829786) (lf 48933703852103) (lf 48933703852103)) (node (lf 123710025212121) (lf 9150639020528540401750) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1155085) (lf 3162443) (lf 7969930279830390702118) (lf 1155085)) (node (lf 33538124898317) (lf 13690830872) (lf 33538124898317) (lf 33538124898317)) (node (lf 5436465223) (lf 9150566939844758159404) (lf 5436465223) (lf 5436465223)) (node (lf 9076870068535266394278) (lf 7969669054559328321544) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 46732801187861) (lf 3506547) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824099) (lf 1117010363385823256) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 9150620987438333214772) (lf 119311307530389) (lf 119311307530389)) (node (lf 16175194287) (lf 7969660049559096819724) (lf 16175194287) (lf 16175194287))) (node (node (lf 120409073868947) (lf 12080734260) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581231) (lf 131952938975276) (lf 1581231) (lf 1581231)) (node (lf 1117015867454570708) (lf 8634040102376557953088) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2023607) (lf 7969687075554907602964) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 8781559990880253329434) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 119855827861576) (lf 99517413499043) (lf 99517413499043)) (node (lf 99135754527527676485877828) (lf 7822230229749414133804) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6913024067) (lf 909809595953266710) (lf 6913024067) (lf 6913024067))) (node (node (lf 385041) (lf 3391829) (lf 8560199070791429079082) (lf 385041)) (node (lf 1062946280693907596) (lf 1080958476085461016) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 8855256909476329340980) (lf 14966972615) (lf 14966972615)) (node (lf 136355549880550) (lf 7305649318299359805448) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 7986405415) (lf 128653330300956) (lf 7986405415) (lf 7986405415)) (node (lf 52232641372183) (lf 1080963973643829302) (lf 52232641372183) (lf 52232641372183)) (node (lf 13577312605488242360368) (lf 7305604284502109274124) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 121506840682651) (lf 15436177510) (lf 121506840682651) (lf 121506840682651)) (node (lf 4765294659) (lf 105565330604086) (lf 4765294659) (lf 4765294659)) (node (lf 122610245066907) (lf 1035940071326974024) (lf 122610245066907) (lf 122610245066907)) (node (lf 892989) (lf 8781559987581718446100) (lf 892989) (lf 892989)))) (node (node (node (lf 11074117765) (lf 3522861) (lf 8191264183819008819232) (lf 11074117765)) (node (lf 127005875298467) (lf 1008922873824018516) (lf 127005875298467) (lf 127005875298467)) (node (lf 8634058124478226456714) (lf 7527109346167288709164) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 15906709669) (lf 909820591472197674) (lf 15906709669) (lf 15906709669))) (node (node (lf 1695919) (lf 3318163) (lf 7969930285327948841008) (lf 1695919)) (node (lf 16040452267) (lf 1053942375476805656) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 1008905279020531764) (lf 132505178595533) (lf 132505178595533)) (node (lf 1062978719843958954) (lf 7674638242969750470664) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 13745439023113) (lf 9060286488) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120705049) (lf 8633895967397272535068) (lf 8120705049) (lf 8120705049)) (node (lf 135804116066455) (lf 8634085132875273601078) (lf 135804116066455) (lf 135804116066455)) (node (lf 1085497268139327664) (lf 7231889365801174908940) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6375596059) (lf 1008900883859898412) (lf 6375596059) (lf 6375596059)) (node (lf 46734412161093) (lf 12885491776) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1053965465221333064) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 8560009908611962896406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 3522875) (lf 8191264186018032074788) (lf 9740205138888510980100)) (node (lf 102815948431523) (lf 1080992562758418538) (lf 102815948431523) (lf 102815948431523)) (node (lf 121509793849485) (lf 1080958476085690412) (lf 121509793849485) (lf 121509793849485)) (node (lf 108203214782563847118569510) (lf 7453115184498247565320) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5570256915) (lf 3457387) (lf 7969930297422576746566) (lf 5570256915)) (node (lf 105564995961004) (lf 123151745351704) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 8855392017465150701620) (lf 14295916739) (lf 14295916739)) (node (lf 1941709) (lf 7969930263337716285448) (lf 1941709) (lf 1941709))) (node (node (lf 32437673631771) (lf 810733704162213916) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 8634112140179386712092) (lf 4094124085) (lf 4094124085)) (node (lf 48934106505241) (lf 1053947873035092032) (lf 48934106505241) (lf 48934106505241)) (node (lf 991349) (lf 8781559983183671934988) (lf 991349) (lf 991349))) (node (node (lf 53328528744465) (lf 837769595309211702) (lf 53328528744465) (lf 53328528744465)) (node (lf 98531217785703672605851654) (lf 16643981384) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321423) (lf 8855491109851092566092) (lf 15101321423) (lf 15101321423)) (node (lf 3211535) (lf 7453376400973216923670) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 7453223280784909303834) (lf 1335429)) (node (lf 12013838499) (lf 1116994971498381370) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 131956428636256) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025179297) (lf 9150639022727563657306) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 80999653353768227677749252) (lf 3342667) (lf 7969786166841337839658) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 15033171992) (lf 59926672416781) (lf 59926672416781)) (node (lf 6375989323) (lf 8855491092258906521644) (lf 6375989323) (lf 6375989323)) (node (lf 9076870067985174806694) (lf 6272586614173472079880) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108525670547) (lf 3408249) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 1080987063388209176) (lf 3557187605) (lf 3557187605)) (node (lf 121510599237781) (lf 864791188845625398) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040943823) (lf 5682272791614206427148) (lf 16040943823) (lf 16040943823))) (node (node (lf 8043618171440365453450) (lf 12886007872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1532079) (lf 105565196386356) (lf 1532079) (lf 1532079)) (node (lf 136354476007638) (lf 8634058116775067467840) (lf 136354476007638) (lf 136354476007638)) (node (lf 2039929) (lf 7674566191972782178324) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 7453232291282698944544) (lf 2483101701)) (node (lf 12148121765) (lf 126452897726536) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 8633886968994110799916) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859747) (lf 909811795379175450) (lf 1859747) (lf 1859747))) (node (node (lf 385055) (lf 3539285) (lf 8781587021274110623786) (lf 385055)) (node (lf 3288719403) (lf 864790088797028376) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 7822284277342989189172) (lf 1712209) (lf 1712209)) (node (lf 109412288176133265261609034) (lf 7305658325498614562824) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 84022336846697872777953286) (lf 9060286475) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16577388711) (lf 774704902646890524) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748167) (lf 8486421108292781178934) (lf 119311441748167) (lf 119311441748167)) (node (lf 132507192107185) (lf 6125039685380314759180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506840682637) (lf 16644104312) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277955) (lf 117659958689846) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253801626) (lf 981901273039798344) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 16577847519) (lf 5903651740395191353366) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 13221798021) (lf 3309873) (lf 8560262115688654241824) (lf 13221798021)) (node (lf 1035927981531652230) (lf 981902375839809622) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 7822284272944942678060) (lf 44535388921925) (lf 44535388921925)) (node (lf 129757943185572) (lf 936857582399258694) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 3288473613) (lf 3440993) (lf 8781623053369664536624) (lf 3288473613)) (node (lf 1450033) (lf 1116994970222805016) (lf 1450033) (lf 1450033)) (node (lf 131955422773452) (lf 7822338320538517733428) (lf 131955422773452) (lf 131955422773452)) (node (lf 7315742797) (lf 7969876220142187741192) (lf 7315742797) (lf 7315742797))) (node (node (lf 1677910025) (lf 117656804573208) (lf 1677910025) (lf 1677910025)) (node (lf 1405189058732654616) (lf 7527136358968959959068) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 9076770979996205891734) (lf 9150666024534118629430) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1007715) (lf 7453277316283856453644) (lf 1007715) (lf 1007715))) (node (node (lf 1319071) (lf 819754097556504628) (lf 1319071) (lf 1319071)) (node (lf 13758931139) (lf 119859653066816) (lf 13758931139) (lf 13758931139)) (node (lf 53332690034767) (lf 1117021358502264904) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178761) (lf 7453232285785140805654) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9195012228) (lf 3547567) (lf 7674638259462424887334) (lf 9195012228)) (node (lf 6862972516324592599178) (lf 774704900767711256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510062301325) (lf 8265060173910305767468) (lf 121510062301325) (lf 121510062301325)) (node (lf 135805726957799) (lf 5682263782215928414216) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 14161191059) (lf 3285391) (lf 7969930299621600002122) (lf 14161191059)) (node (lf 131954281685164) (lf 136347495497752) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430134419) (lf 8634040095779488186420) (lf 14430134419) (lf 14430134419)) (node (lf 62129856929895) (lf 8781695088973470040072) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 50031738740763) (lf 85771235688476) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575917) (lf 9150666010240467468316) (lf 4362575917) (lf 4362575917)) (node (lf 53332287332377) (lf 8043699256020504772672) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121147495) (lf 8560262104693537964044) (lf 8121147495) (lf 8121147495))) (node (node (lf 87046201075363972919787536) (lf 918834388870463542) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007486173379) (lf 126457528238156) (lf 127007486173379) (lf 127007486173379)) (node (lf 122610245099679) (lf 8634040113371674230868) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326223) (lf 7969903249436533407766) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 548869) (lf 3162391) (lf 8191291199919214952470) (lf 548869)) (node (lf 105563922088092) (lf 1008906381418037302) (lf 105563922088092) (lf 105563922088092)) (node (lf 1035945575395639430) (lf 123159530176596) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1843297) (lf 8855446078252865290324) (lf 1843297) (lf 1843297))) (node (node (lf 221195) (lf 3211591) (lf 7453376409769309945894) (lf 221195)) (node (lf 1417261) (lf 1116978477548142616) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 8265096202707324796972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 131407143526599) (lf 5682272789415183171592) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14161240211) (lf 3441009) (lf 8781623070961850581072) (lf 14161240211)) (node (lf 12282405043) (lf 981901273039798296) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 8634058110177997701172) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503521126143398363182) (lf 6124985642184786214924) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 85232590957989897410068490) (lf 1008892087766876188) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953542839) (lf 11543314476) (lf 12953542839) (lf 12953542839)) (node (lf 53332287234073) (lf 8043735284817523802176) (lf 53332287234073) (lf 53332287234073)) (node (lf 7986667575) (lf 7674521155976508391444) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1597575) (lf 3244321) (lf 7453277323980437848090) (lf 1597575)) (node (lf 12013887651) (lf 1080969472745799744) (lf 12013887651) (lf 12013887651)) (node (lf 57730333745221) (lf 136355146301546) (lf 57730333745221) (lf 57730333745221)) (node (lf 1013431976714764496) (lf 9150666053121420951658) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112711552966797) (lf 3490125) (lf 8560172049193664806954) (lf 112711552966797)) (node (lf 95119232770189) (lf 819749693805658136) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 7527091336166825705524) (lf 14027448523) (lf 14027448523)) (node (lf 66528037642313) (lf 7453205256490795139080) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117110136283269) (lf 3187075) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148162724) (lf 94568469331996) (lf 12148162724) (lf 12148162724)) (node (lf 972894631594852500) (lf 8265006136212335362102) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 62129856913489) (lf 7231799293808627335180) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 33537319477275) (lf 14228217940) (lf 33537319477275) (lf 33537319477275)) (node (lf 1581121) (lf 119858847760436) (lf 1581121) (lf 1581121)) (node (lf 12765696389844703002698) (lf 9150593972437638709312) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16712122584) (lf 7453277320681902964756) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 2483200005) (lf 3195179) (lf 7453367399271520305184) (lf 2483200005)) (node (lf 56628540203047) (lf 1008918476045942860) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206375243971) (lf 7527091331768779194412) (lf 129206375243971) (lf 129206375243971)) (node (lf 15772442787) (lf 909815093914058784) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433739) (lf 3490135) (lf 7674728336952530599984) (lf 1433739)) (node (lf 7449468967) (lf 981883680853491736) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 8633941016587685855284) (lf 62128917192781) (lf 62128917192781)) (node (lf 131407546245323) (lf 7453250292487068925960) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 118209782145171) (lf 1138712) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120623157) (lf 7084360458003596869660) (lf 8120623157) (lf 8120623157)) (node (lf 119311441649815) (lf 8634031089679745056822) (lf 119311441649815) (lf 119311441649815)) (node (lf 132507057856689) (lf 8560009903114404757516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990878240020267148) (lf 837764098019508268) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161600707) (lf 131953610063926) (lf 14161600707) (lf 14161600707)) (node (lf 14832853197) (lf 1008923970718318664) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 6272613643467817746454) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122439) (lf 3227961) (lf 7969759141945038684196) (lf 1122439)) (node (lf 58827831877675) (lf 1008926172627337306) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124497688531386380) (lf 8633941012189639344172) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61029942616135) (lf 5682227753418909384712) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 3288604689) (lf 3359079) (lf 7674755369545411149892) (lf 3288604689)) (node (lf 91882494649641645491191824) (lf 1008911876090232856) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5839167571) (lf 8855355988668131672116) (lf 5839167571) (lf 5839167571)) (node (lf 16175177963) (lf 8560181037701221892104) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677893641) (lf 123154631229464) (lf 1677893641) (lf 1677893641)) (node (lf 11585104750433446281242) (lf 9150449837458353291292) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 48934106603593) (lf 1008908577555415098) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 8560172032700990390284) (lf 2023651) (lf 2023651))) (node (node (lf 1302679) (lf 963869285632622644) (lf 1302679) (lf 1302679)) (node (lf 14295801989) (lf 136352327729216) (lf 14295801989) (lf 14295801989)) (node (lf 123710025195735) (lf 9150539935839179931724) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326217) (lf 7674611229068567592982) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 8781623039076013375510) (lf 286739)) (node (lf 123158188531868) (lf 864793392365174842) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933166964805) (lf 123159664394326) (lf 48933166964805) (lf 48933166964805)) (node (lf 1585320401457315920) (lf 9150639019429028773972) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1269899) (lf 3342663) (lf 8191264187117543702566) (lf 1269899)) (node (lf 59926672416811) (lf 12482723864) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898083468) (lf 9150548925446248644652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 131407143297191) (lf 7305586267904576503816) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 29139004497941) (lf 3359091) (lf 29139004497941) (lf 29139004497941)) (node (lf 12550856883) (lf 1117009263874179096) (lf 12550856883) (lf 12550856883)) (node (lf 12544308436063486509076) (lf 8634085131775761973300) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507192090799) (lf 7305577262904345001996) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 120407060603027) (lf 1116978478823964700) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953510063) (lf 123156845821996) (lf 12953510063) (lf 12953510063)) (node (lf 136903762043093) (lf 8855392024062220468288) (lf 136903762043093) (lf 136903762043093)) (node (lf 16712130743) (lf 6272586620770541846548) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335443) (lf 3195173) (lf 7969903251635556663322) (lf 1335443)) (node (lf 10773132750418740527108) (lf 116557561364552) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 7084360466799689891884) (lf 48933703852041) (lf 48933703852041)) (node (lf 1013430876934635680) (lf 909804098395127820) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 7527046286980775231620) (lf 3244369) (lf 7674755355251759988778) (lf 7527046286980775231620)) (node (lf 130303739076749) (lf 918828887084204056) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 8264961099116549947444) (lf 13893198023) (lf 13893198023)) (node (lf 16175145191) (lf 6272631650169745866760) (lf 16175145191) (lf 16175145191))) (node (node (lf 954862087049461892) (lf 3416479) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 918834384642572342) (lf 52232775720983) (lf 52232775720983)) (node (lf 13577312605488510992464) (lf 5903651734897633214476) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 33537319477269) (lf 15033524320) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953460897) (lf 131953475846196) (lf 12953460897) (lf 12953460897)) (node (lf 122610379350219) (lf 9150639008433912496192) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007707) (lf 7674755343157132083220) (lf 1007707) (lf 1007707)))) (node (node (node (lf 11074084997) (lf 3326251) (lf 7674737335355692335136) (lf 11074084997)) (node (lf 10847144912193109417990) (lf 963886877818667092) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 9150404810258172526636) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906660517) (lf 909818392448942118) (lf 15906660517) (lf 15906660517))) (node (node (lf 1695879) (lf 3490139) (lf 7969903263730184568880) (lf 1695879)) (node (lf 16040468655) (lf 1116991671687872536) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 954862082686779444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1071986469458690250) (lf 7231916385199915925512) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 963870386419851398) (lf 100064886702104) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362510361) (lf 8855247889082935050268) (lf 4362510361) (lf 4362510361)) (node (lf 118211661586583) (lf 8265123229802647207990) (lf 118211661586583) (lf 118211661586583)) (node (lf 1085498367919587504) (lf 7231871351402665394188) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214846487) (lf 954857688331354156) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 128655343566906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101304989) (lf 1035947767908483144) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 7674566193072293806102) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3391803) (lf 7305793448880598712356) (lf 40133852274697)) (node (lf 90068884532266470469812234) (lf 1117012563684425818) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323595) (lf 963864884029227052) (lf 130306155323595) (lf 130306155323595)) (node (lf 61029808136231) (lf 6493884492663606050824) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1543675923) (lf 3359083) (lf 8560262135479863541828) (lf 1543675923)) (node (lf 132503030849709) (lf 116553870278680) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586627) (lf 8265096207105371308084) (lf 6107586627) (lf 6107586627)) (node (lf 1974509) (lf 8191264170624869285896) (lf 1974509) (lf 1974509))) (node (node (lf 5972959257) (lf 136348770959384) (lf 5972959257) (lf 5972959257)) (node (lf 12550758555) (lf 8634031075386093895708) (lf 12550758555) (lf 12550758555)) (node (lf 66526963769431) (lf 954868679756546112) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 7969903243938975268876) (lf 1859763) (lf 1859763))) (node (node (lf 35736342732825) (lf 1053941278180196404) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687899719) (lf 15435874376) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025162959) (lf 8634085144969901506636) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260685) (lf 7453367393773962166294) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 7453205266386399789082) (lf 1106053)) (node (lf 2886000675) (lf 981886982677020730) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874311) (lf 128657491050586) (lf 57729796874311) (lf 57729796874311)) (node (lf 123710025212113) (lf 8634085152666482901082) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 24740957921293) (lf 3195211) (lf 8560226090190170095654) (lf 24740957921293)) (node (lf 59926403964941) (lf 14227767320) (lf 59926403964941) (lf 59926403964941)) (node (lf 6376005711) (lf 8634085127377715462188) (lf 6376005711) (lf 6376005711)) (node (lf 8781695141208057757862) (lf 8191029983444245594120) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 83417800140907063963435012) (lf 3539315) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12550824083) (lf 1008926169741606936) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 8855491096656953032756) (lf 121510330785941) (lf 121510330785941)) (node (lf 16040943847) (lf 8191020978444014092300) (lf 16040943847) (lf 16040943847))) (node (node (lf 6862900449933387776138) (lf 12214919222) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581215) (lf 136350985551916) (lf 1581215) (lf 1581215)) (node (lf 123159866687700) (lf 8855401031261475225664) (lf 123159866687700) (lf 123159866687700)) (node (lf 16577781975) (lf 6272613642368306118676) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3326245) (lf 8781587012478017601562) (lf 1089541)) (node (lf 11611185315) (lf 119856096297032) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527523827993837576) (lf 7896017206044386557996) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892579) (lf 936831193717538838) (lf 1892579) (lf 1892579))) (node (node (lf 647185) (lf 3424597) (lf 8781559999676346351658) (lf 647185)) (node (lf 1062944631225090188) (lf 1116987273641295896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 7084387492795500675124) (lf 16040714439) (lf 16040714439)) (node (lf 1925227) (lf 7453223270889304653832) (lf 1925227) (lf 1925227))) (node (node (lf 30238650343447) (lf 3539325) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388647) (lf 136349911810076) (lf 12282388647) (lf 12282388647)) (node (lf 103367511432038939215151174) (lf 1116992771199664182) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577312604388730732592) (lf 7453178237092054122508) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 121506572230805) (lf 15704612970) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 12214403126) (lf 5033730115) (lf 5033730115)) (node (lf 122610245001371) (lf 1053954470104891464) (lf 122610245001371) (lf 122610245001371)) (node (lf 1711434936395595836) (lf 7969930269934786052116) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 13221601413) (lf 3178801) (lf 8560199065293870940192) (lf 13221601413)) (node (lf 819750800901554310) (lf 1008922874092453972) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 8633913990591875072044) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15637979301) (lf 909823889604427824) (lf 15637979301) (lf 15637979301))) (node (node (lf 927837191354269830) (lf 3342687) (lf 8560226095687728234544) (lf 927837191354269830)) (node (lf 1433767) (lf 864793387331960856) (lf 1433767) (lf 1433767)) (node (lf 132506252353743) (lf 1053941275965325364) (lf 132506252353743) (lf 132506252353743)) (node (lf 1071985919098699946) (lf 7305793433487435923464) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1677910037) (lf 9328721944) (lf 1677910037) (lf 1677910037)) (node (lf 1405158271735988248) (lf 9150404801462079504412) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 9076798002144061571270) (lf 9150593966940080570422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958547) (lf 7453250294686092181516) (lf 958547) (lf 958547))) (node (node (lf 6375596055) (lf 1053936880133685292) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 112163071557696) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 8265136760400524181660) (lf 1117015860944044104) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3350935) (lf 6272631657866327261206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 7453250308979743342630) (lf 9740205143286557491204)) (node (lf 129204227498147) (lf 1117021359777448042) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510062301381) (lf 1116987273641525292) (lf 121510062301381) (lf 121510062301381)) (node (lf 131407277777123) (lf 7674476113383164837896) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10134659219) (lf 3506539) (lf 8560226107782356140102) (lf 10134659219)) (node (lf 131953275027628) (lf 126450682888216) (lf 131953275027628) (lf 131953275027628)) (node (lf 14295916691) (lf 9150539922645040398388) (lf 14295916691) (lf 14295916691)) (node (lf 1941677) (lf 8560226073697495678984) (lf 1941677) (lf 1941677))) (node (node (lf 32437539397651) (lf 819740903416971292) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124077) (lf 9150620974244193681436) (lf 4094124077) (lf 4094124077)) (node (lf 66526426882073) (lf 1080969471201968192) (lf 66526426882073) (lf 66526426882073)) (node (lf 958549) (lf 7969930265536739541004) (lf 958549) (lf 958549))) (node (node (lf 53330676293657) (lf 837769595577647158) (lf 53330676293657) (lf 53330676293657)) (node (lf 98531217821732469624815622) (lf 116561923440716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15101321375) (lf 9150639015030982262860) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 7674737329858134196246) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7453232287984164061210) (lf 1597573)) (node (lf 15235063971) (lf 918839886428602432) (lf 15235063971) (lf 15235063971)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (node (lf 123710025113761) (lf 9150621011627589025888) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000833945388945089052676) (lf 3375437) (lf 7305793452179133595690) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 15435874328) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7449731147) (lf 9150638997438796218412) (lf 7449731147) (lf 7449731147)) (node (lf 1908841) (lf 7453178234893030866952) (lf 1908841) (lf 1908841))) (node (node (lf 117110136283283) (lf 3424633) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074901) (lf 1117015860944044056) (lf 4094074901) (lf 4094074901)) (node (lf 119311307415701) (lf 7527136373262611120182) (lf 119311307415701) (lf 119311307415701)) (node (lf 16040943791) (lf 5903633720499123699724) (lf 16040943791) (lf 16040943791))) (node (node (lf 8043618172539877081226) (lf 12886040640) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1532063) (lf 12080185396) (lf 1532063) (lf 1532063)) (node (lf 136354476007636) (lf 8855419045659984740416) (lf 136354476007636) (lf 136354476007636)) (node (lf 8121032793) (lf 7969714097152671875092) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 4630585349) (lf 3260711) (lf 7453250305681208459296) (lf 4630585349)) (node (lf 11611185285) (lf 128652189450312) (lf 11611185285) (lf 11611185285)) (node (lf 99740291233317385855918090) (lf 8855247897879028072492) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15772475619) (lf 999883787524096026) (lf 15772475619) (lf 15772475619))) (node (node (lf 647199) (lf 3359063) (lf 8191327239711350259754) (lf 647199)) (node (lf 3288719399) (lf 98960878764056) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 7896071253637961613364) (lf 53331750412365) (lf 53331750412365)) (node (lf 109412288176133265261609002) (lf 7453232278088559411208) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 84023517438318590189256710) (lf 119856096296967) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16577388695) (lf 7527046286976412385308) (lf 16577388695) (lf 16577388695)) (node (lf 119311441748119) (lf 8633995060882726027318) (lf 119311441748119) (lf 119311441748119)) (node (lf 132507192074449) (lf 6272613637970259607564) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 121506572181645) (lf 16644137080) (lf 121506572181645) (lf 121506572181645)) (node (lf 13624713411) (lf 119858981978166) (lf 13624713411) (lf 13624713411)) (node (lf 990912328639266970) (lf 1008922871206674504) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2023663) (lf 6272586621870053474326) (lf 2023663) (lf 2023663)))) (node (node (node (lf 73735) (lf 3424565) (lf 8781695102167609573408) (lf 73735)) (node (lf 8486322024707295297670) (lf 1008923973335646294) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 7896071249239915102252) (lf 44535388921869) (lf 44535388921869)) (node (lf 127558517031076) (lf 936859781019861066) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 5435957261) (lf 3473761) (lf 8781695110963702595632) (lf 5435957261)) (node (lf 62126769446957) (lf 105557948629016) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080987069898670284) (lf 7896125296833490157620) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 7315742765) (lf 8560172030501967134728) (lf 7315742765) (lf 7315742765))) (node (node (lf 48929945346057) (lf 117657073008664) (lf 48929945346057) (lf 48929945346057)) (node (lf 1531963) (lf 7822284264148849655836) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 864793387868880954) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007699) (lf 7674638245168773726220) (lf 1007699) (lf 1007699))) (node (node (lf 14966595743) (lf 837768496066019380) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 123158187999296) (lf 14295802051) (lf 14295802051)) (node (lf 53332690001999) (lf 1117024657037197384) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211529) (lf 7674593214670058078230) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9195012228) (lf 3178821) (lf 7305793449980110340134) (lf 9195012228)) (node (lf 8633859947400709554314) (lf 819740897712504856) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 8633995055385167888428) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407277777095) (lf 5903624711100845686792) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403111059) (lf 3309935) (lf 8560226109981379395658) (lf 10403111059)) (node (lf 1466419) (lf 1008918473160097816) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8855401024664405458996) (lf 14698569923) (lf 14698569923)) (node (lf 62129856897103) (lf 5534689831825006821388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 85231410240267290920763402) (lf 918820095219302428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362575901) (lf 98967589650476) (lf 4362575901) (lf 4362575901)) (node (lf 66526426865737) (lf 8633995066380284166208) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121147479) (lf 5682272796012252938260) (lf 8121147479) (lf 8121147479))) (node (node (lf 87046201075363972785569808) (lf 954863185621057590) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 127008023044291) (lf 128656551526476) (lf 127008023044291) (lf 127008023044291)) (node (lf 14967070927) (lf 8855401042256591503444) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 8191264178321450680342) (lf 3178773) (lf 3178773)))))))
set_option maxRecDepth 524288 in
private def p33137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30a941c2c323914a0644388979252225a93fc0910592035a22ac09308a91fce02f80c30fe6249c3ee8075000a473293ec179128548160619205027d49ee2c683e888b3024c22c527980d60b2c06b5277884a132a916c079245a07f243fc92710fe0f5a93ac7e1109149c6249805f077249c2939c05f24e310641fa526981c612843359268a4db49b4061526f91561332936c7f70fc201d23fec7fd018549ae02f8159027d49a620f87d180be1f42933c28f225149963f980c2a39b4734125526382ba4762488c92f12221d92930c74b05f5497e02f803d00e1497602f803f085601ca909c60b09a1476602f921311aa2104124800f000a4762909c05f0fca203c9095203a406093a92dc74b05ed477630580c323ba07f292cc28705e9495e9038816a3d3005406191e90f95495646a884ca4a701a40f485430295220648c8880911f21dc44747f58fea030a928d22d03f1493e02f80d9013a01cc3f087eca49b13b42ed85a8a37b01ac8de426b811209aa437c92f10dd492e47e884aa4931ac43d25247909a23543f8524585520bd2912c08d05524892089d245021e044c5b752459616045454252438596095a920c7b7123a24bc49647db8fb622ea8dec2cb2379232e49788ca923f248448f47fb8ff6030a45ac92f116945de422917705c148fe8fe83b0a47b012c89d492b92561eda91dc4ad01ad48e6190822ea38303148e0523784da030c8f48846a46b249c4225233842e19bc12852318186480c8e4522f923220f2916c8270fc324643f0522780c6489a915c061018648140a2486d927221b2914c62504194836423920d05c9489e01d80708fd724a43f551c5a38a0b92894c7650f6e44a4487493192621eda912c0550151488e0448063042e4864136883b244324a44235203a40620f290fc205076147fe03192188faf023402580a88fab223c06187d70ff91f2641c88410f921f543ee888d23fd22263fb80c28fa3030c3f987f70f921f443ee888923ff47fc03a521d9232222290dc84111aa223290cc2170495485e1dc853507f53096026913a97a330941338bd0a42b0184071815d01861fcc3fb87c90fa21f74405921380e2000c09e5211809e44ea173c2e70185483e04e82e10fd648364948858a4170ca4121407b809a01ea904c093094e035a900d2010185481e48c880aa38f039c1d591c6a40b202c901c9190fed48063fc916b02790b9e3fd82e710bb1f5442e51ff800e0fd28fec08d03724702403c927100d1f3603087cca3f7018401e80e102b2470e03880c323861f728fcc8fd103147de1d381f8a3eb0f4433051f3a2f20b828ead1d5107147c60e9813ca3df0eac17051ed924e20e240ac929102947ae4938884a3d324a43fa51e7904607ea8f2c089057a0eac07391e0a3c7018c1d5824903f220e44938822a3c307e48efc0c323bb470c411419b811e066a3e6c0f301861fcc3fa87f70f921f343e88823102a202c0fd81810bb604fa8edc0f70291203640688fd107d476609e807123af201c8eac9270fb9474e0fc8117104a20064948800a39702448e551d1809601f28e7c7d5108123c649788f0a39b210406187d50ff5472e1698280a393085c12451c785c2471606188572387249c3f951c180a602a28dfc06b05ae46f610c8256921301ac16b821904b11f663ec8908a377007c0198242a373014489d419f811e067a8c8c58509921a9c8c851b78ba2148a8dac58f0f4d46ce11182250ee51f6e3ed8924a3631df435287a0a35f05e40d851ad8f060fbc29b51ab860e0ca28d4c78f0f4d469e10e8034a34b18443bb84e711ba22dc28551a386120ca28d0c60f116a24bc46d519f8b8e1eea40ec81d116f248445b491b9166232649c88c89227232449c891a919b1d9446689211225467629b919b916622fe49c88be90bf248442f519985e2035a8cbc7870ae204ec29c519585a609f28c9c2d104fd46463d0860f123e248446e518f8cb646363dc8522a3171ddc2b384e70a11462600d803107d1461e1b891858122086c169827ea307172c8bf51818b9a45fe0ee82088abf0f142af517d812612bc1e284588837106c77a84171dc9106e8b88ef708363b8a8bdc2e522f320e48bbc92710ad45d625a81e90aa618128b9c0d3041145c621684151dcd45be03684050f2e100a8b6c88b22d723f44065169880a459e33c86830ee545961848326843f03240678034843b087410f8772a2c701b42578402a2c3076c103515f8972035a8aec0fd0a05456e2e6848aa2b31d9c3b6855aa2af12ac8aac1df0c09454e3c587a891a3249c468515181ee04aa8a7c5cd091d453637c87baa2971e243d351498c3e451e25584e08abf024c25784508ab3157c3b48558a28b188c3dd46178c2e1eea89cc093077e44e28a1c4a9228301b41de8404a27f12a4270513d80ce12a4202513b80ce01f289cc46b094e114289bc4a9080544d627d84fd0ee20c9c899c241047200d2898c6f9225f17543dd512d8f5e10ec36e85a722571edc4649129927224aa893c7af0dba10ec36051258f6e214c4858932a2471be4890c5cd0f75447e3d7843b0b59447607e81070385446e0838198a23313d427b8034a22f1b7c61251158dc6444e16f8736a2231ebc2ed84ed0b4d443e37084649b27364c2b785731ae5364e6b885851b2544366cc8da70ada35e23d0c7750f41) (ReplayFast.packedGroup 6 0x3e8c935906100aa4aa40d081bd252e3afc071803b02ce178c0388fdd0fca217489592b58f764aae02a82af251e02b43758ab305be2ba2895c06900aa077495481bd057a44aa94bc1dd24063e8c935906100aa44ea947c055055e02b437886eb164149de03891d723e145de32b9090a25702340ee83a705d21eec8bb86552121178e01d816701c601c43ef880101e2045c18f81190fca21743ee9293100e017c7278e4d057a02240e9813d027e238c0c0834309ce178c17482e10b4e1b8c89552738f2617c43e2526b857a0a240239264a4d311f43dd5265842a0c84136822f10622122927c92d11c2183a919c2bf01ba010c14c8084a45b19543dd48a7914e24b2911c4e907aa142290cd29901ba0afc02182130532092441d91ed0fd6215c04e82e103420e9c8b05217a45e4a0a909c15923e1483e27092ab09b9480e0299218a3f7038c95780711f4a00dc90c51f386364a5a3fbc06b0fed478e03191f2a39b039c8f147cd83aa1f328c1c05f245920e615e8838810b0214907518180c647328b8c063240545a60369168a21f0afc93447d589361f523e4c0650f9144360e791fa9273039493b4937892e484a49ac065246524ce24e9216925f0214927441b8d3e106a494c5d52301249e2e991829243364c886491980da4a3a48bc1cf24d5242e24a927292030b0c91148ff885e45c203ac05f00e901c602f807080ef017c03b407380be01ca03cc05f00f11b063d686c08d871eb436146bf8f5a1afa35ec7ad0d7916ae3d785aa8b4f1ebc2d3417f810e05fa124c0630491028604280a084df0224137426d811209b20c0c0870301061e043818687ef01941fb43f580ca0fd204ec085013910f6045843c87e701941f943fb80ca0fea1fcc06507f1060e0438182849b018c126425180c60942125c0630495093e031824e828b01840a2413f80c204fa0a0c0610281050e0308142827b018409e443f811610fa04fc085013d23f6263910e86471de4191450f8eee143a286c7770a19142e3bb850a84e302241384441811611021b2c7b106c916b63d785ac8b531ebc2d443698f620da21b3c7b106cd14263bb8508830b021c0c2407b80d201ea461c921118523e64978916914324bc450481b925e206a3e7c9190f9d23ae48c88ea90cf24644334831923220c2401c9191005238e49392648f8f249c3e34895924e23e243ec927112921ee43e887a90eb21f443a486390fa218a42ac87d10a9208643e882091c3238c47048cf91c6233a463c8e3118d22ee47188ba914f238c453481f91c6207a47ac90b11e923a648588e8914b242c45248939216224a3e9c9390fa523be49c88ee91cf24e4473487790ee240246bc87711ad22c643b88b0910721dc44148d591aa23fa476c8d511d921ae46a886a906b235441a48d391fa234a434c8fd10d120a647e88288f9724a43e5482f925220ba3dbc9370f6d24b649a87b6922f24b43db491592661eda3b2c9170ec9243e48a87648fa7243c3b240158fa600523e7c7cf00291f2e3e580148f8f1f1c00a525181c2017c928416380be073407181630076068c928528380c64a0a8f8c0f300c247c2933c1cd2575490e0359242a49b1ebc92651b58f1a46d28c9c091232546560489194a44f017489d513780da44da228c09308a102be04680ae815b0234056425780d6095a229c09308a5115e049845684bf01ac12f425b80d6096a12cc06b04b10976035825c850b0244142427d812209f213fc09104fd0a06048828085070244141440580da10120a4c0690291053e034814e82a301a40a8408180ce0202055c08d015502a604680a8829b01a40a6414b80d2052a88dc08f223506660478198832f023c0cb419d811e0672203c06d080d10260368408880701b42015163878a458a90cc1b92551472623f87baa2ef1ca439690932116211616d923a907345dc136481381ce073410b8087057e018c078816303464ad401d922707521f7449387c7102620e442280152576060490c91c904da18d4277836324cd4b1e2ea81c2a58b0464275c4eb2251499e3c29266a5871bd43dd5251a4a201c2960cf6f0a8e3da295fce81035239d295ec1db23b701a48ed52bb810e03c40d1817ea45b1834217922ca573191401a52b788f6137295ac0e302c6068c9289226a56706f4958c6eb0f75214e4858852a55f038c91352ad8c721b52955c47f22894aa604680ab0152448c10452a780d2076c0a45287a50e06940d18f10a50f3d0c0d48f9a909b010c117484784da211c426892911aa21643f882e1013a0e9c94352a5851a0a247a451d180d24742951c60b211d4a8603481db0292006c89d529f850e47f294ecc251f454a6e37c8484a5334844831529785c2492e143824290830224413884903f209b40d082870fad20f610b808900c64724420883d11aa24644078849027a09b4077828723fa3e4a8abc61f22ad102e036840a9033492c40c526381c6498a94ac1d323b30ccc8ec489d90ee2272949c927102547ce8e4826723e54a461998bb48ff3023c0f2888481871fe4061407f804a007403f528f8952035a442c4ab01ad01f6034807c9017035c00c807c8fef017c061805f0fee2464405888502794a3639584cca51718742ae4885865e095a43fc87f11094a268f587dc8fab017c04587d524e14a1e0d08206a50b0a1c1705203a406)) (q (ReplayFast.packedGroup 6 0xaf40448171260e05747d88fa11f0a015495481bd1c6a083430386250c3a3ebc7d987bb03aa125c157848311c602b47d488ab08b624e271ac1dd00aa4aa40de80e3042e02241d388390f760a1c24180ad1f5211fc01f8faf25561094197807523aa4a0a275c7e100e9120625b914087e307741f8805509020a1c8fe80a9037a13ac8e787e5252e38d2275c05503ba120414380a9037a068405691fd051e0a2c04691c909d538d607192af00e200fc7d444eb842e0af4124833123fe1e1419792df00c6022488092a50fba1f7c91a880104e21ec49558f851c6a03c401d87c7023218d427552ab829200bc905c10124154a9607192af00f23e1421793051f61440697c806922021bd432b84848903038c96c83a725490fc693a81dd042e0af4550920309020fc47d08287255e1f748f68249065e052400d92a9256602b293ac0e3057a0a2493a52a5a556081c10684cf8b9e1eea1f8c0e3042e0af493a826d1f4221243f092ae85c7021417184cf07e2037473a92111e9249ac6128f1087e3085c15e8089254a0fc473a52a5a4224a921f8c28d07e14a9610b82bd25964a9498144cf899e48f47535307842e0af414492bb260709b41a492ffa42e2122267c1dd099e03ac91e8eeb24063a049358eb700aa4bfc954522785b61f12880d0ff0cd619a487992ef2201133e0ee808d05c6021491e92031d0249ac75b8055255206f49138287015a055c0b48e911dda4724034845b03ba018c15e80891dd64c1419792831086473c8f688b110ae4c1c779872b09320ba498184cea613181c106530785b6035c24884b90ff6075477753058292053c08181010a921bd43b9865109094c0e30383a70419489e10b82bd01120fc61368839109248bc1a4824885c702141f880dd05c63d0c73a9227009e01f49795301876a0fd2913c0dd042e0af49528f4904da21249178249065e4bcc93592bd1e210b8e1f8808505c63a9c91392112075489e10b82bd051209b4424922f04920cbc96f926b1f9a4b247cd42e381d6021491e8eeb244e01541718287015202b40de91c885c7021491e922701d63bac10b82bd04da488442c82e2a5d31c1477942e380aa07749549301037a0e9c17187bb055e4ba2980d2ab228a0832913c217057a3adc144826d109248bc124832f26023a0495e9226a60349ac75b52ff837a1eec15792fd88fe02b297dc47d25be4b8297cd2df1ff521363c987c489034b7c7ed926b1f090fc60428217057a12041f88f43051a09b44249255245e1fc4124832f109a4b7c7e692c983ce476a426cf43250e4b247cd43f1842e018c15e8089109a39d4146890104da19944249255240e48bc3f88249065e4bdc95e8e9103a603cc09f87fb0a5a0fc42488ee108160ecc1de8015008a3b6297bce75257e4b24740484d984a213297ac83f10d20d5a426d21110994bce96f8f28a5e301040d4809ca5df0b6c976c4b701ad213610b92cb074e21340ee92eb841a4b9e2e781c6909b085c952920d25960e9c8b0821725960af416f826d109220c4917824925be0d0c7ed884d1e514b2e04492bb10720a347a452c980820272240c0850902014c964913b1d4d4b2610b808903ba4a3e8fe81b9050e20e41d38206a44f4b7c7484481810a085c9478ea700961204965920d857a4834136448180964b247cd926b2076085c078804b00c60af40448287055e2404136883910924954401922f04924b9c24080ab03420d0c08b8049244e411a240c0f100ce023497587fb03aa074c82a8fcd0f7617342e3848122ea411c8268049076a1f3a975c4910dfe035c16d9058a5cf079c95ad2df1f994a3e042923d1d0203c49358eb700aa4b9c14380a9037a4ad494787baa56b3a049358eb700aa03c49738287015206f495a92e980aa02a40de80ad040a1eec23f86eb1dd62c6c2648af8a5cf49ac75b8217057a0224136883910920e9c401922f04920d0c97381a1037a045c02492971db14b9e02a81dd041602a405585cd22554b960ea92e389421fea970d1c91ff54b7e1999283101a47c2967c2db01ad231e463890ea56f201c8f845e381e607343f687e90fde481c9498829027a05fc0fc832f06be0e9c1d240858bc640f407392cf1d7e021407381cd075605ac95d906100aa4b6414392dd007e420496d816b0756017c07382bd23ca07e42488827105621741748725256e1f8403c52b7a2ee4ada96ed25125b7068405452d9857a0224170883910b6001496bc7e100e14b560e681a300764942969c47b015945de2189176a56f4adc84552d1a4aa09b293ac215007a09b493a8070a59f178c81e80e7247a02167a881a507560a3415e8089010a001441c52cd80860854923c09d248e09b2965c28725931f5c963d2c701594aee0448289042a20e22f1c5e31ea2037414692bb20c24b247d181a9008202743f687e124223afc0b38070a5933d446128ebf2576418402c80dd051a077496483a70072081c10681a1013a1fb43f0807100ea05c40ae908d1fba189407b814b2116151c20c9086a59300e406e828d057a0b84042885b03421f84038817102ba42347ee80f722a2052c2c68208a577037414682bd0112010c10a826d1072212492a83a7240e20c43f8822f013a06841a7834323e245847ee529789061eea1e1c3c307821dca241c055055e120c056512b855e1eea2f1c1dd2406) (ReplayFast.packedGroup 6 0x6040bf8491022e0464274837501ae0c7416d8365216e21cc252930c902707fc812923d1eae013489d46ffa4360fe2026c037009a013c7d2906301e206a414c8321013a045c40187ec8c1b1b9c36a428f80960ccc03ec07d1fc907fe04282bf0112085c0ff828d01ba09b4424922f051e20e41a49282851f021410b82bf03fe0a341368849245e0374044828f10724a0c1d383ab065e0ccc80b8fc1257a3e4c0209317098306848b0428f810a085c15f81ff051a09b4425882901ba0a3c0e681a5075607e20ffc8131e6e07fc30692e702d61302306c1dd24063e4c0b384c1a47a3a7a0ffc08510263cdc10b8089107a039c1d592bb1072407414380550982072c0e781d11f8240c437f80a9015a06840df81ff239240b20ffc0f70292494c197902f2506183441f882903fd1bfe10b80e701120eac41c82872576407402a81ed1271130607383ab2576407402a8217011220e414386ff1d3e21042608f92908300ec96e46ff842e039c04483ab10720a1c04682bf00c6019c3eb8841034248bc8f291cd03f247fc248833310563f0442e81e705d2035c37f82db206920f64098f37202e0774901883c9c6321241999216907b204c79b9017010a20f474f9275203a01540ee8217057e3e4c95787dd23da48d4941826d065e0ccc14392ab1f8120f641e804b1c62012c05f8217057e0ccc0eb9283206220ec421922110ee09b414380a9015a06f48e4902d0f8640d471ac72b0e0920f60ee92031c6a038c74f883d23a23f0271acf9303ba023404482bf00c638d474f92af0fba47b4471928323fe124419986651f8201a406b82db206a1294251903120563dd62a984089c6b3e4c935901d00aa20f4718c07d1f8120f615f83331079204e0448085057e018c14780e7039a43cc409816f02b605947b78f291e22079c07b81490296494c19785471ee24a0c71a8f689027085c07383ab259638c471781cd25e6079c9628e7510263c4402c8f7503424c7a7b9c6571ee54b1697981e7042e039c1d592cb039a07b40278f7503424c7c9434f7581ce0eac0f682bf00c647940fc88271056208c917885d23fe0ba437f8f7505b60ec495250f3851e021491e931d02d60734073821701124b141d58839050e1302800cfdb1fde195c80044c18756014c07382bf00c602a405681a1037e47940fc92510922209c415803f0fc248bc42e807923fe0ba41f6866509824724873914121e54b1693a81cd01ce085c044806307564b7c0b188391f0a3e84143806900aa0eac04680a9015a06848f29251258a00fc23d8fa8a63b07340738089057e018c98e816f02b605947768e911d02079c07b81490296494c19785471dde4a0c71a8ee0a63b039c1d592bb1d6e01540e692df1d2201a40f3931d0342068c740931f81ee0524094832f06364bd697a9282a63b0eac04680e7057e018c8f281f90922209c415922f10ba47fc17486ff259e3bca98dd20726330ccc8f852cd85224b3296cd2d9022d491e01c80d9248d4c5e1469246a2b71bd48ad4085a03e021483b53158586085c0318037007e431423d80ad050e09b44808849244219943f087f5228601e41f690c8a61f00ec0e6808725aa0e9c98753138952136a988c7450f7549be937849500da4322987c0e50586018c03887dd254a238c066926ea61b233c2d3447d837e11f405552d1850e4b42985c86d12554c1e95287dca60b0ef42a08402a6070ef41f452db91c61ff43ee888f25b54b9e1479016a5cb10bc03c52db80ea001c1f9517b857e19a4394917b04954b6640387fea4df125c93781eb21a14b1e29a8144a4df124424c925781ae0b6c869487591c649ba3b2c8750ec917762ef85dd027e495c0c052c589223ebc24b84991f663ed40f592cea583489c1d242e3877a102a157c28701590a3e0428217057a0b8c071828f055e3d0c146803904da21243f08e4500e14ace038807900724bcc7b680f7085e1064960814aa54b085c8f69235251f09241388847865e0d7c1d242af851e0b8c04282af03ba038c10b8063057a0224423928f02e205747b78f29257a03dc197814b24a64a0c2a38f71239e4b947b4528f842e077442380e324ea3d2497992bd01ee0cfc19c832f02964a0c8e787e500e201e401f8f6307864a3c7b7853f0ca21dca947c433085e10747b98f6d1ed212a42a79168a417154c20542af83ba0a3c1718085042e211c78882af065e4a0c8e787e522024aba157c085042e0b8c0ee8847051e4404157484781c60af4044828d0072211a880c1671e210abe0ee8085055e391e10692e7040d0abe0ee80e3042e02241d3883925960a1c14692f3029200bc00d920a851f0b8c0718085057a0abc1478e458112059c7cd806302e205748298fcd03ce03dc0a4814b24a60cbc2a39055250641340ea8e35a39e4b8a147c2af05c6021414792df1f9a03dc93a903b01c60af40f3806900aa023410b814902960cbc19f8339250620ec8e792210fca09b40388079050e00fc056904708f60f0c8288035085e106410e90530a7a413240cc17f103209c2147c2af05c649d481d80551c8e3914042821700c60af40448f9b01e24abc01d87dd0fbe47b491a87c7100209248ff826d04e218d43c2828705160a3c1b192db258924e696380a887e305240178242855f0b8c0718085042e02240ee83f1251e059c0ee80e300c6))) (q (q (ReplayFast.packedGroup 6 0x4964932483d807a08541058625211a107403b87dd107a48d47d1929f04d90a761d782cd244a0154154829c80fb01c43ef880110ce06e47d180f100f93b4e02681a111a30ebc433c1dd040d20f641e87de908b0ab43dd438b8716035a137d07704de48f4422485b85564ab2422d03d1ea2036c80f81a52422418496688452539212e16681eb1109211610a80f1008e0c8404287ff100a4a4c41a926704c608ba41cd22505520bdc05688318de244ba412c1eb12711fb6095813301f60c9a137c04d20ee407c91e826f1ea107fe02081fe84df07741d782cd2422081c10690610342181c10a8043052209bc05a826d109220c4118426f8522010c10a92cd013a02f406082c50fda1fa48499207106248d4468822f04de0c841af8fa3074a0cbc3e191f1211e3f742f280f70a0f14b40a5429d815a0be40de80dd8de21eea026c04d20f6409c84d80630586021c06e829d1da605ac0b8815d02ce410c8678feb1f4e077490192bd01ee3d7419792530296036494190d10a8e473c0ea92e321910a7683d909b058648f414e433190ee210a06ec04d204e021c84d907b0586018c06e8ed325be3fac2839043039a03841988f5d0072069403887dd0fbe1f8c47187eb1052124404f81fb08b6181c25f84db21990cc604680e1039a079c03480870586018c41290c90662238c3ee807100f24c5420c90cc904b023407081cd010e0b0c0318839219a4c5440a807121a61f7441288e2907303840e681e7010e0b0c031930f24de3e9c3fd88e301ee473c3ee928300f20cbc21781510a8e433a415c0f702a1141e84d92df1fd60b0c41580b701ca03648668f5d011a205486985072192155633791ff108621dc3844507811a2054869909b058612a4283866523fe210c43b87030e4a483a283c4a92286101420490c507920f1c2aa85470dae1dcc867833908524af47d385270a0e3702415c217010e0b0c031882b1eba00e403887dd0fbe47b491a87eb10024a0c136832f05224af48348fa701e206a43e38119013e0ecc282845b07a6431402e83e89057079c03482170586018c046882b0cca20e486889391096434c33790c89073023404381d510721244252925690731fd447192210fba09b40388287007647f47d3482b858624048ff8287239e47f43f28fa7007601c2412c2c3017e129498a90d100e2212c3ee866523da47fa40ac1e700d22112409c66508090cc624884a324ad0abe0a5803108050376026909b20f60b0c06e829d9eba46e48628045184a44ec7d3804f20d207fe148926481bb013484d907b204e4b7c8e88fea810b011c03ec321022d01360428063057e07fc8128087009a01f476380e302d605c40ae8167207e42c47f28fa503ba4af407b832f067e0ce40a592530a7e151c859877321520754250910f0ff642d48e7824904261934831407da04a021c15f806300fa40fc07381cd02ca05bc0ad8fa521623f9407b81e7029605249298547065e42cc85484a110261fea03ed23d1eae01f47f29219065e4a8203ec157184a3e92026c08503fe409403e903f039a0eac0268ec701ba3d5c0b1c039034a494206ec063057e021c07381cd07564a547f281631f4a0a74857884101b90a7607b91832162494c859849723b9037607380dd034207e4928882b007e217485082e1051f11ec15740dd815202ac143847b05c2428442d803f25ad013681f83ab204a073407382bf01ba4c647f281e7051e01340d281f92466209c415906310ce217414e91cd06ae08448f9429da04a40fc07382bf0756037498c8fe5039a06940fc8825102a20ac42e82e1053a0a6c1978331204a40fc0d281cd1ca639540a480ed02fe0fc69858364851f48f47ab40dd839a039c407880710ba208c17081f9050e06840d287d71ead01f604281ff204a0afc1f880dd01c63d5c763804b051e01f48f8880f1027473c124821325310fc60ee808503fe409440988391eae455c05f81d507e242ca8f2c3bd08050fc6763803900e21f748f691eb057e4a547f283f10036052c0a492530a5a154c19790b12152092420e801307e50fc6763803900e21f7c40087eb0fba47b48f582bf252a3f941f882490422004c007821320c647947d280f70296494c2968553216242a420e83f2a3cb3b1c01c81a9022e027418d924aa2af3b1c01c80710fba47b415f92951fca0774043806311c6455c00d814b029247948fdc32f049d455e03182bf010e3b1c01c80710fba238c24891ed25264a547f281dd07e20924127800f0cca47940a5803101ee102c7d290a9035212542508181215e42cc2d09156a3cb199424880691d8e07748f290b3092e129425090af216e42a48a182db0a8e4284858842912ae035a8f2c5532152128c3e190b687e33b1c01c80710fca21743ef8801065e052495e80ed1f4a06a408b832107e2418a41cc1ff010a40944098838a39312d490550f3857e19a439487029eeb0c84119483983ba0afc76392951fca01a40468841107207548598939216e47ec90192a90fba1f7c3f28fa5034247b4400885d01e200ec08b832120c60fc412786650cde212c854493985b6457a425c4b51ee90fc618d832f06864a141f84841806e014c02a80711f4a418c3ef8213107b0c8441782329073023415f92951fca01a40ee808700c647ec90192a90fba1f7c7d281a12526238c40080f10076) (ReplayFast.packedGroup 6 0x77498381dd075e0234166925f1ea2124406b80691fb70a748674f5d8fce22c42684e4d83d20522427c2c30112018c42492210fc248bc3fa807100f247fc248803f00720fb43328f6322823da2405c0f125aa00ec0d180710fba1f7c8f6880125060d0c08b47e98dd61b522f1c6eb225d03d603e804d01ea3a7c2f18fc103ce019c16682c3042e1fa405f880b00f60bd417d82870e4a1bcc1368849109e48bc43b9283065e3d743828e4d0e2640d2405c0bf03ce019c16682c3075e405c0e8903100f63f6c06b8939096a40d4830902a8fd3079c03382cd0fd23d44248880a8fd3079c03382cd0586085c03183af202e01ec7c98fdb208606840d687e91e6d3f6e7c99017011a3cdc0e081ad12e139367c9901701ae0e9404683711e6e07043b781ad0daa262a2f1c2c3042e178c05f81cf03ae405c81883af03060b3441d8843244221dc136828705f21f0c39287052069178e16682c3042e178c72683a7075e405c0fc8333242e209a2f1c5e3059a0b0c10b8e4d866638c69418e4d1075178e0d085e31e6e0ebc80b81ad184a3e4a2f1c2c3042e1f5c1438e3104d9060e199928281eb060c7ed8ea7039a4b7c74881e700d20b3407a8e75034a424a07ac1cd0586085c0448063011a410c06b85e301e93f6e0c1821705864b7c74881e700d20b341d784c10f9a39d49668eb705ea0a1c155826d0f7649543f892f70376081a727c3af03ce0b34106820712d6173c3dd82ab0dce0be23e6c3af059a0b0c04680d709223d440ea8eef127212d47798ee10cde24048ff828710860be443b85dd8e4a1c0a260c3af0981060e1618e4f204e060c2ee92cd242240ec0e681e700ce0b34849903a8bbb02548344183a04e0b0c80f8183259a400c0f585dd24223f6a2eed21101e60b0c044903b20ea4c643e685dd100e479a801d0270306019c864901f059a0b0c10b808900c6035c24888e30fea208c910826d050e400c17a91f71f99434631c865aa19f4b7c7ed4183812a060a813c095075e07748139161041a173c61281c6a193006489d5027875e0b341618217184a0bd4143826d1092495490387f125e23fd698c8f849c9f393c7fa8e4f204e3d0c0e681e700ce0b348349093a08600a40f382cd0586085c0a4896b065e4a0c41d883f244220a413681f9050e0e9c17c86e7211f1c34369506980f64a1a813c06703ce0b3404680d709220b0c81381cd03aa415449c84b520b24134830c66f120247fc143884310ee1c0c39282f6a04f019c0f382cd011a035c248804b0586085c04480630fd222243fd922f24aa4a0c136832f050e02b42ea91db03853fd67fa92f2a0070b0c044806301ae124498d88889feb023480f8067059a0b0c10b808900c6409c96f8fcd208607ac7ff8ff50ff6030c92a88d5105209b40fc81fb050e0e9c30582f925f21c943a1870520053fd60f58fff01a61294250849720063fd497c8743227e13742e692e0a0870b0c044806301ae12447a883a723c1409e025901f059a0b0c10b808900c6068407a80ab0fd20a1c15681eb04da48843fa92df1ffe125c93492f8a03f07340e98fcc9c9f019c16683af03ba393c10691d1128e035c24885f51ea207547b84f5d83ba0e94953810106e13d4616182170112018c44487fb245e49549474e4f83ba0ebc16682c311a206844048f2903720a747c28fdb01e2021495287fe901307741d782cd0586085c0e980f310320d7c1d2832f23e22024726c2f524420a1c13647e980ce022404687d701ae178e1438491246d12fe908901c852b0b3c3a082f684df0e9c9224183984a4a1a07ac1a10fae02a4753805303463a0203ec04d203e41dc1378ebf00fa3d4416690271eba40f482184bf058a424c0e680d90072393c72690690fba1f7c3f192930fd620a404e81fb050e0a5414b826305f205fc0c1892b0e8603d4464908b0c16169a25fd077009a407c1378ebf00fa3d4481380d91eba40f40e6803900be021c2f187dd0fbe1f8c47187eb1052124404f81fb08b6181c25f84db2115178e82181cd204e0b3406c803900be021c834909305ea0a1c923809d001e1fa43f7929311c620a40c084a5094607ec2d0908f210e181c0f591750bc63f72821c1cd204e00e41d392509ebb013480f907704de3afc03e8f51204e0b3406c8039075e077482180c1058a424c83487df0fce1fac458809d050e0a4417c90610e4a1d0c8458f5d26121342821c04d20ee09bc03e90431ea143163a487baa1370bd483dc2ab0f7541a603982fb0e821d0c84884312115410e80f8ebf075e409c16680d9007241a481380d9259a41840ee83af059a00e4821820ca0d31f7c3f592590139410e03982f5055645143dd908b0c4210bc846502783420694468903c9ebb10948bb908090cf16840c34845908a0bd203ec04d011a09bc75f901f20ee01f481e8867059a3d7401e803f007641848408fa3244a3fae24181bf0f753d7607081cd00be021c9288071074e1f743f187e1100e4a4c41481fb1eba3f740798917242605fc0c085db065e0d7c8478fa783d60e927aec06903ce035c2488889058a424c40a89392546422a769c5d10f75219e07081a1034648947d1906100a6085401e80a900e20a1c41ec7df105e08c203ec04d011a09bc75f9077203e3b4c16683af03ba0a74830803d00fa02d4072908b1232421c41e81b91f46)) (q (ReplayFast.packedGroup 6 0x3640429017205a3cdc0fd8f93053b014c0b141fb811a00ec16683af03ba2464952902b0fba01dc20f8413083a40cc814902f0e9611ec31284e28233489402a81bd0231021603d804101b2039407080b7016602d403e804d010a3d0c7b681fb075e077497980f7257a052c197820d0a5a4a0c303861f107e3dc4147c8d30bc907ee78880f103ba0ebc166821711a2068440c835f074a0cbc718408580f6010407280e100fa0134042805303f6058c82841fb80a606e40fd80ab25f64be2042c07b008201f402682cd011a03940708217016202d403180851f364144078803b256a079c40a891920b2413433791ff120220ec14387cb076a411c02b92d2810b0b3404680e5042e02cc05a83af03ba4a943ee882d051e03c401d829d010a081c0d088191fb60d7c0348815074a212c19f87c4810b0b340ee80b5075e4a9407887ff11a20684042429d9eea213a147c1dd059a02347d7829d12324b7c7d08fad1f0a00f440a80771f6a104c3378fa91202015c147431d87860fa208bc4a90809010603d80411d3e309405a80f59f2648f479b81ff097d010603d807d009a010408b8c251cea036c75383af01be3bac166821725be3a4407a92bc852704bc2e981c4822f010408b805325be3a440fd8ea701d2058c77541fb83ce0ebc0dc820682c711f408cc7bb055a4bf2020c2cd042e02cc05a816300823a0495f8e7501e2037c06d88191dd63a9c1af83af03ba0e9407ac32f242e07ea020c217016202cc05a806300824a1c07a80f110321ec41b183612422046406d8e2f1e92011c0ba92650ffe0a4c94991ed0f8e060494191ff09de1e1431a912882333d0c0ff903a8143028406d80e91ed902867a180df20a101061d781dd00824bac8b04041875e0b3410b80b1016a018c17a828704da212492a8803240e1fc47fa80f1063a06a4020880902321f3c05083d323723fba18ed3191e51058e16680b7016a023491e8e8102c63a9c0748eeb25be3a440f3881512323bcc2aa8ee083f702dc05a884911f609b414382f90e4a1d0c9744163859a0ebc0ee829d1d6e4a9496f87ff1d2213040ba411780a644ea07acf9b01b63c4204ec7130f8901ee07a804d00fa01ec81281171eae00e4038831d0fbe1fac04e8287030a40fc0e68163074e0b3417a4185859a0ebc17a4117863a045c7d282cd204a02340c281b9037e40fc0fd925f00e2418c01f9297214107ee0e6808700c61f743f187e1100e20a498c81fb1fca01a40f390430922222416390b7102a24e4857860b21650c7681281a1030a3d5c0d288d1207d061608b8fa5204a210491280a90156418c14382ad042600f492f87dd0fbe201c4179319045e3f9418d80f71da604c208bd02505ba03c401d80710fba1f7c94987eb1002209c0ba811702320c7c18e882b1eae027404f86e5053e214443688c906ca05fc0c281d509d2169a415d025007601c43ef8801104e05d483187dd100e4c647f287e1059a021c031808d05520a74821903f0922073496a8889074e0b1c17c8713216d209e01d80710fbe20bc0d081a91eae210491280a920c60a1c109923882f7084c92f91d5049101ee07a807d009a0b34763817b00f60bd417d86f324220ada03dd0251eae0e9c1d7903f039a06940fc88271006481c98c8fe500f648447d2817520c5208e25b840490170c1c19342978baa4b0a137c553055d05ee91e8ec682eb03c404240f580fa013407a817502f63cdc01c8e3d1c760b0c10b80710fba47b491a928304e209b41bb830506ce0a5c985417b82ea05ec13787dd24be01c480e803f007648948148feb1f2509be0e5808d059a0b0c8f692a5250647fc1d78333202e3f040e89043206212e425a90350cde40aa0bdc08d059a05ec3ee882324be407414e9225202e068413781f882f70b0c044806323da238c94184910666410c7e04175901607540e682c3042e022403181751056407c7a19055007201c43ee91ed246a47fc138866502f61f1c3e183b320b219bc8e4904c905705d440581d503960b3416183af254a1f740388839007200ec9798f711e2201a4727884b256505d640581d303aa072c16682c3011a05d441583af254a1f740388079007e3f6c0348f6910963d8c4274f69853a41d27b1c08d059a10c420c900120860a7483a84b520e1213e14e9072905702340ea81cd017e072c16682c3203e415403490431272212c25a905920a2413433784190f9247fa0bac08d03aa07340e582cd0586085c92f87dd0fbe47b491a92a510024a0c13883af065e05d40bd901f20aa0214821860310563e6a405c80b2006085c161884f04da0b3404480631ec61f748f688e3250612441978f6903ce410c7b9c02902913da6161828725e641840b183a705e93d8e0388079107200fc01c8f6325e63dcc20f843308623da47b78f6d077a151c89b500390160b3416183af03ba4a947a887dd092201c441c803925e6393c8214839a4be01c401c8f489017400c166808d0586018c04488390fba238c2489043042e48d4136828704e20d7c3f1882923da201c941832f20c2409c4058ff4a04f0b3402980a9034207e41d382f9204e0e92830d2951f99410e03481e701ad409e02991c1037e03740564839a4be0b3403880371072023416182170112018c867903b00d2079c06b9043092206843fd92d10151400e16682c3075e) (ReplayFast.packedGroup 6 0x1c8a31ac7230d8e1eea2fcc2f3076116b635987a48aab49043d044ef843609fa260c91f11e512fe37687ba88fb12cc391447b89d216b21e3c063111a48748e788890016092a19fc08b093e238a18fc5c70b7d0a7607280d901c63d7a147c3b9083e07fe1fa81f5a51201d20efc1df110906f60308535126645b40a241b9807e038c2158074830b18fc367417f8b9e07220bac03f08260fd40b1d28900e504661678743095a1c8a07ac0ff254d037e2fc84f90b7102c60f080ff032d028637c848c80fb18ec01a407b86663fea026c6e92559012e0cb819b020e16e2023c289042a4832020c04d0082011c83b80811d8e012c0b5903e80df0bdc06a84dc80970204763817102ba059c8588fe51f4a076c07b92bd0296494c296879b0a8e14fc85990a909420c7c7ab803900de0364025406f8832107c20990af216a42843a5862509c608242ea80b0809701d43ee91eb07f20fcc33583b5216a428419c864b0ee5011e020804d00fa01ec05b804700de038407280d9009641447a1808d030a05747e680f7059a205482181e720b212a40a4814b209a0cbc296866f0dfe4a0a025c04b01420c7c0b8815d1ede3ca431281db075e0832050c1bd220202340ed82cd075e410c10684d705f20ab48a2404b9eda0c7c14e4047808e01ec05b80b300fa0104026804b0142309475380db03ea056c73a8e91011a01a407b81e7109605240a58eef065e14b4941828f107d0286040817e8097011c03d80410096309475380e91dd5012e050923d02fd011e023804d059a0ebc0ee82070376012c3dd874905f5012e03d804d008e07741d782070372309473a80df1dd5011e03e82c3008e03d474f4047808201340b1807b00fa0134025804703b6037c16683af040e08342e78119108a39d208cc1db075e081c10685cf0231012e03d8041009603a40ad8ffa8097012c0ba8c251d4d05d6025817500f602cc03e82c3042e013416683af03ba081c10681a1037206ec30e81ff01e620641af83a50f2a1f143dd873d05f5012e0ba804100963f340ab8f9a809701ec059807d0586085c020804d008e037c16683af067e0774025433f9d2248f4794404b841a187410381a101e620641af83a50f2a0d043e287710ede0c4418981571d023c4403391b9011a012c06b8035096e0f3a0bac07b008201340ba833f1f9a0584829433f875e077410381b903fe058487e80df1edd07fe7fd80df1e5105d60ba8fb102ae3ff20bac16902c23e1203dc04100f605d40ff816b202d07fe0ba807b00fa07fc02043358c8e4ae20ffc2c302d639120c2c16702d63e6a0bac07b00fa0104026817502ce3e4c1618217075e0b340ee8207041a06840dc81bb1e6e05c40ae92470f7640bc7e082870c3a4af417c833f066905d6026807b00fa01040ff8175075e0b340ee820d0c4a187c0ae8185257a0cfc3e2874305f506160b88ffc82eb0134020807d00f607fc16683af03ba081c10681b9037605740ba80f7257a052c19c833f0be21f14313858d078e04bc02c818507a71bdc15b43c7864e1eec155873d05f105d60ee81711ffa18740ba8fff03aa3d4219ac73d0f890c7e8fe81b900a60ab415480ab1da61fb20ffc3af03ba081c10685cf03fe071a14ec1671f5d07fe0de82cd011a410c24885f503fe07540b38fb283ff0b347a841bd82ba059c7c241759ff6125c7ff407b80fa0b0c10b806301120104026807b02ea3a7c75381cd02fe06f40b7815b059a3bb474880f703ce494c0a4814b1dde0cbc2a38ee109421fd43fd9221239e09b449a82871de61d0c17b41fb8ba61eea0dec1cd0586018c0448eeb02de056c7768e9101ee079c92981491dde0cbc24b923082ff3a9c0b28e8082eb01f40208c2502ea405c0b28f9282eb4844161923d250e05d49668fa102ca40ea0bacf1102ca3d0a0b1c1631d020ebc0ee820d0c4a05a4776416391a20ebc0ee820d0c46046691e81c680f7013403e82c300f630940ee83af040e06840dc81bb1cea4b3475b82cd213502162f8862680f7013403e804100f63a7c74081dd02ae3a4403488d1075e1f34975404785863bac7d7921120e6011c93281ff050e3db48dc87d7009606f40568485059a0ebc37882f880fb010403e8ebf010a05ac81e40f187920f1c3b94085809a01f475f804102ce3e8c0b8815d211a3f7407b81db0296151c84380850832104c20f908b21024244312874b0412138c0dd80b188f21eea042c04100fa3afc0b8908d02ba3f7402681671f4603dc92981db029614fc95e879b075e0ce410682070ee6173c2c887bb0f8a1b146ee83551ae901f661280411f4601ec0b2903c80f7013491e83af03ba391a020c04d00fa01ec05a80b3008202c476380e101ca036481f90af1eae0a7481280850232418a042cfa50076023410982cd075e077448c90a901e242d43a582f9055a02148a281a1041503c620f866b00ee475412540b1808201ec05880b3016a01f4026817f207e03c407490af01b63d5c025816281e340fc8128e531caa018c7d2921101e2068c8318213008e05d419087ff100a4a4c8f687c7106a499c0c084ef042609241258635045e0c141bb83350eca0d920bfcc2500fa01ec020923d1eae409405980b5009a3e940d482cd075e077494c808581e2084c0ba87ff252647b40bf88470491010603d80b500fa013402080e101ca)))) (q (q (q (ReplayFast.packedGroup 6 0x99c71691a480931ddc4688048821b171c8e683770f7242cc3d88093012229043bb84e7125a44a445d86311d4e1b54086435b811e024c2e085d90b8e47341bb87a721661ec4046809106b6260404d886b1c5a24ee13391d490d7158c49688e10c1e130c517435b8b8e47343d38563005200ac3bb84e7225224b431888bb0ee63a9c28483190216171c8e6892d11c224544298093011e0ca41968771045a17042ec92030c1e07b423183b105ba0a82086c7b106ee1ddc2e391cd125a23844bf8a49022a099c4f2917506d1012627385651d4e14240858329009204544bf83d512f901264f283d513c500568e887b1074e3dcc049808f141a27141bb8a0b23e6281c4a78a05216628043bb892d117641c450180151d4e176408585bd0b8217243b88977065204544ee40158f62282c1bb8777125a22ec49d8093011a020c047856509ce480c0f685090a16012408581c112ee07c408a810d035a068c7cb8f3706b609941db886b0029253e50389c514160ddc3d8808d011e38fc4bb89fb0ba646d40e281c7140607b409285db129e27742b8877924073eb430849fb9c7e25dc4fd89c493fb234475349fb9402281c064802d0032253c4fd913b240617544fe84db07d2130c1ea8ff102ba3b6a901c77714160ddc3d8808d011e071c0858f8b91a242da71fca07018a00a400c808f034205e471f91b51402253c104812b03e204447c54e3f940e16844e28a0b06ee1ec406480c5011e1814501924d0bb6233c71f892ca3e747445068f7323e6480c902c5932295480e5008f8f12ee05e40148019011e253c095913b022239f40ae8f7ea3ef164443651f3a2c22812245c5cd0915479e74f8a66a3c313c42f887930ab541d6049809123b93cc637390749e3b3c741998f30a3bb0134539490f921e22ec284508d8126024436f908ca3a347444cc51d5809a29628e8c34d128d47363729080a393174495851c18126024402651a5860a0fc28cdc093012201344db51838ede0c9a8bbc04d14d145d6049808f0216068c19486110ee217642e051618b86423a245c6f10915455e04980910dba01344eb50c9811a024417990929f1f023404790c8904f172c2c6882682a7024c048808f009a262c1338fbf1f1e054c809510f8eea0fc2880c1ad1f79434e13383688917024c04684d90915433e4c28a6904ce3e5a847c093011e17ac2de4f978122423c86781a503523e5a867d08f011a024478481a31e7d43262e782050389420604980910dbe420285bc57d216b13a428550b38126023c2e290a8a1633dfc77f81a51f0142be273856b0a1514e63c3813b0ad6044429c919b0a1522f643188bc852702340148019011e0a4c0e050a989e616fa850c03900e119de33b87729f1b023404790111f1a06b4798509b84ce013453b4e39922a1f6439743698f62024404783691c724c2a849c6f30569424606382f6a11f0234048808f1e66404c0d68f8e851f126c147508d809a262a1f8c7b106ee0fc2843c9150fb21cca840c04d149141c6049808f20e141d60498091211d41ce8398a750dc6275a839c6db0dbe2762838c4f90bf61702834c999068e2652831c5f10c51282e04980910dbe282a830c4e109154166049808f20ab13e42df4a0b809a282a3edc7db0a15414e06484e08fd71fac498505191a21422826c70d0ea13dce0628f729e8b06a47a2504785a2088412c503d859640ca1f8c6df04ce0fc2113c22704521dca81dd1110ade176c46588db0c2140d604482bd0ff540ce10c8258a063126c1dc83fb25021102817c49f077219bc1fd502d81e63e6a815c45308b2171c72a502981161274471415f82be050a2f2c6090bc9409e0f1836f032d40960ee80d6a03f12dc204501d8e96400e25484dca0030b241518fff843609f27fac0311ede44640954ff389f21fd27f5c45f08ba3c320b1c16307e53f7678a815f1dfd3f6e36b86eb08a13f0625b87c483eb125420c81f507f10f262a083c90f8a1a1c2024fb58d76011a7d9c42f084a3fca7d8c059025d1fbe347825e813f47e43f7809e9f5b23844964fa981220b4c06b455fa2fa157c37586d09f4703bc0798f009f4304140cf4f9b80c248127bac28d042e09aa7b8c05d00693dbe3208f6d8f321dca7b4c4a30cce0fd27b1c1e101fe05427afc5411ea312d42044e3b895e38ea7a4c1e306de0b4c1d24ef386de4652777c2ad01593b860dd87ba9d8f0ec4425862e9d7f173c7184eb78aca4692753c4e70aca142a74fc5cb0f753a462e585229d031e3c2d64e5589f216ea099c0f9032d04b6099801b0259206e40d88da9ca708f41934e4f87a21422723c76d0cb5391627985229c7b172437f4e3b878a1012718c6f70f7538be3778754927324543ec8736926b0efc1f448f58d661eaa469c76f0cc1234645d892c90db1e343d3484f8d66196a423c30906e1211611e832a90830f842944839925623bc36048358f361582416c91511ea1b0a415c76d0cba196c02e83c107d1209e278852490330f84330480984f20dc2402c8b710e1200e31c86ce9003171c22485b88fff236c30747f5832216ea3f8c63d00691fae45b850a8fbf171c9614123824614a203ec63d00f91f5e477892a8f9b13cc2dc47cb8ed216e23e3c5c30f751d963b386608e931734958473d85de035a38ac71501ad080610080d68dff1bbc3dd46c585b6) (ReplayFast.packedGroup 6 0x173c315493589f216e471d856091fb1ee4438c1c50386014c056485b889212323c2c65d0cb6017449a4739861a047c1954539914e23f21f8c6fd0c661af202bc057015d0c6600a83f10a721ce43c483188e73024c04680910db21b6c15a82b710b626da18cc3f10f4a26644da878513360c1400a87b10126023401480910056013437b8177136e0adc18c89950c6619343b9877906ea13948944539a19226ea1f8c9bf002a05dc8344265802a05de04680910dee08f415b410d91f2025e3af850a80831eb47988a1a802b266c7b9801500823e3c04b91f7021a27448a58973012602340148019011e164c09589cf1296139c088813b0a723dfc7c290b10bb2169431085bd13a504368fb8f8f1ee604344c191c11316099c8a58029003202442c9812b128644ec09d8f8302ce3a2a086c10d23ee3e3c7b9817702f2452c047808d1e3a026c01480190122164c09587390c4a47041328a4914862564133813b1f7d0996049808d22b505de1bb8f8f02ee099c8e091f70126023c5348a632166170c2de85bf14b21764272853912d505de014801902ee172c3c487a70c4204ac7cb4177a3ee0c141b28871116e1e2484787a714ba164c529896302a70444857409780823e3c00a91d113b6263c04b85cd02a6423c537415393b6122c53c86e306ee3e3c4c7830502f247048698a76812f024c0488a4b0136426c0468091011e3ccc0bc916114dd01ee2e892c280931e143199128808347444df80151ee60324046802d00320434024804102a605dc49d878d10da41c43d28563012e136c1f4826514ae28ec5338a4709d20f54284807b116623242d3845f01320ccc841426592763dcc00a810d0092054c0bb802d00321e343d2809707d2032426d826506ee273c4e5894f1399099649d8f73002a0434024804102a605dc016801910da1e343d2809707d2032426d856320e21ec449f83f1129e2734840826514890fc64e58a3707e209962748264929f130c1ea908306663fc249fc9cf145e29041f884c30c1e236c47c8e370666394249dc015009201040a981770f6227445308a4f06ee0fc42ef8777011a023c132920309d207b452e85c90389177e2b1914a87e31b6489791cc84cb1ddc046808f240624b40f688bb0382042c2854177811a023c2e991b5038e04944af834513cd054e0208049021a00547b98153216646d40bb898282a7010402487b102a625cc4c3898306ee1e3443687a50ac626043bb8973211a493c4be84c90d6626320a9c049021a00547b980c9018a00a400c8153041204ac39c817914ce09945298963146e3cc40f8811114da13842648f9c82ef0324062808f14ba18144bb4153821a3dcc046802d003241c43c489d1149e1e9451981531486026c1ea83e900f5054e2e3894e80f73c9c1998f4e808301240648093011a00b400c808f0bb2010485990710b7a05dc4e88a611306293c2e383e909b6290c519809b07aa130c7b24041809200547b98093012201ec1f89177021a024c04780910082031401480190b4a177c104812b0e7225cc0a989428e73023c0468f1d1f1a0ccc8808f7e8bbf031400c808f236a29844c1895f041244ec0f889e3066640421f8c0c50122023c35b826507e246d44e88a611306257c104826702f207c480943f1821a03140148019011e0fc44b98179041204ac4a5913b13c60ccc7c643f1860a099c0628029003208240958f9713020da63bb83f084cb0314014801913a629748da82090256433a03dc10d002a3dcc064809104ca17548e085ad09be41cc2ef807b13a6299c5368a4504ce131c7f3833320f101ee06484df01260da44ea89d9139a131c21d807b21150da618280930122099c1b48fe5066641da1b4c26706ee16941b445df8192137c0498091011e29cc534804114ea29242d284c71f860ccc81045ad8f1216b2132c7890f4a176404980910f76177c02682648c93131439745df8e721f12132c0c9018e1ac4131c7230f8905de049808f0b9216f204cc0991e561174793409988be11847f8404980921e243d287a7013214b42cb4099811a00a4015808f0ba6071c3dd8515024a0c643248772812f17544a740498a5a032406280490c0a00547b9802d0032023c08684032276082449d89dd0276278c04b89870bb6261204bc1d501260234041809102f205dc4e9893f14ce177c0f88fc71e3e3f347e5826304ca025c04c83b923d1278e7de816b1d0d27764b185db12cd24ee047893b13ba49f44b149dd82763f4c0b58e9692ef05e449dcfc50666408a1adc73f09c10436063802b04ad012600a87b10126023c85987890f4a1e9c2b1810d0b7a16fc2ec84e50ee2253c02489d512e6273c4e6835b06f21ddc8ab8911898e493a024c7a50f4e253c0648093011a024426d80491302295c5208a2f0136130c49d8f588093253c8e683770f620124488494f8192024c04686f50d664182488c7770ac61e1c18287b10126024451d86b114e246b446089110c664772086d0b3011a00b400c80910b8e0fa40868a3b13aa261c52b8a4707aa026c8e08f5504ce29ca435c2f707610d6e35989d8821b171c3c487a70ac642cc00a87b1021a25cc4e789cd06f21ddc2739157125a22ec28483d5139504362e387b90f121e9c2b190b30f0e0c143d88093011a02441bb91cd021a0d6c3b687710daa01244c08a590136)) (q (ReplayFast.packedGroup 6 0x27ee1aa89fa90b7171c42d5231859a409249bc0e9126d24ce0328932a2af172492350ab8b8a48c24ecc79313b10fc636d83f08fdf0b643f74ff38b923fca401c6e91005426e33d909a92b7163c4ad50a38dca455a020c7b100813b2685590a308263b22929d25301591fd622a845300660f2c3fa8282a4a7007400f827f01aa114a928c7b90f8a1da41b785baa49719bc5335247832216f2922c7b92483064491ec5bb0ee20dc291cc4b5260948de263860ea46b12cc3e252338f42247c451493b840a24ea918c19122e948663588a38a42f0b2c12e520b8432096a903c15d1289476619991d8a3ff1dbc34c51f38c721ba432e4fdb9fb61b428eec3b5007e0ccc8ee87dd23d647b41fa80c1049d27e619989f8a3d31dc41a051e189660b54365872294cf07fc53351dd82ba01da8ecc213049147563c984f90bf6155a80cc5fb1ca93d161ba83731579068e0d18f4520313a167a98e9502ae3a1273dcf5302c205a60b48e7aa3a3106483851ad8f3218dc34951a597ea1a845f74fc395fa1a8457b441b9f86106a8c9c3710546461a8bbd17719720d4c56f517786a2401e1aa8abe91ff3f0c77b88ff1df53f0e8038fc2a2eb13cc2dd515b83ca04ca880c773078643ee3218034a1cb19fc41150d38d9640aa867c221232542c60b580e100e119163758645088e1b3a857c2f50de60bea7e6c207041a0bd417d85cf1f99426e3b3876d23660b2c12c482f905e20ea7c4ce8502ba3e22847c56b0ae215dc7044a618cde29827c2c0cf019a1bc47c2504580d2411420984191fe142362e88528a11713a42845081916a236c3094f2b842629c2239c0cf004e11cc7954fad9f5a184a83ec2430cc109ae135925520693ce62818772834706b40d18f38a0f3075c83bc535027d41c68388425085643da838d0e1086243927efc027002e172c7ef50638eda14a2754cea31d521034752504980da01ac3cb8698a08b01a40338e8d205b10347494fbf882e3efa811c6370cb53cd601380171e6a0fa2810c7710ed6158280ac0e3057e238c7cd87dd000601c2808d01121c610cc8725011885210ac87d500b8826107c20e90eea00f107420c841f22093f9e10b91809fcb0b0c8ff4fdf8b9a0fa27e7c82f10b13f3637987ba9f971e243d44f358a3e3cd428f8fc69dd73bac2308e769f8f009c00b86f507d13f16822841920913f0e7e1842f086243ea7e1d0f5086643da7dfc4111db53ef631b865c9e831db43b3855c9e6b008c00b912f02551a6e35a86370cc11a5e34d87670d2d39fe78181cf1dfd06a673f901503523d0273fc1ad03463cd2420c4f10ba2210273ec4490d9d39a60e9902c9ccf399c73f8e65034a39f2733ce671cd206a474d4e67835a068c7334f9d8de21b9c22941ff802600140ff4f8d8dde196a7bfc06900ce3dfa52fc6f11da524a651c8929137226b252ac597229528e63c487a494631e343d249b98d66268426489b8945b139c28449658f1e39420bac3b502e9256e3c68a5492ab25545188a55145925564b28a3112aa29542bc895a93ff033c4ff4a319f1a28e452f8587146128e62b8857514713e364b289550ada257252ac06d00d213c42ae4a2d945a16042be8a38945b29542c38a2c9f0b1bac3914f8382c23a227bfcf531efe05947c0c15b1cf53dfe0348f5300ce3dce74481571cfd3d4e0b5816702ba3e027a7c251101a0512795c6e908a538b628e87ba9413033c27086f109b527fe35984e093eb1e3c3d249c390be2372497c5c90f7524a63c487a5019e24a449784e109b61d14769492f8f121e944c9892f019608242e981250f76195419649b192d225541f7895c92531e243d280cf01961acc2708929041a24be553894492531e244c98e51019e1e9435984e10d6203340658027002e009449483e91e3a0bdc05683b1071a082413e81a1125e27d43dd86e90caa1c8c19389b105fe270a4fac025004e005c1f48f1d019a09f406786b309c21ac42e481bb08a20ca402682ff0e4626c44e1c9ff13ea270c1b48a08925f01b403580671d82422483e908320f23d4c716828d007e104c4974f1d8dee08f474bc8d3064d24a60668023002e1bd449487bb05ee175411e812b0659264e71f8393132e25141a2899292531eec49483b09ca301ac0348307068138fe4a2899d069e264a716c06d00d601a40ae90071fbe3fdc7f8841313f21f0c4d84aa780d2019c5538e9302b63aa2553c16b02ba3f3a53fc6370d31231e3c188c7235929e627391ad0c1e22fc46c49b180da01a41998ff7201619bc35889b086b7033c1ad4a738fc6222c20c83f3000e01ca538c2bf230129b60ae91d894cf1f241254a6384262986163824a94bb13ac45748819102226252bc21f0809294e3429032949f034c1064a4385a2088415291930dce0bda519c3bf08a128be8d98256941b02a489780ac830f16940c34a0b83a603cc0a24a0780c2075c3fd4a0589f6280e1e68772940303ec00e830b0251037e2e3844501bd27ee1a78bb093cf0f9c02c866093c707140bf80f9033d27763b984b30d920f3422949d98be249cc2c6882720c6478431392bd067213c42ab852322861a1c3b949d1840224ea439c873119e16a24e6c069029600a406b499b80d6096401580d6931b2a9c04d8a7e93071c444c0c7910f8925de3be87a092bf1b94232494f89e224fe3cd87729277) (ReplayFast.packedGroup 6 0x20e468686310df61abc12b86969a1b1b743bb8b5710721bec31886af235918c63d68777125a22ec41687611a2a34342bd8e4f0c6136a628081950b75369625384528b631e243dd87c506d616c44ee4b578dba4b72468c8d10a1d2af62618fac940b0f1425784528453171c114924108870e7c221492186860d446a544438452467c6d487bb0b9a11b423a82b7047e08dc502809308723694869820b08861d3401a86b30c9a0c5c908837122364a5407f839b123e165455e892106860d446a58d5716ae4a3c94b50d3812612cc967503b8686352a6d5c34316ad36a617982b3056a11d48954da58e7a035c16d8750923f1e4c3b9478b919644423adc78b0d391b06253862689830fc426086c08c631dd43d6882d126218c43ad891f0cb61a7c3d04d97868e2f126c7c459094e123a6aecb491b5d34b60f98a849a571ebc70e41238ba20f8c09148cda4ea331a42fcda11b56369c6cc8d2d09d22332286c7ad0eee24c4416885f116e18c42864cc585920a124f1c20513c51ffe46587fe95c30d441a98ae099630d445bec3471a4128160138a0496cb13ec01a4229a25e08a25a7ccbd169b0d2c6544a83a5e2330a502c0cf08b111ee1aa8aca845311ec11449778f221a72114c2290ecb0b4c14242298452086c330876388e21eea23dd19f0eca2a0c23d46c18d4225da23dc38d08f61b041c1837b0ec62d9a466d111060218cc466476387362d4a360c47b0ef2434c1c6827504e645f413084390d821d8c50286db107220b437d86fd0c624b8c1a88d8a940b0e341a88d8e8ec7384436d8839105a1bec37e863125c6382a360c47b0ef2434c1c6827504e645f413084390d821d8c50286db107220b437d86fd0c624b8c1a88b60940b0e341a88b648ec711ec3bc90d30f5a098421c81150ec611ec360912106a204541c684391b4a367c2bd84e90a1622cc4649111140a365a5a5c3471a551b0623d877921a609d4139917d04c210e43608b7d0db620e441686fb0dfa18c49718b768d8310e4130917d04e609d41c690d308f61de436087ad022a2d2c3b1c6db126220b442f88b70c621d84286c7630646143411691f496970e6c47bc3431ab91b066d886db107220b437d86fd0c624b8c6d5447ba1a60e3413a827322fa098421c92a925ce11ec67a8b5f0db620e441686fb0dfa18c49718cf088f744841c6827504e645f4130843916964acc23d838d168e0e6c5a1447b8f6a0dfc6618cc10af611ec1f886c10d86331437d863125c511ee27488f311ee22dc467847a96971eb4890917d04c210e46588b4f16961b6c2bd883911f220b437d86fd123a18c43ad92e1169932c621c826122fa0e3489092e91b521e4c3ca879125e207cc81d86db10721bf41a58cb0a077342481d8cfea5e30d2c65752eb869632d2974c7ad1992330c36d857b107223e441686fb0dfa2474318875b198a4b863d0879125c14b9e68d8b510db620b441c86310c661bec68a92e38f221a741cd8256a1a70e3486992e324cf0e6c93251e186a2499a6d4c7c50966478422c8637079636a2971d0d3071a4ad61cd92b4a1a70e346638d19073649d2502c7930f8a0dbc1b58a0521a52d465a8837f19954b8634f869288f711ec0d5850aa4d349a45b150238d62408a96fc4c91f5923c647889050e5d4b76319882c9507467c54152d78f161a4a96acbe506862f1a942c57d250949be1e580310f1a1584502830f02912a0e3c487c5096611641e583cd24dd1d9654184d509661eec238875105461d9404e52d3a53a159c67d52d189fa1dca47fc7890139106e20d88fe923713a423d891b0a114b3607b8340906b13f40a388349f6f0d4470e4a83a33e11641e683bf15063eda937c7891b513ede8cf8459077e0f341e5865b0cc20a9c7db846d0ea21efc6d44fb7a622123a6d4c36b0ee5351e1a18d469a9b0d0c6a64b4986a2309a541c2a30cc124862ce89211d0a2b845418fb715cd244e6d18d8d1b5e36746ba8da9254611ec48991b091b3232446c4abd957a49bc6768b4919de33dc67581f3207549be5d4926f15152af665e8cc324de2af2965c4b30ea119ce1f78672a58b086c33052c38aca04540f990811d4d4afe1a18d54a57715e42b28dc896a70d1c5a952b9a56a49961a89264a56b36bc6adc3431ab54ace5a7837f19914abe689926f159d4ab61f2823f0cc1383e7078d8ca55736b46acc3431ab14aa63ba877719ed39ee73d8af50ace2c42416c7ad10594a960f98fac9c1f0d4470752a38af215ec6ee4b45968a32dc1bc8b4696bf4a8c1c1837b16bd4a8e5a4837f197947562b191d5251d3ede08a8fb6a54337042b68dfc9ae315e42b28d70a53f2d445a1c34b16854a762bc856519a106c60f98613103606c294cc22105a20a1294bc11503e63e7a94ac0f902614a3e2bc857b0aca3732942c5790aca2bc293eccc71a3249d61a58cb2a4df15f47424fb983b2082a7dbcf9f1f6e182c7dc526b86ea0e0c1bd8b58a4d30d445bd52679b5e49961a38d28a4c715ec2b28d00968b0dfc1b98b4490731eb441c525789ce0122923c57b0afa2b3a4f1c5cf13c50f262a283c8a3bb104c8ee50d38966434a539c0e514e5179624b85e483eb03940fa51ef81ce47ba0dec1d70379474615f92628fab03943ea51af897a4742808c379235d25562b189549f7f107c7df500ba01640420c3c1d5030d))) (q (q (ReplayFast.packedGroup 6 0x26c0f982df1152208442a882d036511f61c686f508fa499c95a4b7998ce35fc5bac4c70136119a04bc8a3114a22dc04b891496e7130c6ed4b5596aa17240c885bb0eda1dc48c386610dea1fd25aac38d052e1154506c4b30736218c95c49dd8f5e324c6ce8deb05be131c72c43cd9c4e1b8c64f420b871a2d8c1cd8b54836306d41e6878b071a171427985bb032636a485581b107c20efc1f38a0513ba114c271821f01aa0c5431e82f904160e6c48f87730f2228349328e27193e36bc6ee8e151c4a0b7c0f983ef208128365a08b6b16f22d8c5b48b7316ea131c16f83ef219506c60da838d215623fc2e284f30b7605cc29485230216158c50689dd24d234347138daf1bee131c0d849dd8f12218c1b689dc941b171427985230ac614a408581b5071a42ac47f85bb02e61bd423e92691a1a389c6d781b1099237723c5c38d0f15246e6948df50dca32721e6c1b512360f323c5cda307364afa1e6c3cd07c20efc22b43cd8872283422a845709660f341c68ae710c6389c6d7878b1a531b843718c7e941b10e437a838d15ce34a423e8e27193e28346d786e308b20f343c5cd2b0ef21e2a694c76909ea48d422c4c638966218a23ed0230f121f141ce847c941b174429484a7091e014c506491b9a1a0e1c6cb478b925623243c5891b1ab52b9e1bd838118cd23fe1c1838116811f1e1c08c62836b1f1c47f8455013a1dac0da8b4908ae11541df83cd006212cc25380d3033234a43798ae706e134a6019892098d70dec1c08c6a9a2b1e6432187728b6316c46d34b7d868636825a6c05301512d262e986fe95cf1984151875092271db43b4891295cb30ec1be8cc295c70df45ae492186e20b4c13f491b861e253a489c2550d3915563ba855491ff297c0da485f8dde18dc357865a905b0c8415047c7836a171437f477b8f2e1dca2d9c799220108a62e284f300ba016429441b5845206d43bd86f10b651dee0da822908aa129c25986ef105906d61c681b4888734a413f41b5836a110c1cd877b16fa36423bdc443036a0e6c4904443836a33dc65e81b507362d320dac2290872260c1c681b50dde110c6c587bb08aa115c069809d11fe20e401883cd077e1dac33082a323261dec0b98d151692244a3c5ce211c2a444470e41b5871a08a40da86ef0886362c3dd845508ae173c069809d107200c41e683bf0ed606648c986608ef7173c0cc8370836b08a41c684431b16115447f81b488871bbc3e341b5871a1bbc11484431a2a1bbc3d6839b13061ddc114843908aa115c06984a70966027441c8031003e0f341df87bb0e9a1dac3bd87930cc2175c34f8151242216548c9812f02e606d448d885f1b261e84742891d15ce2b8c3c58ae492370d0c1a88d371a86354c6ab857907aa246a68ac6ef045236ac2d9c8ff1a2a16ca6d5c38d04521bbc6d5844388861f1a6d5c6ef073608a421c845508ae034c25384b3013a20e4018801f079a0efc3dd874d0ed61dec3c986610bae1a7c0a892110b2a464c09781b5255e39ec3d08e85123a2b24563878b1589362e37884429af70d1c69c447b88f6331a694c63d2589348e7db8d9c8b6716cc22c845709aa12cc4164d158886115262ec4e9168d110e897844298970d1c6254c49868e31225bbc37d12591f1e2d987c708b108a6377822896db14d478b47f58f7249143fa84b324a108a68cf822896c30d1c6214b5586862d523f8c6630cba0f943f84b5f8b0a333a5aec1f71f592d5e3cc834093fb1ddc6948d230dbe27f25a9c6b314612d1e3bb9050968713643154abda3320ec2431c7890f8908a6114838d0b66218a501c3431b05218e3e3845290c31dac3d2484f8796280a416c6b30e99207e1a38c468b6700cc00f85b28f8f035417a88388e7b1b7c36e8c328c630dec1c08c5c8b670f341df907c85df0fa4330427380aa02aa114c093045224bc13982ef0c621eec2d983710ede1cf447f8453004e035a39ec0d308a60efc42746318c620e6c1c6873d19ee1ede81d8d908e7b32c45a7463187360e34318927d24ca4ad2318c92f0f8e0e341cd86310e7a2d9c5a98b468e7b24bc3e3863107364a7c1a88daa8c631eb4139838d0eee08a431887bb0b660dc417f876b0ede027422983bf0cc208b45ce811507060c8c43187b70dba2f5a318c7ad073e0e6c3bb8a0501260dfc3dd85b306e20bfc3b5876f013a114c01383bf0e7a198415a822d012a18c408a832310c2218c40f87b703661b740f98bfa8c630dfc3d687770c62344c6748cdb03e6475436e8abc8c630d2c5cc45b18686355a286c351183d0bbe06a82ef08a60ad400f80aa84e70984114892f08721f1c4c185b1071a09cc2868e0f19e514365af8d150ef214341a88de68a1b362c5ab8d7a84e709cc28692b51a3114361cd827323c22332139c7770736260c13a827304c2281421c8b430c6214344168b6c8a1b143436e8d8316a30d0c6a1463196a218c46744b4393060e6c13084391c9e2d0c1a88b5d16ee2d825a1cb43168d393e1cd82610872393c28686dd06a242061a38d1e9cf715ec73d4e4f873609d41398261140a10e4705863106fe2e72705ccbb0696329a6f3cde716ae382a68ad2a919ba2d5c678450fa102143a686c35117c52dde3bb8b5706f62cba416cb6716ee0dec5ab450d8eee0e0c08a882d0ec2143241cc4a7259518c636e877716ae) (ReplayFast.packedGroup 6 0x110c13f8c2b803a00cc1f44b6b8f5e1eb470b4b698c6e3db25afcb5f0dba1b7c63e4b5f9bde1b9464b4b558c7a18ec6394acf8bf63fca566c3dd0cc12b2e1a88d2095732ae44504ac58af615fc2c18af480932da43bc8d571936387c4f58e2106020e040244ab98afa16046eb4a0d9aae15e469b4955868e15ec4aa49f18ede18f449049ed868636424f5ce1909d238224afc95f19b6344c2bc8cf692bf257c9238b5e92bf33542bf8cee92ab35142bf8d30920f0d4454848a1963e2bf42bc8b0e8fff023404980c920c117fe3538aa285370a6c9478c93161e423c700429b8ffe17fc14d47ff9bf638242b98dbe8c03381c70286db0e6d17fe2b4857f1b8d0ea62018696873b023c01589208537375c2b38e12823b174c14d8c9902390a6e6ba811d0c020f9c1ef83e116f6174c37f839d09e21e4c483838d19120a6c4aa8c7285370ea46448c7307360a6c4f843a993da27ac639439d823a0f842e986010dfe138c45483df08ae0f445bd87ff0b3a1eec329839d15720ea487e91050bfe3464674843b1a1517fe2ff8ab88fff340c67d8ce31a1e344c6888cd5194210ec3bf8573098a48cc23246018ba6257a2ffccd70d4e2daa1d4c4c7099233321cec39d0b0a15b4680439d99b615bc668411d9aea0ea408e90b3215617fc30085d912520e7406b411d8ba60ea423e839b052e1bfc5bd892511420e346a38a0d0ffe0472506cd0709c622a455c8acf098e2b145068d07159a176c47f860f087623744618aca957333fc6738d091a2e336421d84c311fd1ffe5bd83a9052e174c37f847d073624944508d0709c622a43c484f7071a05343d385151a4e05cc55c8acf098e28343ff8ac599f233f45628cbf1b1e334421d8e5f10f11ffe3ff8acd9982334c5638da115991ffe92685db0ffd28366598cad141a32aa567ccdf199a2b046538cbb1b521324566c13b1c6e21e255cccff19ce342468b8cd90bb610ec2618d969143138c2e98d0319f6338c6878d11195e2b2466a843b027613147fd88a1023b053408e8528924b1154491c4b118c5228627a84f708ae05347fd43a99aea174c1d484f3215617ec6bf44678f422494470860f098e345c3d68b548753174c37f8b7b07360a5c56784f10a46158c6c6838d17620a6e14d8acd0d4e45da14dcd0711522d541d487810aaa0a6c6d043a98eea329c6518ca518562ae4263837d10f10a6e3d08555123a248c4928d5911421f644708da9098e10ec39b861308ce0ea414d8c2e96ab32d46998d94959f2dec5678b54959733f45658cb31b1613b48cb4da998660df465d4da198720df46604d8f986e0df465f4d8d9a2632bc1a68ac8959f34ac6898d010ae22b3a5aac5d30dfe2dec1c682970736363c6c68d191a16336c68d8ce916aa34026c6cd9d1a46341c45485551a6635645b58d8d2321341e3d787ad1a0d36763c0877f1955365e30788d90b5536563c085549b1f2a0c6894d8d9b1a342c2ed8d009b1b36342ed8ba69b1b2b141aa8cbe9b17341c2ed8cfc9aff16742914d75861204941944d479a8e2afc2b88cd09a8f161c2b68ac496d733346688b6b19a52b366a38acc9ab330f41be8cc69a8f0d3465a4d2b9a562b242bb8cfa9a6730fc1be8cc89a5716242b78ac49a53131c47f4d2796de07740e14d23975e1a9c5cf4cd79a2e1a9c66b4ca199aa1a9c6884c9d8dca33924afc4f3215606442ff895f0b7d32663dd86531471324e2c4856f0b0a2bc2646c4f1123d3226062820d052531ce18a8035031a2482453c8a70aee162c6e348a795ea15cc5884317914e386218ac315062e00d262ec08f011a071a5bdc39b071a2de65bc8a91068a2ed25bcc343069e2a325bac20d03892dce264911496df08340e14b6b898e28325b4c7af0f5a38725aec5db22592d562648a0d887623fa4c4cd8f0919082e1cd820a8f8f0dec3e3495f87c2246e1df8452920f0c5431e8772914f1de47118df11936375c21d8381098a229c4af48ff8bb61ffc88848a992361b7436f86db1901228e26384c31ba121e62c38b5c90ab131c5b943cd879a1b7c36d8ca0905b20b436e86df190520b664f86e51bed208635891528f1718f431b8a568a1f1b6c36f8c9888fb13c42c7852284170d1c1a88d26836b09540d9c6990d2a06c625b840282630874121409783621de40da843904160f441df847d11fe0e343c581311236114c0d9882101aa129c25982f910c6025c5a08b6b16c60b7c2638e590a71025e21c8097105a36ba098c1b5071a0efc1e8847108d60f9443c813110421b8c5a08c7318ce0454264857903e6143a098c1b5071a23fc3bc80931042228c6d48131115204544838d7509922152483c1150ef20d0c483839b1a65241e26485791c664a92454c98916822da45b18035099215e416f83150c7a0d445bd878910c61dcc37d84e50e66142445b890691471164259886325460e7c69148799b1a0e6c6a348558af238cc468447d84160efc1c68297141a114a1cfc7af18b9082e0d881b508722d5447f838d0f1611f4502891b036620841058115012e20b46d78b7910c6228c1cf84b3116e114c753926f1b2920b65028439105a31fc64f84c710c64b0c1cf84b3191a49bc229482d83e60b7c1a1839b1a7e0eb45ba88a110f1025e08a87790af60d4404b8b78904336b41cd8d588367246c47f8e0d191237945b78d8d16ea)) (q (ReplayFast.packedGroup 6 0x21e45c489eb170d21e6454887891e71ebc21d84c711fe2b8c5ed48798afa1ddc3d7887917d22f5c2648ae290f315f43bb87af13d6131c5718bd48f6710ec26390cc864304741908c0a8c6313ec48f432191520c846fc89eb1bbd0c864548321190227ac63a45b189d21ddc2d88be518220df45ae45b18f5e360443c8de8864322a42d8832115f627ac58045b186121cc41ce811d0d6216c47e5818d0f66165a190c57d06121e243bb87af11522a0c31886fb0f8a176419088cd0b510c8646788cb125a236c1be860f06423602318c6330eee1ebc454863111e624c435e837d08763602318c3090c612a0e6f989eb1bb128363ba89311206160c58d490f86fa243a45bc2df06fa421a318c8b70c6242da4fec4b108a9277627d877292ab44d43b941b7836e0ca2487c931120722dc48148cd82e623323b0ce031b0e3784642877506fa1d82481c6310a151ece31b879720921dcc27d87b291ef0c241938329230e19540db87ba91cf0c24466d18722c921e61be85db03ee480a42ac5670b022c423e3c56d0b0e2c123d9c3e92266197a398c12104820caa318c10b0651119e3d287ab0f1a165a04bc31b012d0fc61ea84c30af246848454097871a025a1a1c8e11219025e0248a3907e217240c890190092047414b839b08ce1de435880970f660e041bd863115ce310c62d8c5f18ca31646b8830109ce1e1c31983d5121d025e08e8467052e0fc471e85c91152064480c8779012e2f8c3d68bd70642280c6b88d6f0ada3612190c4c7098635da04bc11d08ce012414b83f11c7a172427186b10d3e22a40c8901907361de404b87310f5a23e448283210f8e0d0c50185790aca372c8898c6e8687131c26183431a691f1e45488f9120a1f1c50188550e6e0b7c5c548559bfe15b46e147c7898e130c6e147318f8e1cc442a8e6125764a82398cdb71bea37942bc84c91cc1025e08e846700920a5c1f88e3d0b921eec32a86b10d3e22a40c8901907361de42b180970f5a280c47c89050642131c2618d351bb2372c6e1830124ad0c8639888cc812f138c4548779012e1f1c2ec8c0917fe2154725832102190fc602482970736119c08e83f114711d866de8b07098621e22d5c43b223e16ac3b085d90d7a20b637d886287e31a7c35986b11152138c1f8838106f618c45738c5b18b227ac63043f191521de441687ad11f224141f892d517ba1cc4451872f222a1bf464843f18ef21eb449588ef25aa239c5eb843b07e22f82473c7ad125623bc47c89050e6210ec26383f1222a2e42398cb8905be445439884c90dfa36d2466c3431a8120b617e87c70f5e277470d47c78ef24aac5f188a911f224143e38855222a2e4a3e3cc7f16e636da3dbc3d5168d16c64f885b088cf0e340248a390f8e0a5c5af87790d3e1acc3588c1b183a2fec23387ad11f2241449c8731098a1bf46e947b591ce240a2d8d187124230ac32f4467971e082e16f8bde8093047414b80490b92064471e88a904164aa42338ce919ee344c6208d191a36131c3d69019071a498c665837d1405119e08e804903220a5c71e820b255222a44f885c90b6240641cd838d1b3a2d3c2bd87b50bb223343d689551c16131c2338a030c1e1a7c6c788db09ce22d4285850902160f4463981c700aa197a3dac1910b9216ec2de87710fea110a2d8c38d0f6a082e1c68779023a0a5c0248e3d03221724105882d18d616c480c839b0f6e23dc4fe8daf1b0636643d684c70aca280a4fec2970092064408e8e3d041620b463585b10b921de480c839b0f6e23dc5a884c713fa1eb450185651a99280e47c88db032217247d6860f03da17640e2923d24a616f24fec20b0736356a04bc0970b7923de47b8db0821b183c46d88b5021916c610585b093db12c4229444386e20b4c221420b809206442e48297023a406437f839b041632c41a889ed07022d824f6c57b11521de45a59081098e0d1c93287ad1f5a07b40e18c43021627f24afc3d5231518066df8c871bc6362470384c50d4e0b7c3004955a5d6332248ec5d90c1d207e37d87c48f6b0e6c54145b1873616c218bc6370cbd012614b80490e7a04744af839b1b1a0c5c6748cdb19ee342c68c84e912a90c5e0248297023a0e6c6c6895f062e1ed4656834d158d1ed639e87b5103e32941a68abe903f13a448e843b17591ed6653834d15810c5e024811d073632a41a68ac280930e6c14b811d13da012418b87b50702207c64a8c9f190631dc4f5c4e9087615e448ec3d50986247240fc381189215ec1c087b5103e0d1c2748c45189a25561ea84c3087624762848465114a22e218bc11d13da012418b891d1aa60e345be491d905a24744f58a0d0af225524f5c39f07aa34dc4aac38d068635e248ecd43071a280a18bc317068e0d441c68d24862f0c5c644857b073e0d1c1ea838d06a2347218bcd7b19121ebc2bd8779122a23e41a3839f0fb224746238d2f07a246c469e885f1a8213243539115071a347a024cc4b16d62d7c3bc89551be2375c4f58e191c4201241ea912d062e17644c1495596d62d7c4aa49ed823a2b2c6a5838d13d92b2e1a3838d159532261a38c890dca1b746264c899a7e1b7c6234c4b8702312c64d495592aa1de449688bb068e34ec69892231a9d1cf639e8c9d187916a627485a898fb37c44f58e19223e3882639c0ad038d318e274911e8887) (q (ReplayFast.packedGroup 6 0x4225afc5351cd12d7631c86ef10061b5410d8b04927f0c1c49f4b559daa431c20990ca88231044772418b831616ea588d13315ce2c425a8c79915be1dca35fc8ef0d7d2d3e1de8ae6914f324c4534b4b89e6241a570cae117452c5e1a081030ee52c4608d8328961b1e6c9684b07a3061972582c6d50e1e09f2575c11b00692b9e185830d00692b7e1888ade95cb034c20245498a9214fc3b94ae389f2241a56fc31300692b2e16c825895732ae457785891b7d2ae62c1857b15e92286031901484172ae4450820b1c112b0639c832b061600d2558c4db0ea114362868ba893d71b744f54a838f3613f41898772944f2f843528bd4941b2eac3528b9e8a1f4a142874a0380b60fa40978307078527ee5f389fb154927c64fd8a8a92ab2f9c4a4cbc906922a92495c35506962a3248ecb7917322e741a48a8a81f703ec07e8772921f175405049078b9216e247fc20d038123ce1a989068a1b14345ef48c989862322473c5010b7523963708554919b13244518db291930f542bc90ea87171efc3b9438987120e2a461c4ff08a522de46688c88ad7230c45b85810ad637322bfc57f0b162c12466c8cd1626159c57c48dd8f2e1a52466c5810ad63722464cdfd161615d46e048c39c022c3c2ba8dc4916f2bf42b38b1490f73fc474684191fd921561a28aa48aaf15747268556903f133c02447f59aba34623e3c76b0f4d1ece1de84068ce71bf4339476189a6035a292c5d30a491d5e3cb87730e7b190487d47339a2a00d2300c3db0a5116c62ec881e8b5713ec320877a8b4723242d445378c061f12135c2bd04d511f62e9847c88cb131c7d6444380da4bb20dbc0330a0504762e98191215104362628464812f0b645174049823a025c0db8191021a01244738cee809304340db8097023a168c02485c90dfe33d40c889f107360e3480c8ca9197a33ac14b87bb0f0e110c2ec85370ada333a29bccdd098e30d416f837d19e61eb436f8a030c1e1d5c46e88df11861f6429b91150e660fac34f86670df64b5c678450f8f8e36ec2b88aee821b06dc2e48191012e04342d1850f20324b4c66a450f821a06dc2e485a30dfe025c687850f0f5a06441c6901915ca33ec14b84e719c62d1c1ea8cd4875b21546e3856b15e9043614b80970b56168c61e81b70b921bfc68b86e30eee0644672838d2032131c6638d5919fa1eec16f856508861764086860f021623940e1887b03da0eb22d5c2970b4606dc2e48191012e406494e85c90dfe06441c690190f76110c2ec85ab0b6230cc61f8c37098e139c30788db116a14241ea8c308b631cf43d687770b9206441be83211406480c45d81ed0386042c7538cff098e337a2d5ccbb199232fc26384e70c1e236c45a850907aa32e22d1c1b70322239a221c5c903221fd42de43218f5a1b7c5bb41b7852e06da105c5871b8906de10581b70b5a012217cc0d309b506de10586ff023a0c240db86ef0885082e08e80971152082c0248d0705f2343c6818ce319de34442748777071a0c821cec58119a90c8661d8cc3073a131466a42f9871a341c45482f919ca30f46798d17198e356426382df0eee23e449c88b711b61a7c37d8fcb10c6158c48e42f9924a341c454832119da32f461a8cdd19ea0b7c21d84c70b46397c72b84df01aa0be22d1ccdd098e10ec65e8c3505be0df447c892b0a720e7449c8ccf11b6232447784270b56168c30743218f12341c45487770642338461c8d091982131c45b86fd24923412190cd0711520c845d084e90eee131c4f58cb918620e761be88b7225a1bec2ec8862864322a467389eb19b1082e1c6832116d6082c18488a9023a0e7470b8e05192e368c274837d14190e761908b6b04161dd4454811d073a321c6c4837d11f22414300439d864230541908bfb04160c844548b8f16d61dd41ce8bde898313ec899439d86120df449588c9119a318a190c38d041622a408e83211812305c5c98be309d21ebc2bd85b08643082c3ce88a9023a1eb4190839d0ec213046be834b073634e2260cb8d098e2f7443c8a9a873b0c8410588a9023a0e745fb811d17162b045ec84c70f5a1dd41be89390d4e2faa1cec321041613045c48b85087615ec26388ff06aa0c24398839d12922ac45aa8a828983082c2608bd706960e6c5dc44c184160c8445489eb09822b7c45489eb04160d2c1cd8bb6898315ec21d84c1098e1eb43ba8309073a2b8c4798be1133a1e4c31b89548643082c1908d9f06960e6c6a8432184160474190839b1a920d34586432184160c84634835515690c861908aeb1152082c2bd84e90f5a16c63ba8309121d0c86105857b06121cc41ce88a90642289c5aa8309150616c2190c34b07362f1a105c38d064204743d9839b0416355458d83491b45082e1cd820b1a9e2c5c1a48d9a8f672dac18488a9193638246d3877706fa24ac46488cd18f9082e4928bfb153a2e3c21d8c1d05fa0e6c10587b31ae6131427190cc8f670d245e0432186421ecc60c4ac782060532190c3210f66309a47bc3430c1d21e63bb857d15c50c861c683208f6723dc51c4321823a21e45c5887906420474606892505fa2b0427187b317ed2b0616f8bd890f322a443c8ac1155e27ac5564ac1864221e45608b03115227ac57e4ac1924a0bf445484e3152a27ac3d982df15bd21e643c8320950744d448f48799152) (ReplayFast.packedGroup 6 0x256421d91c112d506b6049808d011e4a1c6bc9017035a3cda6bcc093011a023c9438f92891b17441f0848c92db25b461a89949aef35dc4df4c35986a26fa6bbc38720d130d61a98946947745143aa49539476254c1a989e0944347348518b8892db03146bb820d040e173c37f8c35018a35dc103820d0b9e317409291c102ee41cc0858d790f6226fc3ba896d12a6288c51089c90b0613a41bb87ea92db26fc1aa896d0d4e255a6bcc847137e283c1aa89509aef35d48d58d770dfe26ea6bbc0c5005200640dd82090b9604aa4ddc9bf13761a9c4d14d75908e099261acc35018a45841044c358d3e458404780930b9216fc3b8876d0ed2031482c80c7005a00ac1068c350726095c0d983189ae742cc010808d005a00a400c802b025604bc2e48c369ae3172c37f4d6f819200b43889273080521463b5876f0d251afe14f82670d7e21426aec08d0122424a6adc69f083e41c26acc0c9018a42cc2c9858f0c09355e37a87fe9aab285c1338a6899fb099c50b843b142506a60d48cfc9a9b35346aa8e6b051239ba6aac28d05223ac24dfc69f147226fa6a9c0c7018a00541d24d518ed647fa6a7c5c30b7d211e048808f108d35367368eaf05323b12690c7910c7e34826a5c15b1d491fc637a87f09a931bd432d4d458ba20f848318818888b11142f485b8909b18f411b88188c1717ec42641fd8c1607440fe4d43a19200526a0c5b722a934fe10286289a7b1f740384d3b8c06027269cc149005e097a698c69d1a620cdc3b94d358b8202c42b04d338a82458a698c2d7145d34be1a081e7162e253c0a54d27a2b616e214fc377053d3496113827e9a431c5c3494d1f80a602ba68ec6f7047a3ef268dc6f7057134662e883e10a4528a6514803498d31c4435786ef18d21d3268bc44922ad19ce35186729a27074c0e681d51fa50b860e981cd1d1108be07182bd042a00f414482e11f9e08ba674c0e30e5a33a2440c7b9038906662e185cf03310ad63dc82b487af0edc21e888107ad0a9615282fc9a2328b4273919c987718fc61d4d0f8dea198a685c5d30a51342616b82569a0f128c9254d0585aa0a12681c4a908111ea62c987a8871f0e3c6764cfd99fa3c3a680c01f227533fe78a8f95034a3e7a67ecf99034a3e4267dc6bb147d33e601e807282df056c0b5816f1d2933de113827c99eb078c1b7804a946712c45194cf38f7611e486284dc99e3034c26e491b894e246a1b3c30506cd33b60f4814e99d705940f68f531f0125067bf894099d30af41744ce78426092a672c6370d621972671c22105a2095a0e1cb6f03b6070a608c0ff1821338625783c50815337e1838059065133760068013230132be3748cae99b31bcc159431f88920c7a2ddc5c30bd616ea66bc0f70299335616c825c99a7079c0a746c18bd21b042dc4cd18bb61842666c49309992186430832699931dc43b5855a91e3174424746bd91e21af2663c05d1609330e2fd8ae299832fbc5f886fd17e532fe0ec8196997b03ac9464cbb80be49b2121c2432346465265cc09105a2035a65ac49b07720fca659c1d3027d32c60eb92c6995f18e43684cad8e1a1d3a655c70d0da132a61c98996994f17148ba4891916a2242652c0e300e914e63708538994710e43674ca18d96114a64fc6e90f75327620990ec993317143dd47db89f217ec2b047d38f620c0c3e947a18fb61e8264bc5c901553256386880299271bcc179874e99231a3c5654c8986664742635c78d18d530ee3738c3a921f029c4874c878df24ab240cc6f51031216e375885a9883170c62048dd8b922372623c6f7188d32162e28e4493b3172c4ec4c8180663fd263fc061240109a613491e28913147c79a448789121ee42434a738cde40bc90d824e907f20fc3f18071000a092a0b1c15914e610648b589170022000c0b14c7d810e39a2385c4d90e16114a62dc5c318b531d602d9189025531be3c4922698d716443d44c6993061c44357884b0e9d319637088f898c7016c1f448e5861a0ca238ac7130e291a8635088e498c313a4088850b103a404262fc397072a035a62dc5eb0c55313615c82b705da0a125bac08f011a2dd2246c08d01261232208d00b1dba104477d4c4b828e15745b0855a94532b7c58649f38ed21dac084496f92de28a41a789f294770d541a8894c92cf18ec1ef865a8b13259c2c2858912ad259e4b3858b14751a36346877282ff08140bf42ef8dde18e43c282ee9893129c26d4c478c7a08dc32e4b7383b2067a4fdc0cf09b527c627d83ce93bb1e6c4ee48f393f62dcc47989f0962309045884c43869a2a4261bc1c9038a046c61b4c1b860e3dba387c70f18361d4214fc267053d30b61b98c2c9883179c72a4c3f8dde133a61ec3df09ea14a261dc70b0da130e63cb92d0986f023c01a42ef96ba0bba61ac08f01220dc25bac0c516e92c160498b04986730cc84e8f61052241b2619cc3305120a647ad4c339e9a0a3483348e7818e0bd246ec18f11cd0ea646e83a89863035417a4c1b85920b3c3684c15859209f2608c1e1029530267c4816702ae3a525fbc1e3033d2c161df803490730efc41c845085df200c3778639160a007401982ee97c71aec1364b918a522e3e3b8832896fb0d0449fc1e70295130649f8b0d09812de63bc92a896ef0b5c12c4b7391e62e725b0c4b5080906260c481c303b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c8b18f0e9237056c8f8491581123f9a2dac05d039607440e781cd1e2e3bfc78084ab0c36150c034808f01fe18147b187c10b6a0ce410e89c083f305ac41f882914da07e477f81a1122a02240438f091e0203fc813491591c646043ee8005216123ee36188ef81d60b1c380c4191a0d0a2e235891a85030a24480426f88d63c32073c6fb0d3e0b7425a826f050203ac0738f131e06187c14584db0de21d3a137c4b503d61ca433482bf0e023c040e9826f1dfd1c063808f091fca210c43b87030d6e1aec788889f8b6e45f2380c4b503d6019c7d44469816619a47f2884310ee1c0435d84691e211c063948669057e1c0244ac35500f10a063948669057e21d4044808700163c24780917b04960dbc169828710860a0443b86b70e0521d615f806323021fec8e28211042e23541438f090e063bcc8ca86b706d62482234c1cb017e11a436ec4af00da1ca433482bf1f523c2410b8fe522f6210c8f6828910ee1f7478287030d6e28142358f0d03721b0e9088e6488d31ca433480bf03960afc78988eb1e1e01b425783c51f523c247f28843116221dc65e870308b61adc22943bb80424b3a198c08b09261fca173cc891dfd0a2e07591491e25011e24a828b11f6225490e88ab07ea32f41d98013076a116c0238f0c85170b0439584950e0d011e4758f1905821cac24a8a3313da16dc35b8f010cae074c7828eff008e3c1c33787030662092a023c72b01d60cec0238ce31e1109ae00682c10e5603ac24a80650ffa21d443b870507720ed41dd8013001a03ac24a80651c5238ac36e8469113e229447789150d860a2c173837304d523ae39582c10cce125447588fb0e0d23ae3958667082e23ac35449e1911a1f947b4800700e9277e47686a893af44ec73249d5a3723c324e0c3c30069216610b885914c23c3a42cc217058e4844782828904964a0c332832f1c763c4435d826d244221644e08f13227a00c495391ef1e05270639589c093a719bc1da84a307f519f694585608cef19f433b48fd8de223f24e7c0d70e2a02742558750935726ac76e841921d526ae20684131de9162e3d689aa8417082c2c2cab9158a162c2c28b0893930c9c8d580590255271e4d8837706fa32da4e2c5450a7a1dca2a8c54b0aa246ca4e0c0eb241926fe4df8eab02ba3f424dfc1711f050a464df829105123c924dfcf21051a3f624ddcd9116ce0454665418b8b92062a4d8c37b07020dd462849ab8f5e1ec46b6498b9e8a2b5c1bd8aba930f05ac0ae8fc8930b26147d784611e252616231845d1e2125ee0728a5d12f525fe2fa809c915b11744bd86bb115a225c21e497b88ba33324bcca8b152e045453d4975a08e40f415b4973894a44321b8c37f254907ce0f1837083df07cc0f781f703e22cba0f7cbdf03de2cca0f9ca9d152207cc53d4971820a065a4b6cf5319d63dca4a6c419081a3b7a45dc9b103511f5e0f990108b1318dc38887911ade1a4a246c4f10ef5122e092848a835b06b44e4448b8ba63172190c4e70ad2142a010c02113750a4e37a848c825313a4088850a804325b4046808f025207046b98321004247045344021937e04a400c896d011a00ac010802d052630dc2e7832120ea17544238041011e0704092810b0eea47040bb8a1b14b225ac51089d706ee3e2a190c129003225b4046802b004200b41498c370b9e023c0e08125108e35cc08589bf0eea05dc2458a1512a2285c50c89c7216e22ec190834d141e0e4c4fb448b825200644b6808d005600840168293186e17540bb8a210b9e211c020808f038204946b9810b137e1dd424589d3129627544e790b7117624b41a68373138a0e4c4e4448b825200644b6808d005600840168293186e17540bb8a210b9e211c020808f038204946b9810b137e1dd41bb89ab091625645208f8b148d122e1338377025200644b6808d005600840168293186e17540bb8a21108e01044df87750fae25b40468129003200ac010802d052630dc2ea85cf011e2204064869f224e1bec26d874c852725b4149812992da30d44df81291ae6122c4ba8f970b12278486489c11aee277c13391c113dd16261aa894c891725b40948d73108e122c8d580c7018a0e92245d1ab1ae906b64bd8a251446287c507816584ce25c2094c48b186a25b4014801923820594094858882cb059437791c1091625b40498091108e05dc0d68985128625e44bf898b12e6099c21d903f1ae2261c0fb897b072635d24c2c84712da024c04789851712275c4a589c7087605e480b81f11d3e27524c2c84712da024c046898513ca026c4f48951143610ec7a181f11d3e28624f4c96d011a023c0bc82671e5e25ac0f88e9f20e927965098267149126164238091011e25c4509895902f2404c0f88e9f148d25c6049808d0122023c04d8f571e6610ec0bc8a1a835b211c046809112c6261452289d30136355479f81f123cd05968e0848b186a25b4014801902561624423817702ca26144e98d551f2d05964b68c3509160064014812b0b12211c0498091035a250c4bc897f131625cc21d82671f4a059481f41ad908e25b4046808f1f2e06b46bc897114b2292450d89d70222026c0bc8f0092e3211c67e843b171116264f4897513ca27bc21d81ac891726fc245858912da1e74378848b011a00a400c808f091a04ac2cf89710347068c67f4d7992c6) (ReplayFast.packedGroup 6 0x3c640f58f1719d6078c0ee8f0301c214bc78784691e02021c0278f0700c6072c3f1925f1e0a0e640614469894a127478d84691e210e660278f0701a20b0c15f83988a5f078c780808703ba3c0c07081eb1e2e079c77f8fa319d6003c78c804f1e0e072c06884a10a6a41e44508b5f22d63c2c16187e31e12497c0f08f0488d30f1487243999e123c2c0f0c2a324b5003e00780e10731064e3a184e0801f003c787841f19d630d40b6d1d700f1003e675816d1e22022c0278f07001e072c06980cb018a11a478d81931e2a078492e925f00e23c347828037000a47941de91430f2e14f433286870ee64604538831505863c2c8008f0883c3013c78387dd100e079c0f18eff26323c020c9c1eb1e2e10cc03c87dd100e079c0f18eff1e0214bc7d18cb282db0f140278f0703d61a7c06980d11c76458c8b7866502da3c3401f842b00ea1f748f68fe51e1207848be902b09f2064c0f4c2270509078631f86cb0d2905b68b18e3b078a034c23582f909ba28144138f9d0c7e1e12007c0d303c23c6c0f58f17094212747878f11078a003c2158e3b1e1a11ac17c870b09b9003e0f08f1b016e07ac78b84a11e1e003c3ee849d1e220f1403c807502da00dc01f8f0d22c611ac93d82f883c3129467f400fa3da4a4c40380c1009e3c1c69c86651fca092c7848211001e078477f81dd03d63c0c78b8917093a14b450d41e18396034c06881e103d23c0478b849d1e220f14365828508b20d7c4334d39900e07740f381e303d63c0c77f8fa31e2e245c24e852d19c23c4267ec0d309c132de07189e8986b072c0f381e303d63bfc7d190771e2d27be1608c34827f3c348a18f0e80ff07740f381e31e0632dc77f404f83ce3bfc0278f1b010201fc09f415f8d0a096209fceff039603447328ceb0732038409f8f151a72057c8b587e300f201c4219841d007a3c647878a531e09013e77f89ef009e0204665c15d1cc927be00e913b0732399477f8159027e33f478a439983ba3c0a09fce6501c205641cc8f1b009e0864782803d00e21f7440381cb03c627bc7d1813e873339940ac80e10396332c03f8d550002000c01e8c7f1e0a0b041628f0b07323c226aacceb01c201fc93b8d3d83c63c0269ccf150a5e33fe0f58f16992300f4782404f81a209643408f1919223c3c0278e65083e2a4a0a1d16d028533f673281cb04323c1401e81dd03ce078c0f58f031dfe3e8c78b80e10a5e01c48eb813e82db3c547ee816d03b63c0a675c16b1e06076c673c15d1dfd33360b58f029997128c252849f1e1e3c5c6998f1092e714d41fc407f865e034412b8ce304323c247828089058a25cc03f8e64997b195c7864cb7a4263c02644c2a305ed30d639482e896db2c342014399a37a0e6480046dda3ca3c32234c05f058e19a48c088e3000a34f2135c06d0042035c7d482bb05ae0b347848f071e16022410b826b0496038c538884308d221dc21890f31e261aec36e8f1095770b1c248870692e707740f58f0312e63c5a4f7c02b004a2aec34789ef1e1d2aee296803316ce2aec7874b67896e102a509c02114263c2406080b505761a7c93c8919095a129c7878f1b1e22199c1dc8b671cca338c512c33b1dfe05745124b6784420142509c2bd058a3c2c78d84ad24f101461658259009f44ec0278051062d1aa601e843113ca1f944768a131e361c9c33386a89427034c01e843113ca1f748f582cb096612e47888f1724e232d429a8665142507f6072816b03f91e7e9088f048d571e7c3554b339c763c4244fc0f108091c6e21585e7880a0ef478642d185b6439425b802d01ad09ae010866b0cd23c3c9778f1a801709bc26e40098012002c7a740eb8e5603ac15d82d705a63c1c78488fb1e0a3f948bc826a8563022410b8a7085033c6c06a84990946129424f8f131e1e3c5c78883ff050218fc61d8fdb0bce1382140c5fb22f9039e77f81d71e2e074c78080bf0cca3c541668f0b05b63c6c3cb80d5019a031c2ae83ff0562227c78886bb05023c1410e8035020a45a478c80e708d210cc73242b184c21c6c65742898cca3c5415d805100ba39947828fdd01ca10bc67c87dd23da0a2478482d119ce3c1a144cf050cca098410a8f0705963c2c1588289170d2b1619d8efe957714d455cc7c31e2d085610a82c3049529a60ac8a5d82923bfa4fbc52d0a6a27da07ac1d703aa074477f8f0101ea3c0a52cceff149305740a14a0b865e0cec5058efe948f29b4783480d8d6e0a12008c011002604fc406824a948b222c446916b239e04fc007824a9483019c06b491b865e0cec48d8efe9467106420e8f130c363c52512c41f07ea4a2403c4a23857e0b0c785927f1e11287e25084a3142a3c5a50dd1631e2128661e18f70942f1cac50ac7c31e35283e2f080651e1603ac01e80750fba47ac8f68a0f1e0e0afc10988ef04923c6c19784b909663c5c7889029196a075c0ea852d1dfe3d8c7804a0f8bc23c2c075803d00ea1f9c45887e510ba1f748f58a0f0cca0b9478d84b909663c5c7888cb50a6a284e77f833b1a710b9678580eb05821cac82382e505123c22507c49101d649c478884b31e361cac023c04709a127de0a88efe93df20945b649e9810239924f2c0e500e92756075872d09a1178620c840d13aa3992135c28905c9011e20c84a3121649c41fc826b1e2217840238f169383)) (q (ReplayFast.packedGroup 6 0x40c0808031001e0d8c8b482af1e32151c2198f1486c71fcc65d8665054b00fc2f3418780620a9424c84a31e26061c78742a580c632dc1b080e301fe3c040438103020202e401887fb239e03541698f09042e21645308e65054a3c3a1b0c0e301aa03fc7808103020202e401880230052003c05980bf03aa073478b8f03104a020491882d71e3639947858f07054a3c3c68388ef083a3c4c78a8543071e48a2152c00f04d6154c78c91670815061e2a99136827b17846838e6481c700a4011800f01ae038c09e8f0901fe3c0408181871e1e12d425784b71e2e17047888f1b0b4a1aec4018c16830f13ac78982a51e0e038c09e8f09042e124403180ff1e02021c05c80ed1c5238ac38a8f1b097212cc78b8f1103aa16942f083b9018622243fe918123f2487444e866d0ce2061c65a844106c20d8c29986b922511c5610b849101fe3c0405c801b14c219bc4218915111e07543e78f17077212c478844eb81c604f47848491054a3c1c07f8f01017200a4254881509563c3c78d8f170cde075448a40e3854a3c1c07f8f010206003c0b183871e263c6c25484ab094e3c3c78b85c11e2219bc2d280811cca038c0708f0b1e060ebc9148f15083a13ac6e7413d89220a9478380ff1e0202e409e81d51e2e12e425a84ab01023c6c7878f131cca19bc2f08a66827b12441528f0700c603fc78080870172006c06187fb11121ff48fc91cf243a227409e8f1b0e2a12bc2538f0f1e2619bc3e7801314c11f3e48589d68e2b03fc7808087017212441528f0700c6030c8fc87fd113a04f478d8889243a03b400d802f1e22200c142835f030e3c5c25a84ab1e1e3c4c337927113ad04f624880ed005e12dc25c84b31e1e3c5c78885a5030e0ee409e470b801e1a4624880d68d131b243de8772870f008c014800f02c6035c2568f12854b0cec15242bb8d161a443b942a5805e095a09ec44106be203205cc0b90d123c6a05ec02f04b102e638580b9057600bc37d82c505823c2478580bd04ae09640c286e70dda0a941c3827c817b02e415d802f04ae1c2c1628f090d9a1bec38a8f0f0172030405e80b5057603b4017832f06260cec19e87731dfe140412c86650d2627a40ae8175027a3c348b591390cae1f8c7898f05083233e238ac70b01721c5478887cf101e3c6a3e7c031005e1fbc34786c906261f3a407c2bb017200bc12b87151e2212bc38582c51e121b34018831316d91f3e5868b668e2b02e421c80310e2a3c6c34788228e2b1c2c37d88028e1702e415d802f04ae02e43448f1b058a3c241cd92988d1b1c540a2468981720aec076802f0d1212b425b84b909663c4c7878f171e221a3412f832f0bc21c2c77f853519621c568b68cb48e1700bc05c82bb0d1a0cec12f468d8e421a2615d855f804600a400780d681771a2434640b9801e00a415d80b90046035a05ccf07058e3c6c2598f11096e3c3c1dc84b91e2e0b0c78482bf1e1602ec05c82bb01da00bc38e827f050a0a8c1af836f1e0a3c041098187102e1f3c01e89e884a30b1c78d800f095a288a112c7c50ece1b3a111c2510aa23c5c1118225138a3c541108033003a101478d8f09095e3c4436b86bb13ae1336304842f24e63752128c033080d092e33482c70496210c43b8aba842300bc0078a5d0932058c32186650df600cc030870b04223c1c16582210d0a1a445178f091e32022416287270ff6238c46a88ab0e061adc35d8f11095e157c22984f908b6270426642118e1600ac012800f042202240458f091e220b2425780d684230b1c030849902c60844444922f06660942385c02b004a075c0e78f171e0612d491846978622244c68a46958932128c24f8f131e1e3c4404989188d0f0b3c38a839305f514be167923a89d71bec1f586971e0e19940408e65083a128c0b8846914c63f947828f0903c30b340f04469908647b444787dd07ea001c03b4247894601941628089048e0744781826d059a003c7e642478832058c2518065058a022447187dd08d213ac3378f07207a091a275c089058a128c0b184190fa111a603281630ffa223c20c800f0cca25cc1fc8eff0a5a052c0a7831302062da2136c3a702c60ebc78181d123be07f2126c2cb05ee1254258804f1e2249c444688d5049a3c2416286bb0e1109362588f1124e2223c3f3841902c60a8c123cf05007a01d2074cf09042201fe1628be2809f058c00786650102399420c804f1e0e0b2c81e90471336096417b8f051e1212e42588211050e00f478d8f11058a1aec13684eb1091013e3378a14801f27a403f800f1e26058c0748f0f009e3c1c069842f084a10c478a8f0d1e3245048f292390cfe14b42a38f171e363bfc1cc8ceb058e31f469e407f801e3c4c03f849719fd01fe0078f1302c601fc0ee8f03048e39940f38eff02b6078c780804f1e0e0ccc98c880f239e484478282130499091e0078f1302c6013c78381e703c633ac77f8f0100f21f744039318839732f4782416d8a8e3bfa0b1c0e513d101fe332807f1cca03a478780d31a02101203fc66501d23c3c0e580d300fe101471d83bd1e223c34045803f197501fe0278f07048e33ac0b6807e81d303a40f38efe81d303a429a8cfe81d3003c78981dd1e061254074816313d1003e00789e8873312842348f0e801f013c78381e703c633ac77f8f01001e45ac98c400f801e) (ReplayFast.packedGroup 6 0x58c789800f01722464787841f016e02cc05a80bd1e2e22140358f070cd6004452283f4817b339c77f802102c63c4c00780b912323c3c20f80b7017a01cc4b9806b0cd63c1a05ec41f1116223c8b587e720f2000c03b40bb996e3c2c07083af1e0502e665b80fe80e7003c0b18f13004232dc785852f1e36246406b8f0f094e00341dc8f1080c3277c3f24051833e3c02006c41f1ed1002673280b7017e03040068009002700040158019005a024c0108f111e32126c787867f14ad00360358a4680130b6c38540018062038c78780611e02041408380010922128c250849b1e363c5c78885b70d121162000c0230052003c0048f17001a00048af8f1a800300340048f170046018478087f91e26038c78780011e0e02ec05c80810279003600680011e0e038c787801305b63c6c33782cd05a63c2c78480eb1fca3c4c421888f205e274c78891391e19004e0c380611e02002478b85b71e22168400680011e0e038c787866f20621aec1c7400d80123c5c0068163196e3c4c1578f0a801b038c78780131dfe14c478a852d00023c1c0048f1700c23c0405c8023005200340e78f0301021f0c7328f1b00a2077c78985e11a0d014630e80d522aa0e540c78fb8801b004c77f80011e0e0ccc0048f17142a000478380e31e1e02e4337917101c63c3c0008f070cde1bec0048f1700c23c040188089011626cc7848f11096216dc22c86cd12ed000616b80091e2e2854000800d01c63c3c0098eff01da00bc0288e65083202f433283f9111645ac12b832f02ba0502000c00d00123c5c0308f0101c63c3c0098eff017200bc29685311e2a000409c81731e36014473281591e0618740398f1101861f520b9c0091571000600089e880a30184780810701c63c3c018801b004600a4017825704b22d4433d8f1900a223ac785400181c63c3c0098eff0a623c54296800d00123c5c05d80611e0202e4076802f00021fdc0e78f030c3a01cc78880091e2e01847808107020a00bc3e0877304b2038c78783b900123c5c05d802f0cca19ec78c8a2504ad01ce2588d408003038c787841900123c5c0308f010062003c04580011e2201cc25885b708a21f9c302845b1162181c265400d80123c5c0118029001e003205dc0230052003c0b1800d81ae12ac789400980c23c042ec800d065e00bc0048f0705ae097c083810501762602006c0091e0e0b5c0098eff03ae038c787853500c23c040838105017203b40178cb11022223c0b9922b0112022c0068f091e220fec1b786652532097c366833d0ee505ce01781bd0187199412c400989d6030c78580e31e1e05cc78d866f059a004c77f81d70a6a02e407681bd001248aa0b9c0c31e16004c77f81d701c63c3c29a80611e0202e4076800f059e0e1c0b9922b078e0cbc78183af074a0634103417380c23c04018802f0112022c78481731e210f1e0618f0b059e0e1c0098eff03ae038c7878535017203b41e340c3818627a21e3c15b1f3506563378086818732dc061417389661b2c142819508b1030e0098eff0172075c5364087878e33741fd406182e614cc78d80c31e0e004c77f81d3017200a400782cf070e01845208a6d1cc901862998f1b00263bfc0e9808701c63c3c03080b9092212cc25c84ad0ffa3c4478b8f13111e0ee429a85e107e505ce0098eff01863c1c19985e7004600a4007869102e63c2a2f3c1870a67030c78380131dfe074c0718f0f017219bc251853301c63c3c0618f070cde004c77f85e7066606f22f3c0131dfe030c78383330bcd19b69388f108bcf038c78784a300263bfc0e980b9010e030c783866f22e106f60718f0f00263bfc07680230052003c0b180d71e2612ac2538f17037a3c42061c2d7017a038c787802f05ae030c7858257065e287c0b9c0131dfe074c04380b9242a27a2061c02f2486021c0098eff03a602e416b866d00c2038c78781731e261254061916b01da003c1978a0b123632c42988f031e2e3c541d7861d041905ce0b982d70cda021c0718f0f00263bfc05c80230052003c425852f01ae3c5c2f3849116be020493083af12d919b633280e31e1e004c77f80ed004600a4017800f02c632dc06b8f131e1612ac25392431e2e3c4419781bc8bcf27cc42886930eda04222afc4a91e2513ae00983331dfd038e07180131dfe13ac0a24533859a0b4c7858f09196e2452275c0e3065e00bc68442bb9f523c22157c0230052212a0a2c3331e0d038e07184b51e2e004c77f849103ae12a4789816301da02e42578f11011631fc00d913b1995038e00d89d701c63c2c018840309fa14b420280131dfe03b415785411e2e075c0a2916b02ba32dc33280131dfe02e441f8f0705761a3c0828f1b1e02129463e42af81c63c2c65b8031080a199420184fd22de004c05c8f150ab63f74157916b0fc620fc78386851e3210cc03c436186c201d2220cca506c3001412442af80263bfc076852d0a823f740a040e3859a157a009c0e30026061e16d8f1a8027038c00980ff859a3c2a009c0e300260b5c7834013996e0d8407180d501fe3c0404380b90062061c78b84a5002639941578f0f102632dc48a838f85a63c22157ccb70cde3cac3cf401386c2018c07f8f01010e02e4444921d0ff6473c00782af1e1e19bc530917100260cbc1fd852d029d0abe1b080ff1e02021c05c80e301aa))) (q (q (ReplayFast.packedGroup 6 0xedc4f286fd0fba21f421e407383be3bfa027c0731e0e19940088f19009e02e478d866f1e1e38ec0a08f130e9640748a184a905fa030c050414180223c6402780b91e3601cc783866f1e1e199471d8f11093e022c03682c70102399402f8001001e058c0a082c924fe42bc17a82fb096a0a8c3928f171e0a1eec109803d02da3c540fc8889238648bc1248fcd065e29a478141f983a23c0c3108a4e82db10bc3048f5d13c905060b180111e32013c05c8f1b00e63c1c3378f0f0cca38ec788849f01160b1c0408e651e12085c35d81411e1a0ef48a0840716c203546188f17215e0a1c369807f099a495478a8a0702d9050635d84bd093e00fc212898507ad02e63a082cf05f5013e0398f070cca004478c804f0e821d2c1788f1b1e260b1c3378f0f001e1a540408e6500be01d471d84b51e223c5c045826c809f013c05bc2cd05ed013e00880731e0e0bb405b8f13050e0204732805f01723c3c20c8495009e3c5c0a08f0505463c2404482c304d90506109803d107a279205cc0111e32199435a800f00ea12d441684b71e3501d6036807501ad02de332800f00c63c6c3378f0f0952246403ac02d080901ce33280111e320b2c81e904700e63c4c3a583d305ed01ce33280111e32411c784800f00e63c6c165899b00ea3c3c0408e65213610641238f17009e12c43068f110d762fc2039c2cb1336032490b806b0d0d00460408e65001e0084008866500e63c1c0358141207a3c1403a8f0f0cce3c6c29780b880eb0b2c0408e6502be157a039c0110042003c334866b1e363c3c1678442802300440408e6500da3c3c20f8a3d002201b403580690d3e35445ab801100da01ac0408e651e1e107c783806913f23bfa008c1f91e36008400780111e0e01cc030c2cd01ad004603a81f91e36008434f80811cca00040079279092201847878851016e3c4c25384ab14263c4478b8211237a3c141258149002108460408e650116107c0ba87d10676004205bc0811cca107c010800102c6092c78291bd04321e6450c8f0d037a00fc44787e713c9018616580210002003c48c83fd1e26018401b821f04aa0842030c0811cca0b2c010800f12323c4c218872700c2279203ac0210102399400780751e0e0504165903d1e0a02dc1258f0f1232057c78940b78102399405b801084af46cc12c424b8102399401e828f1e22129c05cc6a91e2501d60fc8f1b00420204732800f058e01cc93f80d71e1202e47f291ed0fba01d478784a3044101d60408e650e36020473282a500e901ce16380210102399400780d5092201cc1108f0f123212d42578f131e2e3c4439384310662092c0ea82171e023c241b7900104263c12110c41f14cd01ce0408e650002003c0088073111a473c8fd814883f300840408e65001e14bc1678f1301ae058c25b84b31e1e3c44938888d239e1c84147803d1e0a40f47838fe51e121c74800836f06d6464a0efc547029506f624a840d260103fe7878f0701fe06f478240ff857e01940b184910002003c47d8f1b096612e47888f1701160ee42f080ff0ff6238c44491cf0fba48741f989f7065e0d8436140ff8002003c0eb8eff010202cc7328cb5111a223c8e787e701fe0d820dec2dd01aa003c0408a0f1cc9063678d84b31e2212e478b85e10772022c03281630922000400782211e120af407a8889243a0fcc4fb8535158903d60ba80f4830f3c2c3968cb7096e12bc78d8f1104b208641108f051f6a3c220bac1d71589057e0b98f17092e058c81e8f05007a05d425b84af1e363c440af8f1908621c9c03a897b0fba1f9c786880711620ef426886091e2a101c29685470a7a151477f91b303ae097c1978a4882bf088c0af4175801e266a0b9c00f096a05cc165899a82e712d47858173081615445bb41739ebe3c54217816300660ecc1de83c51e1a3c44249904715963c2478d872b115905060079278827f40cc782413d82963bfa08cc2bf196e000400787e1245e01e42208fdd01ff0cbc0a440ed877a32dc4ea84d11e321cac8728f1a81c73c3401f842f142e25ec59940c1883a10a409f40778c721982031c0771e323c2c39f84ad001e018c16d80c101ae024478480e31e0e1a048e0872281c73c5416d8cb70e7e12b407691ed0fba020407140ed9fca4a0c33283330e463bfc8e0904281c739940b88079085210747868f0f077a4392031c73f095a1384785800f0c36189478b8f03073207440718f0700c6199407682db0e46470406b40ed80ce01a4075c2e71cc9038e00780bd85b21a044cd4063875632dc0078063057e0ac40fc8f091cca024416a8a4080ef3c6439f84ad017a199404086810cfe39947838f0f09ba138406180771e2a186c3128f171e060e64070816b02ea33cc7864077883a05c40718f0d08d63c4424d83b907ea11a44478fe50fce3c2403b81e11921038e01f83b5001e05c48ee80771dfe1f7403491eb0a5e004c1fa40c389ba173427040bd817a030603380691cca481c77f40bd8232003c8e0852e81770cbc19d824f1e0d02de0348cb71e16058c789800f004202e4297891900e63c6c787888d0cce107c47680b70d563c5205bc0e11e06058c789800f017648a2059c001001e141a008c02102c63c4c00780b912323c3c20f80b7016a3bfc67380110a6a3c5c442806b1e0e19ac1998469049d00466738eff0042) (ReplayFast.packedGroup 6 0x3aa008c3eb0016000c78382bf0102399465b800f11de03fc20c84951e360044784809105aa035c0348eff007a24f402f88e3111232ec96d87dd245e001403c813b049100460018f070102399400588ef1e360fac07f82db002200f477f9043011e3c040ea8ab8807b075c55c401180063c1c10b8089092a0204732841900160afc65b805f0002003c471888925b61f74917852d00f2092409d813c80070b5c001400d817230ec145400380d6003c0018f1324123c44008800d1e1d00460018f1300d6003c25480d7005a008478c8685022d00360018f1300d6003c21c800d1e2e12ac65c80d71e1200840318f1b0d76004425580811cca138451989a2802300840318f190e8a1b4c4db400d80063c4c00580811cca0004007800d083e10740318f151e36004416083b90936022c65b80811cca017c000800f1112487401e893307f63bfc19d89f6807b0b0465b808b0102399402f87fd113a0cfc42b87dd001e19948198f0524be3334012c2c10c4a48a41d382e90e4a1bf4271845b0879003624d808b00063c4c035800b196e0204732800d00c63c6c16080f50fa232ec332803d027d00460ba81d714b900361dc800b196e0204732800f0042035c2568f1b0cce1ca44f0800d10ba23b444789ef0d5a1f9c44a400380d6002c16e80811cca003c0088f19004210c406b8025030e3c3c4758f1b031a12e4259825f1e2e3c441978175158a14d43468cb50006223c3f38140804b02047328f190862002c39684bd05ba0094787868f0ea62fca012c66509220204732843100161cb465b800f11d63c6c25c84b30e323c5c7889271111a487442e88af13aa24dc3038f03041a0e9c67482eb1e120a1c86740118016004478780250cca1a0478d8047010239940e58140808f1cac24a80811cca106465b87dd0fce47ac4588046804b0044787800b05ba0204732800f20663c1401e81410fca21741728259031a266a008c00b196e02047328001001e1a1452981731e0a3c5c01e849700223c6c11182c10e56097c0b6832f02ea3c5471d8f110116485403940118d0a003c25b8074801702047328f0b00223c6400580251e26013c78382cb0d0a057a027cf0b001601b4027800f01663c1405e8f091fca20ec910807f01863c440498060818702cc78280bd1e123c2c0278fe51076488403f800b00da004478c800f08720b3406b89b50cf219fc36b8f1b0d7626da03fc217058602240128f131e16002c0408e6500be035424884b5095e12dc78b8f111e3601fc1369258817b00947898f0b001601b40088f1901023994007927f01d2195c25787251e1a3c4401f842512f502ce0128f131e16002c036804f001e02cc3ee91ed042a298c7848f1b096e49fa059c0811cca00f40b18001001e279492f842f02ba01cc78a40259e16004478c874b001612a40318f1b001e01b493f8f09058a030c80e845b009e1eec23784791e223c3424f86bb076e10f444d88d50e11002e02780111e323c3c059802500c61d2c78d84dd018602ec00582f708b6128c0408e6505923c243dd846f08f23c4478686bb082610f494083f480170ee41da800b1e2102ee26e80c3229902e623584dc804b02cc787804f00223c640078f13004a3c4405d8f09012249fc93c8f07017a02e407040bd81023994938888f0fce10640b183af1efe01e205dc261004a3c4478780811cca3c4c20c80b300223c6400780bb1e0e426c05e92790dae33ec78d40bb809e02047329271111a473c7f240259e1e3c4c24a80811cca10640b180b3009e003c04992791e0e02ec01280e103be3c22070c2c905f50096059800f012649e47838f0f009e038478d82cf01ae00940f08f090d960e3414241e1892a0204732841902c6077e1618a6681d30b2464440bb8166003c04992791e0e3c4c78780111e3202e63a080e11e3502ce78780111e3203540ef87b9016602ec05c926105f63c6c78980e11e0e1abc4ba40bb809e00440408e65074e03a478383af1e0602ec78980e11e3612e40f08f1703f2222a070c2c703e902ee0408e65075e3c0c070849101aa033c064805f0002003c0318885094e094478d8f171e2207440458889243a48bc817893313ee02ec77f41f5810239940b1870083c302047328063096619b478940e981661ee44ba80111e321a0478d80b305e60a1c02780811cca03a4789824d130103a624880d5019e03240078885094e3c5c0748f1081670044027849101aa3c640408e65052a0bdc78d874b1e26058c20c87c903fe298478381e11e0a00f40fa81410fba47ac9388f11096202cc78b41e18d5e40f20efc011009e3c3c78c80811cca077c78981e1052a12cc7889271111e1f9c0a0803d20f63c120f0c4911e1e0204732804f03be3c4c0b184190f9207fc78d8a611e0e078478884b11e2e091c7848a430f7507e641481fc83c31244787804f010239940ef8f130832058c0ff87c91e36298478380111e3210e425d824d0e8e1eea0efc011009e124406a80cf01923c640408e65001e018c3a58885094e3c6c17b8f171e22077c0e5c03f007a072a0efc28701d23c1c0ef8f0503c23c2435d890083bf298c41781de81d30ee40408e6501660fec443888b244245ac074832f02ea0cec52c40e9a486338c07440b38a6a02ca0efc287042608c2059c0b31dfd050620c89e4814312f4212898512f6)) (q (ReplayFast.packedGroup 6 0x2a20bac68119a905ce3c885f50e421f120b6c16d16760dcc59c416d86fa0ddc5ac416980da2d3a0b1c77711a105860cb819d03ca16e20afcedb08be3b620acc0991fdd025604a82911fae0a647f140438072010c0228eb282af03c42014151803a00bc095414585ae3e9a0a0c12102361cf209fc48f0b8e1164243413d81fa2d9209cc4a90ab104de1838c1b0e650466693905481ff01f411e802481eb08f456040ed9e8e11848254047847a1ee402388d3065503ae28084ff226503a630888d90b4d039e46688a31bd9038e2f6818a81b71bac73e40c3806609f414182d50c8903062bd8554813f011406d81a5013e060205fc6f311f902f603e865e8173131c39740b383321eea050c6f305e61d52045cae70655022632f876f0655021e1f1908c80ff337c405407984c20d9203ac6f9057101ce37087b680c7018c7c381671d25018e0ab815d1d0501861f7867480bf034412c405193561094772400380d6000a027c16f137d011e1ef83e70a422b0201ec6fd0d461cba012c6f70cc1004e13390c080231bb413c86d4801f11243f4400d8476049c195400b8dc61bf431986be801330240b0817102d1001e16d9024800b0154056912f2449000e10c8a188003000400780071e1e004c00184b51e2e075c77f814b0026001c7878003096a3c5c0eb8eff08020092001c0071e1e000c78380051dfe003c0368fa91e1200443ee91ed0305001601e800d1e2600240038f0f00da002c0018f07057e02047328001001e054419780110fba47b49418249049e3c2400286650122338417180d71e223c3416a80a11e35004601e800d1e26001c78780811cca004436e403d801a3c4c0038f0f00da0204732800b00063c1c65b800f1f523c2401e86651fca47b43ee80470a8e3c540b892e4808f020473280031e0e0034789800f000e3c3c0368fa91e1200f43328fe523da1f740088f0d00263bfc0e981d71e023c5c047854b0a82035c14480e6807b004c0068f13000e3c3c0408e650016009477f81d71e2e150478a914101c500960068f130012001c78780031e0e002c65b80811cca151c2a98f151e2e10bc3048e3b02323c4445784cb01da3faa009c00d1e2600240038f0f00da002c0018f07057e02047328cb7001e004c78480251e1a00fc2128cbb01163c442578fa8804b001c78783bd00263c240038f0f00da003c7d4800d1e2600240038f0f0016000c7838cb7096e12bc78d8f110e56022c01284070cca21d2012c52d0016000c78382bf196e0204732805f0012001c78784af1e22022c3fe887711ae003478984b71e361cac8e28287096a3c5c06a80131e1217943828f150d6e14f42a28d24802700347898009000e3c3c00580031e0e0afc0408e65196e017c0448915206a222433288d50fc2004478683bd1c76208c7888f1b0d7638d2008c03f084a2792006c00d000e3c3c03684a9001e0eec031400d800e3c3c254806d0102399400580031e0e32dc00780251f523c2401e866522863c3401f800d11321f84917807100224a0a006c0071e1e12a401e8665080a0ecc681800d1e223c6c007806d004a3ea478486bb00263c64004843d08b613749898745008e3c5c0e891451e05011e2a9861f1cfd00f60068f111e36001c78784a9001e01b40128fa91e121aec0018f07042e002400582bf00023f9441d88432442225c43b82710e060d7c39284dd08b610fc2d0817d00a100960038f0f09520024036800b00063c1c15f8cb7001e009448a82ba804b002c0018f07057e32dc0068f1101160204732805f00121ff444e8f1b067e215c0038f0f09520d8c00786652286101468180c11e1a0ecc78a803f0a8e470c77f8159004a3c0a009cf1b000e3c3c254800901023994007826a801b001c78783c50952002403680811cca002c0018f07196e003c7d48f09226e38ec332800d1fca0ac478691ed007e1f7465284291e2a151c6998eff03ae3c5a004c0071e1e004c7898009007a3c6c24f8b328027004c78b80071e1e01b424c84931e363c440498824807b003c0038f0f00da002478d849f1e2248242488fa90502458a009c0071e1e01b40078497094a12747898f1b1e220b6c904400980263bfc04080088027001c787806d0102399400580031e0e0004007814902960cbc2a785470aa63c5478b8497094a12747898f1b1e22018c00983c5241210cc16a8f09250647b43ee8ca5037200dc7868adf0b66450a003c001001e001c05f803c800f00040078007065e29740038003028900461978001001e04dc52e4007808e004478980811cca002c65b80031e0e0afc027822100c63c6c53384131e1a093c4218877000e01845398f11094e0a2c05c86b70bb90186000800f0a5a04e409e400780063c1c0088f13009e0204732800b057e093c8f687dd108621dc4478047196e08840318f1b14ce104c786841d1e2a0004007817b00e23c1400385b507f63c0c296814b1dfe075c78b91490e4a1c1a023c001001e00f601e8507008d013e337804e808f00f403480610936128478880471e2d01860088f130016000c78382bf196e021c0ca804f8cd6018c78d404780223c4c25580811cca003c9048047082628cc13784da808f0044789800b00063c1c15f80811cca32dc6838f1b00c60b543358f091fca210c8f6888f0fba0fdc0038ca4807b002c0018f070102) (q (ReplayFast.packedGroup 6 0x3a9a0cbc49300460c9c3b587a50d3e24a42ec846b0332158c196810b135a176c5268a65216a1324066c3991171019e2498929135a25742ed8960804f124c1588023064e1dc4013801710c610fc23483f50f76325c15b40238926008c03391f7135101a67c287c480cf008c249806708ce256c4d44067932608f424989a11252176413980cd019601b403389ff0caa1acc32b87bb05ee01441d88209124e06ec23c85968047264c24982ab019601a422d80670046013c004812504121eac3d38769093d008e139838d0556124c2c989ad1252176c2ec8993092e116c0658023024a174c1a583290f76120c23981c716963e82011c4931252176406580230412065c2218ca71469116e13989930556124c06580230942164c4d689290bb2176c4b0838d19320a6465384730696065a155c2ab0a5a295424942ab8926116c4c982ab09261e943d38273019a08f432a82f70f7618841d842ab932609cc01180170ed60ca409585cf040a0aaa251c413210512868a58492893f195c748449d8c6619ca0b5ce9902d63f52221c06900ce013c7bf851f087b10f40368067154e110c20684251a950fce0ae815b1d590b1e16383f2893717ac3e24499847a1bdc583449794123b4c4fd44958dea4482249c273137a25141a68ca8888701b40348067208a21ec2218ff6892308241d8448f84e6008c00b921f025511ee32b8050817348dc2d880b8855709cc06687bb07620aac37f82f688f30ca4235c06d00d24082234c0cf004e1bb437c845288c3104c827445b8d661bfc3d28fdf0ece3e32222c3ef0dfa3ba2221c4251d1d10fe13980cb00461704483838d032d0ed605681c086b704941da4075814e01d21a5c125171e342a139ce3f06b626741a5827313790d2e1a5899686b71e54728427384e625944c9427394721ac451c86b30f12452c51c80cd019601a40338023002e09cc3e285d9074a24a42c9861d128a25b409784410caa4592139ca39019609cc8fb8945135a0d6c10689b9154d09ce06680cf0e461ba421f86e92296164c2208639019601b401187bb0166133c7ef86210b9a19847bf894104e622ea220c023002e133c095443f8f12452c06589291326165c2ec92c11c5a468a21ec06900ce261c746843582b63a8a20fc6db0dfa1cba15ec2bd1dee327487b40978ede1dac3b88699012e214216ac37706f22cf2169c6cf0daa0b5467b41e985a607a215ed1af057a3b9a20ec10718e50ed62e9852a858b1b8432441d78e4e1cb486e41bd97aa06f41a88bf4837b401c66d404588c6011420683b510fe06f20a1c1d70a6a050c16244178f3615747a08771082903b60769056882b277451443cb8ee6073e28084ff006905661e58c1a813302640ac8f2908c63fea09ac135039e344c0eb901a881f15a42bd8c0e87f730a45cb82df17cd0fe628c915c87ef18a4003862685c30b8474d81cf1d0d0fd62598ca086db078c1b6897081771d2c14a84ad01750fce06c8d0687d741947a5828d20d50f8e87890a70d7643a219fc33f22b10f5e883872921a90f4e0f38148878f03bc96c91f0877714b44538dd70ae22bf21dcc279195d0ede4538b151b9a161c70943ad8ace462c4488434873b34643b6881884ef15b427685db118d08ae13b864704550e663ec8734871f07c42be8c60870f0e3c1c3839d19dd0e3e55f8ac90af22b0a1c3c5870afa333a1b8c793077a0b9420241858e2e06121b2c6390ee50d8e264837086c30f440c3435f83ba4b02084c14702110cfe5b08f4085af05e4274887306cd095e16b8256867b0364850433b89e23a42198c2070c510bb63bb877917450bae5f28aa3069e2eba058c4f90bf640643c980b10ab50ba645e832285cf24d42a180b11ca907a63b5877103d10b963018fc085c704040a642d98e2e3f6a164d15b197e18b20b0c1610b7d0416082819c857f0afc7ba42c5894225ca160c6af0b110af620b894c853f1b7c14f42bb8b861b02158c6f9233d0a1e14389c6855f174430042a58b861112151c2f319b10a863738caa853317143e642918dd24342147c7931a750a2e0168c808513462450142818efa1a82138c313162d09be373870e84db254c4b741d583aa15aa135c92b1291098631d878a84bf01648d340058552001212ec5cd0c5d095e3b491e880a301444d5841d082a103c76d405180a2095c21484211dc5095e870842f1dad014602890e284a30b5c12e41f784a207c40fb8b6284a334b4574424f91721bec3ec80b8849b1724718424b8dee07ea124c9230e45091e47c84c911b638e42d8860e847704ec80240b98dc202e2118c2550455088e3bb87ea8443173c76342178c6e2062088c1110f4108562e78d3e84231ad46a44007895a001a0ffc5cd1685014602890f483fb17ac43141f98d6227d20fac4dd0c4d07963fa8d0d08f5064e2568192831717f40c541e1870a026c89282a083bf1e545be41d583aa15cc2bf41d583aa15dc2c18dba83ab2bbc2b48af083a7143c1d68dbf161215d46fd4095812a0a4479141d18aba03dc2ab41cb8d6606ba0dcc34105ae095a0d7c6ef0cb90696808881b19a106663e3832680ef1ba43b884f509ee44cc03b85190655065646788cb125a236c0d78610831b0c1c26041878dd201da0c1c5fb09f220020c0c54319d905f62b685db249d05ee31c800f0dea01dc42d8055054e) (ReplayFast.packedGroup 6 0x6d41aa42b39f862bea0c2c0ad1101040e1ee8d48800716d42978003074200841d1817301ad000e2da80030a5d03ae657804d0e3a1142066d0470565000e2b9869f00061ba406640e781f604aa001c5a70d3e34742da8003115200841c982fd060e2da43ce8573081e1dd42ca85891056138c40580eb0cb2039c1d0839b09de16442d990a5213a42e449884230e5a372c21e8c0a8007169c1838b690d3e18dc2da857300421e543ce86f51a9216540d98fbd2422000c07d810300121632066c0cd0309171e1ba8bca8b7f015402c81c88b6f2d1c57041b38c6e29fc1de81b28b4f16d42d38d228b6b008424b83548b670df41b98b828b531ec43d68d608ae715cc1aac39306a915ce2b980210c6e125c5418d230a56202a073c4e30f5e2dac0738e608ae716a418d85730aa516c62f8862a8b53008424b85a786a20e4c2c445a38c7613d48c745a196421b7c55a45918b221a9c5c38bf104ce2f322c8cbd1172916362ff8a928b132f543538be48b07197c331876d231915fe31d863d089515f63b3876f0eda06e407b893e8567096416582b28af7445c5ca452f8a5e1e748d28bf28a5f1a9c3528c20881f103c2974577876e2da224fca9301322fa20dac6370f32008434f831707ce0f7c0da849e853f0a7c42988b881eb112c07a457386a628322b8c1ef0c262a722b5d04715961b422b4c1470371157e3cd8c4a8abb202c8d5811f08810d562a98355144d154e54986a5153d15461f08e471a3114ae220863b03190286649800701410cfe31d833e82db05b42958379070a31422a2c01b015914ce27885608963329c2588160831713e40c5416189e617140b080f90b7d14c61db8772893f0edc24f452f980a15bc603428b803e0a2a225c127089514ae1bf816c8a531ee43a7444d88720a6200bc9c902a2051c00b41e18dca0782225c11f0069033e2e180ce854b17a42dc82a51276112c2268da488cb1b84232450b84e22df2174c4e7022a0ba4285450f88e6105227dc4730ee5136609e877a896f13ec25b433b81f204aa088c583022109762c6833a8443136412e4215840a3e3c1108214844f089c141417997aa05e45cf4507976e0d34549450189e212da276c79109721dca058c5fb016113ae069820688bb0d145db409981320574011c0231dd611742318e7489a30e4c6a983f480db01b40e344cd9df60574806411d88920472124c86318de092414c44cb95ca476a25dc2fb0565070e60881c287770eec6af837d18a511fe0928b8e844b031406880d303c6077411284bb08fe2202260c1510655105e14783f4802f005c20b43cb802e0f2a0e7c017039d105600b841484bf005c12f4077802e01da003c017000d088600b822081eb005c07a4047802e011a05ec0170179022e00b808a81d7005c07540ff802e03fa09ec017027912ee00b89d08973005c39e44b7802e1d5a0a0c017028104de00b813685a3005c16844af802e2862252c017198d128600b89ce893f005c5a8407d802e01f224bc01718d10e2600b83888927005c582448f802e30da244c0171621063600b818c8907005c5734479802e1d82239c01715bd11ae00b8abc862b005c18a4469802e1fc2145c0170515080600b820088b7005c4254443802e4662220c017226510fe00b913481af005c06b4035802e00d21dbc017223107d600b85f10b220eda042d2730be2021425681f4887b139c2b4890286cf17ac2dd88c30b790b9e2fd836681631e4c17380b087ef1f2c24d42ad8e1a126c15687690f2a0a847a485ba86cf13e41cb839310c61e242e488dd19861eec0a486c7140a1582025c04b0b790aee00b893b0a5e487a112c01701a633c44e841ab8b8617ac06781f50ed20aea0d3c01702e6317a0bcc34f152504a60bc8129100a0d9a0cac5db032a42d475b88b3034e168a0cac1ab032a16a2053c6f9014e0ada0afc0170dce1c343a6815f1e62212c11243f5802e317a0dbc02f036d0eee1bb837318b10ede1fb927287330f9c4f3852880af02bc02b8055030d0dbe1cc836f063d0e6637584490f861b4a19ac8011a2e1db4007c5c70892003c67a85bc857f1ad414842ad8b8617ac3b687670b721b2424d42ab8f1213cc4318ca705321b241b6877284e7005c19a40cf802e17ac8b083f70935032e0678bd501960e6c5db81c586922a4a0cbc3bb076d057e3738cac819f0e3406540cda2c63482065c7b1179902ee2e392b080db2dcc0e4406b8dea453a034d2ff057d019e00b812115d5009e07b814a8047057c7384017802e01ac03682730926008c0138993065a066419385930ed61dbc3f6848f0f4a173c10280670eb61f0c05d862a80cf01a40138493004609cc4c981990b260cb42208fc7002e1fb41028969147a019c21e4069804609cc249899322ca032c19680270332164c24780170fda08142e78441064e19940338c5b1f42071415684950159019e249899300460cb401381990b26123c193876b0f4a11043a380cf0c3601a426e402784e6019c01383b080cf124c4c98023064e24a42ec846b03320cb406584890b2e0d2c10440279342124c4c98023064e1dac3d289290bb2218c14a84931252176443186fb04e60ebc16e802313260c9c23580cf05e6138401380cd0886019a066c49300460c9c3b587a50d3e24a42ec846b065a042c4d6819714b629ac52884c9019a))))) (q (q (q (ReplayFast.packedGroup 6 0xda424c8241079a1a3c552816f00121334192812b006203f4171849523120e142038411234a377a1c2c63716d21622171c1d50f5a0b8a1b4c379060e19ba171cc29181a2cdc5fa8b97183e1ddc1c292de844f45cc333840300a101c60388227059330941964227a42201c601186b50d3e1eb417183271016459419687710ed60c3403787ed0b3607543228379003e016c02983cd044e3a5c2d887b900e2189c164862f13da353c1d78c3307b501c619687ed00a6016c405837903aa166c1b4859b05ba01c4027820901a20bda038c1d500e10da66198c771916326c4648c8280df0c9c3b58771065a18dc3f686450032007c02d91370b6201bc1d880071a610b8e011823d06761ad42cd86370d0a0de4120823d0f22039c194800905fe2c3c56e8369156d065634180f1043e055a038cafd164a2a1c58a8b0f032a2a72011c68f004628e201bc2390949008e1d3831b0d4e0c9c0cc880b22ca0cb418585630d6201c480f8d0519a60e5432285970fda1c8c24a85bb006e016c02984ad09660a541d881ed05c635340118c5518f62cfc63c8c61155d0b8e22280e5152501c61d383270616202c12d8199065a0c6c17186450b2e1fb424a801f006e016c0298e970f721adc038861d10c5111604c815d012a2e22038c4070c5627b4038802317fa2fa4600844517f101c60388099130e05743508be88d6f01bc31283b08d5b2fac1b48bcc881b3ad475c840d1d651aae7608ebb081a3af22ffc0c90bfe260425a8d308d4f08f432a80b70d4d1aa657d8af7155a002c56c46a78762452c251c5970c421eea01cc039084a106483f403989464222000c03b007200021a9ce711cee103473942bd9d9e103476840b586a60af2038c35d10ca21a48f687e3216201c419e80b51e763c7c8ec8f3c8d4b0574350887a886b10d443d40e586ba21a43f18071067a03947b584131ec91a8621284131fed1a6602d805d06591a5634a842508623d9a34acf7908563d9233acef11d9a1aec77e43db956e323c33a8c4e810f147c1ed80868aeb15d4349c5870ada2c522bacb1f0aea384a348c7b91d2d1a3e612868da4220cb20ebc1d72216436c39591048d170354344d17310d519068de9243064e280419644ef8ede190427746879ea2407c4314685a35618343cc80fa8cf304ec609467582763ff421dcc0308763062339c6a318450d9e2e18366832b13243bb89390e6e241445a895f0eee06540a98b190fbe2c0a255c4ab09c119c647b87368cdf0c9c194805922a119b63458340859f0b3c391466b8f8634c2334c6570ae60c9a333d17309c1197636c8ed31151192678e851f008d191e18491652346193428a87728c8b3c7411e86098c120cb2314c4c50c3f0f541d646118cf62dda067c795019d15be03e8473129d15563bf856f0aa9171e2e38b9c83172b3c0c5408b847a1be4195808b0ede2b32045c23d02ee0cac045876f190d062e3c9818a808f011c0bb823d001a211461e83e709050dae081844106d516c637a869b1a1d021e0438328855f0abc194426b925609ac5da457f87fe167c2ab40e18b3e169a03ac07501c2029a15cc34b09160f7c24442b7856e331415c433b8bd20c248b291a31242090419d44d187be120a135c79d04d6310a1dad2730bca12b427585b083b7132420f4189829e3d8c66b81db076904060a6814f02020622012c819052615fc6a2400d8e7203fc012876f001903d60bb86f712ce311c33183e701e90f2617283c8810f1dc4043433f8c6e0cfa234c7790fa50fe61c684d086e30dc43d9436b820611a219cc3c107f10b963c982e485830b0424b41038c76040a0f4c36b03d10b8e19c82e282fb1ebc0be460d860e27221c4c6db0d79090e42383888437086c121403d8db600f208cc4f9023101de8e08076808f05dc02340ff82ee03fa24ec7830939122624485908c13016c3f6437999ae23940a6437786f20e141bb8b5a86f3315c1bc8b408c0718dc246460186fa0dcc554447f824a11fc29245f58bea319c1bb8d608beb0df41b98c5689631e5c3b785f5090504ce0b0845301a604cc25845bb8ee20db42dd44b98f2212e22ffc72107e914c63b983c30a32318a277c64309dd12e625c85308a03211c18491a3023e14022fec155201917d61ff869c855f1dc415780878616112c043848282230d543d887590ebe1eb45ad8d6b02222b6a2f6ca8906ee2a3a0dac1b5165a0e145c143d78c060fd20ebc1d707ad10763dc877301f610722f4c239098116fe27a8440855316fc15480ac895712ac25689808aa31bd42a845e783e2184a2f2c6c524e517869358b4481372cd45c9809b17fd17763d887ad179d062e0c585fb258116d62da838307022c9a2dacb29070a2dfa2d9c36d03c604cc19445a78ee20c342ab4591864e0cb409084828b1b120c0338328850f26c41438c2d185d154e4c68ad289830c2c26043558006141c2c68355069a154a2c6c6a506aa000c5e145898f2205cc3b98403012d11362ec844c8aef1be4769457387be0c2c22543539ab63efc76b84231dc50d1e1a98347069a2a2a297c48309df112c194435397320d4c546435586aa000c283445189fa11021aac6a706aa000c21ecbc7069a2a8a207c75f0a110ba61c182e886ab008424b41b586f20ddc5934003836a000c01085b50a5e169c1838239048215da0dac0030ae6) (ReplayFast.packedGroup 6 0xc620cac24104721a2c3d186550c9a32640ca83b1079a45541314195a44a424429783b7079e23c422a401380020a7c055801300ba08e432b83df07c212ac29780c92166211c201841b02a905c60b8819680270a7c055800101ca049c08f82390c6e004c8c784f5043e0fe2009c29f059208e400080e5024e0c9408f8013032a01444d184b8859302ac000909105920174177c23905c70f7c29742c9800202ac84884ef053e0394164812704720edc8c742c9853e000405580e5024e08e431b8325023e0b240ca8791052a1a72164c2cb05ed0b1e37a8988853f48642ce42098b9638c2055c001047a1bdc193830b22ca3134193832d024e1dbc40c80aa83c332148db845503bb45cc1d841af898613245804171914e15d2072cb8f0a4d02ce76e8e7908c63bd2050c0a102e205747fc900f058e3cb2050c17102ba3f8201fc35d10d21f8c07780e5067a00fa009c6670761000600981af03ba004c1c680b3014200040f086fe83bb07741d841e185220bbc2388b5c83bb02cc000870d000207846574013800202cc10480130dce0772009c0130982000405982f30e82459460a8cae8413004c26080b300021b9c2fc83b1064e45943a08c150411004e14f80b300021b9c00981dd83ba074c826429f8002004c1d842098ede1b42009c01303c30e3480041afa3e60002059c0b3000218240c340b3871a02ca0d1c0cb16622fac5c38be90eee0782022cedd1dea3b940228e788333458c33f8802807f00fc1998f26816702cc00084990472465414886e90c7201343b18784816702cc32a823d0472000431c86b50e2e465436840b38166452a009c23d052a32ba004c2cd047a0bda000c0010012004c0d7416ba1de43ac2188edc802700248b28009034606640ea801309820a0c104880b00020cb48fe816b18662e5c5c0834d1511016e02d80e68443162c5528a9f151e2a645508a9d151a2a6c3ba8633060a09da104c00900020ec40b5c6090e8e3a5a009c00900020a8c0f483268013484400086ef02d6004c0048001075e1d520d8c1b1203e0ef442f416b80021bbc00981dd03a5002600086ef0002004c0d1816b03ba08241b487510442002438987111526102423d422180b219343df80e684131d140e9d1450411068e110800082d70ebc009c16b00020da42fc896d0762468c194922503d20db43b581d30f4a166c0ea81a3150e2a145408a7d06aa004a0e9c16b06521dac17f91ab0002468c6a1836d076248941b4896d0bf21d2c0e982210c5a07ac4bf846a84431acc2cd41d38b2e074c3d381a3150e2a14540910f14f905ae000810b00b20ec41b485f9025600c419d816b053e0b243d5804f0442075463a885f080e104454942c99472166a14fc001021601641d883690bf204ac018833b02d603e407e80290b2e013c37f82c9080e0a7c20d8a92853f116c14f85c10bae13541fc42c9800201640958029092d05ae16e822d0e96195c35986af0b36101c027805115f22bc45778aad15fa05ac56c41af864e1dbc0d740a1a192028214fc46d1891097e07783331f66401209ac1351d8505be199816e844f1dcc31d825e82d70a7c1904155947e28ac50889cb12fa059451b4135a10a109484a40efa5ea0d5c43487e3067a3d542128f5881b30e5425040c1a03e0f3a000c00105924844000406f87e605aa01cc0390d55000600080d9116e03040cc815501de036406081990d6a18dc0008609064e0cb403787710ed61fb400f8bf100a217fc20140c1800222dc06c80c10f560554077c1351541030606080ef0d6a08f43268685067600540d340c1800222dc06c80c10f5608f40aa8e630f560cec1bb813516462c4c58d81110aa905561aa8c26826b0da4266411196421b8c55940c1800203bc11e80d90d6a1934342869f06d20cec1bb813500122c8c5908b1316162c6c56a8ab302221e1c37180c0826b1ad4326824105c503be8a580d98002166c2cb836901b21824193832d0fda014c32284950d6e16ec492802281b3166c51c80b38c8a195405b84a30761008e550809917fd000634783db0c120f6c011879d03aa0d542cd82271df6090411e86510cb20e4c23b849519a631d48c483e9015e1e148068fbb077a3df4000910302aa036422f8fbb01de0e9c18d8cf1228a185c059905d026a068c8e9447780461e742cd81d507b619643dd823d072609041aa8227230a4304283843d020611dc238841b220606c4222443d87d2138c1de841a87b7008c3ce81d506aa166c1138393087a0e4c011879d03aa0d542cd822707b6141a22fd1050836117c57644458d76442a21ec4950a0e43bc77d8411084a400c88243db9df643bc2088425220a12ac68143858062007c095422780461e7435a86370b3619143428385064e0cb43f6806f0ee21dac00f805b0d361ee411386270bfe100c335422787b60ec4113850687b70b34344840307b50e16011864506761e7435a86370d0a00540d3838503da008c120864506761e7435a86370b36075434283690eea1eb43c880e700122a74283843d0db617b496f43858762008c120864506761e7435a86370b3607541b49225075e0e121edc0510a0d0f360688208870b013c53d85b303460b8e3c880e682df0d5c97a88651d164adc74e407189c6414c1b5402380e2008c193832d0ede1fb402d865e804701c4011859b03aa)) (q (ReplayFast.packedGroup 6 0x4e03180050002085400985d50cae0f746ab85908027018c34c8001000a11fc1f483bd0cae202c8c4814d042a138c0b8809d1526004c80290f500ae2a345518a9d15321e0429a9190813b00040318657065a11fc8c4880b029a194c770804e811318dc2be40638726018c000835b03aa001410a8f1d06f201ac2448031020601c40248507000f001c57e40638726018c03440779ea2407c3e2406380023c74035848900c6014400286b507fa0fd2003cdcd1a6e001c11d4063800208540008005052e138a024c16b0092108c2128efa80933bd42159104800f377c6dc84c71bad00160008005000e1bbc35982b9099e119a003c0011692166a002c8f50dfe001400087b90ba617242ea8c2b000e08f417982a310720e341ca8c950509001e00085d3000a17548c48c2b0b9e17243dc839300d6053424b86990926018c32b815f103e001c3a6871307e9001e00383af0091001e29480070761018e00280010ba617541c9806b09120f048c48c2b0d32124c03e8497029a173c2e487b9064e4594196876b03760b4c024c04f1526013c11040058dfe00042e985cf0b2e00042e78691047a00141488f8d009218ec1c98d43091100160008691048208f411c885f0b9e17242e987b9074e0c6c359829b072601ac905858d0062018c8b181b11a0601142048f510ea201240ca80d3075e00140a7819f009e027c0598a9280c70004348823d072601ac12082390b1a19342ea85c900c60ca43b8876b079e086c150845513fa0272031c0010d2208f41c982410baa06240dd83b1009e1d2c0288a9280af2a9433c8bc8807f441457d8aed098e2bd2011c089024e02f2000c68f0001004e0d78b1d098a2bfa000c023002647cc1968001238219a40c340238002008c37f803f00ba14848d591a30652350c268403f80260a44011800100261b9c74f8a5f03a600fc2ce80e5024e047c11e839300d609cc137823905420e3413e4045a2c6407c401403f8d66008e0008023007e017411e80c0807f00fc1488012807f195c000802306f2004c11e806b007e18e435a80770dd208e412081990a5e0f3c223844f0872015c0318e9f0d6a066433280770b3a05c427180e500a2011405583250cee0282031cce302ea32ba01fd14b00260004011823d0d6218e40358239048214bc03b86e90f76172c3458409079e10e48e48c9900ae46fc3ce8379074e0c6c2b187a30a3a191c8ca84e3007e02ac0318be917da131c5f9403f81e600e401f833317822ee4261806281572bec5768af515e234a4579403f81e600e401f83330aa60d4a011c0130002008c8e083df0ab9008e000801300460a4418386b500ee2da2011c307235646a43c7851506c9004e00080ab0046202c193832d00d615cc00080130b961bfc01183270ede197c011880b0026000419387711d2202ac0358593034e1ad20adc33301e721ec35080f2826b04d454640238002008c6b8801281df1a9407740c180d60bba011c0230002004c2e5829e8047000400985cb01562e4408f80231d2213d41c9844100d7211c00a402382b600041c983790182004c2e58b910a2a164c0558043064a0e9c8df823900d606540ce802300d3141c5fa4023816a458c2048f51203e035414c82f7004601a40e5c3550ce630a2034c3e30cea109403490090666425a0cec6370f221dca0cac27f050603541214069853a1a540348355085610c421d90e680d30f8c21290d7212e42ec134806882b702ac0098625016e0ec2060c001002602be2e5922c8087489491f401381560004009880b064e459419680150ae6004c193800100861dbc3b880c1015d04d604c8bb881830c9c3b781cb0b39010e0008013064e0cb4055880b22ca00542b98013064e1dbc3b88001008602be29187b90cc1025675481350869010e00983270ee21dbc000830b065a049c055880b22ca0054297859d0a3a1eec06088610d3e1e742b183b305060de428283a706361a2c0ad80af0d62102412d83cf08aa010c5c38195012a35340ae8a92832b0b7432e82490bb22fcc5f48bed098e19c2021c039007e10341a98213008608cc419883710d2220c1ac833310f63a4c23183d882b7004c0128000826b056c079d02d1d1d030627184e108de12a41e740138026000405580c100ba1bfc11c83df0a4214bc8d591a3002903060608013000206542ce885f04c503060098001032a167452f80ab03a61bbc35786571932039408f80c1080e1104028833c818300040ca859d00261bfc32b80e50a2e193435786ef14be074c07981e101821d42079c001032a16740b8864d0cae039400986ff0a2e047c52f80ab048202bc3778c9904721abc0e983a706360bc481e827f07260de41c6819d0592458c2048f5122e6013c04f849f0167097c09a409f9d423a547768e791dba3be405982e11d561694079809e859301441e7845522e6013c54941d38e8a074a0cac013032a23d20e9c74b05f2074c1d84195802600040ca87a50ed61d9c194851f1f1906563598012807f00e4352803e8027065400082c9002602ac35a826300ba1ecc11c855107be138c297841b06af42cc19ec84702a9098e0728127064a08e419e85a304c50cf62be918f0ed20edc6978321818e40ca164d14b032b00040ca851b053f19643dd419580260004055859d0d16102427081951471098e2978197908e) (ReplayFast.packedGroup 6 0x18c04ec4170001025e192843f044e1dcc07b859f067d018e6ba80630d6a001404e80970651027600b8d75000210fc2cf879303a1026e1938097861a0daa031c001002e025c04d832900b208e4031409b802e00043cb80e0812f00043cb80e1064d018e3cb813d0b3e074202ec84700ba005200bc005002e065c1578005002e065c2e880dd0d6a047c1b540178002005c012405d8df21ffa00bc0a1108100160008005101646ac03f83070f36005c8da89f501ce19bc1a0867b1211005e00080050f360c1c03f91ab002e03c402e806316c2167c073866f22b1018e0008005235601fc00b805d0f360c1c073866f0cd90176183894f023e098200bc00500fe46ac000801702e2138c002880b000201748d586b50026047c295823d23820d5a02ec001000a01fc8d5801700470c1c3014017825600a400b4005800200143c6886d236a1e94011853d0a8201740318e3b0c9a19543b987bb0bae0db42e04063806e000202ec00110da15043c687a5236a0cb43f6801f21ca1f12023c03901e60ccc09a4023800a05c4011804702bd014e32680e6808f00048da864500021e343d291b52122090421f864d0caa195c3b987bb061a120c2eb89f10b5e0f4c2b040378f1a4922011c005000246d40b884e3074e0c6c8b2832d09821fb4304801f00a6342478e81870d160a0c229802307624af424f803901e6018c1998b80804700048da86091e3a02da004cb61080a00242ad4013816a04a420d400580260b740b88001000a011c02e832d23460ca4116831920021dac3b7830d004638ec0b4823d009a02f416781a30d6a138c01f85410f89008e8009225045a0b7411e8441017a025c01b804d059e068c35a84e3000e072c7bc90bb21fe008c8844097817a1ad414889f10cb611543dc80b080bb004c0238171000a017402c80970256191401880bd0809025e271859f18ea0144034405d8d6a0c9c3b78c750cbd011e00280010f2e011c19683290ee20c34185805c808f004c0b880010c6e011c02c8325047208f4848809c808f00140008327008e0c5c04b8c62808f00043cb8013064e00140b8830b22ca138c2cf820b18ea1fb432285a7030e007c02980bd182a43942298069000e441c7bb90b921fa008e35d809a800b05c400286b500460cb48d1832906320c340ce402382e2001435a80130002049c08f8499212201f402383250ae6008a023c6b5093242440558326800b004c3208171000a0cb4194830d0196011c848819c81970ca41968001008e0904848829509610016009800102e2049c280800501430c943014005864e0c2c000800507fe09942254005864e047c09380010f2e190427885570c9242440024013832a05c4009832d2346046411e82410d6a138c2cf820b0092032c050411980260ca41968195061a0c2c3b8876b00bb00042cf855707fe1914120806b0069004e0b8819500261ad4271859f041631d401f80cb0c8a0a4419d80a0802700043cb819502e2167c1058c751e3a18dc03580fb01ce10fc02c80530aae1dcc8b280130d36061c50287b903d20464619805c800b120c18683d3000906560ee8171032a0cb411e8198812f0ffc04b419986520c34196806b03321ad40cec44112ce1ee461e419986520c341968001048211048df8005254e0ec20cac199032a0c94185876b023e05c4000844b033a1ad40d383bd0045069e35a811f09e2155c28f8022833b1dbc3b584f107fe155c28f89f1030e1154335836d194d0656193823d032906660628490832b0c9c08f800109e201ac3c9822683132d4c0004171872605c200bc3070b3e005a0bfc32d06520c34220416f83d6167c66440ef807203cc19980ef02dd05a634c816882e3057c000816b85e601ac20b415fa2fe0ec20a7d2bd11ca0522059c5cf218a02cc49d414d9f7617f477d4139a206111486041298a3e31d2072c2cb145d03061de8481080a1d3405ec0d505ed004e32f8317002502ce2f985ef088502ae48f863108a1012620d9303007f00fc0248433084e10b476d40a78dde28ea050cbf517de2fa45f981b50501027e11c8637013b30e425b8034810f109420c90c280c7353403184250832430c84f822f20dd018e6a68b551d9208bc1f5405d95122e345c58b27170206d40948b82807f012401f842908423bda01fcedf085e43b2019d14902721372009c76d0ede1d9c31d833f0656132c0e8400981a6476a003c007098613246004007983a13145fd40058ed612c41ff87c30a650006002868d0001001661280018002001c009803f0b2e487c00280090065015e0f582248067487c1668f8f0baa4ac42c8916500661d9405382f6807f122c043834a80270004009803f0b9e015c3dd86551471015e02e812100ad017690f85cf040a0cb4154817e80af487c7c7820522ca0c9c2678eef1102078c7d081fd0bd60aea01fc001000e0ae42cb4013800e00042ce82051f1e173c90f859b024a0d2c0e48699099e021c7774007a29600140008063000e175410a83dd1aae1222003c01300c60004002847f03aa462402b805d0cb20fa441584cf005a138c21e8007026e027404f804f056600fa04fc391029502768d58ee10001001e000806308fe0014009805700ba075432c84cf087a46240a6800680af018c000847f2312075400980051016053410a8699087a001e28384e3000d))) (q (q (ReplayFast.packedGroup 6 0x1ad40aa801380e2004a054c12900de03a43ca80630151022612080e90f2a0c1c2f886b5063a0a442f280c905ca20d4295406f81d20e6c09480e90f2a01bc05780590166022407340b380b20e843ca8307023e297c5be80a1206608641d180b713060a2c10f82c10c090286093811f1e621b9c13987bb0a2e1dca037c12901d21e5403780a1015e016431b80e6815318e402d8186814304a4037815116ee04a40748795060e028407e80f7037102860748795060e2df2037c12900de049c08f80e90f2a0c1c07a80a1047a03fc10b853080df03a41c9806f041e04fc094811f060e02cc054828b16d213cc28c8149015e110406292110296013c4ac894b12d6250c4b1816512a102ce68c839d052616fa054c129023e03a43ca830701521dcc27a80af08820c8428540af901603a2054c0e90afa04a2037c0e9060e04a409e828b0b9604fc0678127023e2da419c814900de02a4163406f8252047c0748307027a0a2c09f80cf16d20ce40a484e50b9630941c983a3066217640a5816d015e0c5c22080210166081c3ba806f12b225ac8968962815f03a4057880a827b04a40748795074604fc183811f0296033c09e876d0672053c484850a829f1ad42c14149a38211040c3413d827a03a209fc0e9060e04a428a8b690252047c07483a30296145409ec795060e06e209cc029005a140a09ac76d060e142c12b825882670e8423c412b8c0a0bd406484a0825346ac07441199546131c54a41178caa133a05cc8db120a02e2082c7111561040e0c1879309f217ec30582db0e460b942598d3481eb08f435a80f480c718e48e08063057d03e614d85951bba35a4133909c81df18fc3c882d9232a09ec67b802f0a0503a600080e4801730a46138c23172e2f4c1fd800a81cb09ac4aa406b80d600cc00a8ad080d7021c1d5806a81c7164c8d4408796aa021c15e40e18c1e0d0c39a40cb8b9a0ed2060cc6f0e4502f636a86cf0e3e3ffa05bc133109e0582059ca77131e28744ed8a4b02ca29ba058c1812581029e30e835e814305dc03e409f8b3606aa04ec1e30335018e0318c8c81370f0c79c400584e6001401a409984e600d442786cf0daa1c7c13e40958b8a02c2035cea91f8a1094230406981c6035a031c3e709a10126056806c808f18940c240438b9e327a002c0c3000900de82f83ab21bd00560ad8038801b1e4c38e8536800b111c3f440018d1e0e4c0028001001a173c7188f8f243e02cc05b400d800a000400a823d1e3a05dc21f832d064e16441de876b0019007e049808d12ae02645154015800201ac20b806b000a122431d8001087e007c3c68a310ee600dc1968657002900de03580050912007c01b83b1000228c421f878d0c761dcc0dd87bb0ca6005201bc0bd00d60fd200fc06b000a1224018803706d600c4038801f000a0ae42cf804900d100de03580050912000421f82b90d6a00c43cb857e802b1dbc3b883f512460b941e7400da5920f5c2b04005800a0004006879b060e01fc8d5880b002a0d0410c8b770c6e123407340158002202c183866f04ba19444a7400d800a000400680150762080c0a786ff0dde029c31186210c321d44168855880671a9404a4015800205ac006c00d047a0014000806b016e0ec4101814f002a0ca43b8876b0cfa0b941fa4015800a02dc1d88203029e01ac006800123ee0c9402c8043237e125411c809f0d6a00540958c75006203e41488c4108ae00dc35b8032806f47dc35a8325093e011c01f83c901550056171825c801b00541968e310c8a14840064015864e1dbc3b58771065a001400091f700d602dc1d892bd0cfa05a432f86b50cfe49ca002c001002a1e348da87a5000a46ac03f830702a2039c33786110681001600a8189000a1f7c00080150f1a1e948da80370cae182201bc015000246d4322868b09c200dc0cb843f0bd2096c00286f50f7621b42b1878d0f4a3a5c11682410c9a1dcc07382ff061a0c24082848301860e541cb8149012e1c8c3e285d90a8227c421c8475013607b404e80630142359c6b28d6309d203a2050c6ad05aa31146368c7105ae2cf204ec001236a2fc4031c03901e60ccc031409b874e0c6c1d8896d05ba2a8407786a8812f111c0264037800200dc00a4063977e2cac5e08bbb151a0e3c5d9405d89e2047c1498226802b0e4c00a4017804202440eb813914e9005602e8017013a211c6ae8014802f0174031800505e601ac00b8e3b012e0cb4194922502d202842434097802e017417980050de2018c5a68097013602863a58103022d026e71d84870cae030204bc05d05e6018c03580050de20c9c3b781690cc1005e02e82f300d6018c00b80010802110c0f3809702de0ca204bc05d05e601ac03180010f2e005c0028b4d012e00041ff84010f2e0bcc03582f10de2459419387710ede05a40728cf7187604fc3a5819307510176031800501360174050913f01960ca43b781690421032e0658e3b01c20ef4202823d0d150386243823d0085032e35a805d064e1dbc0b48d488143001404d805d00c600041ff80a102fd0176048808d108e005415a805c8137018c002913f1aea026c1968329244a0c340b48487078a110204dc00500c644fc6ba80a11c76026c9128487077a101411e80bc81371ad404d40a180c6005c002800101421e5c04b40a1864e05a42d840639aea) (ReplayFast.packedGroup 6 0x1b48a58e8100ba165c038839b05d613243718a390d3e452c2b180b50492176433880c305be16a205ac4c90152162c06185db012501c651c86b122961e3c3748639019602d403881870ba214442e291bb073603ac10e919481871b8c338924f05be1de45ce40718f1e02d4330807123761dc406140cb8f1e00bc2b58270813305e41c385790131030e1cc8472817f15ec37186db172502de1ee83e508e502d63c780b387ce144c1ef84fa815f2a245bf834f170902b65eb8a95069e2e82054ca9b17ba0d3c5d340a194f62ca41a78b2e813f02645d14085810a2f8204ccbd9069e2a5a049c0931749025604482470f622f2c5cd834f151d024e54c834f17b502262e3837306f62e6a042ca9f069e2eaa038c90916f901be6a3806f069e2a642b68a9280df2a442c38bd480db2a745d4834f17bd01a65bb92cd16f9019e3c7802f04b209c202fc05f03b5018e6c88e091b8a0d8c5b8405f8f6a127202ec39b050d015606b84d705ed01465ec90b517b9013e27e810880930e8c09940218dd613cc08e844902460c7c400818f04e6036c3de82d2803f007c010819e807f13242f34011889200443b6803e8037190c00d40438dc22442020c7af04ed00fe1b7833480770c041818bb2806f3e3c2e782a500d1005e3ec80168017002c0664017858a043437d8ca2800b005c002879d11e500c66c983511a55009e4b68942802722d4009402389e20f7c2af83e707be15ba010c54513c5007e10285cf10e1006e1888230802f0e4c00283468027103c47c400ba08e094c25d40058f3a000e074839b003e03a4009801b0baa000c1c98b748007004c00d8831001603a43ca8393000604a403a811b060e08d403384af02b2243a001c0e90006009c29580ae8007002c07480130f2a0c1c00181290236048402e825516f9000e00f8013003620c407483930baa002c3328795060e0cbc001810b0236049409081410b320a6c276809b09ca06dc8ae800502b203c4061858b015e1bd4908848519fa052c0109147002e008c01885f50c022aac1338ad68063088c54b40239d9642948568fe9217e104c0a140178b421b6c0884003802603a400f801b0baa0e4c0e1832d10620bf400581a10f2a0c1c197831b05722da437a82390b320a6c90880170062041c88e81c716de293c90780d101de11640ab848504fe195c20d803b00060fec07c8c76802f1bd415c85d5060e005c220802319fa0564242401b806e006a010c14b041a013a00dc01301d2007c1c9801b0b922dd4005830716d213fc244401b81d20e4c00f800b0026006c06488e716ea1ee408280e90f2a004c15c801b0042006489d801f011e0e4c06280430192002c26f8063007e1f142cf82891346152c028403f8016006c07480630026007c1c980c909be0ae40108b750f7200fc340882a807f03a400980192276007c0478393018a010c3ca83070682167c14489a30a9e0142010c0e900160c1c09c8b688037006c010802781d2002c18384fd16d10086074800b060e006c2d58013057204a40a08067060e16ac3ca844104620a240a491ca803703a41c9801f0016004c3ca80210742260c38883a30256181410687b9096a02fc34b819f003600c4056848e804303a4183879500260ae400f829b0b320e4c00581290216046c090814109da026c27281b70a0603c40578021242222a42c584e300a20eec1118bea803f03a41cd800b02e6004c26785cf01d21e54183873105722da431b86f70582125420e80af0472196432a803f004e136489d808509ba271429f80b5003d009e16086f716d205cc1d0809f17ee04e41008184801703a41cd80130016175441880af01d212546ab81290236009a005c0e9015e002c094839300260484092811b187e08f401388e7008228840248e2f097a251c4c889af134e21e44cf404981d244ec3ca8307015e0e84819802d04722df414783410cae19342a48a5709b601444d14043811a23fa01dcfbb1df640e4806814d00760f1a00bc19f16dd002e02180af045a03a40098795060e0ae411e839305fa0124094811b004e024c06380c920661c8c26f834116fa1f142a685430ee6193400b85850015009e11c8795060e14ac11381df00be009a024c0af047208f400980e90f2a0ae418387310b9e133c1d1864f0ee6107401f8089004f009c09a403f8092317401f404381d20e6c0578013008603a2024c06d00aa0122021c0430f2a0c1c398823d047218e48e0839300420f2c3b980310236041c8ca83a316de17540754063860e2da202ec1cf026d00863748020807f01f41e540238ca2026a010d1c10131004e009839b01d1004e0748307002601bc0108b6909fa1832010c02301d1004e0098909015d004e03780e90f2a0c1c0948013051e02bc1a08393028e19bc4a7809509e2276452f80a108aa08f410782271a3e0084328864d03de03b44d24013802600de11e80ae802704a403780e90f2a0c1c1c982fd002602bc02c83410742051c337894f012a13c44ec805d044e083c031864d0ca2032401081ad2276137c391803f198200da009c12900de03a43ca830700e20d042d985430a7e051c2a385490cde329c113864d13b201740318155184a004a038c0a901d20e4c094806f00e2167c06583b518ea1ad43dc866280e301bc0748307129e02544ec811f024e009403e8261184a)) (q (ReplayFast.packedGroup 6 0x10e0318a9d14f601fc2c78a9900e601ec01684c90b5a008c5458779070605f454d8083152a138c0428aa1243201141558a9f0bb20fbc72e8042810b018c0168a9d1532017c90c8a9e8107018c0168a9d0dea0f840bd90231542017c54f407b8dc201ec54a407fa296018a03ac0011515008e2ef8062801311f4011800880e716b4015404d85d600145e3800117ca0d24551404b8d46076a024c01f17ed004e3bb801280572a8c0158be506920122015caa3005601260028bc680570d140008bae802344c40084029971a42d45c5401f805648648b085eb0092316c026801f00561e2463780290e761d0c25081e3009500a601580490bd6316c2e1804d193e01f200fc01f0bd600a2026c5eb0b86129c25683f68097007c2f582ad03fe0d9a024c00500d2007c2f585c3009616f42dc81d90ed24b04024849b1e92064402684eb0e45012e00f85eb009600a64318028809701a42e184b30c6a17ac637802b8052007e00f807307f1007e03985eb071a170c06a80d30056316c25384d3095a007c025402b81a617ac1c9838d0b8608140258923000600aa039c5c31c6101c690c806280df1acc233406d8c2a38c2034c5ad00c5019e002929080c700a4000806280cb335c563810080c300145db405d80ba018451c8aa480c70014015c34700550176002805d068d01860308a39000a01741a38bc880bb000402e4061947201741a2834d00022ec201bc0051701007e3e2801f0ed200da02eca390051013e2e681f480930b6c24d40358ede1dac28f805a8063060c06f85fb00f900be1818305173100b60168001173e2a4c002845c805b00145db81c517a90026278858f0f1a11f429283df00120742015cbc910aa2ec2014c00501c900660ba8018803b1e2400e4017914a005a013c4e70ace01ca008c0110c720ee413c8c87012e0c5440481f322360e2a00ec1e70161006e06882fa80330514431400b874a034c2fb807c800b002c00181f9060e00148e080c9018e0314014899b00061e548a581df1d020d042a1807c80170e4c002826d0f1e49241c9800504da3a048e080c9018e03140468083005a00a400c80910056023c391899b010a0bec175800b23ee01b410684e102f2295c264801b0dfa466a00dd0f9213242f481b90d91ef6416c03283ed0586073414691c680170e4c002826d1d02021400c913b0192031406391c10e4602340168029011e273420580932296218c6ac8179025e03b41f7861d03520704013400580360014005880b00fe08e4075818c8017002c00dc0052432000a005c005000600143c78307235601a411c880a800b002c00d80048017001400e800b0f32017437b86370cb606cc7de823f0412448c19b831c803b002c35880ae80170014005801ba3ee02ba005c00b13ea02ba005c0af000a3a04071869f00ba0e4c049808505d605e404f83ef00160e8406d83a30b9a012494d892301ad002e042809307de1e0c00280e3013e3a04175878f0f4e158c34f83d10c9628b468883ad1172176426288e910c631bc05686fb00ce02dc030824516f90016057800b0f361e943588005001646d4740805d003603a41c9806d05d605e404c809f0992007411f864d242200bc05684e30dc20f5476d8a83082a09347d8830f01523eac1cf8167131500be002913100b90076005805d000a0e6c07486f70cc2013c05180ea8037001400591b51d0201741e88657072601b41758099013e01d405686e100360934054401b873e0e6c044400b87260174002824b01d900161c980cd006a01741c9800511e61e6c1888c47046e18f437b86b100160d042a4914a800b017401a80e907a2311c34f8311046e00bc00e83930dee026c12a801b19ca08ac13a90270a1a06f4037803103ca178426487ad0db613b427280050b6e018a002c5e1006206f4286800500e1026e01a805d188e1ad43c787a700ba00d462380e9013602cc615409b80ba00d462386b50f1e03a4188863d005e1bdc426919f013501f60608862806306f428680310d2501c660980710bb2176c6538c1880e301bc03887b117a501c6264924f0eea1de45d8406f819630a2027c6f7030e0ada01ac035072607e447940358726021403688f30f1e083c17581790d4601bc176809901da00d405686e100e100d602e809f05da04b404282eb02f21a8c26480a111e61e3c37b839b229628e408185e1015202743d7804f048e1b6c077807d190e198420a913b006a08b43b882ff014a07dc5d686130226270c19140a5812e111c15383cf1cce151c7a98a91151e030c545407d8dee18e403e864d014a0ada077c3dd07ca192c28740ed94aa23ca037c393010a0bac0bc86a300da1324479878f00ba46d4049806f07de0e6c34385e10aee02b427186e11cba396c12340eb8eda18ec3cd84730ad200d2074c6f70c7a08dc330406396f224e40318fad075626ea031c16300c63842059c7950c9602ca067c3e10b2d017602e8795072623cc8fb87a5240a3a04049869f0d62027c1758179010a0fbc06780db8c5202b2067c49500b9033674088f2809f0c4c02740cb97ca0d445d740c3822a42d440e87d6816b13cc114813080bb0174057c39311e5017e351805e812b493c226853880bb0e4c3c78e81229628e42b1869f00da0bac05786e302f201748da82ed00e30e6c04a405d872628e40bc86b1015e) (q (ReplayFast.packedGroup 6 0xbc03c400d80160d14031800d002748645d5400d80160d140318ba923ee2e948a585931746139c01685630f0e04ec1f7853b1182231445a88e902a6257c5948ba10b9e178c5d680dd093a00aa005c00b00c6001490c8bc28017018400b80630016481400d8019070606843bc805d000a004c5d9803b1782452c8da87b103e2161c3598bbd0056017c0208465001a2f12009c6330eba005c031800b240a006c00c8383021e06843bc805d000a2ecc5e08bc5229646d40f885870d662ef40158465034a00365dc8013177d002e00d801900c6199400b805d0d3e0014030800d23ee452c2b18bb300762eec5de82e900160fbc0a984e7045a22e44598893117e11a429d863302ba2f141b08436801b018c00b914b0b2e0174030800d003600641c181a10ef200145e081f100461acc5d987b10cca00ac23281031771006e5bd8016803300641c680148033018c332805d000a00648fb801513322cac90f82050b9e019416680810d0e1eec01687470ca6015c71880550065006603180170ef2017434f80050f12452c2b1801513322cac5d98bc10f620dd400c91311772006c0158c650171006e1cb82f30de6036200cc01706ea1ec4031805d000a00dc14b8bb90dca452c2b187890ef21a7c359802d048e00aa00bc00517310056002891c80171e0c3c38bc2800f161c01f400380620b9a000c0050002000c0038a39022e005c0008059000e000c3c4920500a628e2000c007000600048a5801f0f12459400a800b003601b4960400b800e00548b2802d1d7e002a00ac003000e005c6128001002a007c17e802d22961e248b280a723ee334c51c921900ee006407d8049092a002c26781210ca6011c035400b802e000c3c4801901f6001c8fb921900ee00048a580a7184a00546699205003e0e1402d814900150066001800723ee1e2490c80770002452c0538017184a00546698a39003e192c31c800b80d6002c30d8c6e802f0cb400180070002452c3c491a3014e47dc669921112da0022003c00314721ac400340158032000a003c003000a28e434f8043004e158c00f8001003a005c14b82b90b2e062c00a86570ca630ac1b8869907d24594193832d0f760efc810810b037e17640108d1b056e0b7440186fb005a013400380e08043013401680070052183a00ac001000a005c01382b90b2e007c14b84e30d1e00741288f1d0042005401640218792008471d80350dd2061c18480bc802b0bf404380f3002a00e4026806705be2e0200bc005000200740218027003e009400b4035803e000c7af82e500f900963b7868f0612083c2b1804d001200b40f784c912da0c9401a8f1d030e19840b680bf0bba1bd42718e4925bd005e0018a39000200141288027003e1e2472982fd008a165c03b804f22ca0cac0128c250a3e138c00b802c809f007c00187890cae08e4120864d0ee613d427b83b7043e05246ac807c808b000400f8e53000a00740018a390d3e010c01385630f12163c01087db009e0cac6128044809f193405588471aa50116107804d001200b40f7896d0992042c309802991b6237c45a87d900a244540144019947200648df91648087010c0008bde8087010c0028bc080870d240044027a296000a011cb2b17662eec1c78bbe8043000c3c482e5113d007e2d68002803b000c8a5801d2592468a00bc00522960074107806a8027060c067817a801f13a41f883d50af21764284824f0f8900362c38581180d0026004801315150026006800900022a441bf837d001d004e006800907060e04007ca7b1d7e2a22006c063001a2a6400480690056004c54a800f153e00b426283ef0d46187c9028a96801f004c54a8009003e2a6c3d78789001a2a64034802b0d621ea40074013892a0022007ca97004e00b2006c00913b2018c54b8777001201a4015800d0dc21b6c54a874915410036004802d00d200ac4a3800d098a013c54a400d801231ac34f80690056007c9398a9b0df61ebc71c4009953a018c0048a97001e158c01180450d3e1e8c016801714f600840068a950dc20f5400980b8801b018c0078009008a165c00b8a7b0042008c54e802d09921e8c358869f0ac62a5c3bb894700861b6c3718aa1151218e464380e70176022c54d8979216a22d446d800d07ea15c2021c725048e00c43d78a9a80430e0c1bf8042802f008c54e8063008a00b426486b1153e003c00485970d3e158c54b80171542107c37e8633121a0e2447084390c1e17645718a9b13d60a5c54a401780460084022800f001200b434f8563152e18e437485e3152a0f544978a9b2116005c45c40458012119c03140238012018c037802a801f018c00788f50055003e00782970046018a007c063001e008e4108725153a04640048a9700462a642b28063153e1a1c01684e307de43d2007c0231532018c4108a9f005a002454b8a9d00be2a8431c84c90aca29e42ec85db001e2a6a021c0751521008e436806280431b843718a9522622a22004c063128e010c0048a99004201ca004c58f10420022010c0632432018c021824b05721e240168a9d09922a2c3bc8a89070201ec0be8a9b016a14b43928023128e2a7c03b83ef00be2a840108187152a138c1e88e5d0129010e0318789004600b454e8a7b00fe163c54c807300f6010c0008a9103de083c90c8a9f00ee0fbc7208e4306c5) (ReplayFast.packedGroup 3 0x4004800d0c0e002c1a280632296001401680690056000c2cb8ba503f648643748bab00be2eb2001c02d001a01a4015800500160d1403180150f1a46d43d28ba30d3e486414b8ba10006003c5d3400580c616b4002802d00160d145948995001a018c01584c9000e237c3ec921917561a8c01e8bad00261b843718ba116fe1744158801117462e9c1c78b9a8027003400a86070e6e0b740af4005805a002c1a28b29001a018c0028bad00d200ac00388df0fb2012c009400580160d1459484bf16fe16d437f802d00160d1400a800d000a00ac26480070dc6236c46f886f0fb201c45d586a30e5e1bec1c68b9b195e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33137 : (runProg 6 (evenMask 217) (s33137,get4 s33137 0) p33137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h72 h76 h84 h94 h95 h100 h114 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33137 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z7281,(R u1 Z4 1)⟩,⟨Z788,Z4332,Z788,Z788⟩,⟨Z1808,(R (R Z5145 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u127 Z2443 127),Z5759,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),Z3635,Z7606,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨Z1073,(R Z4737 u76 76),Z1073,Z1073⟩,⟨Z1968,Z5265,Z1968,Z1968⟩,⟨Z2646,Z6742,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z427 65),Z3825,Z7836,(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z4856 u76 76),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5388,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2847 u63 63),Z6885,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z621,Z4084,Z621,Z621⟩,⟨(R u62 Z1518 62),(R (R Z5058 u20 20) u84 84),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2257,Z5605,Z2257,Z2257⟩,⟨(R u57 Z3022 57),Z7038,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3458,Z7327,(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4432,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1829,(R (R Z5184 u20 20) u84 84),Z1829,Z1829⟩,⟨Z2493,Z5848,Z2493,Z2493⟩⟩,⟨⟨Z272,Z3672,Z7661,Z272⟩,⟨Z1102,(R (R (R Z4764 u20 20) u76 76) u84 84),Z1102,Z1102⟩,⟨(R u7 Z1995 7),Z5310,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2671,Z6775,Z2671,Z2671⟩⟩,⟨⟨Z483,Z3861,Z483,Z483⟩,⟨(R u28 Z1302 28),(R Z4898 u76 76),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2180,Z5433,Z2180,Z2180⟩,⟨(R u127 Z2868 127),Z6903,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z652,(R (R (R Z4142 u20 20) u84 84) u100 100),Z652,Z652⟩,⟨(R u127 (R u95 Z1597 95) 127),(R (R Z5077 u20 20) u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2295,Z5630,Z2295,Z2295⟩,⟨(R Z3092 u64 64),Z7089,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3505,Z7437,(R u1 Z40 1)⟩,⟨(R u114 Z910 114),Z4516,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1897,Z5206,Z1897,Z1897⟩,⟨(R u121 Z2547 121),Z6321,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3718,Z7683,(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R Z4788 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,Z5344,Z2036,Z2036⟩,⟨Z2743,Z6813,Z2743,Z2743⟩⟩,⟨⟨Z517,(R Z3974 u76 76),Z517,Z517⟩,⟨(R Z1391 u92 92),Z4933,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2220,Z5461,Z2220,Z2220⟩,⟨Z2911,Z6939,Z2911,Z2911⟩⟩,⟨⟨(R Z699 u94 94),Z4192,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1694 65),(R (R Z5095 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),(R Z5668 u100 100),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u127 (R u95 Z3256 95) 127),Z7182,(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3569,Z7495,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,Z4596,Z1023,Z1023⟩,⟨Z1931,Z5239,Z1931,Z1931⟩,⟨(R (R u114 Z2611 114) u122 122),Z6675,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z3762,Z7798,(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),(R Z4828 u76 76),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5365,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u62 Z2786 62),Z6863,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4018 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1455,Z4986,Z1455,Z1455⟩,⟨Z2241,Z5517,Z2241,Z2241⟩,⟨(R u57 Z2945 57),Z6988,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4264,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1755 114),(R (R Z5122 u20 20) u84 84),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2408,Z5709,Z2408,Z2408⟩,⟨Z3353,Z7223,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,Z7285,(R u1 Z12 1)⟩,⟨(R (R Z806 u72 72) u76 76),Z4354,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,⟨(R Z1816 u100 100),(R (R Z5153 u20 20) u84 84),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2459,Z5772,Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3645,Z7613,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R (R (R Z4751 u20 20) u76 76) u84 84),Z1077,Z1077⟩,⟨Z1973,Z5273,Z1973,Z1973⟩,⟨Z2652,Z6749,Z2652,Z2652⟩⟩,⟨⟨Z436,Z3829,Z7848,Z436⟩,⟨(R u121 Z1268 121),(R Z4861 u76 76),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2157 u46 46),Z5394,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2851 u63 63),Z6889,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z626,Z4106,Z626,Z626⟩,⟨(R u95 Z1581 95),(R (R Z5062 u20 20) u84 84),(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2261,Z5610,Z2261,Z2261⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7049,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3472,Z7371,(R u65 Z28 65)⟩,⟨(R u65 Z856 65),Z4464,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1833,(R (R Z5190 u20 20) u84 84),Z1833,Z1833⟩,⟨(R Z2503 u128 128),Z6029,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z294 u72 72),Z3679,Z7667,(R Z294 u72 72)⟩,⟨Z1114,(R Z4770 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z5317,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2689 u20 20) u50 50),Z6788,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R Z487 u76 76),Z3868,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z4905 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5439,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z2885,Z6911,Z2885,Z2885⟩⟩,⟨⟨Z657,(R (R Z4154 u20 20) u84 84),Z657,Z657⟩,⟨Z1620,(R (R Z5081 u20 20) u84 84),Z1620,Z1620⟩,⟨(R Z2318 u46 46),Z5643,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3121 u92 92) u122 122),Z7146,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3521,Z7463,(R u1 Z44 1)⟩,⟨(R Z938 u20 20),Z4540,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1905,Z5214,Z1905,Z1905⟩,⟨(R u114 Z2587 114),Z6329,(R u114 Z2587 114),(R u114 Z2587 114)⟩⟩,⟨⟨(R u71 Z326 71),Z3733,Z7712,(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z4792 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,Z5349,Z2047,Z2047⟩,⟨Z2757,Z6824,Z2757,Z2757⟩⟩,⟨⟨(R Z540 u76 76),(R Z3982 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u28 Z1400 28),Z4942,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2225,Z5470,Z2225,Z2225⟩,⟨Z2920,Z6953,Z2920,Z2920⟩⟩,⟨⟨(R Z704 u94 94),Z4204,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5100 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2384 126),(R Z5676 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,Z7194,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3585,Z7516,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1038,Z4636,Z1038,Z1038⟩,⟨(R Z1949 u46 46),Z5244,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2620,Z6716,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z343 7),Z3789,Z7806,(R u7 Z343 7)⟩,⟨(R Z1207 u20 20),(R Z4834 u76 76),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2089 57),Z5371,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6868,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4030 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1472,(R Z4998 u100 100),Z1472,Z1472⟩,⟨Z2245,(R Z5530 u100 100),Z2245,Z2245⟩,⟨(R u121 Z2956 121),Z7016,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4284,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R (R (R Z5127 u20 20) u84 84) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2429,Z5722,Z2429,Z2429⟩,⟨Z3372,Z7234,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3430,Z7294,(R u1 Z16 1)⟩,⟨Z811,(R Z4376 u100 100),Z811,Z811⟩,⟨Z1821,(R (R Z5162 u20 20) u84 84),Z1821,Z1821⟩,⟨(R (R Z2477 u46 46) u64 64),Z5786,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3653,Z7621,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R (R (R Z4755 u20 20) u76 76) u84 84),Z1082,Z1082⟩,⟨Z1977,Z5287,Z1977,Z1977⟩,⟨Z2659,Z6758,Z2659,Z2659⟩⟩,⟨⟨Z453,Z3835,Z453,Z453⟩,⟨(R u121 Z1276 121),(R Z4869 u76 76),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2163,Z5400,Z2163,Z2163⟩,⟨(R u127 Z2856 127),Z6895,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z635,(R (R Z4124 u20 20) u84 84),Z635,Z635⟩,⟨(R u95 Z1585 95),(R (R Z5068 u20 20) u84 84),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2274,Z5615,Z2274,Z2274⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7061,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3491,Z7385,(R u65 Z32 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z4478 u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1837,(R Z5196 u100 100),Z1837,Z1837⟩,⟨Z2507,Z6079,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z302 7),Z3696,Z7674,(R u7 Z302 7)⟩,⟨(R Z1123 u94 94),(R Z4775 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),Z5322,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u114 Z2694 114),Z6795,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z491,Z3876,Z491,Z491⟩,⟨(R u28 Z1343 28),(R (R (R Z4909 u20 20) u84 84) u100 100),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2198,(R Z5447 u100 100),Z2198,Z2198⟩,⟨(R Z2900 u64 64),Z6919,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z4170 u20 20) u84 84),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5086 u20 20) u84 84),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2326,Z5650,Z2326,Z2326⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7159,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3527,Z7474,(R u65 Z65 65)⟩,⟨Z943,Z4558,Z943,Z943⟩,⟨Z1919,Z5222,Z1919,Z1919⟩,⟨(R u114 Z2596 114),Z6429,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z330 71),Z3750,Z7720,(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z4800 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,(R Z5354 u100 100),Z2055,Z2055⟩,⟨(R Z2767 u125 125),Z6832,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z545,(R Z3996 u76 76),Z545,Z545⟩,⟨(R u28 Z1407 28),Z4950,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2232,Z5485,Z2232,Z2232⟩,⟨(R Z2928 u128 128),Z6965,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z714 7),Z4220,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R (R Z5112 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u126 Z2391 126),(R Z5684 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3322,Z7198,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3593,Z7546,(R Z162 u20 20)⟩,⟨Z1049,Z4656,Z1049,Z1049⟩,⟨Z1955,(R Z5250 u100 100),Z1955,Z1955⟩,⟨Z2633,Z6723,Z2633,Z2633⟩⟩,⟨⟨(R u1 Z392 1),Z3803,Z7817,(R u1 Z392 1)⟩,⟨Z1217,(R (R Z4840 u76 76) u100 100),Z1217,Z1217⟩,⟨(R u121 Z2112 121),Z5377,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z2812 126),Z6872,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4052 u20 20) u84 84),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5019,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2249,(R Z5589 u100 100),Z2249,Z2249⟩,⟨(R u121 Z2963 121),Z7024,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z771,Z4306,Z771,Z771⟩,⟨Z1782,(R (R (R Z5134 u20 20) u84 84) u100 100),Z1782,Z1782⟩,⟨(R u127 Z2433 127),Z5736,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3378,Z7267,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,Z7303,(R u65 Z20 65)⟩,⟨(R u65 Z840 65),Z4396,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1825,(R (R Z5170 u20 20) u84 84),Z1825,Z1825⟩,⟨Z2484,Z5821,Z2484,Z2484⟩⟩,⟨⟨Z264,Z3665,Z7626,Z264⟩,⟨Z1088,(R (R (R Z4759 u20 20) u76 76) u84 84),Z1088,Z1088⟩,⟨(R u7 Z1987 7),Z5295,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2663,Z6762,Z2663,Z2663⟩⟩,⟨⟨Z462,Z3854,Z462,Z462⟩,⟨Z1282,(R Z4881 u76 76),Z1282,Z1282⟩,⟨Z2171,Z5413,Z2171,Z2171⟩,⟨Z2863,Z6899,Z2863,Z2863⟩⟩,⟨⟨Z647,(R (R Z4132 u20 20) u84 84),Z647,Z647⟩,⟨(R u95 Z1591 95),(R (R Z5073 u20 20) u84 84),(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R Z2291 u76 76),Z5623,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u121 Z3059 121),Z7075,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7393,(R u1 Z36 1)⟩,⟨(R u114 Z899 114),(R Z4486 u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1871,Z5200,Z1871,Z1871⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6245,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3712,Z7678,(R u7 Z309 7)⟩,⟨(R Z1128 u94 94),(R Z4784 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5340 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2729,Z6801,Z2729,Z2729⟩⟩,⟨⟨Z500,Z3881,Z500,Z500⟩,⟨(R u95 Z1379 95),Z4923,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2212,Z5456,Z2212,Z2212⟩,⟨Z2905,Z6928,Z2905,Z2905⟩⟩,⟨⟨Z689,(R (R Z4178 u20 20) u84 84),Z689,Z689⟩,⟨(R u1 Z1672 1),(R (R Z5091 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2342 u125 125),(R Z5661 u100 100),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3207 126),Z7167,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3546,Z7478,(R u65 Z69 65)⟩,⟨(R Z966 u84 84),Z4576,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z5235 u100 100),Z1923,Z1923⟩,⟨(R u114 Z2605 114),Z6515,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u7 Z335 7),Z3758,Z7726,(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z4814 u76 76) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,(R Z5360 u100 100),Z2070,Z2070⟩,⟨Z2772,Z6857,Z2772,Z2772⟩⟩,⟨⟨Z551,(R Z4008 u76 76),Z551,Z551⟩,⟨(R u28 (R Z1416 u20 20) 28),Z4966,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2237,Z5503,Z2237,Z2237⟩,⟨(R u57 Z2938 57),Z6977,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4244,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1737 u50 50),(R (R Z5117 u20 20) u84 84),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨Z2401,(R Z5699 u100 100),Z2401,Z2401⟩,⟨Z3335,Z7204,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3615,Z7573,(R Z166 u20 20)⟩,⟨Z1058,Z4724,Z1058,Z1058⟩,⟨Z1962,Z5258,Z1962,Z1962⟩,⟨Z2642,Z6727,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z418 65),Z3818,Z7826,(R u65 Z418 65)⟩,⟨(R Z1232 u72 72),(R (R Z4845 u76 76) u100 100),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R u121 Z2121 121),Z5382,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z2818 126),Z6878,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,⟨(R u62 Z1510 62),Z5051,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2253,(R Z5596 u100 100),Z2253,Z2253⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7029,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z779,(R Z4322 u100 100),Z779,Z779⟩,⟨Z1790,(R (R Z5139 u20 20) u84 84),Z1790,Z1790⟩,⟨Z2438,Z5750,Z2438,Z2438⟩,⟨Z3386,Z7274,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3415,Z7282,(R u1 Z5 1)⟩,⟨Z794,Z4336,Z794,Z794⟩,⟨(R Z1813 u100 100),(R (R Z5146 u20 20) u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2444 127),Z5766,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z194,Z3641,Z7607,Z194⟩,⟨Z1074,(R Z4738 u76 76),Z1074,Z1074⟩,⟨Z1969,Z5266,Z1969,Z1969⟩,⟨Z2647,Z6743,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z428 65),Z3826,Z7838,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z4857 u76 76),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2131,Z5390,Z2131,Z2131⟩,⟨Z2848,Z6886,Z2848,Z2848⟩⟩,⟨⟨Z623,Z4088,Z623,Z623⟩,⟨(R u62 Z1519 62),(R (R Z5059 u20 20) u84 84),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2258,Z5606,Z2258,Z2258⟩,⟨(R u57 Z3032 57),Z7041,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3469,Z7329,(R u65 Z25 65)⟩,⟨(R u65 Z851 65),Z4440,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1830,(R (R Z5185 u20 20) u84 84),Z1830,Z1830⟩,⟨Z2495,Z5850,Z2495,Z2495⟩⟩,⟨⟨Z290,Z3674,Z7662,Z290⟩,⟨Z1103,(R (R (R Z4765 u20 20) u76 76) u84 84),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5314,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2672,Z6785,Z2672,Z2672⟩⟩,⟨⟨Z484,Z3862,Z484,Z484⟩,⟨Z1313,(R Z4899 u76 76),Z1313,Z1313⟩,⟨(R Z2183 u122 122),Z5434,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2874,Z6905,Z2874,Z2874⟩⟩,⟨⟨Z653,(R (R (R Z4144 u20 20) u84 84) u100 100),Z653,Z653⟩,⟨(R u127 (R u95 Z1598 95) 127),(R (R Z5078 u20 20) u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2308,Z5634,Z2308,Z2308⟩,⟨Z3105,Z7101,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3506,Z7438,(R u1 Z41 1)⟩,⟨(R Z911 u84 84),Z4520,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1898,Z5209,Z1898,Z1898⟩,⟨(R u121 Z2548 121),Z6323,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3719,Z7705,(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R Z4789 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z5345,Z2041,Z2041⟩,⟨Z2744,Z6814,Z2744,Z2744⟩⟩,⟨⟨Z518,(R Z3976 u76 76),Z518,Z518⟩,⟨(R u28 Z1395 28),Z4937,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2222,Z5462,Z2222,Z2222⟩,⟨Z2914,Z6940,Z2914,Z2914⟩⟩,⟨⟨(R Z701 u94 94),Z4194,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5097 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2377 126),(R Z5669 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7183,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3570,Z7506,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1025,Z4608,Z1025,Z1025⟩,⟨Z1937,Z5240,Z1937,Z1937⟩,⟨(R (R u114 Z2612 114) u122 122),Z6695,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z3763,Z7799,(R u7 Z340 7)⟩,⟨(R Z1204 u20 20),(R Z4829 u76 76),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2082 u72 72) u100 100),Z5366,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u62 Z2787 62),Z6864,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z557,(R Z4020 u76 76),Z557,Z557⟩,⟨Z1464,Z4987,Z1464,Z1464⟩,⟨Z2242,(R Z5522 u100 100),Z2242,Z2242⟩,⟨(R u57 Z2946 57),Z7010,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4268 u100 100),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1756,(R (R Z5123 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2412,Z5710,Z2412,Z2412⟩,⟨Z3355,Z7227,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,Z7286,(R u1 Z13 1)⟩,⟨(R Z808 u72 72),Z4356,(R Z808 u72 72),(R Z808 u72 72)⟩,⟨Z1817,(R (R Z5154 u20 20) u84 84),Z1817,Z1817⟩,⟨Z2463,Z5781,Z2463,Z2463⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3647,Z7618,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1078,(R (R (R Z4752 u20 20) u76 76) u84 84),Z1078,Z1078⟩,⟨Z1974,Z5275,Z1974,Z1974⟩,⟨Z2655,Z6752,Z2655,Z2655⟩⟩,⟨⟨Z440,Z3830,Z7851,Z440⟩,⟨(R u121 Z1270 121),(R Z4864 u76 76),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2159 u46 46),Z5395,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2852,Z6890,Z2852,Z2852⟩⟩,⟨⟨Z629,Z4108,Z629,Z629⟩,⟨(R u95 Z1582 95),(R (R Z5063 u20 20) u84 84),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2262,Z5612,Z2262,Z2262⟩,⟨(R u121 Z3046 121),Z7053,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3473,Z7377,(R u65 Z29 65)⟩,⟨Z859,(R Z4472 u100 100),Z859,Z859⟩,⟨Z1834,Z5193,Z1834,Z1834⟩,⟨(R Z2504 u128 128),Z6031,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z295 u72 72),Z3689,Z7668,(R Z295 u72 72)⟩,⟨Z1115,(R Z4771 u76 76),Z1115,Z1115⟩,⟨(R u71 Z2012 71),Z5318,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2690 u20 20) u50 50),Z6789,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩⟩,⟨⟨(R Z488 u76 76),Z3873,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z4906 u20 20) u84 84),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R Z2188 u122 122),Z5440,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2888,Z6912,Z2888,Z2888⟩⟩,⟨⟨Z658,(R (R Z4160 u20 20) u84 84),Z658,Z658⟩,⟨(R u28 Z1623 28),(R (R Z5083 u20 20) u84 84),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2319 u46 46),Z5645,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7147,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3522,Z7466,(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z4548,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,Z5215,Z1908,Z1908⟩,⟨(R u114 Z2589 114),Z6383,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨(R u71 Z327 71),Z3735,Z7713,(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z4795 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5350,Z2052,Z2052⟩,⟨Z2761,Z6825,Z2761,Z2761⟩⟩,⟨⟨(R Z541 u76 76),(R Z3984 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1401 28),Z4945,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2226,Z5471,Z2226,Z2226⟩,⟨Z2923,Z6954,Z2923,Z2923⟩⟩,⟨⟨Z705,(R Z4208 u100 100),Z705,Z705⟩,⟨(R u65 Z1703 65),(R (R Z5102 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2386 126),(R Z5677 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3319,Z7195,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3586,Z7517,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z4638,Z1044,Z1044⟩,⟨Z1951,Z5245,Z1951,Z1951⟩,⟨Z2623,Z6717,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z344 7),Z3795,Z7808,(R u7 Z344 7)⟩,⟨(R Z1208 u20 20),(R Z4835 u76 76),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2091 57),Z5373,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2806 126),Z6869,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4036 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u95 Z1484 95),Z5008,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2246,Z5547,Z2246,Z2246⟩,⟨(R u121 Z2957 121),Z7017,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4286,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1765,(R (R (R Z5128 u20 20) u84 84) u100 100),Z1765,Z1765⟩,⟨(R u127 Z2430 127),Z5728,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3373,Z7242,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,Z7295,(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4380,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R (R Z5163 u20 20) u84 84),Z1822,Z1822⟩,⟨(R (R Z2480 u46 46) u64 64),Z5800,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3656,Z7622,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1083,(R (R (R (R Z4756 u20 20) u76 76) u84 84) u100 100),Z1083,Z1083⟩,⟨(R u7 Z1981 7),Z5288,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2660,Z6759,Z2660,Z2660⟩⟩,⟨⟨Z456,Z3837,Z456,Z456⟩,⟨(R u121 Z1277 121),(R Z4872 u76 76),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2164,Z5401,Z2164,Z2164⟩,⟨(R u127 Z2859 127),Z6896,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z641,(R (R Z4126 u20 20) u84 84),Z641,Z641⟩,⟨(R u127 (R u95 Z1586 95) 127),(R (R Z5069 u20 20) u84 84),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2280,Z5618,Z2280,Z2280⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7062,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3493,Z7386,(R u65 Z33 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R Z4480 u100 100),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1838,Z5197,Z1838,Z1838⟩,⟨(R u57 Z2518 57),Z6151,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3707,Z7675,(R u7 Z304 7)⟩,⟨(R Z1124 u94 94),(R Z4780 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5323,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u114 Z2703 114),Z6798,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R Z492 u76 76),Z3877,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u28 Z1349 28),(R (R Z4914 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2200,(R Z5450 u100 100),Z2200,Z2200⟩,⟨(R Z2902 u64 64),Z6920,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z4171 u20 20) u84 84),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1659,(R (R Z5088 u20 20) u84 84),Z1659,Z1659⟩,⟨Z2330,(R Z5655 u100 100),Z2330,Z2330⟩,⟨(R u62 Z3183 62),Z7160,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3531,Z7475,(R u65 Z66 65)⟩,⟨Z954,Z4560,Z954,Z954⟩,⟨Z1920,(R Z5223 u100 100),Z1920,Z1920⟩,⟨(R u114 Z2598 114),Z6469,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z331 71),Z3754,Z7722,(R u71 Z331 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4802 u76 76),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2058,(R Z5355 u100 100),Z2058,Z2058⟩,⟨(R Z2769 u125 125),Z6833,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z547,(R Z4000 u76 76),Z547,Z547⟩,⟨(R u28 Z1410 28),Z4953,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2233,Z5486,Z2233,Z2233⟩,⟨(R Z2929 u128 128),Z6966,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4224,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,(R (R Z5113 u20 20) u84 84),Z1717,Z1717⟩,⟨(R u126 Z2393 126),(R Z5688 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3325,Z7199,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z163,Z3595,Z7552,Z163⟩,⟨Z1051,Z4660,Z1051,Z1051⟩,⟨Z1956,(R Z5254 u100 100),Z1956,Z1956⟩,⟨Z2634,Z6724,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z398 1),Z3805,Z7818,(R u1 Z398 1)⟩,⟨Z1223,(R (R Z4841 u76 76) u100 100),Z1223,Z1223⟩,⟨(R u121 Z2115 121),Z5378,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z2813 126),Z6873,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,⟨(R u62 Z1504 62),Z5025,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2250,(R Z5591 u100 100),Z2250,Z2250⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7025,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z774,Z4308,Z774,Z774⟩,⟨Z1787,(R (R (R Z5135 u20 20) u84 84) u100 100),Z1787,Z1787⟩,⟨Z2434,Z5744,Z2434,Z2434⟩,⟨Z3382,Z7268,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,Z7304,(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4408,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1826,(R (R Z5174 u20 20) u84 84),Z1826,Z1826⟩,⟨Z2485,Z5832,Z2485,Z2485⟩⟩,⟨⟨Z267,Z3668,Z7637,Z267⟩,⟨Z1090,(R (R (R Z4760 u20 20) u76 76) u84 84),Z1090,Z1090⟩,⟨(R u7 Z1990 7),Z5296,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2664,Z6764,Z2664,Z2664⟩⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,⟨Z1288,(R Z4885 u76 76),Z1288,Z1288⟩,⟨Z2173,Z5415,Z2173,Z2173⟩,⟨Z2864,Z6900,Z2864,Z2864⟩⟩,⟨⟨Z649,(R (R Z4136 u20 20) u84 84),Z649,Z649⟩,⟨(R u127 (R u95 Z1592 95) 127),(R (R Z5074 u20 20) u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5625,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u121 Z3060 121),Z7076,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7405,(R u1 Z37 1)⟩,⟨Z907,(R Z4488 u100 100),Z907,Z907⟩,⟨Z1879,Z5201,Z1879,Z1879⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6269,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z312 7),Z3713,Z7680,(R u7 Z312 7)⟩,⟨Z1129,(R Z4785 u76 76),Z1129,Z1129⟩,⟨Z2024,Z5341,Z2024,Z2024⟩,⟨Z2735,Z6810,Z2735,Z2735⟩⟩,⟨⟨Z503,Z3914,Z503,Z503⟩,⟨(R u95 Z1384 95),Z4924,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2213,Z5457,Z2213,Z2213⟩,⟨Z2907,Z6932,Z2907,Z2907⟩⟩,⟨⟨Z691,(R (R Z4180 u20 20) u84 84),Z691,Z691⟩,⟨(R u1 Z1675 1),(R (R Z5092 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2344 u125 125),(R Z5663 u100 100),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7168,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3547,Z7482,(R u65 Z70 65)⟩,⟨(R Z967 u84 84),Z4590,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1924,Z5236,Z1924,Z1924⟩,⟨(R (R u114 Z2607 114) u122 122),Z6633,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z3759,Z7728,(R u7 Z336 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z4822 u76 76),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R Z2078 u72 72) u100 100),(R Z5361 u100 100),(R (R Z2078 u72 72) u100 100),(R (R Z2078 u72 72) u100 100)⟩,⟨(R u62 Z2774 62),Z6858,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4010 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1417 28),Z4975,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2238,Z5504,Z2238,Z2238⟩,⟨(R u57 Z2939 57),Z6978,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4248,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1743,(R (R Z5118 u20 20) u84 84),Z1743,Z1743⟩,⟨Z2402,(R Z5702 u100 100),Z2402,Z2402⟩,⟨Z3337,Z7209,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3619,Z7582,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1062,(R (R (R Z4733 u20 20) u76 76) u84 84),Z1062,Z1062⟩,⟨Z1963,Z5260,Z1963,Z1963⟩,⟨Z2643,Z6731,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z421 65),Z3821,Z7828,(R u65 Z421 65)⟩,⟨(R (R Z1233 u72 72) u84 84),(R (R Z4846 u76 76) u100 100),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u121 Z2123 121),Z5383,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2825,Z6879,Z2825,Z2825⟩⟩,⟨⟨Z611,Z4072,Z611,Z611⟩,⟨(R u62 Z1513 62),Z5052,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2254,Z5598,Z2254,Z2254⟩,⟨Z3018,Z7030,Z3018,Z3018⟩⟩,⟨⟨Z780,(R Z4324 u100 100),Z780,Z780⟩,⟨Z1791,(R (R Z5141 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u127 Z2439 127),Z5754,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3388,Z7278,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3418,Z7283,(R u1 Z6 1)⟩,⟨Z800,Z4340,Z800,Z800⟩,⟨(R Z1814 u100 100),(R (R Z5148 u20 20) u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2449,Z5770,Z2449,Z2449⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3642,Z7608,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z4747 u76 76),Z1075,Z1075⟩,⟨Z1971,Z5269,Z1971,Z1971⟩,⟨Z2649,Z6744,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z430 65),Z3827,Z7844,(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),(R Z4859 u76 76),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5392,Z2136,Z2136⟩,⟨(R Z2849 u63 63),Z6887,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z624,Z4092,Z624,Z624⟩,⟨(R u62 Z1520 62),(R (R Z5060 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2259,Z5608,Z2259,Z2259⟩,⟨(R u57 Z3033 57),Z7047,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3470,Z7337,(R u65 Z26 65)⟩,⟨(R u65 Z853 65),Z4456,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1831,(R (R Z5187 u20 20) u84 84),Z1831,Z1831⟩,⟨Z2498,Z5864,Z2498,Z2498⟩⟩,⟨⟨Z292,Z3675,Z7663,Z292⟩,⟨Z1106,(R (R (R Z4766 u20 20) u76 76) u84 84),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z5315 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2674,Z6786,Z2674,Z2674⟩⟩,⟨⟨Z485,Z3863,Z485,Z485⟩,⟨Z1322,(R Z4901 u76 76),Z1322,Z1322⟩,⟨(R Z2185 u122 122),Z5435,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2878,Z6906,Z2878,Z2878⟩⟩,⟨⟨Z654,(R (R Z4148 u20 20) u84 84),Z654,Z654⟩,⟨(R u95 Z1600 95),(R (R Z5079 u20 20) u84 84),(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2310,Z5635,Z2310,Z2310⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7112,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3517,Z7461,(R u1 Z42 1)⟩,⟨Z917,Z4524,Z917,Z917⟩,⟨Z1899,(R Z5210 u100 100),Z1899,Z1899⟩,⟨(R u121 Z2550 121),Z6325,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3721,Z7706,(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),(R Z4790 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,Z5347,Z2042,Z2042⟩,⟨Z2746,Z6818,Z2746,Z2746⟩⟩,⟨⟨Z519,(R (R (R Z3978 u20 20) u76 76) u84 84),Z519,Z519⟩,⟨(R u28 Z1397 28),Z4938,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2223,Z5466,Z2223,Z2223⟩,⟨Z2916,Z6942,Z2916,Z2916⟩⟩,⟨⟨(R Z702 u94 94),Z4196,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5098 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2380 126),(R Z5670 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7185,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3581,Z7507,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1028,Z4610,Z1028,Z1028⟩,⟨(R Z1945 u46 46),Z5242,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2613,Z6713,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z3764,Z7801,(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),(R Z4830 u76 76),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2083,Z5369,Z2083,Z2083⟩,⟨(R u62 Z2792 62),Z6865,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4022 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1469 u31 31),Z4988,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2243,(R Z5524 u100 100),Z2243,Z2243⟩,⟨(R u57 Z2948 57),Z7011,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4272,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u114 Z1757 114),(R (R Z5124 u20 20) u84 84),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R Z2426 u63 63),Z5713,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3357,Z7232,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,Z7288,(R u1 Z14 1)⟩,⟨(R (R Z809 u72 72) u76 76),Z4364,(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,⟨Z1819,(R (R Z5155 u20 20) u84 84),Z1819,Z1819⟩,⟨Z2472,Z5783,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3649,Z7619,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,(R (R (R Z4753 u20 20) u76 76) u84 84),Z1079,Z1079⟩,⟨Z1975,Z5281,Z1975,Z1975⟩,⟨Z2657,Z6756,Z2657,Z2657⟩⟩,⟨⟨Z447,Z3831,Z447,Z447⟩,⟨(R u121 Z1271 121),(R Z4865 u76 76),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2161 u46 46),Z5398,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u127 Z2853 127),Z6893,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z631,Z4112,Z631,Z631⟩,⟨(R u127 (R u95 Z1583 95) 127),(R (R Z5065 u20 20) u84 84),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2269,Z5613,Z2269,Z2269⟩,⟨(R u121 Z3047 121),Z7055,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7383,(R u65 Z30 65)⟩,⟨Z864,(R Z4474 u100 100),Z864,Z864⟩,⟨Z1835,Z5194,Z1835,Z1835⟩,⟨(R Z2505 u128 128),Z6053,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z296 u72 72),Z3690,Z7669,(R Z296 u72 72)⟩,⟨Z1118,(R (R Z4772 u76 76) u100 100),Z1118,Z1118⟩,⟨(R u71 Z2013 71),Z5319,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2691 u20 20),Z6791,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R Z489 u76 76),Z3874,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z4907 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2189,Z5441,Z2189,Z2189⟩,⟨Z2897,Z6913,Z2897,Z2897⟩⟩,⟨⟨Z663,(R (R Z4162 u20 20) u84 84),Z663,Z663⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z5084 u20 20) u84 84),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2320 u46 46),Z5647,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7152,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3524,Z7468,(R u65 Z63 65)⟩,⟨(R Z941 u20 20),Z4554,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1911,Z5218,Z1911,Z1911⟩,⟨(R u114 Z2590 114),Z6425,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u71 Z328 71),Z3737,Z7718,(R u71 Z328 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4796 u76 76),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2053,(R Z5352 u100 100),Z2053,Z2053⟩,⟨Z2764,Z6827,Z2764,Z2764⟩⟩,⟨⟨(R Z543 u76 76),(R Z3988 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1404 28),Z4947,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2228,Z5479,Z2228,Z2228⟩,⟨(R Z2925 u128 128),Z6955,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),Z4212,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5103 u20 20) u84 84) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2388 126),(R Z5678 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3320,Z7196,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3589,Z7518,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z4640,Z1046,Z1046⟩,⟨Z1952,(R Z5248 u100 100),Z1952,Z1952⟩,⟨Z2629,Z6719,Z2629,Z2629⟩⟩,⟨⟨Z387,Z3799,Z7810,Z387⟩,⟨Z1210,(R (R Z4838 u76 76) u100 100),Z1210,Z1210⟩,⟨(R u57 Z2095 57),Z5374,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2807 126),Z6870,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z564,(R Z4040 u76 76),Z564,Z564⟩,⟨(R u95 Z1485 95),Z5010,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2247,Z5562,Z2247,Z2247⟩,⟨(R u121 Z2961 121),Z7022,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z758,Z4288,Z758,Z758⟩,⟨Z1771,(R (R (R Z5131 u20 20) u84 84) u100 100),Z1771,Z1771⟩,⟨Z2431,Z5729,Z2431,Z2431⟩,⟨Z3375,Z7265,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,Z7300,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4384,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1823,(R (R Z5165 u20 20) u84 84),Z1823,Z1823⟩,⟨Z2481,Z5812,Z2481,Z2481⟩⟩,⟨⟨Z247,Z3661,Z7623,Z247⟩,⟨Z1084,(R (R (R Z4757 u20 20) u76 76) u84 84),Z1084,Z1084⟩,⟨(R u7 Z1984 7),Z5290,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2661,Z6760,Z2661,Z2661⟩⟩,⟨⟨Z459,Z3840,Z459,Z459⟩,⟨(R u121 Z1279 121),(R Z4874 u76 76),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,Z5410,Z2166,Z2166⟩,⟨(R u127 Z2860 127),Z6897,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z644,(R (R Z4128 u20 20) u84 84),Z644,Z644⟩,⟨(R u127 (R u95 Z1588 95) 127),(R (R Z5070 u20 20) u84 84),(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨(R Z2289 u100 100),Z5621,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7064,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7387,(R u65 Z34 65)⟩,⟨Z895,(R Z4482 u100 100),Z895,Z895⟩,⟨Z1839,Z5198,Z1839,Z1839⟩,⟨(R u57 Z2521 57),Z6209,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3708,Z7676,(R u7 Z305 7)⟩,⟨(R Z1126 u94 94),(R Z4781 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),Z5324,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6799,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,⟨(R u28 Z1350 28),(R (R Z4917 u20 20) u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2207,(R Z5451 u100 100),Z2207,Z2207⟩,⟨(R Z2903 u64 64),Z6925,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z682,(R (R Z4172 u20 20) u84 84),Z682,Z682⟩,⟨(R u1 Z1663 1),(R (R Z5089 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2334,(R Z5658 u100 100),Z2334,Z2334⟩,⟨(R u62 Z3192 62),Z7162,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,Z7476,(R u65 Z67 65)⟩,⟨Z958,Z4562,Z958,Z958⟩,⟨Z1921,Z5224,Z1921,Z1921⟩,⟨(R u114 Z2599 114),Z6471,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z332 71),Z3756,Z7723,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z4809 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z5356 u100 100),Z2059,Z2059⟩,⟨(R Z2770 u125 125),Z6834,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z548,(R (R Z4002 u76 76) u100 100),Z548,Z548⟩,⟨(R u28 Z1413 28),Z4962,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2235,Z5490,Z2235,Z2235⟩,⟨(R Z2930 u128 128),Z6974,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z720 7),Z4228,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1723,(R (R (R Z5115 u20 20) u84 84) u100 100),Z1723,Z1723⟩,⟨(R u126 Z2394 126),(R Z5689 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3326,Z7200,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3596,Z7554,(R Z164 u20 20)⟩,⟨Z1054,Z4712,Z1054,Z1054⟩,⟨Z1959,(R Z5255 u100 100),Z1959,Z1959⟩,⟨Z2638,Z6725,Z2638,Z2638⟩⟩,⟨⟨(R u1 Z405 1),Z3806,Z7823,(R u1 Z405 1)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z4842 u76 76) u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u121 Z2117 121),Z5379,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6874,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z602,Z4060,Z602,Z602⟩,⟨(R u62 Z1507 62),Z5047,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2251,(R Z5594 u100 100),Z2251,Z2251⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7026,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z776,Z4314,Z776,Z776⟩,⟨Z1788,(R (R (R Z5136 u20 20) u84 84) u100 100),Z1788,Z1788⟩,⟨(R u127 Z2435 127),Z5747,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3384,Z7272,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,Z7314,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4416,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R (R Z5175 u20 20) u84 84),Z1827,Z1827⟩,⟨Z2487,Z5833,Z2487,Z2487⟩⟩,⟨⟨Z268,Z3670,Z7639,Z268⟩,⟨Z1092,(R (R (R Z4761 u20 20) u76 76) u84 84),Z1092,Z1092⟩,⟨(R u7 Z1992 7),Z5307,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2665,Z6767,Z2665,Z2665⟩⟩,⟨⟨Z473,Z3859,Z473,Z473⟩,⟨(R u28 Z1291 28),(R Z4886 u76 76),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2175,(R Z5431 u100 100),Z2175,Z2175⟩,⟨(R u127 Z2865 127),Z6901,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z650,(R (R Z4138 u20 20) u84 84),Z650,Z650⟩,⟨(R u127 (R u95 Z1594 95) 127),(R (R Z5075 u20 20) u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5628,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3071,Z7077,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7417,(R u1 Z38 1)⟩,⟨(R u114 Z908 114),(R Z4494 u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1894,Z5204,Z1894,Z1894⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6271,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3715,Z7681,(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z4786 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5342,Z2030,Z2030⟩,⟨Z2740,Z6811,Z2740,Z2740⟩⟩,⟨⟨Z514,(R Z3927 u100 100),Z514,Z514⟩,⟨(R u95 Z1385 95),(R Z4925 u100 100),(R u95 Z1385 95),(R u95 Z1385 95)⟩,⟨Z2217,Z5459,Z2217,Z2217⟩,⟨Z2908,Z6933,Z2908,Z2908⟩⟩,⟨⟨Z693,(R (R Z4182 u20 20) u84 84),Z693,Z693⟩,⟨(R u65 Z1689 65),(R (R Z5093 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u125 125),(R Z5664 u100 100),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u127 Z3254 127),Z7173,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3550,Z7484,(R u65 Z71 65)⟩,⟨(R Z968 u84 84),Z4592,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,Z5237,Z1925,Z1925⟩,⟨(R (R u114 Z2608 114) u122 122),Z6635,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3760,Z7729,(R u7 Z337 7)⟩,⟨Z1182,(R Z4824 u76 76),Z1182,Z1182⟩,⟨(R (R Z2079 u72 72) u100 100),Z5363,(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨(R u62 Z2780 62),Z6859,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4014 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 (R Z1420 u20 20) 28),Z4980,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2239,Z5506,Z2239,Z2239⟩,⟨(R u57 Z2942 57),Z6986,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4256,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u114 Z1744 114),(R (R Z5119 u20 20) u84 84),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2403,(R Z5703 u100 100),Z2403,Z2403⟩,⟨Z3351,Z7221,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3620,Z7583,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1070,(R Z4734 u76 76),Z1070,Z1070⟩,⟨Z1965,Z5261,Z1965,Z1965⟩,⟨Z2644,Z6732,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z422 65),Z3823,Z7833,(R u65 Z422 65)⟩,⟨(R (R Z1234 u72 72) u84 84),(R (R Z4847 u76 76) u100 100),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u121 Z2125 121),Z5386,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2826,Z6883,Z2826,Z2826⟩⟩,⟨⟨Z615,(R Z4076 u100 100),Z615,Z615⟩,⟨(R u62 Z1515 62),Z5054,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2255,Z5600,Z2255,Z2255⟩,⟨(R u57 Z3020 57),Z7032,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z783,Z4328,Z783,Z783⟩,⟨Z1803,(R (R Z5143 u20 20) u84 84),Z1803,Z1803⟩,⟨Z2440,Z5757,Z2440,Z2440⟩,⟨Z3390,Z7279,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3422,Z7284,(R u1 Z7 1)⟩,⟨(R (R Z805 u72 72) u76 76),Z4344,(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R Z1815 u100 100),(R (R Z5150 u20 20) u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2454,Z5771,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3644,Z7612,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,(R Z4749 u76 76),Z1076,Z1076⟩,⟨Z1972,Z5270,Z1972,Z1972⟩,⟨Z2651,Z6748,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z431 65),Z3828,Z7845,(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z4860 u76 76),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5393,Z2151,Z2151⟩,⟨(R Z2850 u63 63),Z6888,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z625,Z4096,Z625,Z625⟩,⟨(R u95 Z1580 95),(R (R (R Z5061 u20 20) u84 84) u100 100),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨Z2260,Z5609,Z2260,Z2260⟩,⟨(R u57 Z3034 57),Z7048,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3471,Z7347,(R u65 Z27 65)⟩,⟨(R u65 Z854 65),Z4458,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1832,(R (R Z5188 u20 20) u84 84),Z1832,Z1832⟩,⟨(R Z2501 u128 128),Z5869,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z293,Z3677,Z7665,Z293⟩,⟨Z1108,(R Z4769 u76 76),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z5316,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2683,Z6787,Z2683,Z2683⟩⟩,⟨⟨Z486,Z3866,Z486,Z486⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z4904 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z5436,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2884,Z6909,Z2884,Z2884⟩⟩,⟨⟨Z655,(R (R Z4152 u20 20) u84 84),Z655,Z655⟩,⟨Z1606,(R (R Z5080 u20 20) u84 84),Z1606,Z1606⟩,⟨(R Z2316 u46 46),Z5636,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7122,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3519,Z7462,(R u1 Z43 1)⟩,⟨Z935,Z4528,Z935,Z935⟩,⟨Z1903,Z5211,Z1903,Z1903⟩,⟨(R u121 Z2551 121),Z6327,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3722,Z7707,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z4791 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z5348,Z2044,Z2044⟩,⟨Z2748,Z6823,Z2748,Z2748⟩⟩,⟨⟨Z535,(R (R (R Z3980 u20 20) u76 76) u84 84),Z535,Z535⟩,⟨(R u28 Z1398 28),Z4939,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2224,Z5469,Z2224,Z2224⟩,⟨Z2917,Z6944,Z2917,Z2917⟩⟩,⟨⟨(R Z703 u94 94),Z4200,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5099 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2382 126),(R Z5673 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,Z7190,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3583,Z7508,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1032,Z4624,Z1032,Z1032⟩,⟨(R Z1948 u46 46),Z5243,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2619,Z6715,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z342 7),Z3784,Z7803,(R u7 Z342 7)⟩,⟨Z1206,(R Z4831 u76 76),Z1206,Z1206⟩,⟨(R u57 Z2086 57),Z5370,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2800 126),Z6867,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4024 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1470 u31 31),Z4989,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2244,(R Z5525 u100 100),Z2244,Z2244⟩,⟨(R u121 Z2955 121),Z7014,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),Z4280,(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u114 Z1758 114),(R (R Z5125 u20 20) u84 84),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2428,Z5715,Z2428,Z2428⟩,⟨Z3359,Z7233,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,Z7289,(R u1 Z15 1)⟩,⟨(R (R Z810 u72 72) u76 76),Z4372,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1820,(R (R Z5158 u20 20) u84 84),Z1820,Z1820⟩,⟨(R (R Z2475 u46 46) u64 64),Z5784,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3651,Z7620,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1080,(R (R (R Z4754 u20 20) u76 76) u84 84),Z1080,Z1080⟩,⟨Z1976,Z5283,Z1976,Z1976⟩,⟨Z2658,Z6757,Z2658,Z2658⟩⟩,⟨⟨Z452,Z3833,Z452,Z452⟩,⟨(R u121 Z1274 121),(R Z4866 u76 76),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2162 u46 46),Z5399,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2855,Z6894,Z2855,Z2855⟩⟩,⟨⟨Z632,Z4116,Z632,Z632⟩,⟨(R u95 Z1584 95),(R (R Z5066 u20 20) u84 84),(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2271,Z5614,Z2271,Z2271⟩,⟨(R u121 Z3048 121),Z7056,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7384,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R Z4476 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1836,Z5195,Z1836,Z1836⟩,⟨(R Z2506 u128 128),Z6077,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z298,Z3691,Z7673,Z298⟩,⟨Z1121,(R Z4773 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2016 71),Z5320,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u114 Z2693 114),Z6794,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R Z490 u76 76),Z3875,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1341,(R (R Z4908 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2196,(R Z5443 u100 100),Z2196,Z2196⟩,⟨(R Z2899 u64 64),Z6917,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z664,(R (R Z4164 u20 20) u84 84),Z664,Z664⟩,⟨(R u95 Z1640 95),(R (R Z5085 u20 20) u84 84),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2323,Z5648,Z2323,Z2323⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7158,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3525,Z7469,(R u65 Z64 65)⟩,⟨(R Z942 u20 20),Z4556,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,Z5220,Z1914,Z1914⟩,⟨(R u114 Z2593 114),Z6427,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u71 Z329 71),Z3739,Z7719,(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z4797 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,(R Z5353 u100 100),Z2054,Z2054⟩,⟨(R Z2766 u125 125),Z6831,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R Z544 u76 76),(R Z3992 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 Z1406 28),Z4949,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2230,Z5481,Z2230,Z2230⟩,⟨(R Z2926 u128 128),Z6963,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4216,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R (R Z5111 u20 20) u84 84),Z1706,Z1706⟩,⟨(R u126 Z2390 126),(R Z5682 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3321,Z7197,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3591,Z7539,Z159⟩,⟨Z1048,Z4644,Z1048,Z1048⟩,⟨Z1953,(R Z5249 u100 100),Z1953,Z1953⟩,⟨Z2632,Z6720,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z389 1),Z3801,Z7813,(R u1 Z389 1)⟩,⟨Z1212,(R (R Z4839 u76 76) u100 100),Z1212,Z1212⟩,⟨(R u57 Z2100 57),Z5375,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6871,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u28 Z565 28),(R Z4044 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u95 Z1487 95),Z5017,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2248,(R Z5588 u100 100),Z2248,Z2248⟩,⟨(R u121 Z2962 121),Z7023,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z770,Z4300,Z770,Z770⟩,⟨Z1773,(R (R (R Z5133 u20 20) u84 84) u100 100),Z1773,Z1773⟩,⟨Z2432,Z5734,Z2432,Z2432⟩,⟨Z3376,Z7266,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,Z7301,(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4392,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1824,(R (R Z5168 u20 20) u84 84),Z1824,Z1824⟩,⟨Z2482,Z5819,Z2482,Z2482⟩⟩,⟨⟨Z261,Z3663,Z7625,Z261⟩,⟨Z1086,(R (R (R Z4758 u20 20) u76 76) u84 84),Z1086,Z1086⟩,⟨(R u7 Z1986 7),Z5294,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2662,Z6761,Z2662,Z2662⟩⟩,⟨⟨Z461,Z3841,Z461,Z461⟩,⟨(R u121 Z1280 121),(R Z4876 u76 76),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2169,Z5412,Z2169,Z2169⟩,⟨(R u127 Z2862 127),Z6898,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z646,(R (R Z4130 u20 20) u84 84),Z646,Z646⟩,⟨(R u127 (R u95 Z1589 95) 127),(R (R Z5071 u20 20) u84 84),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5622,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u121 Z3058 121),Z7070,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7391,Z35⟩,⟨(R u114 Z897 114),(R Z4484 u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1842,Z5199,Z1842,Z1842⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6213,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3710,Z7677,(R u7 Z306 7)⟩,⟨(R Z1127 u94 94),(R Z4782 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z5327,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2719,Z6800,Z2719,Z2719⟩⟩,⟨⟨Z499,Z3879,Z499,Z499⟩,⟨(R u95 Z1378 95),(R (R Z4919 u20 20) u84 84),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2210,(R Z5452 u100 100),Z2210,Z2210⟩,⟨(R Z2904 u64 64),Z6926,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z685,(R (R Z4176 u20 20) u84 84),Z685,Z685⟩,⟨(R u1 Z1666 1),(R (R (R Z5090 u20 20) u84 84) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2336,(R Z5659 u100 100),Z2336,Z2336⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7163,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3545,Z7477,(R u65 Z68 65)⟩,⟨(R Z964 u84 84),Z4564,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1922,Z5231,Z1922,Z1922⟩,⟨(R u114 Z2602 114),Z6509,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),Z3757,Z7725,(R (R u71 Z333 71) u72 72)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4813 u76 76),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2064,(R Z5359 u100 100),Z2064,Z2064⟩,⟨(R Z2771 u125 125),Z6856,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4004 u76 76) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z4964,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2236,Z5492,Z2236,Z2236⟩,⟨(R u57 Z2936 57),Z6976,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4240,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1735 u50 50),(R (R Z5116 u20 20) u84 84),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2396,(R Z5691 u100 100),Z2396,Z2396⟩,⟨Z3328,Z7203,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3613,Z7572,(R Z165 u20 20)⟩,⟨Z1056,Z4716,Z1056,Z1056⟩,⟨Z1961,(R Z5256 u100 100),Z1961,Z1961⟩,⟨Z2640,Z6726,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z415 65),Z3808,Z7825,(R u65 Z415 65)⟩,⟨(R (R Z1231 u72 72) u84 84),(R (R Z4844 u76 76) u100 100),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R u121 Z2119 121),Z5380,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6876,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,⟨(R u62 Z1509 62),Z5049,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2252,(R Z5595 u100 100),Z2252,Z2252⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7027,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z777,Z4316,Z777,Z777⟩,⟨Z1789,(R (R Z5138 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u127 Z2437 127),Z5748,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3385,Z7273,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7326,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),Z4428,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1828,(R (R Z5176 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2489,Z5845,Z2489,Z2489⟩⟩,⟨⟨Z269,Z3671,Z7660,Z269⟩,⟨Z1098,(R (R (R Z4763 u20 20) u76 76) u84 84),Z1098,Z1098⟩,⟨(R u7 Z1993 7),Z5308,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2666,Z6773,Z2666,Z2666⟩⟩,⟨⟨Z476,Z3860,Z476,Z476⟩,⟨(R u28 Z1300 28),(R Z4887 u76 76),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2177,Z5432,Z2177,Z2177⟩,⟨(R u127 Z2866 127),Z6902,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z651,(R (R Z4140 u20 20) u84 84),Z651,Z651⟩,⟨(R u127 (R u95 Z1595 95) 127),(R (R (R Z5076 u20 20) u84 84) u100 100),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5629,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u28 Z3091 28),Z7078,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3503,Z7428,(R u1 Z39 1)⟩,⟨(R u114 Z909 114),(R Z4500 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1895,Z5205,Z1895,Z1895⟩,⟨(R u121 Z2544 121),Z6281,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3716,Z7682,(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R Z4787 u76 76) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z5343,Z2032,Z2032⟩,⟨Z2741,Z6812,Z2741,Z2741⟩⟩,⟨⟨Z515,Z3942,Z515,Z515⟩,⟨(R u95 Z1386 95),Z4926,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2219,Z5460,Z2219,Z2219⟩,⟨Z2910,Z6934,Z2910,Z2910⟩⟩,⟨⟨Z696,(R (R Z4184 u20 20) u84 84),Z696,Z696⟩,⟨(R u65 Z1692 65),(R (R Z5094 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u125 125),(R Z5665 u100 100),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u127 (R u95 Z3255 95) 127),Z7176,(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3566,Z7488,(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4594,Z969,Z969⟩,⟨Z1928,Z5238,Z1928,Z1928⟩,⟨(R (R u114 Z2610 114) u122 122),Z6653,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z3761,Z7732,(R u7 Z338 7)⟩,⟨Z1197,(R (R Z4826 u76 76) u100 100),Z1197,Z1197⟩,⟨(R Z2080 u72 72),Z5364,(R Z2080 u72 72),(R Z2080 u72 72)⟩,⟨(R u62 Z2781 62),Z6861,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z555,(R Z4016 u76 76),Z555,Z555⟩,⟨Z1447,Z4981,Z1447,Z1447⟩,⟨Z2240,(R Z5509 u100 100),Z2240,Z2240⟩,⟨(R u57 Z2943 57),Z6987,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4260,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1746 114),(R (R Z5120 u20 20) u84 84),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2406,(R Z5705 u100 100),Z2406,Z2406⟩,⟨Z3352,Z7222,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3632,Z7605,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1072,(R Z4736 u76 76),Z1072,Z1072⟩,⟨Z1966,Z5264,Z1966,Z1966⟩,⟨Z2645,Z6733,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z424 65),Z3824,Z7835,(R u65 Z424 65)⟩,⟨Z1235,(R Z4852 u76 76),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5387,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2831,Z6884,Z2831,Z2831⟩⟩,⟨⟨Z620,Z4080,Z620,Z620⟩,⟨(R u62 Z1516 62),(R (R Z5057 u20 20) u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2256,Z5604,Z2256,Z2256⟩,⟨(R u57 Z3021 57),Z7037,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z784,Z4330,Z784,Z784⟩,⟨Z1805,(R (R Z5144 u20 20) u84 84),Z1805,Z1805⟩,⟨(R u127 Z2441 127),Z5758,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3412,Z7280,Z3412,Z3412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33137 ok33137)
