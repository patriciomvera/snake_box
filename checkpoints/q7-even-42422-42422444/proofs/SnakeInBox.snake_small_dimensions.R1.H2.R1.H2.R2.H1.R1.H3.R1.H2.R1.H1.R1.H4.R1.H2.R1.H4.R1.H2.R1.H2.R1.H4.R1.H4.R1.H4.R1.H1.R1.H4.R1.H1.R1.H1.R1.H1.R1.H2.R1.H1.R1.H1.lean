import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s39640 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 792708308187611144) (lf 57349)) (node (lf 2886000675) (lf 136348770959450) (lf 1071961172301643838) (lf 2886000675)) (node (lf 125908377215173) (lf 918834384642457654) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 8855473108646722584676) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7379382255801213173892) (lf 3408249) (lf 828739304229896204) (lf 7379382255801213173892)) (node (lf 10994520700901422022666) (lf 963853888912883736) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1663051) (lf 125351036977210) (lf 1663051) (lf 1663051)) (node (lf 7584211025) (lf 137998105378828) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269907) (lf 1080958476085461003) (lf 6789149504627947126816) (lf 1269907)) (node (lf 3959857203) (lf 9150593952646429409308) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1008923970718318656) (lf 1728595) (lf 1728595)) (node (lf 13872496543862660726840) (lf 1130511269750145062) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 828750302635278472) (lf 116553870213131) (lf 7453277332776530870314) (lf 828750302635278472)) (node (lf 1414164371814629418) (lf 1080958477025542188) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 1117004865827717196) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 138001863475268) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597573) (lf 3490133) (lf 882780300735184904) (lf 1597573)) (node (lf 12148056227) (lf 125353654730852) (lf 8781650087062056714310) (lf 12148056227)) (node (lf 56630687948871) (lf 1026920777310011446) (lf 56630687948871) (lf 56630687948871)) (node (lf 1108016365720617126) (lf 1117024657439916144) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 81000834017446539126980612) (lf 819738704393715736) (lf 5903651740395191353366) (lf 81000834017446539126980612)) (node (lf 1351104630041640972) (lf 8412634115505134338072) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113263322349706) (lf 116556688949306) (lf 113263322349706) (lf 113263322349706)) (node (lf 811091) (lf 1130493676758532122) (lf 811091) (lf 811091))) (node (node (lf 14295670937) (lf 98962086723595) (lf 6789167521225479897124) (lf 14295670937)) (node (lf 12685058213) (lf 9150404810258172526636) (lf 12685058213) (lf 12685058213)) (node (lf 14832804037) (lf 1117015860944044096) (lf 14832804037) (lf 14832804037)) (node (lf 8523800671) (lf 1130511270018580522) (lf 8523800671) (lf 8523800671))) (node (node (lf 18143888236557) (lf 136347495432203) (lf 909820589123387434) (lf 18143888236557)) (node (lf 11732696719620923932702) (lf 1116991671687921716) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 105784551419033653416149022) (lf 9150548947436481200212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244321) (lf 138002266128458) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483134469) (lf 3293535) (lf 6125012663782550487052) (lf 2483134469)) (node (lf 56628540137507) (lf 131949851967499) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 9150539923744552026166) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1630363545429098538) (lf 1103489669972656136) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 647199) (lf 774704900767711243) (lf 7010528442413815775254) (lf 647199)) (node (lf 8707709976289488437388) (lf 83571340165144) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472097415308) (lf 136347495776314) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1859795) (lf 1130493677161185312) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1026920779927552054) (lf 6789167522324991524902) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 1035922479140831276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 8486421118188385828936) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162371) (lf 138000521166896) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 1026932874555457612) (lf 891813888269008952) (lf 2214846491)) (node (lf 5033730115) (lf 8265042163909842763828) (lf 5033730115) (lf 5033730115)) (node (lf 123710025212065) (lf 1117010363385856086) (lf 123710025212065) (lf 123710025212065)) (node (lf 3457325) (lf 6272523563778688778248) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3359083) (lf 7231889365801174908940) (lf 581639)) (node (lf 12416589991) (lf 7527082313574408159256) (lf 12416589991) (lf 12416589991)) (node (lf 57730333745221) (lf 1035927976967716918) (lf 57730333745221) (lf 57730333745221)) (node (lf 69826438324303) (lf 1130491476795719692) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731785) (lf 94562295316487) (lf 82469278318614) (lf 2214731785)) (node (lf 62126769446929) (lf 9150404801462079504412) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 963882476215304256) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 1130504672546062372) (lf 7986798679) (lf 7986798679))) (node (node (lf 31338296188937) (lf 123154631229498) (lf 7305766428382346068006) (lf 31338296188937)) (node (lf 35737953542169) (lf 8855401020266358947884) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332287332425) (lf 9150611991234194735176) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260681) (lf 1130511271360757822) (lf 3260681) (lf 3260681))) (node (node (lf 35736342700049) (lf 1008923973604081750) (lf 891817185193279550) (lf 35736342700049)) (node (lf 55530505183301) (lf 1008905281033994292) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 125352782102618) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359035) (lf 720650713075810312) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3342667) (lf 828737104132898824) (lf 548869)) (node (lf 15235063971) (lf 1026943867054456843) (lf 107758045757508) (lf 15235063971)) (node (lf 117111747289221) (lf 1008906378532044854) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798918) (lf 125352782151780) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 3539321) (lf 7305793435686459179020) (lf 352267)) (node (lf 783720904639398026) (lf 1035911484024553496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979639883) (lf 136347495432250) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584161841) (lf 1130493676490096662) (lf 7584161841) (lf 7584161841))) (node (node (lf 14161207443) (lf 94566456066059) (lf 828750297735561248) (lf 14161207443)) (node (lf 12148170899) (lf 9150620974244193681436) (lf 12148170899) (lf 12148170899)) (node (lf 5839151123) (lf 1080981565829988416) (lf 5839151123) (lf 5839151123)) (node (lf 136905708437688) (lf 134701315129382) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50031738724379) (lf 6040322059) (lf 828755795830571050) (lf 50031738724379)) (node (lf 12685058205) (lf 7822239241346715402292) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 8486529206778466173004) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 138001997496390) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3178841) (lf 8191246156226359771144) (lf 1597575)) (node (lf 125906229436579) (lf 1080990363735162982) (lf 6980042832) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1116992771199598646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 1130488177992351752) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 6346382602072256233604) (lf 83572212367384) (lf 720658409657204758) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 7896161310237346398232) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 126450683035706) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1130504671874973722) (lf 2023669) (lf 2023669))) (node (node (lf 14295670917) (lf 1080962875944468532) (lf 7010555471708161441828) (lf 14295670917)) (node (lf 34638441930775) (lf 918828887084318764) (lf 34638441930775) (lf 34638441930775)) (node (lf 52232775720983) (lf 1117018059967332416) (lf 52232775720983) (lf 52232775720983)) (node (lf 69826438225983) (lf 134701583630378) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 156132597514252) (lf 918844284475113544) (lf 7010591507102250238000) (lf 156132597514252)) (node (lf 1564846) (lf 954862082686713908) (lf 1564846) (lf 1564846)) (node (lf 123710025162959) (lf 9150593983432754987092) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162407) (lf 138003608223824) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1122437) (lf 3375461) (lf 8781343810401557757964) (lf 1122437)) (node (lf 10847144912192639614982) (lf 6641530511643681980440) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166964805) (lf 9150548930943806783542) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175177933) (lf 1130514566271811592) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695889) (lf 85766202163211) (lf 7453313350578433622038) (lf 1695889)) (node (lf 16040468655) (lf 1008889887871205400) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 918844280247222336) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 1130507970812559392) (lf 2040053) (lf 2040053))) (node (node (lf 819738705199775878) (lf 1080963975456096310) (lf 8781415882289246978086) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 94566456229932) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 9150539933640156676168) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3227907) (lf 1130507972423172152) (lf 3227907) (lf 3227907))) (node (node (lf 2080595991) (lf 1080976070084001868) (lf 909828286778523704) (lf 2080595991)) (node (lf 14161584323) (lf 7822338320538517733428) (lf 14161584323) (lf 14161584323)) (node (lf 15101313184) (lf 1026938371241181270) (lf 15101313184) (lf 15101313184)) (node (lf 3244337) (lf 5903633718300100444168) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1630343) (lf 3506539) (lf 765688908372852748) (lf 1630343)) (node (lf 11879620745) (lf 819738699360550936) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852041) (lf 1080963973644107830) (lf 48933703852041) (lf 48933703852041)) (node (lf 13503584177088541540430) (lf 1130500272888872972) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 5436088337) (lf 918828887084204043) (lf 7010483408616565243930) (lf 5436088337)) (node (lf 11216124835161333661712) (lf 963856087936139292) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 53331750412365) (lf 1117004865827602496) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712130775) (lf 1130514568150859812) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330573028833030774806) (lf 9329000506) (lf 8781505954281794551846) (lf 10330573028833030774806)) (node (lf 12416639157) (lf 94566456442924) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 9150620998433449492552) (lf 48933972287513) (lf 48933972287513)) (node (lf 3195149) (lf 138001460691006) (lf 3195149) (lf 3195149))) (node (node (lf 87046201075363972919820304) (lf 117656200593419) (lf 8781541996272953114686) (lf 87046201075363972919820304)) (node (lf 97926090784102505085681668) (lf 1035926877456089140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1603338648727339076) (lf 131948912394330) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211583) (lf 738665111585325064) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 7453340364479616499720) (lf 286739)) (node (lf 12013887651) (lf 1117015862219309152) (lf 909835983359918150) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 1116992771199549494) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 127008828350631) (lf 1117019159479009382) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 3359103) (lf 891789699013197836) (lf 1400971)) (node (lf 95668988559498) (lf 83571339952152) (lf 95668988559498) (lf 95668988559498)) (node (lf 99740291233317385855918090) (lf 1117002666804314170) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175186156) (lf 1130507970141470742) (lf 16175186156) (lf 16175186156))) (node (node (lf 14295441555) (lf 98965375107124) (lf 855771895499833376) (lf 14295441555)) (node (lf 1482805) (lf 1116978477951549468) (lf 1482805) (lf 1482805)) (node (lf 14430134467) (lf 126450683035712) (lf 14430134467) (lf 14430134467)) (node (lf 2056381) (lf 134701315325990) (lf 2056381) (lf 2056381))) (node (node (lf 85232590831888008332066826) (lf 125351036977163) (lf 7305766430581369323562) (lf 85232590831888008332066826)) (node (lf 35738356244535) (lf 8486322028001467220020) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832738461) (lf 9150621000632472748108) (lf 14832738461) (lf 14832738461)) (node (lf 3277083) (lf 134703462809670) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335443) (lf 3359067) (lf 74773770665992) (lf 1335443)) (node (lf 12148056197) (lf 131948912394247) (lf 130849266532440) (lf 12148056197)) (node (lf 118211393167559) (lf 900819989488533558) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642341) (lf 1103473177297993736) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7527046286980775231620) (lf 1008889885857349643) (lf 6493992586751244533782) (lf 7527046286980775231620)) (node (lf 130304007577741) (lf 954846692342661144) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793849541) (lf 8456454202) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 1130514567479771162) (lf 2007219) (lf 2007219))) (node (node (lf 954862087250788484) (lf 100059450884103) (lf 7305766427282834440228) (lf 954862087250788484)) (node (lf 93696104730989123407855638) (lf 94566456180780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151126) (lf 1117019159478976576) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1040481) (lf 138000118644778) (lf 1040481) (lf 1040481))) (node (node (lf 103914654638235) (lf 1117002667811340360) (lf 7305766438277950718008) (lf 103914654638235)) (node (lf 35738356228129) (lf 1026919677798383668) (lf 35738356228129) (lf 35738356228129)) (node (lf 123160269340878) (lf 1026937271729553492) (lf 123160269340878) (lf 123160269340878)) (node (lf 3309863) (lf 138003608223832) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3506533) (lf 6789140486433576091660) (lf 11074117765)) (node (lf 15503581351) (lf 774702703086764056) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874311) (lf 1116992771199811638) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906480301) (lf 137997836812296) (lf 15906480301) (lf 15906480301))) (node (node (lf 1695879) (lf 1080949679992307723) (lf 7305766419586253045782) (lf 1695879)) (node (lf 12819226791) (lf 8855473066865280729112) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 1008916274136809536) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 134700912541728) (lf 2023543) (lf 2023543))) (node (node (lf 963870385950048390) (lf 9328656442) (lf 7305739406784581795878) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 8855355984270085161004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882133) (lf 963880279876485192) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 134702523088952) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 963886877818667092) (lf 1071957873766629432) (lf 6375596055)) (node (lf 15235342531) (lf 8265096207105371308084) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 117656200757334) (lf 7181475939) (lf 7181475939)) (node (lf 3391797) (lf 7453160220494521352200) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 7010555458514021908492) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 9150404799263056248856) (lf 101166882275492) (lf 101166882275492)) (node (lf 99135754527523827993837576) (lf 1080963974583681078) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 131957436235982) (lf 1130512367516958732) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456909) (lf 963864887586111532) (lf 7010591495007622332442) (lf 11879456909)) (node (lf 16174686383) (lf 1116978477548437532) (lf 16174686383) (lf 16174686383)) (node (lf 44535388905489) (lf 1008922871206674496) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577650871) (lf 134701181108260) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416393367) (lf 136348770959418) (lf 891803992664358950) (lf 12416393367)) (node (lf 16711622839) (lf 1026915281496997932) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769369) (lf 109959619362888) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 1103490773510832196) (lf 3326221) (lf 3326221))) (node (node (lf 123705863905425) (lf 126452897726554) (lf 909831585313407038) (lf 123705863905425)) (node (lf 117111478853827) (lf 1080962874132480052) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 9150612004428334268512) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 7305658325498614562824) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3375445) (lf 8781505937789120135176) (lf 1106053)) (node (lf 55528357404707) (lf 125353654567012) (lf 999907975236354118) (lf 55528357404707)) (node (lf 8412670172896167501956) (lf 954863182198341686) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846534) (lf 1117019159881777254) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 42333143932933) (lf 774702701744422923) (lf 909804097522712588) (lf 42333143932933)) (node (lf 24741897609229) (lf 900803495471939608) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 112157300195386) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175169712) (lf 1130525562327777302) (lf 16175169712) (lf 16175169712))) (node (node (lf 12147990681) (lf 900818886352863243) (lf 999887084515426336) (lf 12147990681)) (node (lf 169328549208100) (lf 819749694074175532) (lf 169328549208100) (lf 169328549208100)) (node (lf 186922882998354) (lf 1026943867054456896) (lf 186922882998354) (lf 186922882998354)) (node (lf 1941725) (lf 1130500274902138922) (lf 1941725) (lf 1941725))) (node (node (lf 10470252682) (lf 9329000512) (lf 8781505956480817807402) (lf 10470252682)) (node (lf 69823350956063) (lf 819754096684089396) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701911) (lf 1117004866230616140) (lf 69825498701911) (lf 69825498701911)) (node (lf 3440925) (lf 138002265931850) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3490139) (lf 6051207673089068548108) (lf 1089541)) (node (lf 125905692565637) (lf 8456585227) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023109831) (lf 918834386655871030) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 1130500272620437512) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 647185) (lf 1080947480969019403) (lf 7305658333195195957270) (lf 647185)) (node (lf 8707709976289488486564) (lf 9150548914451132366872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990904631520952460) (lf 126450951569466) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 1130525562596212762) (lf 2023603) (lf 2023603))) (node (node (lf 47832447000599) (lf 918834388870463542) (lf 891802892078989348) (lf 47832447000599)) (node (lf 105015777091735) (lf 963864884029161516) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 8456585280) (lf 122609976631447) (lf 122609976631447)) (node (lf 991297) (lf 1130512369932877872) (lf 991297) (lf 991297))) (node (node (lf 14832378013) (lf 963882479772155980) (lf 855785091249979448) (lf 14832378013)) (node (lf 35737953509409) (lf 1116991671687970868) (lf 35737953509409) (lf 35737953509409)) (node (lf 53332690018337) (lf 116556689129556) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260715) (lf 138003608305758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 6789149493632830849036) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 6715425574329711493144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 1026920777712959542) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574827) (lf 1103512759717183496) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1140957193) (lf 810742500255236140) (lf 882787996242837526) (lf 1140957193)) (node (lf 1450033) (lf 1116976278928293912) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1080973869248479296) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 1130494776941264932) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233367) (lf 6040272903) (lf 8191183122324250886182) (lf 48930482233367)) (node (lf 66524279136309) (lf 9150539918246993887276) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348761) (lf 9150593976835685220424) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 1130525564609478712) (lf 3514795) (lf 3514795))) (node (node (lf 18143888220177) (lf 1117009265149542484) (lf 882809985938522174) (lf 18143888220177)) (node (lf 1613893) (lf 9150548929844295155764) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 123152416637018) (lf 15369789635) (lf 15369789635)) (node (lf 3522869) (lf 7305604282303086018568) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10268844169) (lf 3424627) (lf 7231952416195958210572) (lf 10268844169)) (node (lf 101166882259080) (lf 83571339903000) (lf 101166882259080) (lf 101166882259080)) (node (lf 110514207752328) (lf 116553870213178) (lf 110514207752328) (lf 110514207752328)) (node (lf 131407076245678) (lf 134699570364428) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 792721505079361672) (lf 1026915282369413164) (lf 8781505947684724785178) (lf 792721505079361672)) (node (lf 16174686353) (lf 9150539909450900865052) (lf 16174686353) (lf 16174686353)) (node (lf 101553901283135817486237712) (lf 1080980466318344256) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121032793) (lf 1130500274633703462) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805780617) (lf 109960223064128) (lf 999890383721447462) (lf 10805780617)) (node (lf 16711622809) (lf 1035922480751755308) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 8486457149184428113996) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3260687) (lf 138001863278660) (lf 3260687) (lf 3260687))) (node (node (lf 123156108116112) (lf 7114276875) (lf 999903577189843006) (lf 123156108116112)) (node (lf 125908377182403) (lf 1080962875072053300) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 123153758896224) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 7305676339897124077576) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 7010591485112017682440) (lf 90117)) (node (lf 11208532131) (lf 9060728922) (lf 891820483728162884) (lf 11208532131)) (node (lf 117111478853765) (lf 954863182198292534) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 9150621013826612281444) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1138699) (lf 3449251) (lf 8781478918390379118604) (lf 1138699)) (node (lf 10994736873683535806474) (lf 83568924033048) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 50033081294923) (lf 126450682822714) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584210993) (lf 1130534357749841932) (lf 7584210993) (lf 7584210993))) (node (node (lf 1466515) (lf 1116987273641295883) (lf 7453250305681208459296) (lf 1466515)) (node (lf 3959873587) (lf 1008892086894460956) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1026938369496236096) (lf 5839167571) (lf 5839167571)) (node (lf 16712122612) (lf 1103490771497566246) (lf 16712122612) (lf 16712122612))) (node (node (lf 1269787) (lf 117653516058635) (lf 792726999885283370) (lf 1269787)) (node (lf 1414164371814629402) (lf 1116987274044571692) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 112158642487372) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 1130534361507938372) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1138823) (lf 3539285) (lf 7453376393276635529224) (lf 1138823)) (node (lf 15369281699) (lf 126450951569419) (lf 1071965570348154950) (lf 15369281699)) (node (lf 98530627489893313900199942) (lf 1035927976698970166) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 1103458883646619656) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000834017453136398098442) (lf 83572212318232) (lf 7010456384819777716246) (lf 81000834017453136398098442)) (node (lf 1351106279510409228) (lf 8486421091800106762264) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1679437) (lf 117653784674362) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 1130494776270176282) (lf 811059) (lf 811059))) (node (node (lf 12147990661) (lf 1026919677798285323) (lf 7010528450110397169700) (lf 12147990661)) (node (lf 9002857885867424759972) (lf 819749698637578284) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269653364932) (lf 123153758814272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8523735135) (lf 1130512369530224682) (lf 8523735135) (lf 8523735135))) (node (node (lf 1279039888305635340) (lf 136348770959424) (lf 8191264189316566958122) (lf 1279039888305635340)) (node (lf 11732696719070832541726) (lf 98964502691892) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 105785658228184424664121374) (lf 963886876946251860) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 1130534361910591562) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 6272586616372495335436) (lf 4630618117)) (node (lf 1324087979878400006) (lf 131950724497520) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8486466157489704943750) (lf 954863185017077814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1630361895557480490) (lf 1103490769484300296) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9961593097067841011718) (lf 774704907143184412) (lf 7453250300183650320406) (lf 9961593097067841011718)) (node (lf 11879702699) (lf 8412724187497681911832) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 8456585274) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1130494776672829472) (lf 1859763) (lf 1859763))) (node (node (lf 100615582834835) (lf 1035927979182309430) (lf 7010528451209908797478) (lf 100615582834835)) (node (lf 135802505322663) (lf 94565114052652) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 9150503904843137646664) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3187075) (lf 1130525564072607792) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 1035940073810214988) (lf 8781541992974418231352) (lf 2214846487)) (node (lf 5033746499) (lf 8412616116499787612212) (lf 5033746499) (lf 5033746499)) (node (lf 15101313244) (lf 117656200626262) (lf 15101313244) (lf 15101313244)) (node (lf 3506477) (lf 7010393326728413020168) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1122439) (lf 3391851) (lf 7305676342096147333132) (lf 1122439)) (node (lf 11879637129) (lf 9150395792063801491480) (lf 11879637129) (lf 11879637129)) (node (lf 48933166948361) (lf 8855473083357955145782) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826438291535) (lf 1130493675819008012) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3288473609) (lf 94562295316491) (lf 999881586957287446) (lf 3288473609)) (node (lf 1369129474381414416) (lf 918820090991296540) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 16040845519) (lf 1008918473160097856) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 1130507971080994852) (lf 7986798647) (lf 7986798647))) (node (node (lf 48930482233353) (lf 126453166161978) (lf 7453340380972290916390) (lf 48930482233353)) (node (lf 66524816023605) (lf 963864886713696300) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526963769429) (lf 1026930674659786824) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293449) (lf 1130512370872401982) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293657) (lf 1026938372113596502) (lf 891817185730150462) (lf 53330676293657)) (node (lf 55531042054213) (lf 1026919678201331764) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 126450951569498) (lf 1876069) (lf 1876069)) (node (lf 3391803) (lf 720650714149552136) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 828737105206640648) (lf 155659)) (node (lf 11476983971) (lf 123152416636939) (lf 107759119499332) (lf 11476983971)) (node (lf 125907840311429) (lf 1035927976698921014) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 9150666049822886068324) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 3187075) (lf 7453367388276404027404) (lf 614411)) (node (lf 783720904639398026) (lf 83569997774872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 58829979607107) (lf 8456241210) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454063665) (lf 1130494776001740822) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 94567329153068) (lf 828750298272432160) (lf 12013756563)) (node (lf 12282388643) (lf 1035913684658733084) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 1117010363385823296) (lf 14430150867) (lf 14430150867)) (node (lf 16712106168) (lf 137999850012710) (lf 16712106168) (lf 16712106168))) (node (node (lf 50031738740763) (lf 9328869440) (lf 828755796904312874) (lf 50031738740763)) (node (lf 12684992669) (lf 7896026217641687826484) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 8855464088253328293964) (lf 15101304989) (lf 15101304989)) (node (lf 3408153) (lf 134703462678598) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1204363) (lf 3227993) (lf 891787499989942280) (lf 1204363)) (node (lf 12148121765) (lf 1117019160754192486) (lf 1071978764487606352) (lf 12148121765)) (node (lf 113812943986883) (lf 100064014368822) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642343) (lf 1130491476527284232) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7526974222789667537028) (lf 900803497686532120) (lf 720658410730946582) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 8265096191712208519192) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388872717) (lf 7114276922) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1130507970409906202) (lf 2056437) (lf 2056437))) (node (node (lf 810733705035399300) (lf 1116991672963498036) (lf 792723701350400036) (lf 810733705035399300)) (node (lf 31339772698647) (lf 963864884029112364) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 125352782102592) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884494345342271550) (lf 138000118513706) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 156132798865420) (lf 1008916274136809479) (lf 828759093828583472) (lf 156132798865420)) (node (lf 12819284142) (lf 963869282075672628) (lf 12819284142) (lf 12819284142)) (node (lf 123160269340878) (lf 1008922873220038740) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211559) (lf 16442523728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3391845) (lf 6272613637970259607564) (lf 11074084997)) (node (lf 12282290339) (lf 702645109048705048) (lf 12282290339) (lf 12282290339)) (node (lf 57729259987013) (lf 963870384271835190) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175177901) (lf 134699301863432) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 85771235622940) (lf 828744800177422358) (lf 1433739)) (node (lf 11745452199) (lf 9150611964845915668504) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 954873077803057216) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 1130512368859136032) (lf 2007269) (lf 2007269))) (node (node (lf 963853893275631750) (lf 1116992772475125814) (lf 6789194543922755797030) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 9150485875051465343020) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 954873080621727816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3252619) (lf 1103490772705525816) (lf 3252619) (lf 3252619))) (node (node (lf 4228112411) (lf 1117004867103031372) (lf 101160975990840) (lf 4228112411)) (node (lf 15235326147) (lf 8412634130898297126964) (lf 15235326147) (lf 15235326147)) (node (lf 15101296800) (lf 1035945569153761366) (lf 15101296800) (lf 15101296800)) (node (lf 3309873) (lf 6789077433839769534472) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3539307) (lf 8191120057635816423436) (lf 1122313)) (node (lf 12416491657) (lf 7822239225953552613400) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874249) (lf 1116992771199942710) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503584176538450182222) (lf 1130507969470382092) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5436219409) (lf 954857684640038923) (lf 6789149501329412243482) (lf 5436219409)) (node (lf 1369155863667154960) (lf 85767947288604) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 62128917192783) (lf 112158642372672) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130743) (lf 134701180911652) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988168) (lf 131948912001031) (lf 7453376409769309945894) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 9150593961442522431532) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865689) (lf 1035937873914544200) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244301) (lf 1130525565012131902) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919787536) (lf 117657073336406) (lf 909831583702794302) (lf 87046201075363972919787536)) (node (lf 97926681079912863791333380) (lf 8855473082258443518004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603338648727339044) (lf 8456585306) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277119) (lf 6272640657369000624136) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548883) (lf 3211601) (lf 855758701360300040) (lf 548883)) (node (lf 15235113123) (lf 123153758814219) (lf 8781560015069509140550) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 100064014319670) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941383) (lf 126452293779558) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1663115) (lf 3383707) (lf 909804095912099852) (lf 1663115)) (node (lf 1417261) (lf 7822320290746845429784) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 109959619084346) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507124990128) (lf 1130512368188047382) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12147990675) (lf 98960341893131) (lf 855771896036704288) (lf 12147990675)) (node (lf 1387139475112869924) (lf 810742496966901804) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14430134419) (lf 7114276928) (lf 14430134419) (lf 14430134419)) (node (lf 2007277) (lf 137999850209318) (lf 2007277) (lf 2007277))) (node (node (lf 85232590957989897477251082) (lf 126450682822667) (lf 7453340383171314171946) (lf 85232590957989897477251082)) (node (lf 35738356244511) (lf 819754095341912116) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 1035940072937799756) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 138001997692998) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597587) (lf 3391835) (lf 999873890375893000) (lf 1597587)) (node (lf 15369412773) (lf 131948912394251) (lf 1071978764487688286) (lf 15369412773)) (node (lf 127007486189767) (lf 7896125297933001785398) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129454227529) (lf 1130494775062216712) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 139275) (lf 1008889888743620632) (lf 6789140491931134230550) (lf 139275)) (node (lf 103915460010125) (lf 963853889181499416) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 123153758814266) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056439) (lf 137999044706330) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519223940) (lf 100064886734902) (lf 855774096133701668) (lf 954862087519223940)) (node (lf 93696104703966975552176150) (lf 900814488306450476) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 103367511405016791359471638) (lf 126452293746752) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1040449) (lf 1130534359763107882) (lf 1040449) (lf 1040449))) (node (node (lf 10537361549) (lf 1117002668079775816) (lf 7453340390867895566392) (lf 10537361549)) (node (lf 35738356162593) (lf 1035926877187342388) (lf 35738356162593) (lf 35738356162593)) (node (lf 14967029966) (lf 9150621005030519259220) (lf 14967029966) (lf 14967029966)) (node (lf 3162411) (lf 16442523736) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3539301) (lf 7010501415318493364236) (lf 13221601413)) (node (lf 15503646887) (lf 774702704831594520) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 100064014581814) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080994217999302828) (lf 1130525561388253192) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 7453340372176197894166) (lf 1695919)) (node (lf 16040452263) (lf 9150620972045170425880) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 1026930672914726976) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 1130525562998865952) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 112155286781959) (lf 7453313359374526644262) (lf 1253401)) (node (lf 1515577) (lf 9150503889449974857772) (lf 1515577) (lf 1515577)) (node (lf 48934106603545) (lf 1008916274136957000) (lf 48934106603545) (lf 48934106603545)) (node (lf 3326211) (lf 138001057972280) (lf 3326211) (lf 3326211))) (node (node (lf 6375858207) (lf 1008922874092453972) (lf 999900279326097464) (lf 6375858207)) (node (lf 14161633475) (lf 8412670159695316156468) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 1080981566769725526) (lf 6778806339) (lf 6778806339)) (node (lf 3424565) (lf 675614716802023432) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143287027277830) (lf 3482023) (lf 7453277316283856453644) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 819738703521300504) (lf 96768164659336) (lf 96768164659336)) (node (lf 110514274869385) (lf 1116992771602710582) (lf 110514274869385) (lf 110514274869385)) (node (lf 131957436235950) (lf 1130514566540247052) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10805715081) (lf 94564040146955) (lf 828747000811290650) (lf 10805715081)) (node (lf 11879686289) (lf 85770363207708) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192781) (lf 1026937269984591936) (lf 62128917192781) (lf 62128917192781)) (node (lf 1117028512710705334) (lf 137999715991588) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 88520954929289) (lf 9060728890) (lf 909818391173873702) (lf 88520954929289)) (node (lf 136901614297241) (lf 1035922479409578028) (lf 136901614297241) (lf 136901614297241)) (node (lf 66526426767385) (lf 9150666034429723279432) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 1130512371275055172) (lf 3162383) (lf 3162383))) (node (node (lf 88521156264080) (lf 126450683035659) (lf 104459510874174) (lf 88521156264080)) (node (lf 125907571876035) (lf 1116991671688314932) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 1035951066711900256) (lf 130307497435301) (lf 130307497435301)) (node (lf 3195205) (lf 7453232278088559411208) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3391829) (lf 7305793433487435923464) (lf 1138821)) (node (lf 55528894341157) (lf 1080989262411497483) (lf 108858631192646) (lf 55528894341157)) (node (lf 1630279) (lf 963870381587300406) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 1117024657037197418) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 42334217805837) (lf 774702708119928856) (lf 8781559983183671934988) (lf 42334217805837)) (node (lf 26941055082509) (lf 9150485864056349065240) (lf 26941055082509) (lf 26941055082509)) (node (lf 927853687049044106) (lf 112158642372666) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 137998776467478) (lf 974947) (lf 974947))) (node (node (lf 14295474329) (lf 918833285130780683) (lf 87967910264864) (lf 14295474329)) (node (lf 12685058227) (lf 819749694476828716) (lf 12685058227) (lf 12685058227)) (node (lf 186922681647172) (lf 1035951066443415616) (lf 186922681647172) (lf 186922681647172)) (node (lf 1941693) (lf 1130504672948715562) (lf 1941693) (lf 1941693))) (node (node (lf 85772310036618) (lf 131948912050183) (lf 7453367404769078444074) (lf 85772310036618)) (node (lf 69823216705591) (lf 98960341942324) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 8265105231896812109908) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490077) (lf 138002265997386) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3539291) (lf 6272568601973985820684) (lf 872488965)) (node (lf 125906229436549) (lf 9329164394) (lf 125906229436549) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 9150503894947532996662) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13282196226605860028488) (lf 1103483072902791176) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 253963) (lf 1080947482781679640) (lf 7453232285785140805654) (lf 253963)) (node (lf 8707655931444491223180) (lf 963853891597418520) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1080990361923141690) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056419) (lf 134700510019610) (lf 2056419) (lf 2056419))) (node (node (lf 84022336846697872777953286) (lf 100064886997046) (lf 909817290588504100) (lf 84022336846697872777953286)) (node (lf 135802505339063) (lf 94564040310828) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068487) (lf 1117024657037197376) (lf 135804653068487) (lf 135804653068487)) (node (lf 925793) (lf 1130514568956166192) (lf 925793) (lf 925793))) (node (node (lf 103914654638221) (lf 112159514902604) (lf 7453367412465659838520) (lf 103914654638221)) (node (lf 4362477601) (lf 98964502741044) (lf 4362477601) (lf 4362477601)) (node (lf 6510338129) (lf 1080980467258097748) (lf 6510338129) (lf 6510338129)) (node (lf 3309867) (lf 1130534363252768862) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3539303) (lf 7453232280287582666764) (lf 73735)) (node (lf 11879637157) (lf 810731499703140376) (lf 11879637157) (lf 11879637157)) (node (lf 48933703852101) (lf 8855464076158700388406) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 1130534357481406472) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 819749693805658123) (lf 891795195497594902) (lf 2214731789)) (node (lf 35737416605713) (lf 774704906270769180) (lf 35737416605713) (lf 35737416605713)) (node (lf 14966972619) (lf 1117002666804314176) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 1130496975964553252) (lf 8523800679) (lf 8523800679))) (node (node (lf 31337759301641) (lf 9060433978) (lf 828753597881057318) (lf 31337759301641)) (node (lf 35737953558553) (lf 954857687458938924) (lf 35737953558553) (lf 35737953558553)) (node (lf 66526426882121) (lf 1008916276150272072) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 134702523285560) (lf 3178761) (lf 3178761))) (node (node (lf 35736342732825) (lf 116556688949259) (lf 882809986475393086) (lf 35736342732825)) (node (lf 55530236715075) (lf 1116991671688183860) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 1117015860944044122) (lf 15369789603) (lf 15369789603)) (node (lf 3359031) (lf 6789122469836043321352) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187435657) (lf 3506547) (lf 7453313345080875483148) (lf 110511187435657)) (node (lf 1400875) (lf 900803493190172696) (lf 1400875) (lf 1400875)) (node (lf 110514207752328) (lf 117653516058682) (lf 110514207752328) (lf 110514207752328)) (node (lf 1974385) (lf 137998105247756) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 1035922481624170540) (lf 8781541976481743814682) (lf 1204243)) (node (lf 1080961229026328720) (lf 9150548916650155622428) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461298487312) (lf 1117009263874179136) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121032761) (lf 1103483074916057126) (lf 8121032761) (lf 8121032761))) (node (node (lf 12416458905) (lf 109960491499584) (lf 8781650069469870669862) (lf 12416458905)) (node (lf 1116994424628740248) (lf 1080958476085968940) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 52232909905947) (lf 9150539935839179931724) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 134703328460868) (lf 3293455) (lf 3293455))) (node (node (lf 123156108083344) (lf 9329000538) (lf 104460584681534) (lf 123156108083344)) (node (lf 117111747322053) (lf 1116991672091082804) (lf 117111747322053) (lf 117111747322053)) (node (lf 9003074083391570215076) (lf 9150666047623862812768) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 7453250292487068925960) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155653) (lf 3490121) (lf 7453313342881852227592) (lf 155653)) (node (lf 11476967587) (lf 8456454155) (lf 891820484265033796) (lf 11476967587)) (node (lf 125907571875973) (lf 963870381587251254) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 1035953267077333092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 106507) (lf 3473785) (lf 7231979437793722482700) (lf 106507)) (node (lf 10994736881380184383498) (lf 1008889885857677336) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 50032947060803) (lf 7114063930) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856716849) (lf 1130488178931875862) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1728659) (lf 1116987274916986924) (lf 6789194540624220913696) (lf 1728659)) (node (lf 12282405043) (lf 1035913683316555804) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 1035945568885194816) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437688) (lf 1130512369261789222) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 32437673631771) (lf 117657073008704) (lf 7010591503803715354666) (lf 32437673631771)) (node (lf 1414162721943142426) (lf 819754092523339828) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 9150593979034708475980) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 1130514570432561222) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204359) (lf 3359063) (lf 891787498379329544) (lf 1204359)) (node (lf 99517413499043) (lf 126453166194790) (lf 8781650089261079969866) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 100062672191542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243941) (lf 1130480481410842632) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112711552835717) (lf 83567178874887) (lf 6789122477532624715798) (lf 112711552835717)) (node (lf 97318390292645) (lf 9150503878454858579992) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 117656200593466) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 1130496975293464602) (lf 679987) (lf 679987))) (node (node (lf 14295474309) (lf 98963160465419) (lf 7453250307880231714852) (lf 14295474309)) (node (lf 1499191) (lf 94562295431212) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1035953265466703936) (lf 1761367) (lf 1761367)) (node (lf 8523735103) (lf 1130514568553513002) (lf 8523735103) (lf 8523735103))) (node (node (lf 156132798865434) (lf 8456241163) (lf 909820590197129258) (lf 156132798865434)) (node (lf 12819284142) (lf 900818886352961588) (lf 12819284142) (lf 12819284142)) (node (lf 105785658228184424395685918) (lf 1117009263874228308) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326241) (lf 16442392656) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 7305604284502109274124) (lf 4630814725)) (node (lf 1324114368157466630) (lf 136347898544139) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1646665) (lf 963870381855916086) (lf 1646665) (lf 1646665)) (node (lf 13355938164155175485482) (lf 1130512367248523272) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1187979) (lf 810733698323546123) (lf 6789194535126662774806) (lf 1187979)) (node (lf 11879702695) (lf 8486511163792654336024) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 131949851967546) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 1130496975696117792) (lf 1728691) (lf 1728691))) (node (node (lf 118209782161559) (lf 100064887128118) (lf 7305676356389798494246) (lf 118209782161559)) (node (lf 135801968320663) (lf 1080958476085624876) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 7896161336625625464904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195139) (lf 138000521297968) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 112157300195339) (lf 909828285167910968) (lf 4228128799)) (node (lf 13356277955) (lf 9150485879449511854132) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095008) (lf 9150593984532266614870) (lf 123709958095008) (lf 123709958095008)) (node (lf 3522861) (lf 7305541231908302716936) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3441003) (lf 7453250294686092181516) (lf 1237127)) (node (lf 12416508041) (lf 810731504266543128) (lf 12416508041) (lf 12416508041)) (node (lf 57729259970569) (lf 9150620988537844842550) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503521126143666995278) (lf 1130494775330652172) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5435957257) (lf 94567328645164) (lf 82470352125974) (lf 5435957257)) (node (lf 1369155863667154988) (lf 85767947239452) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1071978770998051014) (lf 1035940071326974016) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 1103489671851704356) (lf 7986667575) (lf 7986667575))) (node (node (lf 48932092911641) (lf 7114014727) (lf 8191210143922015158310) (lf 48932092911641)) (node (lf 66524279119897) (lf 1035922479141044268) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332287332377) (lf 1035937872572366920) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326217) (lf 1130514569895690302) (lf 3326217) (lf 3326217))) (node (node (lf 87045020344130017658339344) (lf 117654858416139) (lf 8191246185913173721150) (lf 87045020344130017658339344)) (node (lf 55531042086981) (lf 8855464075059188760628) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139264581) (lf 1080990361923141722) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440955) (lf 7305649318299359805448) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286731) (lf 3457357) (lf 7231979435594699227144) (lf 286731)) (node (lf 12013854883) (lf 1080987063388209163) (lf 107759119564868) (lf 12013854883)) (node (lf 125908377182341) (lf 100062672142390) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1117018060370149476) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1155211) (lf 3219847) (lf 7453376395475658784780) (lf 1155211)) (node (lf 95669055742090) (lf 1080947480969347096) (lf 95669055742090) (lf 95669055742090)) (node (lf 99739700883462732043010058) (lf 109957203165242) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7583965233) (lf 1130496975025029142) (lf 7583965233) (lf 7583965233))) (node (node (lf 10537345171) (lf 819754091852234763) (lf 828750299346173984) (lf 10537345171)) (node (lf 12282388627) (lf 85770363551772) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 117656200593472) (lf 14295916739) (lf 14295916739)) (node (lf 2056429) (lf 137999850078246) (lf 2056429) (lf 2056429))) (node (node (lf 50031738707987) (lf 123151745286151) (lf 8781478934883053535274) (lf 50031738707987)) (node (lf 103915929829532) (lf 819754094268170292) (lf 103915929829532) (lf 103915929829532)) (node (lf 14832804045) (lf 9150611993433217990732) (lf 14832804045) (lf 14832804045)) (node (lf 3195163) (lf 138001997561926) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1335435) (lf 3277145) (lf 8781541966586139164680) (lf 1335435)) (node (lf 11611185285) (lf 126452293746699) (lf 130849266532432) (lf 11611185285)) (node (lf 118210990497987) (lf 8265042165009354391606) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129454243913) (lf 1103472077786349576) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7527046280383705464964) (lf 918817896196046872) (lf 6125057705276382412822) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 8486457120597125791768) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495239061920104460) (lf 131948912263226) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007267) (lf 1130511268944838682) (lf 2007267) (lf 2007267))) (node (node (lf 954848893111255172) (lf 98964502642699) (lf 7010591500505180471332) (lf 954848893111255172)) (node (lf 34638307581975) (lf 94564040261676) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 126450951569472) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040505) (lf 1130525563669954602) (lf 1040505) (lf 1040505))) (node (node (lf 10805813403) (lf 1008916276754251848) (lf 8191183127821809025072) (lf 10805813403)) (node (lf 12819284142) (lf 98962086821940) (lf 12819284142) (lf 12819284142)) (node (lf 15034212566) (lf 8486529211176512684116) (lf 15034212566) (lf 15034212566)) (node (lf 3227943) (lf 16845176912) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3424613) (lf 720652913172807692) (lf 13221568645)) (node (lf 15503515811) (lf 9150287705672744402968) (lf 15503515811) (lf 15503515811)) (node (lf 40136939708425) (lf 1035927976699183158) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676941) (lf 137997836746760) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 1008892084880637963) (lf 828744800714293270) (lf 1695883)) (node (lf 12819226795) (lf 1026904286380720152) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 963880277192015936) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 1130514567882424352) (lf 2007253) (lf 2007253))) (node (node (lf 7896026202252887867526) (lf 100064887291958) (lf 7010591501604692099110) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 900814491930394668) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348821) (lf 8265105225299742343240) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260675) (lf 1130512370469748792) (lf 3260675) (lf 3260675))) (node (node (lf 6375596059) (lf 112158642372619) (lf 101162049732664) (lf 6375596059)) (node (lf 13624729795) (lf 9150503893848021368884) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 9150621006130030886998) (lf 1859683) (lf 1859683)) (node (lf 3326257) (lf 7010438362724686807048) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9739988966106397196292) (lf 3244399) (lf 765688909446594572) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 7896026202248525037592) (lf 12416589961) (lf 12416589961)) (node (lf 57730333745161) (lf 100064014712886) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192058063) (lf 1103489670241091596) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731940489) (lf 954857688331354156) (lf 7010510430214329516058) (lf 9731940489)) (node (lf 11879702701) (lf 1035913683047809052) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 963886874261880896) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781975) (lf 137999715794980) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780631) (lf 131948912001035) (lf 891803991590617126) (lf 10805780631)) (node (lf 136901614297269) (lf 1008900882987483180) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526963769417) (lf 1080973869248757832) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 138001460822078) (lf 3260685) (lf 3260685))) (node (node (lf 123705863938201) (lf 123154631229530) (lf 909831584239665214) (lf 123705863938201)) (node (lf 97926681115943860034904068) (lf 9150620987438333214772) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1603336999258325028) (lf 131949851967578) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 6789149491433807593480) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3244369) (lf 855758701897170952) (lf 548899)) (node (lf 8338730055520019054755) (lf 123154631475296) (lf 108857557385286) (lf 8338730055520019054755)) (node (lf 8412670170696942895236) (lf 900819985864589366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 9150666050922397696102) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 136348770959367) (lf 909804096448970764) (lf 1155085)) (node (lf 26941055131685) (lf 7896107267041817853976) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813212455107) (lf 112156226453562) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507124990128) (lf 1130514567211335702) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14295474323) (lf 98965375156276) (lf 8191210140623480274976) (lf 14295474323)) (node (lf 169328549208114) (lf 9150395803058917769260) (lf 169328549208114) (lf 169328549208114)) (node (lf 1744981) (lf 136347495645248) (lf 1744981) (lf 1744981)) (node (lf 2007261) (lf 1103512761730449446) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 126453166161984) (lf 855777393594843178) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 8855256909476329340980) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690034775) (lf 1117004865827848268) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326235) (lf 1103512763877933126) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1597603) (lf 3440987) (lf 74773770731528) (lf 1597603)) (node (lf 15369281669) (lf 131950724382826) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 918834385582129206) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500738633) (lf 1103475376321282056) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 139271) (lf 1026904284635267083) (lf 7010501420816051503126) (lf 139271)) (node (lf 130303739076749) (lf 8265105198911463276568) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 125351439925306) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023651) (lf 134700509888538) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519273092) (lf 100059853537291) (lf 8781505953182282924068) (lf 954862087519273092)) (node (lf 101717107957911) (lf 918828887084367916) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215052822) (lf 131948912394304) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 991345) (lf 1130504673351368752) (lf 991345) (lf 991345))) (node (node (lf 10805813389) (lf 109960223506504) (lf 855785090176237624) (lf 10805813389)) (node (lf 4362592305) (lf 98963160563764) (lf 4362592305) (lf 4362592305)) (node (lf 1843297) (lf 1035944470984310868) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 16845176920) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1351813) (lf 3359079) (lf 7231862344203410636812) (lf 1351813)) (node (lf 127005875298467) (lf 9150359763266782461976) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745223) (lf 9150593966940080570422) (lf 57730333745223) (lf 57730333745223)) (node (lf 1957999) (lf 134699302060040) (lf 1957999) (lf 1957999))) (node (node (lf 927837190414745734) (lf 85770362912779) (lf 855766398478565398) (lf 927837190414745734)) (node (lf 16040583343) (lf 1116976278525526040) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 1035937872303685696) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 137999447556128) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619768329) (lf 112159514787898) (lf 828753596270444582) (lf 18143619768329)) (node (lf 35737953558581) (lf 918828890439909420) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287348809) (lf 1117002666804461640) (lf 53332287348809) (lf 53332287348809)) (node (lf 3350935) (lf 134702523154488) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 116555346771979) (lf 1071957873766760504) (lf 1318945)) (node (lf 15235375299) (lf 9150539922645040398388) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 1117010363788755030) (lf 7181492323) (lf 7181492323)) (node (lf 3473717) (lf 675614717875765256) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10268778629) (lf 3359091) (lf 792710507210866700) (lf 10268778629)) (node (lf 101166211170440) (lf 83567179153432) (lf 101166211170440) (lf 101166211170440)) (node (lf 13490503876) (lf 109955995140154) (lf 13490503876) (lf 13490503876)) (node (lf 131957436039342) (lf 134699570298892) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 11879456905) (lf 94567328858156) (lf 7231979445490303877146) (lf 11879456905)) (node (lf 16174686381) (lf 8265042150715703230492) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 1035944469373550656) (lf 62128917192777) (lf 62128917192777)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349911) (lf 9329164346) (lf 8781559997477323096102) (lf 101715631349911)) (node (lf 12416622745) (lf 8855473077860397006892) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 1080973870188331080) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211535) (lf 1130514570298343492) (lf 3211535) (lf 3211535))) (node (node (lf 1008894837687255184) (lf 126453166162010) (lf 999903577189777470) (lf 1008894837687255184)) (node (lf 117111747289283) (lf 98964503085108) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260036) (lf 8855473106447699329120) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3227973) (lf 8781397851398063046664) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3424597) (lf 882780299124572168) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1117018061242564708) (lf 1071965570348023878) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 100061598449718) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 131949851967594) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 80999653353768227677749252) (lf 810731505138958360) (lf 76972793987084) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 900803496814116888) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 113263389532298) (lf 1026937269984591930) (lf 113263389532298) (lf 113263389532298)) (node (lf 974931) (lf 1130534358420930582) (lf 974931) (lf 974931))) (node (node (lf 12147957893) (lf 954862082686615563) (lf 6789149506826970382372) (lf 12147957893)) (node (lf 12148170917) (lf 7896026213243641315372) (lf 12148170917) (lf 12148170917)) (node (lf 186922882998340) (lf 123152416636992) (lf 186922882998340) (lf 186922882998340)) (node (lf 1810621) (lf 1130507971483648042) (lf 1810621) (lf 1810621))) (node (node (lf 10403070090) (lf 131948912050187) (lf 8781541985277836836906) (lf 10403070090)) (node (lf 69823216705567) (lf 98962086772788) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451407) (lf 8412679184486756958292) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 1130525565817438282) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3162463) (lf 6493929530858903093260) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1117024658312331376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 918834387998048310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 1130504670667014152) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 647179) (lf 1116976279800709144) (lf 747680007421476886) (lf 647179)) (node (lf 8707709976289488486540) (lf 1008889885857890328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1062970472097464460) (lf 126452293746746) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056403) (lf 137999044902938) (lf 2056403) (lf 2056403))) (node (node (lf 84023517438318590189256710) (lf 1008906378532012043) (lf 90165859713060) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 1008900880973955116) (lf 101717107859607) (lf 101717107859607)) (node (lf 122609976533143) (lf 131949851967552) (lf 122609976533143) (lf 122609976533143)) (node (lf 925761) (lf 138000521101360) (lf 925761) (lf 925761))) (node (node (lf 121506840682637) (lf 1008918476045942860) (lf 882806687403638840) (lf 121506840682637)) (node (lf 1597507) (lf 7527172400960118521908) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1117009264277127252) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 134706147213416) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3178857) (lf 6789167508031340363788) (lf 188423)) (node (lf 12416508069) (lf 810731500105793560) (lf 12416508069) (lf 12416508069)) (node (lf 57729796874309) (lf 9150611981338590085174) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324327) (lf 1130485979237498892) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 3288473613) (lf 819749699509993516) (lf 891795196571336726) (lf 3288473613)) (node (lf 62126769446957) (lf 810733699129049116) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040714443) (lf 109959619084352) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 1130500274499485732) (lf 8523800663) (lf 8523800663))) (node (node (lf 48929945346057) (lf 9328869434) (lf 8781478932684030279718) (lf 48929945346057)) (node (lf 66524816023607) (lf 8486466138791496826924) (lf 66524816023607) (lf 66524816023607)) (node (lf 48934106505241) (lf 8486529204579442917448) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211529) (lf 138001058168888) (lf 3211529) (lf 3211529))) (node (node (lf 53328528777241) (lf 116557561708628) (lf 882809987549134910) (lf 53328528777241)) (node (lf 55530505150531) (lf 98964502954036) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 123153758814298) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7010483398720960593928) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490069641) (lf 3252619) (lf 828739302619283468) (lf 13490069641)) (node (lf 58827831877675) (lf 918817891968090136) (lf 58827831877675) (lf 58827831877675)) (node (lf 13490503816) (lf 6040322106) (lf 13490503816) (lf 13490503816)) (node (lf 62129856913489) (lf 1130525561656688652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812127763) (lf 94565113888779) (lf 8781559990880253329434) (lf 1812127763)) (node (lf 1466419) (lf 85769021243420) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 116556688949312) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8120901689) (lf 1130504672680280102) (lf 8120901689) (lf 8120901689))) (node (node (lf 12416393353) (lf 112155286831115) (lf 6789194546121779052586) (lf 12416393353)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 963882476483821644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 1130525565414785092) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 131948912263179) (lf 1071961172301512766) (lf 1335331)) (node (lf 125907840344261) (lf 100059853570102) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099008066820014244) (lf 1080987064327864416) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3227975) (lf 7010555456314998652936) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 828737103596027912) (lf 286725)) (node (lf 12013838499) (lf 9329164378) (lf 891820485338775620) (lf 12013838499)) (node (lf 125908377247941) (lf 100061598400566) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 1117018059967381604) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3506553) (lf 855760901994168332) (lf 221195)) (node (lf 10994736881380117200906) (lf 1026904284635594776) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 58829979623499) (lf 131948912050234) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161873) (lf 1130491477466808342) (lf 7584161873) (lf 7584161873))) (node (node (lf 10403111059) (lf 94567060717612) (lf 7010591498306157215776) (lf 10403111059)) (node (lf 12148170915) (lf 8855473069064303984668) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 117654858416192) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437688) (lf 1130514568285077542) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 50029725442067) (lf 6040322055) (lf 7453313361573549899818) (lf 50029725442067)) (node (lf 12685058221) (lf 7527091336166825705524) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 1008918475173527628) (lf 15101305045) (lf 15101305045)) (node (lf 3293463) (lf 134703462613062) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3408215) (lf 891787498916200456) (lf 1335431)) (node (lf 125905692565667) (lf 1080990361923141643) (lf 1071967769371410506) (lf 125905692565667)) (node (lf 98531217821735768226848774) (lf 1080963973643763766) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 1130485978969063432) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552966797) (lf 83567178874891) (lf 7010483406417541988374) (lf 112711552966797)) (node (lf 97318390292621) (lf 918817895323631640) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 123151745499194) (lf 44535388921869) (lf 44535388921869)) (node (lf 1666396739890462770) (lf 1130500273828397082) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14295670941) (lf 1080962874132037643) (lf 765702103586127908) (lf 14295670941)) (node (lf 34638441930791) (lf 900814488306401324) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775721031) (lf 125351439925312) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523604031) (lf 138000118448170) (lf 8523604031) (lf 8523604031))) (node (node (lf 1279039888305635340) (lf 9329164352) (lf 93465468403754) (lf 1279039888305635340)) (node (lf 1564854) (lf 918833285130879028) (lf 1564854) (lf 1564854)) (node (lf 105785658223678075989245982) (lf 116556688998484) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178789) (lf 16845045840) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7453178237092054122508) (lf 9463472261)) (node (lf 1324114369164140550) (lf 136348771008632) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 44535120453701) (lf 8486466144289054965814) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177957) (lf 1103492968507588616) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433745) (lf 819740897712504843) (lf 7010591492808599076886) (lf 1433745)) (node (lf 12819243183) (lf 9150593950447406153752) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 136347898544186) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 1130500274231050272) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 1080963973643681803) (lf 7453250308979743342630) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1116987273641459756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 8265096218100487585864) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3219847) (lf 1130534360165761072) (lf 3219847) (lf 3219847))) (node (node (lf 6375612447) (lf 1080976068271767563) (lf 909828285704781880) (lf 6375612447)) (node (lf 13624713411) (lf 900818889976905780) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095008) (lf 1008923972731666518) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178801) (lf 7453115184498247565320) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3457387) (lf 765688907835981836) (lf 1368199)) (node (lf 12416589989) (lf 819738698957897752) (lf 12416589989) (lf 12416589989)) (node (lf 57730333810761) (lf 1035927978309894198) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584177088541573198) (lf 1130496974353940492) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 3288604689) (lf 900814488306286603) (lf 1071939182068957206) (lf 3288604689)) (node (lf 1369155862660481040) (lf 900805692213428252) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 44535523156041) (lf 112157300195392) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 1130512369127571492) (lf 16712130791) (lf 16712130791))) (node (node (lf 48932092846089) (lf 7114014731) (lf 855775195645329446) (lf 48932092846089)) (node (lf 66524816023577) (lf 1116987273641672748) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526426865737) (lf 8855473093253559795784) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 138001460625470) (lf 3178765) (lf 3178765))) (node (node (lf 87046200935750735069642768) (lf 1080981567642140758) (lf 891817186803892286) (lf 87046200935750735069642768)) (node (lf 46734412128261) (lf 1026919679543509044) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731139018789) (lf 126452293746778) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 738665111048454152) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3490125) (lf 7305766411889671651336) (lf 548875)) (node (lf 15235080355) (lf 1080987065200279648) (lf 1071964470836527172) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 1080963973643714614) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 1080990361923174502) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1269899) (lf 3416479) (lf 891789697939456012) (lf 1269899)) (node (lf 94569476931722) (lf 1116976278525181976) (lf 94569476931722) (lf 94569476931722)) (node (lf 99740291179273090748661770) (lf 1035937872303685690) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107185) (lf 1130500273559961622) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147957907) (lf 819754097556504628) (lf 7231979448788838760480) (lf 12147957907)) (node (lf 819754100241744018) (lf 1080949680932519964) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14295916691) (lf 123151745499200) (lf 14295916691) (lf 14295916691)) (node (lf 2056413) (lf 1130525563401519142) (lf 2056413) (lf 2056413))) (node (node (lf 85231410240267290920763402) (lf 123151745286155) (lf 7231979454286396899370) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 8264961099116549947444) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 8855473095452583051340) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 1130525565549002822) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597579) (lf 3342681) (lf 74772696924168) (lf 1597579)) (node (lf 15369347237) (lf 126453166358630) (lf 122052770775128) (lf 15369347237)) (node (lf 127007083520195) (lf 8855337975369133785142) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500755017) (lf 1130493675550572552) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 7527046286980976582794) (lf 83572212580376) (lf 6272631657866327261206) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 9150539907251877609496) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495237412451287052) (lf 136347495645242) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007251) (lf 1130512368456482842) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519273106) (lf 98965375664180) (lf 828752498369429540) (lf 954862087519273106)) (node (lf 93696104730989123407855654) (lf 94565114003500) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151174) (lf 1080990361923141696) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040497) (lf 134701583761450) (lf 1040497) (lf 1040497))) (node (node (lf 88521223397517) (lf 1026930672914726923) (lf 8781478938181588418608) (lf 88521223397517)) (node (lf 35738356228145) (lf 1008905279020466228) (lf 35738356228145) (lf 35738356228145)) (node (lf 15034212558) (lf 9150611997831264501844) (lf 15034212558) (lf 15034212558)) (node (lf 3260711) (lf 138004682096720) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1155205) (lf 3457381) (lf 6272631652368769122316) (lf 1155205)) (node (lf 12282355879) (lf 6715389545532692463640) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 100062672404534) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676909) (lf 134699301928968) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433735) (lf 1026906483658555403) (lf 828744801788035094) (lf 1433735)) (node (lf 16040452267) (lf 1035911484293300248) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 109957203165248) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 137999447359520) (lf 2007221) (lf 2007221))) (node (node (lf 963870386017198214) (lf 4295442439) (lf 7231952430489609371686) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 918828888023990316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603593) (lf 9150548940839411433544) (lf 48934106603593) (lf 48934106603593)) (node (lf 3285391) (lf 1130514569493037112) (lf 3285391) (lf 3285391))) (node (node (lf 4228112407) (lf 112159515197516) (lf 101162049798200) (lf 4228112407)) (node (lf 14161600707) (lf 7896161325630509187124) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1035945570495938646) (lf 6913040483) (lf 6913040483)) (node (lf 3375413) (lf 7305586267904576503816) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 8781415867995595816972) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 8855256894083166552088) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99135754527527676485877828) (lf 9150666024534118629430) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507192058031) (lf 1103490769752735756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10805715085) (lf 963864884028997643) (lf 7453250302382673575962) (lf 10805715085)) (node (lf 132503030849709) (lf 85769021030428) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418185) (lf 116554273030208) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577781943) (lf 1130525563267301412) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 131950724382778) (lf 8191246172719034187814) (lf 10268893321)) (node (lf 12416639129) (lf 8486529189186280128556) (lf 12416639129) (lf 12416639129)) (node (lf 53332287234073) (lf 1117002666804592712) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 1130534361105285182) (lf 3293453) (lf 3293453))) (node (node (lf 123705863938193) (lf 125353654517850) (lf 8191264200311683235902) (lf 123705863938193)) (node (lf 112713432342723) (lf 1035926878798266420) (lf 112713432342723) (lf 112713432342723)) (node (lf 1603338648727093284) (lf 136347898544218) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3547567) (lf 7010510420318724866056) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 855758702970912776) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 125351439925259) (lf 108858631127110) (lf 1351717)) (node (lf 8412670172895966150788) (lf 918834384642506806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 1080990362862747750) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 24740152582149) (lf 702645114081869848) (lf 8191264172823892541452) (lf 24740152582149)) (node (lf 26941055131661) (lf 8265042148516679974936) (lf 26941055131661) (lf 26941055131661)) (node (lf 113263389532354) (lf 1035940071326974010) (lf 113263389532354) (lf 113263389532354)) (node (lf 16175186096) (lf 137998776270870) (lf 16175186096) (lf 16175186096))) (node (node (lf 14295670931) (lf 900818890580885556) (lf 891800694129475616) (lf 14295670931)) (node (lf 169328347856932) (lf 810742499382820908) (lf 169328347856932) (lf 169328347856932)) (node (lf 1531272257522516036) (lf 8456454208) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007229) (lf 1130534359494672422) (lf 2007229) (lf 2007229))) (node (node (lf 85772310036618) (lf 7114063883) (lf 855777394668585002) (lf 85772310036618)) (node (lf 69823350956087) (lf 9150404814656219037748) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825498701915) (lf 9150666036628746534988) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375389) (lf 1130534361642156102) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 1071931485487693832) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 136348770959466) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 8486421108292781178934) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642313) (lf 1130496974085505032) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 253969) (lf 1026904287253135384) (lf 6789149499130388987926) (lf 253969)) (node (lf 6936768500368374268044) (lf 8486466127796380549144) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472097464516) (lf 1117018059967332410) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2023635) (lf 137999044771866) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 100064886784054) (lf 891802891542118436) (lf 1237015)) (node (lf 105015777091751) (lf 954857684640202796) (lf 105015777091751) (lf 105015777091751)) (node (lf 122609976631495) (lf 136347495776320) (lf 122609976631495) (lf 122609976631495)) (node (lf 991329) (lf 1130507971886301232) (lf 991329) (lf 991329))) (node (node (lf 12684894365) (lf 109960491941960) (lf 8191210153817619808312) (lf 12684894365)) (node (lf 4362592289) (lf 1080962874132135988) (lf 4362592289) (lf 4362592289)) (node (lf 53332690018385) (lf 1117009263874359380) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 138004682096728) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1613957) (lf 3424615) (lf 738667311682322444) (lf 1613957)) (node (lf 127005875364007) (lf 774702707247513624) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964745) (lf 1008906380545622070) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 137997836943368) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187857) (lf 810742494416699403) (lf 8191210135125922136086) (lf 1187857)) (node (lf 8781505959783715651750) (lf 1080947481909264408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 109958276907072) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1130534359092019232) (lf 8121147479) (lf 8121147479))) (node (node (lf 31338296188951) (lf 117657073008698) (lf 828753596807315494) (lf 31338296188951)) (node (lf 31339772813337) (lf 8412670155297269645356) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526963769431) (lf 109959619231816) (lf 66526963769431) (lf 66526963769431)) (node (lf 3449251) (lf 138001058037816) (lf 3449251) (lf 3449251))) (node (node (lf 18144022470681) (lf 1080980466318344203) (lf 7305793463174249873470) (lf 18144022470681)) (node (lf 8338874188302428700867) (lf 954862085505450036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 1035951066443415642) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 7010456377123196321800) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490004101) (lf 3391859) (lf 7010591487311040937996) (lf 13490004101)) (node (lf 101166882275464) (lf 1116976278525132824) (lf 101166882275464) (lf 101166882275464)) (node (lf 110514207752328) (lf 112155286831162) (lf 110514207752328) (lf 110514207752328)) (node (lf 1080995317645164718) (lf 137998105182220) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879587985) (lf 1008900880973791243) (lf 7305766421785276301338) (lf 11879587985)) (node (lf 132503030833297) (lf 9150485866255372320796) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 116555346772032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147449) (lf 1130496976098770982) (lf 8121147449) (lf 8121147449))) (node (node (lf 101715094462601) (lf 109955995140103) (lf 91266445148198) (lf 101715094462601)) (node (lf 16711622837) (lf 9150620983040286703660) (lf 16711622837) (lf 16711622837)) (node (lf 103972048106303450790821912) (lf 1117002667207360584) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3244303) (lf 134703328395332) (lf 3244303) (lf 3244303))) (node (node (lf 123156108116120) (lf 7114276871) (lf 104460584615998) (lf 123156108116120)) (node (lf 125907840311491) (lf 9150666023434607001652) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099008066820260004) (lf 1035951068054077536) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342661) (lf 7010528434717234380808) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3473749) (lf 882780299661443080) (lf 1335429)) (node (lf 11611185315) (lf 125352782102539) (lf 999907975907491910) (lf 11611185315)) (node (lf 56630687883331) (lf 1008906378532094006) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 136347898544234) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81000833945388945089052676) (lf 819738698689216523) (lf 1071933684510949388) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 8265060162915189489688) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 112163810721930) (lf 1117009263874179130) (lf 112163810721930) (lf 112163810721930)) (node (lf 974899) (lf 1130491477735243802) (lf 974899) (lf 974899))) (node (node (lf 14295441541) (lf 963869282075574283) (lf 7010510435711887654948) (lf 14295441541)) (node (lf 12416622757) (lf 819749697295401004) (lf 12416622757) (lf 12416622757)) (node (lf 14295916741) (lf 1080987063388209216) (lf 14295916741) (lf 14295916741)) (node (lf 1126034063100707004) (lf 1103489672254357546) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1286173) (lf 131950724382784) (lf 909820588586516522) (lf 1286173)) (node (lf 11732417495893935570974) (lf 98963160514612) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 69825364451359) (lf 8486466160781729382484) (lf 69825364451359) (lf 69825364451359)) (node (lf 3178785) (lf 134703731245130) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3277151) (lf 675616916899020812) (lf 4630585349)) (node (lf 1368103) (lf 131949851967495) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 7896161326730020814902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1630363545429098570) (lf 1130507969201946632) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253959) (lf 83572212875288) (lf 6494019608349008805910) (lf 253959)) (node (lf 8707709974640019669132) (lf 1116976278525394968) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854107422429315212) (lf 131948912394298) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 1130534358689366042) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279848181766) (lf 1026920777309929483) (lf 90166933520420) (lf 84023517546408279848181766)) (node (lf 105015642841239) (lf 1026915279751872556) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804653068439) (lf 136347898544192) (lf 135804653068439) (lf 135804653068439)) (node (lf 794689) (lf 134701986283568) (lf 794689) (lf 794689))) (node (node (lf 8117414157133615939724) (lf 1026932871938015243) (lf 891813887195267128) (lf 8117414157133615939724)) (node (lf 4765294659) (lf 7822320306140008218676) (lf 4765294659) (lf 4765294659)) (node (lf 53332287299617) (lf 1008923970718351446) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440941) (lf 138004682096744) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3228009) (lf 7010528436916257636364) (lf 319495)) (node (lf 11208532105) (lf 7379508360984463310872) (lf 11208532105) (lf 11208532105)) (node (lf 44535120437257) (lf 1026920779055136822) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 1130488178260787212) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 5435957261) (lf 94567328596012) (lf 8781541974282720559126) (lf 5435957261)) (node (lf 62125695672337) (lf 9150395794262824747036) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966972615) (lf 954875276826345536) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 1103483074781839396) (lf 8523800631) (lf 8523800631))) (node (node (lf 48932092846103) (lf 123151745236999) (lf 7231979452087373643814) (lf 48932092846103)) (node (lf 66524279136281) (lf 963864885371519020) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 8855464086054305038408) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227913) (lf 1130534360702631992) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293661) (lf 1008923970718318603) (lf 8781532989073698357310) (lf 53330676293661)) (node (lf 46734412161093) (lf 9150593965840568942644) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1117018059967332442) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 7305631303900850290696) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490135177) (lf 3375481) (lf 828739303156154380) (lf 13490135177)) (node (lf 58827831861283) (lf 954846689523925016) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490487432) (lf 123151745286202) (lf 13490487432) (lf 13490487432)) (node (lf 62129856913457) (lf 134699570495500) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1237139) (lf 94567328989228) (lf 84669375381530) (lf 1237139)) (node (lf 3691421747) (lf 85770363420700) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 117653784674368) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 66527500640313) (lf 1130507971215212582) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 101715631349897) (lf 112159514787904) (lf 7010555475006696325162) (lf 101715631349897)) (node (lf 32439015923739) (lf 94566456573996) (lf 32439015923739) (lf 32439015923739)) (node (lf 1558297154224275530) (lf 963882478899740748) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162391) (lf 134703328591940) (lf 3162391) (lf 3162391))) (node (node (lf 2617548835) (lf 131950724382810) (lf 8781650082664010203198) (lf 2617548835)) (node (lf 112713432342661) (lf 900819985864540214) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1117015861346893920) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 7305703361494888349704) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p39640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5b41d4817b05a30b441a652dfa5be2d4476b8b5324ff06d40f941af835e06625a8c3a905a23c5c5a8927f1cb52d461d482d11e2e0e9c96f80bf055e3d1c1558f330402017c0738293064a090c5a887a91d3a1d0c19c87c71ebe0ee4171527fa5be02fc1558f330402017c1578f4701ce0a4c1358f5f074e0ee419282e324fe090a96fc0bf06fe4b76388870d057a0b0404882cd03c94b6e16081e5840a0a4205fc8791e6602fc0f2837f1e8e0a5c74180ef10f23ccc0f2837f1e8e02fc14b8e83011a0a5477a8051036a02a296cc4c51f5d4b5e3458fbea49b128c94384b31f2e3e0c7d78061098e0efc22392cb1f76136c2d785b30b6a149492652cf91161fe2965c4c700c2073406187730eee1d0c3a588110ffa13dc2ca842296bf22343ba437f858e0ea20f2ced706fe07940cf81991d7e0ea4063923e86ff2d7c76b8f5f02ca3eda0f2c8791e662d7c1d392cf06823c5c10083251dae4b2c7af837f03ca4b561d482c71e8d079602f83b9048607943d4888b0f3d4b4e95e879e86ff0dfc76b52cf96be4ae61d386bf0d6649a61a6924f85a20ea20ccc08f033148fe95c81a1011a3a0a5afc3a916be0e9a5bec0ff02912d7e06380cb10f23ccc05f82c71e8e0a5477a82971d06014405482d11e2e080419283391d3a09ac72d8b51036a3b5a5a8c05f04861ea43a1875b01c64b2c5a88155000a01b25a8c05f02aa04ec1218b3f8f0a21bc3d74adb827601b4483c77f1187222c3ad40bf817e2da43998b3a817f02fc35986ab074e0ea45a480d3058e3d1c46183391ebe0ee476b890716c6051452b8367249d241e598890b258a3afc0c48adb120e14942d98fbb0b2a15f45b68fa303da1284019814a918702fc1d482d116920e9c35f86b3069a0dc439c8b8290f30244967437f81d23eba172c1a1118502fe05f83a707520c941a082c7059a3c5c7a38f3300be080412187a90e861f1c399872f05c902fe05f8e9d06fe3eec1d480d3059a16cc799852510f203ec07e8b7c9657024c934437f9d3a02fc2cd837f0afa3afc047819d259e03ec799887980ba0e9c1d4832505a2050478b87578f0e080412187218ea21ec21bfc59b0b262d4459f86bd0d663e8c0499287259e152c7998b2b16be174431f88650eae21e41bf8ebf033a00cc250857b81a60ea21bfc57b06fe1c8491f4863911e218a968c7b101861d443bd52cf859a0a3205fc0bf07514b3619c83a6a59707040e18ebf1d3a4b1e04792c494a7080412140bf817e02ec05b80cb01a60b4416382cd258e3c5c7a38f331f7608042d983a7064a090c3d487ab0e861d1c3e387b505c60a045298ebf259304040ce4a538d661aac0e4818b1d3a0ce40a28f5f0e0e294c1b38b6696a32d441d352c783a2073474e8ebf258b041c0ce52c385c64b0606192bf8f8e4af64458772a57703ac17187c70e861dcc06184c5098e4aca95cc19f03423a0c95bc04f01514ad626984cf25673e5c9438fa296a7031c1d44b518d661aac7db8b5116a61c0c7df8b4b08ce3eba5becb5d1d7d2d4e38686bb0d661aac2fa870307fa0fcc5be8b67120a2d4c24f84871f452d467db8b5106724aca5aec08f03392d4695a8fb70e1a1afc35e86bb0d661aac74e834d0bee17d47df861b00b22d742a2854709be01a494383c51f4610f47d7869107fa0ea406380cb058e02b47a38e830d16129c5a84b5d96ba14a42958fbb1f2e2d8626f85b296bb1c345ae862b16c2099c34a52b59f6e0cdc959cf5f0dfe3efa958c6bd0d6610f421f84df0a894abe16a83a8a5531b341fd858d0a45221e95487e0841f1b34383420d841a083c36347598eb2221a956c145069906960c481a48fa3223c3e852ab840e00da3edc8930fb54aa644987cea54f141428c52a582720cc2951c8790d4d4a863cc881d91062072418c83111261e5a5b8c6c90e092cfe5b88733167d4a7e4498830a53b1b2438148259126209294dd2970d8d4a663cc87d391061f4a94bc0310066178294ac2cb05154a4e35a86ad0e054a4636585f50e32148a947c54f251b140c28b528b803a00cc2085289863a040c095525b898e1a2c92d4499879a1262943c09309b20f34250528582da363e07f812a9b17362c6c786250c6236426c7cd970c4e363a6c5cd8d1b1618ac6c45283a50640bc2289026a50749ec818845520494a06173927f8f52222c3e3527d89be14f42d5527b88ce113c815527980d210f4376843aa4ef018c0798179010149d600480050002131c227852b084604f4939c7ff24e321bc3c2526f819a034401b4207840e0824363526d80d2136421d526b8126394c934c4db0941499e03487030dce1ba4221526581e605cc0f952638d221a64164926189c6035292fc5890979497635a86c10a89496e004800108a2108c92484f88e131b9c3845259898a13ea92bc17b063e04d241ec88b107949560b6925381fe04b2928c58909811c2e364870aa49f1c145c1524d8846492e27b92498ff215264458810844b043c11280368933024c26c84988a87152435b8542a48f39242be8e5284771b3c11985fc845308ec1148036a48b164438f428984160a22425c88f1095490e2c4871ea483121c2c1523f8ba21a9a448c893112148f6286850f006d48ee1818391070147fe8ff91e50c0e459291cc20b0596096291bc5950a0e15fa91ac4ef09ea3612237c41d08dd) (ReplayFast.packedGroup 6 0x3ac342932c816b1c3496682ab016a493c35986bb0c4602fc247869516f24a04987857aa69b19646f3457b811a2c1c053857b09394a060448f9926663c1c075868504024b946f2818b19752de631e86831c1d18e67838e4916ea038c94042aba49e1acc35d8623017e1c3434a8b72816b123c1558b5325ba4b3405a924f0d661aec31192c7091e02fc38686950c722dcc14b8e711cee114c99b8e2496e72dcc5bc865917014d2e3b9888b0ecd4d2602980aca68f115c79552cda5d24b329a2c08d008e02a29a0ccbd0cb232e2583cde519760624583533780ca01240b78080a59b02fc79180b5249e1acc35d8623091e1c3434a8f270d0a359c568c44f1e5502d692793290d661aec31180bf091e1c3422280b525ba21e49a08e671dee3c8c06e84d5268638dc03f86951e4e1a1456883a9259a4cda9a1c03b0e9e01c4122875b002a1d0c3fc8424a6834b1c05a8445249e02fc2478639055703ac06e8e76816b111492792c7091e02fc05a82ab25e218e2999c4d109aa3e12993c74b03164cf23a8d33316ea1ec43a787511c92200499353339d463c1c31e83c31972378c212818b0eab200c06187550ef91d3e3d487b10e861d443ad88010e9d0aae92782ab26521acc35d8623258e02fc999848ea67f1d2c99ec77701854cce3868695265d0aae04682cd051a0eb4155833904dd4cbe97892f31d4a3c8c7938e3709aa1a146f28cbb03164bd606187730eee1d0c3a5875b0ffa1d3e97a8070816b023492786b30d76188c96380bf091e1c34076807f016a4cbc34a874f26654cee06184250eee4ce643e87fca66f0b3435986ab0e0a385478d836726014cce04686b30d561c0c70a92cd04e24ccc166933585560a32999cf311e561bfc78d474f888a4ca403286bd0d661a147c48f2709aa0b343a782910a8200c40a55331867209c2997c4450c714cae3d88843100118e604493290d661aec311870d0d2a18e49958b750f521eb43a1874b0f8e1ddc99686851f123acc7d484d5039a030a996ce0f197609f4173532b81123c2c7518f0f09961a140e68e0f1976030c13e877b0f960b9a994c05f00c23c1231cc0890c72132c3428e0f1bca32ec13e82e70f8e1d0c3b987a901862dd40c58ea28c733c2c7c48b7509aa4ca205ac0ed011a111492786b30d76188c05f848f016a02e407586390e9e3c2c7c48b7526531ec43a88801084a109c1e185251f32217626d85b28e9f01947938f0b1f120b341d680d5064a136c1238f990f620f0c3a88801084918e607580b5011a18e442e874f1e4e3c2c1669315848a4b160fe829090bb023479682cd051a4b3415582708c7302d422292c51e1e2dd496687a91eb23ec47dc87430dfe19fc42e8638a58b02d435e86b30d561d3c5ba8f05259a3c4c3828f0d0a823bf437f85271b992dd610082448e9f03ac05c80b5088a1ea43d887430ea22174400874f259a3d347c68f930dfe19fc31c474f888a109c2938fa6891f493c05f8ef900be4c5c247808d258a035c3a78065258e4ba47538f1904022dd40238f3d01d23b1c0b98081088a4c547a1931b048a1ec43a8880126523ce421385271e814ca677c931b0d761acc9438f3b0c3618f42be8de2a62b019498a88010ea21ec4977832516f94c5698b805f262a137c26d8f391e76181c993c3c308492dd696682768e9f4b1406b80b7091e493c77c805f1d1e4ba478c820116ea38e40708ec7035e4b84753824301fa1ebc3a787850276054c93f4b75a49e02fc97493211df23c64100931700be1c4438686bb0d6609ac349861b1e8a0ae430182450f5a1d2c4368f3d0cfa2dd4332932584fa32ea990c6bf0d660d341d3531d878614b421452c5891e02349278ef9017e4c949748f190752034c98e92c526414c76100805f263a4b1c753931700be1eb43d8874b0ea21ddc40080c3039a3d0c98a8f3ca64b021c0448ea71e322d74166932380620a42990d31700be030c3bb874b0f5a4bbc19283ad059a3c64100931ca5df017c1218a5303fa3c641668290a58b023496292ef035e3b1a247c48f074d4b160e081c31d4e4b14747531f8a7a16ca98ec2452637180c7a253198d761acc30d448fa49e02fc2478f3ca62f134426a93139e764a1c79c448f9df24b7443c8f190402017c19282430f5a1d2c3bb8e69010a037c26580c326264b1c75381cd1e86021426587b10ea220043d58747100e4c5426d84df1e763ce431e84a70786123a98ac4cb00be16cc292853d1e823ce42278607084d4c4e977931182022d72987c6850cfe3eb25c0cb7516f619745c0530da50e3e3a985c0fb01fa2d7475253099d5e4a1c758530780ba038c0ad80c30ee61ddc3a1874b0eb61e0c982c06d000a04ea174c0eb09960ba2981c87d0f054c0669e8d350cba34ba1dccecb07723d3297fced307723d6297ec78325f721f43bb42e981861a143bd82e90f971d443e552f9a5ee3ae40e88e84a5ef07240e68e98a5eb002421252f3810e022475252f181d6038c72652ef9d4e072474752ed9d4a072474652b7811a06d495b477f91161dfa95ec0c3257a1d6a3c8c86f0f214b56105829096a30cdc1d340bfa5aa2d4405f87110e1a0b64975c2b925d30b341d452e78a82052a972c05f01861ddc3a583a70f5a0c9412152e394a64b8619283a69187230c3d452dfa5763eba5a8d2df074e2d4476b86bf0d66)) (q (ReplayFast.packedGroup 6 0x288e3358a528e970a6c14b8eda8e871e84332c87d0ebd18e631e8f068b3f134426a848f9e0e4a1c782428380ba030c97e8140816b493c05f848f016a167c1418f071d164d44049928700ba3c1426a92e91dee02241d383250752034c250803316ba3a8c0e480fd01861ddc3a587830282149429685b31e1d0a0e05a924f05064c82155c0eb01850a0e02f82830b3e02d405f848f249e1c3435d86b30cca09ac349861b0e863e8433f860307520b3479282ab0c711d0e135821706a6017c1c7928725e24b843a18b7304564c3c70b8a271bca32ec5f5866125820c040c5886d8626221c1c147e191261f823a1d28725c24ba497887430cfe4d0413e8f308e874d8402f8e17144e0aac3308e371e463a34798874308b23b149a183a91cce031c93f46658506167c247924f017e1c4438686bb0d661a4c30d86651de64ba433f860305723b6c1558b728ccb1aec355870d0bee09cc9b0871110da199497482b9144619fc32b8f31052a2dca511c09317020a5414d8f231cce3cc430380ed008e380405685e709663c82332c7110e1a1ecc33292eb16e521b603192871f42199433f86031702380496e85e701da011c7ba847301011d1e0ae8f9a8ccb0a4c14a88791e490b8622b8f9a850702d405f848f249e0a0c9ac8e8a8507493c247859f0d6602fc35d8665250e188c141870d0d264ae2141d24f0d661aec05f848f0b3e0e9c19280b505c2017433292870c4602241008a530f561d1c3da82830e1a1a4c9b2935705ba3e4c3038e0e8ccb1c3435d86b31e0e1a4c30d93571f410b869ae82e125d23c92170c05d074e0c9405f86bb0d66024c94386230752034c16684a11dee3c8c01984d50c0e2d746968a23048e4bb43d6874b0eee21b406182e10cc94b8e9438f88a5733c1c78992870cfe3c143008e0e93ef039c0718e2a8b3f4b8c2cf89f7040202fc31e92b900be022c24783a7064a0dc452987ab0e8e1ed414182db261734dc3968d38a5c702fc4fb863d26b6167c268808b091e493c97181c303924c9c14b930b0e1a1aec35986930c364d9416e8e0f0c063a040d78ebca6cb34b4980865b1a714c9e100805f264d4d861b783a6a6171c3435d86b30d26186c9ab8ed4a5c7017c06187770e961eb497149f7a6b64ae42cf805f017e1344045848f26c221e44fb930b1d8a070c06187770e961eb43a18e3704d63cc476d860326c707fc122474380be070c06187770e961eb43b987430eb6055403680071e62180c122530b817e123c05a84d10b3e4ae49ad936113ee21e4985805f0752031c06983a7064a0dbc0f9819f035a022c9768ea501861dd43bb87470e961e343c18191028215f429285b31e5927de43c89f6a6c34d6c95c859f00be02fc268808b016a123c388870d05264b7497482b904d63cc471b867f01c64b040e192ed035e3b129afc1c303923a7a9adc59f017e02d4247924f26b64d769748e8ca6b718f49acc70d0d761acc349861b1d364d5e33f86031c1d4ae605a92b8a6a70a547315277809249da9a7cc6d18d2196c630459f817e493c24792e91dee18f438686bb0d661a4c30d8f130cfe38743999300816b493c2cf80b48f673c1c3038f84816b02d492787b326a64d3c7835355911a1da2960d2c105cd4d3e92780bf250e4d3a9a9c0bf016a1ecc3019353250e3e829a9c0bf25c3181c3018f92a5033a8c7588607250e3aba3d9d2c7016a493c05f87b31d46180c75e47b3817e4a0405a924f0f664b829a8c0eb1e154b8631e92e11e1e15ec9a7cf0525f7180478947b3817e4a0431e84d1258e4bcc05a848f0e1a017c100860725f64d449a787b30e861f1c34182eb0e661a4c70e47b38ee61ecc061818b050d4d3e3868deb0cb64d3a9a8c0eb26614d3e3498de8a6633e242bd8fa8a65b39c42bd8e7ca64f0a0c3da87470f564b8a97dc0bf250218f4970c57d0e471c8c6f55281a58e4bcc05a80bf091e493c77b8ea500be181c79192870af627dc7928f2d09a207342be80c30eea1ddc3a3874b100e1eb494092e104854b3632d86571bd54a063038f23250e3c94268870d002a124c32b865d0d2a37b216fc051015102d696380bf091e493c05a92870af60b7c2cf8ef71e5a3a9479284d7011627dc02f857b1e5a073406187770e960e9c3d68325048d27de0758f268b3f0244166828d05220eb410f933085bf02d42bd92c7017e123c92782df0b3e18f49408ea313ee3c3a940c08900be08045ba8b7985061eac518c88d0f6927de05f924f091e02d42cf863d0d761acc2be861b1bc5167e044857b250e4b1c7588f071f3a073410084d716f24b9216fc0890af64a1c9638a310d0a19fc16e82df0b3e3ac47838f9d039a017c5ba84d725a119ae97d87ac8b3f18f47d4859f00be4b344fb459f89a218f47d480890b3e1d2c3d68b751e25167e3bb886d018619ac2cf8d12946315ec963928109a218f4332886d0e961eb45188f0f264b017c5ba4a318e1a1a4c5188de916ea4b362be8ea2a50302242bd9287258e3ac47838f9d00be2dd426b81cd0f5a1d2c3bb80c316f303ac7cc457b89be4c7a05ad2c7017e123c927870d0d761acc31192cd016a15ec34982aa8af71a149a082df04fa378c04493291e163e247598b7509aa4c9c3d642aba64a383a05ad2cd249e4ca435986bb0c464b1c05f848f0e1a02d47518b750f521d0c3e386951d66) (q (ReplayFast.packedGroup 6 0x4de61be8f328feb21f43fa48038fda200a9bac08d054e0a329b9d34b01854dc63ba80c2a6cb030c27e85490ee54b561648690a58b3c641be8f369c27024416542a581220a941474e0980b6036404e806f1bf319943b54d1381fa04ea660c37d050132d6044828098d72dfc0614c6985860a423f1c88f0fc52fce98187a0973f205c3f687708edf1eec421876e85bf1cbc69c42af811a03c415782de90db0e5443642cb84160b2c1484b939d321ca474e4b7f90de1de23acc759104120ce447883296f31cfc6fc481b8ef6030a1c9c88f10350ba618083148337066c5bf839305d1167638693588727167496442e9a6c23aac174839312cf31ac9b98cc287274d847558a3905d30e4c5bf93611d56066c192824f1d46017c4b382cf1d7e3a9c5bc83b51a720e74759899705d12de675f8ea70e1a3acc34a8b1f8d0a32fa4b3c05f1d4a4bcc1008b7914a50e4e9b08b7f03360e4c755859d25aa259c1298b1f16872d0c5974b1f9d4e3aac38886ab0d661c3415c825d045e3aa43828ebd075e349c9bc8d2c92cf3a9c75587110e1a259c15c825d1d520ebc51ccc6b1909259e58f8b2e8b3b1c443868091011a0af447f43939d462dfc75393611d56066c388870d0b3a3a7c1c98cc3165e25a44b38c85072e0ebc60686631d521eb41b7887d0f6e0a147528291040a0b04077927e87274d847518b7f1d4e3aac0cd839301d63aca1c9cc6b064a017c5c98395072628ec33187b10f52210c445877b0f8e0b9c33d8b9f1472030a5cfc4c30cea3afc2658eb28cc7017c3314b9380be266417187c910fa1eb4331ca5304864b14752459da6c22e4c751805f16fe3a9c755819b038a0ecc0738c85132e344c69c82e325860e6c3e484c30b3a21f475c87ad0af6091c9ab86631d7d2e4e7518eab0d7e1acc7428351065a31ac6064b7f83364d845cf86ab0d7e1aec359870d17263aac5bf82f518d62fcc1ca8e1d18d20d2412d82531d7a17dc70986251c1131a635586bb0e1a099c1b88ebd0bee387c3188e0897e72e7c5c98eab16fe31ac17682f50d7e1acc634825306922fcc75e4c698ce64d9475f4b7f97263aac5cf8b4396fe0e545a14b93973e1afc35992c7172609841a88c6b18d12c7e5bf839b163d31ae9ba8c6d072a3092634cb931eda2fcc3998b7f05ea316639e8e1c97e71aec35582670e1a17dc13086b31686349c17a82ed1a6a18949b88d2c97274b1c35f86b306962e7c5c982f516fe2c7c5a1839517e63a425c9c6bf0d660d2c5cf86ab0d761c345c98c251a6a34e41cd8e911e920cac77f825b0e0a17dc7b68d370c62349a5c9c6bf0d660d2c5cf8b93072a0e446364b938d7e1acc1a586ab1d222fcc58f8b93045e1c147b68c5918d618c46344b939e921c4435586bf0d660c8c5c983630e0e31aa5f9cf490e221aac35f86b306560d541ae8eff04b60c8c5f94b9f8e221aac35f86b319862cbc17a82ed197e32141d48cc1258e32d41a58c0d072e3a447a4832b06aa3bfc5cf825b064532d665f8cc30d561afc35d86b30e1a098413383510bee303465a83971eda189465c93718c36187c27086749983330c35586bb0e1a3aac1cb8c0d26e2099c1b88ebd0bee33043188cb4a6e33aac9b88ea8a6db1eb4529419b83364db29b9c39718194dc666187110d561afc3598397181a0d2412d83230e0a2e7c1b18cc0a6db330c3998c8483374d840cd4be386020c4a0cdd37117c63aac963936d03363cdc9b982671dc61ccc9bd537397c64dc475592c726da1ccc9b9419b97c63aac149936f03354dc69889370a6fb3d942688f6ea6df023c9b7419b9e3a0a5c0cd4bf38e0a2fca9b8c32517c63aac9af83ac97c74dd45f1536f851e4da60188b5c97c72f8c1c786bf0d664df41ca936f26d24b1c9b8536985263a949b4809126ed4df65f1838f052628ec9b692c71d4a4da49bbc1fd051d4dbe612837126154da6149870d1d4a0244147828d006a082c06982c3059e12847518ea71d7e3ac402f8243011613443d888430ef63acc34a80eb0d0a030c1ce8e1c97c70e3c9b7937526ee0e545f1937d26d209741338e291d463af4753805b01c6294c3d4888b0f8e0bac3458eb2a6fb3aa435586b30e0a3af469b86ff1d6d4de63138d3697c71c4435586bf0d761acc3868ea126f60c8c612834904a61c1475e85f726f22f8c5f4862717e54dee35586bb0e1a17dc6128369176a4de610d8d26a6ef1aac35d870d18da4de4750937b06d24dda9bdc7110d561afc35d870d06464dda9bcc38f0d7e1acc9bc83491d52096c75383af1a714de638682671d4e34e416e86991c394dde5fa821b0bee38229b7d36f26eb0e6c1c88d38a6df4b1c1c7936d072a4dba9b9d2c70d7e1acc9b8536fa58e1afc359936f26e30d2c612536fa58e4db461283710e5a34da9b6c6bf0d6631b41a583711a724dae39c8e1ea6d309b41358ea7052a3a820cdc19b1cd54d9e9888eaa8337023c08081b303354d861d4935f85aa0b1c05a52b781de4ada9aecea50c7a3ac2923d2471c514d6e38684e326b31a6433a53578d761acc9a9c61f0cf14c9e95780b4a6430f0c00b52ed81da4d12972c06525c94bae95782d901694b9619c814890db0c044364e87a6be3a140e08e86a5731ce45a4474b8e964d4c7334ef39e4a4a1c7914e0f81220b3414881fd25c92dce02f8a53048e181c7914a278186) (ReplayFast.packedGroup 6 0x4fa602d8291040a4fa47774f8188b211347c053d980b6134c99f805b0ffa1eb4212844d16ea3c02513c0e309a618149e4459d8b3a0b5406980cb0afa289c9f78f651ece127425084a3077a503a513c59d05a60b2406980cb0afa0734043805b144e508c943849d0942128c1de83c7285217fc338867b28623cf47c48f7901c6134c9ec5431839a021c02d80e50992503c0618f730ee6117c445942f902213e2a14c1cd010e50a479e8f891ef2038c269942d889a4bd2a14c1cd010e016c07284c9281e4eec782542380b63e6479d8f0701ca1324100941781864b443b985ff281b222c33887c727a319ec9e0c3b505d5289e2ce82cf019e15f40e6940c8b3b1c3c3868a270b3a024c9e0459d8b3a4f424b0c5bd12c1289e2ce94170afa073404384c309c213747c28f65144e3e641d693f701ca0c9407e93c4a82f15f4965941928230ea478e459d8e1e1c342ce809309ba4f06a08849c8b3b505c2ce857d039a008c043805b27ee3e6407e80e50992030c3b987750eee222c446887d0eb620443c687b50ffa1eb40c793c10cea19e433d85ff28563e149c88f07065a080412453c19f32039406680c909c23e1422993c128460a02a0bc57d039a021c99094170126137401484a0a77f0a5c9df459d80ca008c387870d282e50a404984dd093a128406a83c70b3a1302a14c57d039a021c02d8f9901ca132406187730eee222c43e88110ffa1eb4a1486750cf219ec2ff942b1f0a4e445ba8f06a8571324072805b08a613f42ca8426a853021c2be8f9901ca073402d84c901861ddc43e87fd0eea22343da878d0ee6222c408875b00ca033406484e11f0a114c9e082812846063c07d8013000a509e211806f284b14940a9814aa783016c9e05423833e1c3c3868293284602a40578053096d508e7cc84c90e1e1c3425e8e730136326c2cb84f6a82f15f40e6808726425064a06d40d1de54c867cc8f25099202441658291281607f4a0b402383160634011942305aa4c847b55423a64250861d48f6aa83f19ec175541d805203529e8c57d25970ea47b240238046021c9e8809309ba127425084a3077a507416a8f6725964fbaa0ec70d27a2024c26e849d0e1e504625083c7098200a406a859d81e216729e8c0230afa4abc7b240238afa0df4a088027004600a406780d105224f42990c08706fa3cb404882cb059e50641488f0f1f3a07f41028eef007a3ea402d80e5098a4b4406185ff0eea19e444684e10e8a4c847c74a279f321324513541b8682187a513c05b1eca3e6416a80e5075a0c941a08a271e0d50462be818b010e0df4a0893ed01220b2c167829103fa505ca0cc091059e0a4401a84dd0941505e02d8f851f323c1c27080e50992505633c94138bfe4b42a08c37d03165036a0684d30afa021c387870d2816024c26e849d0942128c1de83c7098203bca0780d5059e3c9aa05c05b1e4a3e6404882cf01ca502aa06c4d30afa021ca06809309ba127425084a3006a0ef4a078f27059e0a42a07c0872597039422992caa81b016c7668f251f32038404882cf28170a4422982051dd24fa6061803d27d150269c88f88a80f3eec2968e9ca80b3daca01c7231ec9500674e8f6f01fa4ffe1be8194a7fb3a4474a93cb27b54fee3bc886f107e3c747628f2d1e661ca49fcc5a30b723caa9c7c729271d4f361be93cca7ef3a642be8e94a7eb3eec2be92b2a7e73a742688e94a7e3384c791939127e11d2643e8748a7e33bcc2688f32a7df3d8c7b592870afa3d929f6cef30afa3cb29ebc4a127ae0f1c7b04b93a5e64fb4658819501fa2e4a9f6d37906fa3a3479687290a5a169a9f5c0c327d31dcc445875b00e14f9e251849ca7cb128c27b53e380b6055409e53e180b64f629efc05b007201c29eec19b26ba3afa9edc63d09252bfe394857d15fd4f6606193d78ee6222c3ad805b27ab00fc2268070a7a71df406153d189423c929b2c5bd26c94f3e3328814a79b18f43928cc2a7970df40098015032a122c14353c988b24bd602d92f4a78f4a1c7ce53c58a5a0a0a999d3331f2e13347d153c38ee6030a9e0c00700e14efe1d9837d16494ef69798ea5277708049685309899e134c98452bf81860ecc95f82eaa773114c27e53b786fa329a9dac2f505194c369868f9ca7571d6c9d5538d8c0e4e321dbc72906fa0edc1d053b38c7a32aa968d2d104891c8e31e8722a763210c3d88244a713134426a9388a75f18f478e53ad8caa02d29d5c43d088a01c2447c6031ed921de44788770d4d4ea6100837d05260a029c5d38b274f0e441cb8cb0a74b307468b839b18f94e6602d9398873f0df41cf47c98cca1f229d1d2bd00e54e862e585aca73f03849cec05b00e54e6e29285b50b594e6601e806ca72f05540708adaa72b17fc33c53939e660a9477a49df8e1e1acc35e808901163b147928ef3250e14b42a585c71e4e16f44ef53918c2a19e29c7c63d1f394e362268424a60b16f427e4adb80b64c1442187b1048600440038adaa60b016c3b1878726094ad626b92b48cd719ac123538b98a60e5460353899d9a4a1c76552d381864b4c0f55387899e030a9c2cf37065a3a3a9c1c96719092d7e00b80c316be1d129c0c8430f75079676e8f19012207929bfc2c90cf14de69bc8ebe854b0814152537b8ffa108a3cac1cb010e13fc40b87ed0efa1e54061818f0996)))) (q (q (ReplayFast.packedGroup 6 0x3dbc04980d309420f1c1de9287256a0734043805b01861dcc3bb888b10fa1d6c3fe938d058e50d49ec860727aa3c029c6c0231ede016c9f78eff271a3d825b9c09301a612841e383bd0d664a1c35d862304f64ad40e6808700b60e3c1be82d716e6030c07292e31f5e1ca465e86071e152dce35986bb0c462dcc3948cbd1986195c1788cc496e71ddc43e87fd0d661aec31192b500b63c5c7cb8f8316e611342cd8422a81f503ca10944581c603947b3837f1e7950d605a8f62a843008c95a8087039a2c14a078f6f00b6030c3bb887d0f5a1ff43b9888b102204ec9439435288a5082a23c60706fe3bfaa10c087039a016c0619421288151169438b0b283950d6a1a8f88a8435084a0e544187523bfaa10c77b108621c43039420a87b0c941d6543580b63c2c7b382010c0e0eb41928248a83b0ea47b1540f804604ec58281cd010e0df4a0e940ea85b0f1c07884c0a83b1ca466186b3250e1aec3118cbd0cae33143868690a81f503c0728faea81f3c5c35992870d76188c95a805b01861dcc3bb888b10fa20443fe92871f2e4ad45b98b0b1f5d4cfea0e84a09617016c2298b0a96e732f4586c6051f7d2c2e049859b0b2e108c27b83bd0946127a582cb0d160a2c1e709924f1e392c160118b0d1ede04ec04992b5039a021c5b98b0501a60b3416184a127de3bfc79b83c70c0e038ca168f60960b2dcc0118b0d1ede04ec9268093052200d424f84a3051a0a4c35992870d76188c95a81cd010e016c38680c30ee6222c3b38811161e50d42599375014e1a545858597160a2c1c27d8f0b0c0e3e22582c6590cb64d040c48b049edf02fc7b74b73961a04ec9438023256a0734043805b1e663bdc78e940f249a4cfc5b9540fa7da04ec04980d3093a128425183bd281d2dce3d683ad064a2dca586c13b0126008c95a81cd010e016c58680d309420f1ca1e8e13058a4fb47908f19007e113407193eaa87b04ec0498b0d01a6128401a943d05860a3ca20944381c6039479e544180461acc09d92870d76188c04984a1078e127495a81cd010e016c061877311161d6ca1f872916171c3c38684c10d2a029c5858189198632f432b8cc4a87f016c7cb93d51f0550f609d8093161a034c25083bd093a128c9f6940fa81e3c9a586c023249a2c34709943927d950ee943870d0d224eaaa1cce131e4e4ad404381cd00b6030c3bd884310e23ccc3949421286f180479854218d0219a2926c0e301b203947938f3d26ea39da586c0230d6604ec94386bb0c46024c95a81cd010e016c38680c30ee6222c3b3924d0e5250841468291052600d424f84a3161a06246618cbd0cae331434a9375286a2c3e01d80a0961b128c149805b01861dcc44587670d661aec311870d014650d49ba80a70d2a2c2e5878b0d0cae2c2aa1ace771cca39c422994238c0e4bd2a10c72900464ad404381cd00b6030c3bd884310e24fb477b86070cd21a04793524d8126021c799828d05220a4c01a8205093e3bd4251924d007a0284741541781861dec42188710d0619a29e0c6011f414eae66186bb0d66331432b89738c3232f21d0cfa30d761acc9d5413b804615f495a81cd010e016c7cc80e50276030c3bc886f0fd60e84792897326be3d924b9c0c70afa3e647d1870d06fa1ca49e082c512e54f062be94171f454eae31187b319790e8695a8087039a3e64072805b01861dcc44587c71f460b341618f651e761a149e0413b8afa3e6407280231f464ad40e6808700b604ec2ce8f2501861ddc3bc887d10de1eb43f583a100ce4eac9278f64a7573e647d1870d06fa1ca44ba80d5076e03dc4b9c6951e761a1466243b79f321c3c2e38ecd0b7a32ca1d0cf0707423d941d6832528450e860e6837d0e520edc4ba897307423b3406a80f7076a3cea2cec05b01220b2c1488f07004e00d40fe82051dd2030c01e877325a2222c2ff93ab0f6504ee2be8f9901ca008c95a81cd010e016c272841b0b3a3c94061877710fa1e0c3d6942127de0eb419294231e0e0d0419b93f71e9e03f40ad813aa847016c52954218afa3e8c7cc870d06fa1ca43488cc50cfa3e82a0bc37d039a1ca41d1857d0e1e3c1c1db832d064e3b349fb8f4f02ea3df62e181fa8b3b034406680230afa4ad40e6808700b60b2c1488f07006207f41028ee9018600f43b98777111621f43ad87ad00da090c0a9832502920eb49fb832d1ec9008e2ce802301264a1c26e849d09423e3c25183bd078e3df401f844d1f52021c02d80e5098e505c16a8f6b03964faaa0bc4c701ca19d433c867b0bfe13e49249430a81b18147dc40238b3a3e74043805b1f520394262802301a60b2416982d5059e3d0c7878f6b1e5a08040e59416a77750343b953498f8e4f02011c59d1f52008ca118f2d2692072ca1053498cf217fc2ce8f9d098a0394043805b269250a47c7939127763c3aa14c4c500b60f0ca1454338cf217fc26280e5010e016c06187750eee223443e878d0f6a1ff43d693cb28623e3c9c88b751e1d50c602d942988a61092a11c6750e1a02441468291004e035417b8698804716747ce8fa9004650829a4cf9d098a0394043805b0ea9008e2ce84e11f1e114c1e180c9019a13140728023010e016c0e593e91e5a030c3b987750eee222c446887d10221ed43fe84250bfe19cc33d84f90946121c25284a7050a3df473e82932691) (q (ReplayFast.packedGroup 6 0x108c214844d0c0e3c02790c4db0b5e16d404984a1078e0ef424e84a309023bcc79092b1089a1fe4445881109ee3c9a4b3d45512ce132c2688f9892cf51540e58023010e016c061877710fa1ff43c189671c263c9476c8f230af6137c74685b301fa149409e815d1e554ac602d85b30a4a4d1c2114ed99c263c9ca1b942892cf51540e5802328a6061c76c80230396021c02d80c30eee21f43c189671d13016c782857b09be3a2c2d980fd0a4a04f40ae8f0c92cf024402d80c30eee21f43c1877311161f1c1c786bf0d664ba406780d30b661494773857b06a23d04744828f05260b8c17389670cae1964a0b4e898eee21f43d6877311161d6c02d803503fa081412282430bfe0cb49588e89088a4f527a0c05b270a3d04747815d027d3b9e048877710fa1eb43b9888b0f8e1d6c02d8f3928b60a4c147803103fa08141218ee7064a0cb49cc8e9302a60522a2dc2e70d0a3e22974c0910e221c3c386828d05220a4c013820505824ba426f85af01aa03bc2e552e98ee6222c3e38f39076a0b8a76cc091010e072c02d80c30eee21f43d687fd0ee6222c3ad841b07463c1c3d98245048e07f400a8007064a0cb4148842900da3a54067852525d10e8e043805b01861ddc43e87fd07860e8c76c80d30b661494a2d84229db302443b9888b0eb6016c14882051db200f4038945b88ae3c321d1c3c30122016c061877710fa1ff430384290a4a16cc069829103fa4b420c3c091010e016c061802305860a945b9828d05220a4c01381fd030e51641d18f84a8b31c3c26f85af01aa398e07b85ca87471dd444687450ee6222c3b3808700b63b9c738803d0745061e043805b01861dd444687450ee6222c3b38e63007a515c7838e650786061aa2bc05b2841398e3ba888d0e8a1dcc4458767010e016c7748e63078600ec0c3c1870139514e04381cb00b6030c3bb887d0ffa3c9477b94571e4615ec26f94531d19515e30394291e4d5156011924d1f464b64799809105963c5c0e5808700b6030c3b98777111621f43ad87fd266a3e5c2bd84df1d3a514e2d980fd065a1494141533587864cd4a28c4571f6d4cd6048805b084601c4292803b007a16cc7418ef501a64cd2a21c77710fa1eb43b9888b0eb63ccc04882cb1e2e016c9c982c303fe4e64148824302a6009c0188325065a052474e524d8396021c27185af0b6a510c70982d3272219d4791944d0cf6493479887f908b2222c40884fd1e4d510e27181cb0d06510ca26857b286a3bdc7958e8d289f057456dc32d15b55136a248f85289713147c45449899a131c7cc54438d06138c0e5808700b6030c3bb887d0ffa1eb4926943b1e464c541679394a877138c2d985250396021c2bd94351dee04ec74654358e1a0b3c9ac531580b63c147918091059e4c52926c4e30b66149402d940b078610a421185ff08ae19e41678f2a8d07138c2d985250b5e072c043870f0d761acc16486790c3e01a42bd85cb01ee03540488f251dee3c9c74684c5027703f419682828047008c09d8683249a4bd44b98f6aa843181c96852f5a842021c0e5837d25e9331638686850d2a331432e8cbea5eb4a1ca1a8fbb1f1e135402d80c30ee6222c3bb887d0ffa1dd444687b510223ea497a94310c023ee297ac093077a005424f8287094650ec32c84f8a5d3054c0a7524d804604ec7dd8683250e3e3c26a8093010e3cb41658f0f0c0e49349748f6b03964bd2926c13b1e5a038c92682c31e854bd6a1a928725ea3e3aa1ad2871f1e114c7d4468382761a0ca10c0e51f51503e7878fbb0d761acc7c793758c464d263038cb896e70b0c9ba468382763e743418f6b004625ce1bf80b48d07008c09d8fbb0d06384c9e68f2c8d07008c09d8fbb09a2021c0e5805b01861dd444687b51e1e1a0c796863d06fa080414346838276008c7dd84d1010e072c02d80c312e63d0c3418b0581861dcc445934892e702443ba888d0e8a1dcc44587670276021c02d82c326ea0a341488e7d052607f401d83a3961e02742428187830e005a09dc02302762c145b983a312e60394585d24f1ecd25ce582802302762dcc1d18f6f256a0734043805b01861dcc3bb877b111621f442188110ffa21c44b9924f1e6e4fbc7b3866796161a143f5866692e7008c95a8b0502762dcc1d189731edd4f961bf8f668fd7024c02d84532756195c3f553ab88a6024c02d93aa92e70b1404381cd12e64f661d48f6692e70b14943941d00b6030c3b9888b10221ddc43e87fd0126114c34087eb89fa13e42ca84a308460ef424f43a3839a021c1be83a3058a510c1d182c5256a016c06187eb0ee61ddc394888b10fa20443fe93d887474a1c1d180e51f5e1ca44b980e5250e3e243008fac92e71aec3598972a7b34f6438686951e7a4c3c66253d999864a1c04992b500b61c3434a8cc50cae1a1479c8453275750c421383bd0b2a4f9424f47eba56a016c061877710fa1ff43b9888b10224a1c3868f971e8e3ebc585869525ae33121d1d2b500b6030c3bd884310e24a1c38683a30e52330c3f586570d2233123f5c6690cf64eaa1d1d2b500b6030c3bc886f0fd61ddc43e87fd0ee6222c408875b00ce4a1c7cb8faf1616114c1d18325271a17fc12c82031dea4f5601e8070a71b114c97a4b73960a04ec011940f16e64e3407180e51ece0b1c79e538d804604ec582940f16e6) (ReplayFast.packedGroup 6 0x5074069828527b20a1401184e31ede136c261808700b61c3422981870d021a543a8924f1eca3cdc31e8685197e38740c580c30ee6222c40892cb8e6213f27dac77710fa1ff43b9888b1022114c02d83c32852108c30385251df216b43428fb48d030a1401184db0d022c1e1bf8f648d031a04142802309c63dbc0c384df0e1a18f46618b071972196c3488cbe960f1aec35986188d03008c26d80d3050a4b2c2618087050a008c2718f6f00b6062c061877710fa1ff43b9888b1022114c1e184230a4a16b42da868109f91d46142802309c63dbc0c3845309b6137c26180870306016c03586bb0d66188c58392fb0f661d4297dc02309c61acc26f86bb0c460a147b7863d1972181c97d4b07850a008c2718f6f030e136c26180d3010e016c0c580c30eee21f43fe87ad288208043039429049250f47b24187850a2c1c01184e30e1a061c34a8453050a3dbc26d84df0986034c06681830d761acc3118adb051a0a4c1d1818b19324cbe3038cc51df132669a08cba8747021c02d83a31e76325e34292c095b7016c0358f191dee181c997418781a60a140c38e132821061e142802309c63dbc26d84df01a61aec3598623030e4b2c3b48adb16e60dfc78e4adb850a0dfc73547698e1e1c3404a84a7097a326464d865d192d061e14280230986034c043818b03121da41c7818716e650420c3c2850046138c7b784db0986061c7334769850a008c2718f6f09b6130c0c38f24871f00ec1e184a7013e1dac3b4887d111a1ff44098ee6850b008c14280d701c603640728f3d26a60df473b808d15b6323ca2e92e3071d4dd6196863d18190e3e647838f0b261afc3598f891f324cc4a0a8f0b00d20d441969417181a18f47d74c8f89be3e2256dc28501b2039473b808d01c63cf49a9837d01ae01ac35d86b308362b6ca2e8f7926ea3ebc311849d1e1612cc3038f8108ee323aa2ec067058a035256dc02309b62b6a9bac41b1ef21a367cc8faf0c7a1a329a9ce7716e63c9a974cf3316e63a0a7bcc6bb0d664d4a56dc28501ca036407180231e423e6479e8e7716e6259e9e68f268d1b106c35d86b326ea3c2a142c023050a120426d85af15b6259c346944925c61d7e38684cb268e4aca346c0930046136c25083c7250e3dcc2d785b5005212742518f79282e3ce4971803f00b6117c038875f10fa205434684fe9ef31204974496795b6008c14284db0b5e259c38684d5098e3ebc3a082d328924d623a0c09309b612841e383bd006600a4043805b1e163de4100803f089a01c43ad888b0e821ea400b8a5301fa0c941938e97029205c47a9545b88be13daa24c09309420f1c014849d0e1a0b1406a80f124a12b6e14280930046136c25083c7250e16bc24e84a3077a16cc29280870396016c0618773111620443bb887d0ffa2b6c2da92e31f1a11a427b4adb80b63e0421142858396008c14284c32892516c7c2857b1d2a3e6c0ae8adb27223e8c2658f98a7230b4c9c84adb9d2a2b6c783545b8046259c142944909860df426884c50912516c7d782d32811516e1c786bf0d663e242bd8351270551561d98c84a82f1aec35982c90cf2516430f474780e61d0c0f5428592ce072c011808700b6030c3bb887d0f060a14a0b93cd1f0a15ec26f8e950b6603f429287470279505e14280870396016c061877710fa1e0c3b9888b1022008c9dc85b30a4a4f44a1b8e89282e04ec7c2857b1d2950de2d785b505a63e4c9ad53d1a77216cc292805b27a203f409e815d1f6d3e4e1629409272219d433d84fd08d63e4aa0bc023277216bc2da85b30a4a259c04381cb00b6030c3bb887d0f061dd444687b50ee6222c408837d0b263a241008287090e04ec9e893d50ce219ec92c9415a6623a5a9eac05b28254f467cb857b1d3904ee0e5808702754f0602d9414a773137c2718f96850b259c14293cd1f32114c04381cb00b6030c3bb887d0ffa1dcc445875b270a4f04a18538580b600240384fb58b6a13f2142c0230e1a4ee47da82851f46138c9a3c2d326b10a164b380870396016c061877710fa1ff43ba888d0f6a1e3401193cb050a034c16993850b653ed69dc8967010e072c02d80c30eee21f43d6877311161f1c0118fb51f463c1c79d84e316ea17fc9e886709f6b259c04381cb00b6030c3bb887d0ffa1dd444687b50f1a1dcc445881106fa008c9e593471e4216cc292842308b2115c7da53b9810e072c02d80c30ee6222c408802327aa0b141428fa309c619d42d7867b1f3216d49dc428592ce021c0e5805b01861ddc43e87fd0eea22343da878d0ee6222c408875b06fa008c9e592b108a63b9c21184a3090e129c29293df12d20a142d982930192138c0568e82a7ab106c01186bb0d664f547d184e326a70b249a953d592ce021c0e5805b01861ddc43e87fd0eea22343da878d0ee6222c408837d00464f2c9a38f21256216cc16493858a4a5144211534780b6114c7738423090e149414385b30402138c78b52b180b63c842d98525084610a422b85ff0cf23eda790c4e31f5d3b9e02d845308464e6c27b49678396008c043896709023b9c790941925624ba695984cb25c54ac626a84c71f5d3c862408ef31e03131c7934ee789b616cc292809309420f1c1de8029006a4a1c02d8f210596506414882c301861dcc3bb888b10fa1d6c3fe943f1e023b9c7824f0180b6))) (q (ReplayFast.packedGroup 6 0x328c408859909f93a060e58023010e016c0618775111a201c982846b1f423cc424684a706fa3a044ae80f101a94c1602d80c30ee6222c3ad8071000e4b425c9c1cb010e016c004801317263c3c789846b260a030aa2fc091051a4ed617b80d4a60b008c043805b0ee61dd4445888d0eb620443c6806f09fa4c140c881530b6a3b0c0cf80f703e92e4e00a81cb010e016c9684723883e008c043805b019a034c2618b931ed63d8c0e6928709c23d947b780c30ee61dd4445888d0ece201c7b98009276a1c8c78e53b596e60a347358293094e02827b9d3db091a3c742538b731cd52e4e261841f0046021c02d81cb1726030c3ba8779111a21bc403883f1ee64a1c9da93e928be518c1be93db196251963948f9ca8c71c3c38694610e52168c276848d1b063bcc5b984bca8c33e74796848d16e6129c73e545f883e016c0118b930986021c0e580c327d23dcc3bc886f107e517c9da8469088a1ddc43e87ad01a20ef400a94610a4a10fc2ff8244a8c3072c26185a71f614fa63ba888d0f6a1e340e580872566510c9e593e8a8bf072c2618f0f288e3c5a9dad2870ef221bc41f8775111a201c0e584c300464ea49f493b5288f1ca4a1ec5bb0b454ed60e584c301a60334011808727694fa63ba888d100e1e340e584c30192033401180872566510c246837d0946129425381931f063a0c0cf805301554ed69f48f9d27b63cb22d3c7290b4d4ea63b9888b0eb64e127b9c0d3019a008c35d86b31f1e3e5c3118729196237ac6f3837d0cae3c8c9da8dec9727072c26180d3019a021c26e84e11f0a3c1406187730eea222c44687670f1a1ed44038493091a00249e584979e462dcc1468e7105260282249c0c9019a021c25184a5094e3dcc7388b7300a63c8c9d480ac883f008c043805b0d761acc20d84c708a6125c7bc8623083e3dac77f8f6f039a181c0618de71bc61dcc3bb8659111621f440887fd09fa1664a0e441f8836125c7bc8453098e008c043818300b61afc35981cb01861dd43bb8779111a21f4437878d0ffa20fca0e8525092603dc20f8093094200a401980d505862e4c0a8814b02ea0d2220fc77710fa1ff43ba888d100e1acc20d86bb0c46131c0118087083e50c4a1e87b30c0e1234a22d3db094e510677b8b731cc950f67dd85271f6d107e1e1841f1f3a3e8c6ebc7291bcd124e02d84c708a6106c7bc877710fa1ff4a0e8775111a201c3c68773111620443ad81cb0d661aec3118023276e124c049849d0942128c1de84f9259a50c2249c70f0b8e114c263841b0046021c6eb94310f66181c2498f0f1d86195c98253b78e1e171c0118fbb1dae510c2de93b69baf008c043805b0012004c1e1841f00de064476681dd1bad507620d8423084e0ef41e18f0d0f663e8a24bc453098e106c011808700b61aec35984971ed63bfc0e6941d1ede188c30380c31bce378c3b987770cb2222c43e88110ffa13f42cc8426a83b131c043805b09ba3d943aa9429281718147b653ad9cd62dcc78e4b0b819207ea4b9c05b0eea1ddc446887d0f1a1ff40c38422892f114c20d802300d611f46468d57072a333a142c2850c0a3c3c2968e8a850b3ee42968e9a830f072c011808700260f0c0ca837d2815008e1429445030e008c9d6837f0045061e1428023255e3dba011c2851ece125c0c3828512e62c2c7b784cb249e008a585c2d3272250724b9c28516163dbc26589730047125c01181870b661494142808700b64e8e7b1857b1d223da407e81c902ba4bf606192fd02792c2e0118285030e1d4424b93591ec62c2c94384c51ec94d66386934785aa4d62585c49700460a14043805b1ec615ec7488f690392057423493a28ea316cc387870d1ef20b24034928728b219e4046843506fe39ac25e8f6d1eca129c23589a8892f0a1424b8b0b0ea14cbe38693468ea3125c3a88285265e02d47b3535788364d5aa08c3bd07863c347cc532f892e106c0c3828526ae0b547b344978ea2008c0c385af0b6a16cc2928285010e016c2638453092e4bec7b7924f1e6e1a1427e8815102e21f43f687fd0efa109c061818b19894bee1699340892f114c26387510046061c2d785b50b661494142808700b64f647b792fb0316030c7da8496a5f71acc20d86bb0c464cbc97d53d988a6131c02d934105aa0b3c78e8eff04023a1c21183bd07863c347b24e878ff22004445884310221ec427e82450cf617fc3384751850a1d449f24e63830607047438ec9160f0d041d647518ea2008c0c385af28920a14583805b030e008c2d985250b5e16d43a88453098e021c38783c308461fe43fe888b10fa20443bb84f7090e030c0c589691cc651729a0c4c70cea19e433d92498bfe49223a8c2850ea24f9270ec4d5083616cc292805b1c3a0ef41e18f0d0f660b842134f0d8126128270ec4d50b66149402d84230852115c3038f0c8ea30a1420d81871ef23dbca23805b030e008c2d985250b5e16d4142841b1ef23dbc2298e1d092e135435986bb0c46021c3a892fb89aa4d04924c427249213f224bc4d508361dcc3bb888b10fa20443fe84f70846109c25183bd092e1eca70ec453050a106c0c38f791ede135435986bb0c46008c2d785b50b661494043805b0786108c3fc87fd111621f4408877709fa13dc24386810ea3062c06146818cf6330c32d8c98830f034c142802309be) (q (ReplayFast.packedGroup 6 0x329c2cc8ca28cd727c433581cb0ea2137c7b1466b93e20874709866b00462d9478e8f631ede4a1c26f940496cb0874709866b010e016c061877910de20fc4f880230e1a4fa4a238afd06fa32ac65886590d2232b257ecf2d09be3c8a4f8c66b043a0b147098023010e27c40e58e630ea23c747b784db1eca18f46558185071e2bf40da8e6a93e319ac011808700b6030c4f88775111a201c5b28f6b1ede136c7b283c31ee52d9610e866b010e016c0618775111a1e343b9888b0eb627c4229802328d22bfe7098f2d09b6280e3bb887d0ffa384ca218ed91e4927c6335808713e23dbc9c686011ed927c6043805b01861dd4446878d0ee6222c3ad841b0b26139422980cd004627c41be8cb127c232340c981950e523e0c0cf80fb000a0f1c037849f02a6015c1fd812c93e350e410e466b843a384c01184e309c21d4433587a79ec63c8c9d18f8e8ea3072c0e68f6a8cd7021c02d80c308a61374271821d058a384c011808700b61dcc3ba8187111622342ff875b10221e3433993df0cf613e427e866b1ed651a4796466b894613740c385ff0ce6114c06480cd0cd61c8c7b284a70cc239aa391c02312e60df42cc8cb08cd7128c26e81870bfe19cc06480cd010e4c842538e670cc30bd405641878eee21f43fe8775111a1e34a149431030e3d9210ec37f0439107e33580c2843b107c10e8f668b4f02449d789fa8b3b3dbc77f86bb0d66106c303862313e227d46f18ca91bce035432c82c31bca3c74177827d16c9087620f80230d7e1acc10e84c30b3a1c8c2d38f89250e15ec1a893f31f5e167c1968c530cc2313a2d3c4d51f5d1676261859d256a3eec26a84d1278e280a2cec4c31ef24a1c7d484cf1f3108760e5841f0046021c02d821d0b3a1c8c061877710fa1ff43c185a71c3a3a2410e841f0b3a072c043805b00461c8c061877710fa1ff43c185a71c3a16cc2928593027650522d3c5b30a4a016c9e894512839167601186bb0d66137c2718f21191e3c2c31186071952379c1ca8d10843b107c78581cb010e016c20f821d0ea2030c3bc886f107e008c3d392871f5e16741be8cab271e32c22ced2870836072c0438fa90b4e3bcc161859c8b4f01a40e580230e52169c50385a315fe035416180230d663cac94e85571bdd2bfe0c187110e1e03c407b93531d9e06fc0d08afe8f4f008c35d86b30c46280ca22860713e2378c6548de706fa1ca432c8f2d1d0237923a8cf79059219d4034945f1e163c9c10093c0843b072c20f8023010e016c06680d30ea2030c3b9888b0ece1d6c3d38fa91f5e1ca4658837d1e4e4d4c1528291051a00ec776801f006207f41499399043a02740a98311033e04aaa22c0231f76510c9d1c37d0e4e32c23a8c1cb083e021c02d84dd09c23e647858f890786030c3bb887d0ffa124c21284571f4d124e3028fac883f107c24993a30986131c26584c50ea24aca9d1c4931dfe107c011808700b651142d985af0ea214942da8f6f27461aec359841b08a63b9c30386230ff2379c6f1888b0cb2204427e54458046021c26f84e309b63d8c7b78f650c0e0f0ca148f73284b1fec9c2c88d100d124e20f80230926130c26384cb098a1c8c95944938396107c011808700b61c3c24985b30b5e149439180c30eea1ddc446887d0f1a1ed440387fd0f063b9c9c293d11d1201a4943857b02764ff42e5945301ee508e04882c301a94e162d9852500461c8c04381cb00b6030c3bb887d0ffa3b9c3ba888d100e1dcc44588110eb616bc2da8f971f1a11a427b84a3270a3e14a09c09309394e160118087270a129c9ed8e7116e63c8a773c05b08a65072391cf79059201a494394590d06125e1be895c8927072c20f8023010e016c26f84e309b6030c3b987750eee222c446887d1022201c3fe84931e0a3c1c78b83c3288a3b9a249c0870396016c0618775111a201c3da877311161d9c26d84df01a60334011872308a64ee47c284930922123431e8009092d1c8e04381cb00b6030c3ba888d100e1ed43b9888b0eb61acc27186bb09be188c26d80d100461c8c7c2849317274e142464723810e072c02d80c30eee21f43fe8775111a1e343b9888b0eb6008c391837d032a32a407d8013000a03f4303842300de509474e4723810e072c02d80c32846510a20fc023010e016c20f872327522e4c7b58eff1ec6073403492871eca51947b780c30ee61dd4445888d0eb6201c7b983bd002a4e142229412a8cb0b2433c85ff1eda518e2359304a7531324262930c9727072c391841f0046021c02d8b9301861de4437883f140601a49d48f0f1e2e1ca46588a070b460df42de8ef71d860b0ca30c0f701a94ea694380870396016c0618775111a201c01193a908d25184a31837d196251947db54638ef221bc41f8775111a201c0e58023010e518ca215461888a01a404381cb00b60ef400a9413a82610f29d4c775111a1e343b9888b0eb6072c011808700b64ea4a30946986fa519e0ca800500e151969ed9464a8c34a1c034877910de20fc3ba888d100e072c01180872886518439485a30b6e3cac161859d28be12342798dec94071aec3598f8f1f2e188c3948de7196237ac501865706fa37b47918e818586517a5c9c1cb0046021c02d8f79059219d433c8069250e19ec2ff945f17263a047878f131dee11ac1be80c3196232343b984351116) (ReplayFast.packedGroup 6 0x13f439485b50b5e3cb2039c1850e1a061c34a81e50836008c043805b0d761acc31180730186072c7b789731e6d01ce20d86b30d76188c386869508a61dcc3bb888b10fa1d6c3fe87ad1dce14942d982e112e6501c032807292e71a1456d40738a4a016c78b940700e201cc003815304860c940a742e188361acc35d86231e6e3be47a38f430e52181c6f3418783ca06143869347030a0794997818703961d442d985af0a4a16d49ec418783ca114c043805b030e030c3b987750eee222c446887d0eb61e343fe87ad191e0df477f930514a601c403985ff064a00240a986790846033c2928139029e3a420c3c2e103ca114c043805b01860e8ca0c82cf272a061a1d1c08700b6030c3bb887d0f5a1dd4446878d0ee6222c3e3875b00463bdc78e930500e217fc00280070ce20654121867b07220baa170c1851e6e3c64a0c82cf249a25cc7a141e5830a008c38681e51c260b849278695160e0e8c0e587511ede3c7426d86851cc73d9431e8de88747008c0c281e51c260b84927870d0d2a2c1c229808700b6030c3b987750eee222c446887d0eb620443c687fd0746323c1be8f6f0d0a4b2c6f64c8f8046021c02d9466960f4b147a38cab19621c8e32c8cac87471c3434a8f1d1e323ccc3428ded1bd21ca432e8f2d2852136c79242e183ca034c27182e10ea22c1c97b42e181a60ea426e84e30192034c06684530046021c02d82e101861dcc3ba8187111622342ff875b10221e3433993df0cf613f427c84a307463e747b584a706fa39f40c9819f01550e8e22985b70e463da2170c4dd09c607947098453010e016c78e82e11e590796229841b030a008c35d86b30e1a323c34a862303ca072c7b78adb0d0a0e8c79b4adb9bda37a432e8de48747016c77c8e630c0e1d3a0f2c185191e02d40c28c8f03ca09ec043805b0186106c35986bb0c461c3434a845315b60e8c7878eff1e2e136c1be8fb50f66326256dc27b00460e8c77f8a031e2d0e8e043805b01861dd4446878d0ee6222c3ad802303064c140388607000a3dbc9bc819483cb1c34388818501a603340c18453191e2b6c1468291040a0b0414980350836021c02d80c30ee61ddc445887d0eb620443fe81e51db213941d193351f453b66229841b093e128c25984f90d0a50fa56dc41b0d661aec311870d0d2a2b6c79941e59df207947a381ff28ad323e06984e3191e0ea43a84c8f81a60ea46474e6381a60eb419280cd25de3be2647c4e308a6021c6478f0f281a4c12647c4dd01a625ce229808700b6030c3b98187111617fc40886730cf616ec27e42e1818625cc10ec5271e55061610e80671c260b140c284c305c2323c9f89409256a398c7b784d115fd398e95a80231f060df47c4895d28b1323e17084c3099a134c57fcfa91f3251242d742e18986131c26584c527524acc2d7939128923e120c2c18505c2072c9f242e1843a0b141d482e1030a08741628e130046021c02d85a72812030c3bb887d0f063d9c97a8e631e4d169e647838f1e4e169c7b38f8314070df43948cb08b4f3ebc1c7c4e11f110b861bf8185043a0b147098023010e016c1c78aff01861dd43bb888d10fa201c3fe8f670b4e3dcc76c85af2892280c17083c316ca4ac22d3c08700b608741628185071e2bfc06180230b4e398e1be8cb10e523eba57fc05b0cf217fca088fad08b24cea1c7c185010e016c1c780c31ece1dd44468807030a19ac10e8e130046021c57f8ed909b63c845b28f988cd7138c7d4438f830a08747098023071d169e3bc886f107e008ca2187290b461cfc68b438f9ece4e8c7934185843a0b140338023010e19ac2d381cb0392398c1bf80f70ea23a4406a85b30a7a0234049895d1ec639ac7b28185071d38762e585ae9a2316f44f64c8d8a8e16ca2d3c37f0cd6087416280670046021c02d8c8d01861dcc3bb888b10fa20443c18d111c3a4bd47b78f6b1ec64a1ca2c85a71ec94bd61628e1300ce008c7c185b30b5e4f44a248f9306fa32ac4ae863d28b23e127c9c52500b63c8c29e8e8d1e5603f40ae813c9f073e3c7968fbb250e0df49d98f9c9c3b4e44a1b8f8e9a23021c02d821d191a030c3b9888b1022384c0118d111c3a3c747b78f63250e500a688c66b043a0b14709806700464e447c98f631e4616f41be8ecb12ba5182646c66b043a384c011808700b6114c6888c8d01861dd444688071ee63c747b78f6b16ca16bca248f649ee71ddc43e87fd0eea2234403878d043a384c011808700b63b642d985af0a4a51242118a0300264ffa76cc023010e3eec79692f516ca3e72646c453083608741628e131d0232347b54e8188a6016c2d985af0a4a16d497d4c8d804601ac796943306fa32347ce4d118cd608747098023010e016c68880c30eea22344038e1d1e3a3dbc5b28f6501264f5a70ec66b043a0b1470980670046060c70e80f701aa2574503872926f138763bc886f107e164c10e8e1300464edc3948cb10b460df42de8ec49a23114c335821d058a019c011808700b61c3c38686750cf634449b28ec901ee035404680931cd612f47b289bb894e26ea688c21d058a19ac33c85ff0cea19ec7098067010e016c68880f701aa024c0c380c29a23114c20d8023010e016c03593651d8a030c1be8187191b2574646849d09420fbc23c466b843a0b141d4866a96cb0f0c9ed49f19962))))) (q (q (q (ReplayFast.packedGroup 6 0x2d4957818780e63d9c0c381e500e60614011837d196232ac38686950e463eba171c67f1bd90b2e9c593a4830f061c70980731e4d0796039848f010e016c165818701861dd444687b50f1a07947b38073030a008c043837d12ba06540c98011033e0a041498297052a39dc776932f00aa032405441e59c263c9a0c3c073091e0b2c043805b0682030c3b987750eee222c446887d0eb61f1c3c687ad03ca061c7b3802300e60df465592e305c618e478b42e380e6123c043802306fa065400280fb12b632c402d8a5316ea01b419282eb02a60524a00418780e63d9c0f28073091e021c02d834101861ddc43e8783030a008c38682e31e2e3a240c38f0e85c701cc247808700b60d04165818500460b8a175c65d0cb60bac65542e38e1a3c9c34a8faf05c617fc9668ada85c70244061877311161f1c20f92d1064a07f49c5828f05260b8a0f2c0730682061401181e487470a3c14992c083cb1acc35d841b0c461c3478586951f5e181c0f28de4868301cc247808700b60d04061877710fa1eb43b9888b0f8e0e8c1c782cb00463c2c7b3820114a64f5419286712716507a247c1cb1ecd0e8e1a08073010e016c7858f670402072c24992d086830b2c0398f0b1e4e3d9c04882cf05220a340e581fd052613ba165c073030a3cf20c3c7290d2637ac35d86b31bda195c05fc61b1bcd01ce0c2870d00e6130c26384cb098a4acc3af93590d32132c26384c525664ea426180230d7e1acc33a82cf1de602fc943857b1eca3c1c1a88e9503070df41968c06817f131426384cb2566130c33886bb0d66187a039c185017e02d40c2870d017e1a540398023010e016c0c384f50596384c51181cb01861ddc43e878303061a141708cad1f060df47c985b2830702fc1658e13010e016c0118073030a1c3434a81871446072c0618775111a201c3da878d0ee6222c3ad818306810b2e27a8187030a1c3405f869500e6008c165848f039607241d18750891f02fc0c381850e1a1a540398023010e016c2478f6f1dfe288c3428973012217fc96092d10f4f0a4c9bb448f817e021c02d80c30ee6222c3e38187030a1c3434a8023091e1a146f68cad05d70e54175448f891e024405f808700b6030c3b9888b0eb601cc0c392b31e2e1e9c03884691f6d1e9e043805b01861dd444688070f1a008c01c8009000a001c01d848d032213bc74184a3033e0a4c058448f817e021c02d80c30eee21f43c18775111a201c3da878d004601cc0c2870d0d2a061c165928709ea123c2d98e8927a2514c29e852502764ff227ac187030a1c3405f869500e6008c27a8e131446072c3d34a239ede3d8c78e8685250e398a3d3c08700b6030c3bc886f107e1dd444688070f6a1e343b9888b0eb6384c0c2870d017e1a54039802303061e9c26f8f83288e0d023d3cf971e461a141be8cac89eb061c0c2870d017e1a5403980230596137c3a8802300e602fc0c2870d0d2a061c165928701a60334043805b09ea3dbc7b286851bd24b0431e8293051a3c7227ac02300e602fc0c2870d0d2a0b2c26f80d3019a123c148828d03fa0a4c2778f1705c23c3a277c08700b6030c3bb887d0f5a008c96193a70485123e043805b01861dd444688070f6a1e343b9888b0eb6061438680bf0d2a01cc01181831f060b841a0d2b31e664de49e58c8f195a13bc24642e18d0a1ca46f642cb8d761acc7cb862312e5061e0c2870d017e1a540398023010e016c79b8f391e8e2c1c0e5928701220b2c79d80c31df21ddc43e878305c2123c7a18729030e0d02247c5b30a7a14947a043418396021c02d80c30ef6210c438877910de20fc3ba888d100e1dcc445875b00461ca42d1866909ea13cc5c942e1830a02441658ef90396008c043805b01a6137c1488f4303fa1ca496881879bd6195c6f640bf80e606140438183017e0b541d68325030e0b8499783370682138c2708f4d25f24c1c74942e1830a4d6416a83ad064a021c02d84e309c23c147c781cd1c1e030c5118f22830f3ce42709358817f01cc0c28023017e384c99784e309c21e9a05fc073017e061c17081cb03921d447b183a3a63e3a42170c073017e061c0c28023010e016c1708f631dfe4a1ca1a8f651e3a030c100877527aa223433c86710f1a201c06580c70cf64b041498297052a39ac7718051015a02a4251819f092209f40c942e1830a1c3434c808700b601cc05f80c30eea2234403878d0ee6222c3ad8187004619c4170837d191e06546568013002213bc9ea848d091d0b8603980bf030e19d416783a308d63cc20c3c023010e016c06680d309c613843a88f051ec6030c3b98777111621f43e387ad030e17fc339867b25820bac149938b051a0c945298f22830f3c1402d8b75262902fe0c280870e1a3cdc79c81cb09c250d49c88f191df208049ea86990ce101ce0c280230d761acc386841b030e1a54039924f017e188c4b98adb1df2181c0f2d34d1bc501ce0c2870d030e1a540f284530046016c0398e13160e0b840e587511ede16cc2d7868512e614942da924885c3061c0398e13004606143868695160e0794229808700b6030c3b9877511162234408880705c23dbc78e868516ca27fc27c93e71ec90b860c380731c26021c02d80c30eea22343c68773111620443ad8023030a1c3434a8b0703ca114c170837d191d0b8679986851bda) (ReplayFast.packedGroup 6 0x18e2513c48f050a008c758932f0786133414280231d4e038c7519357059e3a941008a271d6e16bc2da85b30a4a008c02d845708463a1c7594a2780463a8c04586391d72289c75e448f819a4b2424748078d3219ca247c02309c618e458684e10986034c02d8eb11d663ae4757808b091e114c06185ff0ee619cc445867b102213f427ac5b71d6d0a160119367050a1c3c38684f5100e384c9888aff01261274250942d28b9201e27a8023100e2c1c049928709423abc019819c960f201c14284f52622008c7578aff00d20244161828d05e60352403c28509ea008c02d88070b66149458384810126128401a8033077a2d7475f8ea325021354214880110861ec4634802300b62dd47524b0789ea201c2d9852508360a1435986bd160e4b1c2a34b0788364ccc011805b1d7e3a8c7588aff0c0e0f0c15284291d4220040ff93b0900f1acc14286bb0836188c27a802300b618e440384810126128401983bd078e2d747568ebf1d724a0422684d50e52109451687fd10fa1ddc58680c2900f2c1c9888806960f0a1401186392622039420d933300463afc7518eb10c0e123a57fc02327b9201e0118eb289eb008c27a80cd160d1d0606980cd0046066c79084db1d663e640ce863d00620a4479344f5804613d43a08639050a201a3a0c0d301a20334011819b2772516426d87410c7a3e12403c0cd2592039426180d3019a008c0cd805b1d5e3afc943935d1d620a945b9828d01163a8472f8293018600f4253934b014113d614284f50fd7033496447558c7a3a32391cf330c0e3bda27ac0e50986008c0cd805b1d7e13d470992f326ba136c31c8eb901861ca43b987770ef2222c43e886f10221ff441f87eb287913d60118ebf08a6106c07284c303361aec35986231d46181c27a935d09b63ae42498dd689eb008c02d8b732686397a249c0231d7e3a8c303841b0d661aec31180e50986016c31c84e51d721ca451680c30ee61ddc445887d10221ff49d5428580464d9c0118723050a124c16480230cc21d5427a8f79100e01a4a2c93a889eb0b2427a8674900f0b2414286750cf217fc2498b0d0046016c35f86b31ef201a4a2c945f0c720b2c1a892c7277a3a8a3aac2c90cea106c27a8f788cc31c3c386808f011a024c72f84bd13763ac227ac2f928b90a162498b0d00461acc35e80cd0986137427184e10c7219841428eb30cd63e64963819d011613d474b466189c2033457f42858046138c31c84e109ba130c0668493161a0b2435986bd050a1d547588f9d01124b1c0ce8e9509eb152c07d852d1b86328c1cd8282850b0a1401184e30c72130c06880cd161a0b2427a92c7033a00c433085ff091d198635f86b304b209841a544f58046138c31c84c30192033458682c909ea123c25184a5094e17fc7568e5f0ce6014c33042858046138c31c84dd0986033458682c9050a3c1c3aa8eb11f3a022440342858046138c31c84c316ca4b1c1e1808b08a62c3402d848f01861ddc43e87fd050a108a5b2c02309c618e42618b0d1d46123c4adc6051d79124e01193670046124c391d3111d65124e586895b00461c8c249939126223aba249c2c9161a256c33c85ff092609ec011819b00b61c3c3868f79250e2d94047808d1d463ac425e84c5090e25544e7839d27792d96586895b1ef24a1c0348723059219d433c85ff09260224011805b282e035431c93a901ee030c3b9888b10222d9478394631f412d9633d8b0d0046066c243925909f211ac7dc85bd1da91c8e1648b0d12b619d433d86790bfe124c044802300b6106c26384531ef23a0431c80c30e461dcc3bb888b10fa20443fe942b09f23ae47ce84a3011e1272586c02301c203640728ecf1cee06bc759495b8046138c31c84e109ba130c06682c915fe256c583d2c91d652bfe0118a23a5923aba4adc0230e464b247584807a58e067474a80fb065a4f12249c0230926384c9888ea48f8f108c3afd2cf0eb5124e3e382c90046124c7bc86790cea01a420d85ff28be3bcc7938ea51dee3cc404584c5011e11aca2c86392609124e3e382c90046033426e84e309c21d7c3a087550c72124a3e3c0d901ca4d4a249c08b09860b24011805b01861ddc43e87fd0e463acc3358493258e4c7474b474180463abc3a08f228ebf008c75187411ded1d560118eb11e4a1d06991819c8e47008c0cd848709e918e60e781d31d324b1c75c44f58116114c02d848f018617fc3b98673111619eca17448f80b6022c3aa94288047008c993837f00450e3e77f8f6f0d761acc3118f630c0e378a175cf17161a3e5a0c2c349059501ce5868f168047008c03980e301b203940c286bb0d663cf47b38faf26a60df45018cab19623ea431e865d1f3232a494384db15fe188a0c2c07301ca036407180d700461aac3598f3d1ece39dc9a982c906fa02344ad80d5030a09847a987051f5a32bc37f8fa6830b13841c786bb0d663c2c249861f195101ce0c28073016a4abc039c073091d061e1d98c7c80e70bac0c384c300e6061401186bf0d663d9c997837d1e1613d47c492871f32133ca0a9331065a0d4460344f5830a061c261932f00e613342698f990e823ea2175c2eb091d13be1d993a4891f061c0398faf09aa13447c492871f310d0698b8f4685d7061c0c281e51e3a3c047798481099e493479641e5898650d20c3c185030e)) (q (ReplayFast.packedGroup 6 0x1ca41db45a78e1e171c2d38f6b279a3eea2d3c57d0b4e125c7648f6f0b7a18f46ec449786fa280c65385bd1dad01ce1be8a0300e632a2249c0230d761acc7198e3f1c92396c1be863d1956491c2bd86232692391210ec28500ca008c164821d01ee124c7bc867901aa15ec00d8741092e38a23a0c0f700ca05cc33584350101125e0119247092e38fa249c21d00461acc35e84e309c2124c3a08e2889271384271821d00461acc35e87c709261d0472947c780461acc35e87411c91124e10e849305091d062a0866a8d07187c339466b82e6019435f86b3029e199e13683488927138c07b870f092615260b98f7c892715f401193a31c7d0876164806500461c3c386849303363ac47148eb31d3e03d4074821d1ef203542bd808d0cc2171c75c84bd090e16f44de449385920a1497984931ef219e42bd85ff0a923c3c7ce8ed31f52017c10084c501d24b422a4c70f0af6171c20d82c900ca008c2a4924727de15f407a837d1f323b344b080d48a931c3c2bd85c705920194011854906fa38fc7b38ec901ea16f44f680d48a930b24032802312ba329c06a80f51ca216dc7264493850a138c10e849d0942124c76980e90cd512867cc80e91d9912767b380e91d91124e2be93a28853008c71580e91c990a160118e371e4a3bdc02f82851e66134424e84a1092615ec2d98f230a4a0f0c39184291002210c13487b126c63b6a249c0231c6e3a947928f1d1e5a15f435f86b3092512860118e371e663bdc78e86bf0d761acc38684a10b2615ec57e86231e4e1c8c13683491e361a4479883270cfa318a250c0231c6e05cc38785c31615127679282851e66134477b805f1d4a4bcc762849d09423ccc2688ef700be1ddc43e87fd0a9215ec2d98f230a4a0f0c39184288a933ccc2688f2d0afa4fea24ecec51e4a3ccc2688ef700be1274250c0c301d23c9a24ecf3309a23bdc02f877710fa1ff424e8afd07861c8c7938ad1084912763bc886f107e3b142688f1d0e5215f49fc4285804638dc07a806505920a140b9849d1ef219e406a801b0056020421a814a893b3c947528f1d004638dc35f86b309c63cb42be849384da0612142cf270592008c71b80f51d4a3c9478e80650e1e3b14074821d0d0603542e38f2d0afa344210ec4e12652138c26192f30046030c10e828509263aac7148ea3064e09b475444938986138499480c30eee21f43d684e309263bfc7b1940b16e9124e19280230596491c136848f0afa3c3c1938f58891f3c1c1938f4e850b130c270932901861ddc43e87ad019a0b2414286631d450a1626184e12652030c3bb887d0f5a138c35f86b3050a0d245298eff1e0e3c3c1d1c57d059506560ca8280850b130c270932901861ddc43e87ad0eea22343c684e300460a141be819504da090c7194195802208040ca8f070afa3c3a142c02304da38fa10ec77910de20fc2618f251d4a3c8c7938f2d1d8a15f42de821d0b4102de2718f788047008c9af83a90047008c05b9366833b138c99740b7850a008c02d83a301264a1c24780671c26124c0ce80b7018218e426d85b31e1a12745838525077a0f1c25192c71d4e3abc75f8f8108463acc3fc85490f8d067694380930902008c02d86b30e1a1af433392b326263abc77980e3258e067404480330942127c26184db0946030c7c48695261a152c3b9868505c21ca44458dd31022165427d466781261d0496486668f8f114c3d4c68509f1199e011805b1d4e3a149798ebf01c6135406187730eee1dec445887d108620443fe88710cce3c341de83c71d5a113421185250a5a16cc75c47418046016c9638ea725e63afc07184d501861dcc3bb877b111621f4421875b10221ff443886671e1a00cc1de83c71d5a00fc22694268ccf008c75f84d51d4e038c38684db1d661a5475c866705c1124e26e932e891f0e8c943802300b6123c05b80c10c72136c2d98f0d160e14941de83c7258e3ab47578f81007e1f1c038448f87464a1c049802314460a141d18093091e067401987eb0941123e24784810046016c75f8ea71d464a0426a80e3277a124c78683c71d5a1134982874f001a0912249c0231d7e135424092811d464a1c35986bb0c46136c3a08eb3092627ca247d2870046016c26e94191e1a00cc1e38b5d1d5a3a9c7578ea31d4a00fc22680e300e21d6c44587a912b62dd21d1c48f16ca289c247828526220e8a20fc4d125b10e8e0118ebf15fe3a9c7588eaf1d46022c26883a3039e18e42bd8e848747038c04880230336016c06187730eee1de4445887d10de1d6c3d6883f17263a14196841f0486195c0fe83a29727038c011857b1d721ca407f80690122008c02d8b93273201b47508039007e081401b83c51d592e4e011857b1d7201a402d81530292052c19285250486169475b80070ade01c2513c48f144e2d96709931115fd1d563aa8e9c961b3cec78c863d1e8d289e142848f2622106c35986bb0c464ccc011870d1d7e3a9c7588ea30c0e289c34a8eb319321a141ce8e16944f181c04580231d4e038c9e48ebc8e830244011805b01a60a440fe92d1048a18e43a784530e81123e142848f265e289c24782852622008c7538eb11d5e3a8c0718b0d0b6614f47428eb7039e513a586c023286a3a94100808b1d4e038c02d86391d724c2406193d52775289e9888a26960f008c35986bd191a) (q (ReplayFast.packedGroup 6 0x9ec35f86b30e1a072c05b841b28b205040c1835126321a4404b8fa11e0e3e8c7cc930d0cfa180c3948e16812f1c34348870f097a0a1410e8249012e0cb456d8f0b0cfa3c4a124c283269e197432b8c70843b3c5c1968faf25d24fd42538c348283008c0a08e48830700e404882c30522009c01886bf0d66199a0a0c0231cb61344719805f028102de0e5808700e600e435f86bb0d66188c05b835103063c1c74a8fa30f660cb410e41838e1a1c3c5b984bd01220a94161828d05260a4404381cb03061acc35d8623265207f413d824905d60e3c745832904da3bf21c7c70d0e1e12f41968e971cba3a4c25387690c0e0e6c6c942eb96e609ec141838f28820bac7854283850631321c7c6071f1239c4175c4a71872197461e428398c2121c61b4249810e3a747d792e927263e5c07e82ea83074ccc9948248816f1acc0399333265200e404882c3052200c4013828d05262dcc15286bf0cce0922039c03901220b0c1488b7300461c3c35f86b30e1a1af425e80b709c613840398eb91d5e3aac7588e291d463acc72f8183094e0d44742854b065a14b46194073807202dc27084e30e1a1c3c5b984bd01220b0c148827b00461acc35e80731c7e3d947b393ad1ed63d8c0c184a70afa3a442a5852d1af902de04882c30522009ca2f867480e7021c039803901220b0c146829305222dcc1529329016e51341248183071e3c1c74a8f851f3239cc7ce832d01fa14b406f8282871f02dc35986bf06a24ca40438b7301220b0c14881fd051a0a4c152828501fa0e8c7d48f8f1dde39f4175c3c30082129c06f80a1002e1d243b542858e1a1c3c25e93f71d2e39742538c951b060e6c61a42498046050472441838062009c35f86b30d7a09b41a4854102a105060118e4d1c5e389402084a701be4dcc05040398d761acc01c807327ba072c0e487511eca3bfc78e8f6f1d2215ec31e86231ec60e3c303818b197101ce0a08eab039e18e40398e848283072c0e487511d2201ce2bd80b680734bcc01186bf0d6601cc1a8818327ba0a1417580391c7e3d9477f8f6f1d2218f41db80fd00be106c62793ef09be16cc2928757028100e635f86b306a20df401c8f071d2a3e8c02f820101fa0cb46098c0d0e5219747ce824909be16cc3d8852510861e1c0a040398d7e1acc1a8841b06fa0e8407a803909260cb49e68e9c812f15f49fb832d1e1d00e61be89311266301c60684890afa1d5431e848b01fa3c5c7dd93b9040216cc292813b02821e143c1886f10fa1d343dc878f002e0a040c78039012e0a4c0cf80a91d050bae14281830d7e1acc039835100461aec31182eb1c7e3d9477f8f631ede3a44303863d076e3182175c6b303061aec311828527ba1afc039835106fa0bac7838e951f461ecc1968c0a85d70a140c193dd0d7e1acc039835106fa0bac35986bb0c46152478b859d8c7a4e0a2a4c32d1d263a743aa934889274f3478b42eb8d661aec3118c0d181618f417543a1804638cc71393751cb50a160c193dd0d7e1acc0398351004638dc78e8ef71d1a3ccc02f80fd065a0a1420d83a109be16cc29281410f0a21bc3d782691db607fc12143a19e5a4fb43948c52850b3ccc35d86b31e46188c391821d8e4a319a0c1c6bf0d6601cc1a880230e1e1c34164818303363aac7588e291d463a14759806301ea0cb410e84e101aa02341428660843b3a8c742832d0d661af405b8eaf0a963ae429687271895060e16486bf0d6601cc1a8870f0e1a08741d080690836138433c818328b216cc0468435097a124c7b28f671eda39ac7b484a708ce26a2249c37d126625d41cb895083070b2435f86b306a21c3c386818301ea035404684bd09263d949f78f67137639aa249c37d126625744b4895527ee121c1968f0687431afc35983510d7a02dc2a5818307423d9477f8f631ed63a44296857d188a0ede195826d1e910e8635e86b3016e152c1be82cb27ee0e847838f851f3a0cb42968c0487431af4359854b27ee15f47878f8f065a30142958fb083071afc3598351004638cc7138e3f248e060a10ec2c90d7e1acc1a880230e1e1c3471b8f1d1e4a3bdc746806301ea0cb410e84e101aa02344a2893b050b12f42438938843b3a3435986bd016e3c8c2a58f2d0a5a15f462240738e1e0a1410e93dd09260e8407a80730af61524142821d27ba0e84039857b08360edc7b293ef1ede18f47b58ec90e1e171c7b385bd1bb10ede2bd841b27ba0df42ce93cd076e4c322cec57b08364fd424bcfbb0e1e125a039c49300ca1afc359807302e609b41a48b7c80e7124c07a870f00e63d947b1859d0afa38747b540738d661aec31180f500ca0df40398f071f0a3e8c3038c9912c6139617880d480e71c3c70e837d00e618f46618729281d01ce35986bb0c463e5c7dd857d00e5125e2e384971f5d0e86064821d050a124c1d0866b09ca10c499b44e5892619ac0b980c909ca16a40fd449d9e2e0c9c7af43a1850a08742d3857b093a3d947d1837d0e4a0e8224ec21d25e60a1424985a70af64ca42c984c301921d0477f8f63093a3dbc1e1860701861ddc43e87fd084a111499b4741826e0df43a0868d28291d061be9329279a130c06480650d7e1acc78b8ed7040203a40618775111a1e343da8281052648fc0c780fb0ccf05bc33381488b4f139420d85a71eca3e747d1837d076f) (ReplayFast.packedGroup 6 0x1a54994862305060df41c782ab0eea22343da82870402124a143c2870c7a3b5c1d992d7190d0a0e7998ec51e4e0ecc124c6852601087601c80b70e220794387870d057a06fc124821d007202dc38881e50e1e06fc12481931c3a080402f837d0396021c26f8283111a1dd4175838f8d1a3e22141c37d010e1ed49e68281052e3a0a124cef71d8a399c02f83b303420e7c3988af2832b008c72d8e371c5618f41be9454832700e405b81950492061c0c981411e1d079678c93cd1e8d02de01c87110e1a02dc04882cf051a0a4401382050582079407780d509c21aec359870d0d321a0a0f2c0b7059e024414682930072072c04382831e0e3cec766805f0766039c0f292c2850700e405b870d0e220244167828d0522081416081fd004e0a4c0e580870046079414184e301aa03b42738e388507072c043870f0916139c07680d509c2171c994838f1e163b0c1418f0e871f021c0e5838f0eee21f43d6870d048a17fc40344e7804638cc71589f700be0ecc961448b8e1e3b1c7a1857d0b8e3cf42de8d0f194e0e546ee421d9d864efc732419580720a1205bc0390396021c01187110d7e1acc38680b71c923c1c79d8f2500be08041be821d0916065427185af0b4e0ae413583491e9e123c1d78bfc832b0df4783805f1e76072c0438f9d032a22343ba8f99092f03ac26480c2832b021c3c687b507460652245cf251e76008c72487110e1e1c3415e8e73052e037414087b5111a1dd40618f99097a131c5948f8509ce12ac59384731ee90876792837d1e761c3c76683b3043a0ede63e8c8b0e1e3e742cb85c518fd0e862bd8350873f072c0438f191cce3b140d080dd076607a45778aeb0f46122463542a58ef2030a124c7110e1e1c3415e81bf04920df4152839f0afa3b4c9df8e7c873f31f459683b3052e3982152cec71cd23d0c0d0857d15c9092678c8e671d8a3cb40d083b30afa2baa0c3c0231c6e38e4715924706fa061a05bc0390396021c388870d049202dc7858ef71df21314075837d054a0e7c27185af0742169c14982b904d63bf41d7894f25850e8677c8ef71e161c44387870d057a12f473284a7052e2ca21cfcef706fa122c78742a5816e3bdc1be80391df21c3c76183b318fa15f410e8f0e816f00e412481cb010e1c44386805f016e0a9427185af07420edc1be82010b4e0a4c15c8497050209ac3da87bb111a210c3bd87e905563d4c1d78327073d0aae26282aa8b4f011c04680f300c61c3c35d86b30e1a4d1405681ed096e020423985498d32187c338449784020df402f80870e221c3414982b9050209ac3db8f3510fa0c9c9b643b789c616cc29281cb010e3c647938f2b01d60eda1d0c4e30b6614942d785b50b26017c388870f0e1a0af425e849706fa0e8479e8e77052e2cbc596848716510e8602f81cb010e13142a48e691cf603ac061813b0eee397443e83a126591526262837d01e6017c03181cb010e037c25380c302762ca43b982970532222c7478edd102205cc02584f7088a020224bc4e30b6614940e580871e32399c7938f2b01ba0ede26280c328761ddc791887d07430f0c227937a854b017c0e582a507420df4100848b1f5213141db448b854a011c04680f300c61c4438786b30e1a1af42be818502fe09ac04082b9015a12dc23985410b8627c21dbc0871e8603ac0618775111a1ed414083a385264ada1d0c047011a03cc03181cb010e1c443868f191e5a3c9c07584cf0afa030c0c2877302fe09ac44580810572204422280ad1e62128c34584f8854b1c44387870d057a12f4152837d07460e8479e8fa9052e15f459643a38e221c3415e8e691cfa15f4596874b04d6061635f86b303090e862538b29192a0a5c2be8f42854b1c4438682bd0d7e1acc78c8e671e5a3c9c2be84a7169e32546c1874b073609ac1a48c34816f00e4124870f016e08740c9c0ed00be072c043828506fa08041c78775111a1e343da828105264d14152819f0326063c07e93f6871f0bac79e8ecf1f52039c9c342eb898a030c07580e91d8d0a9602380ed011a018c38786b30e1a1af40569337096e03fc0b7847325cd0a1638785c71e323b147968f2705070ecc2be85bd1a1d02de38880390e1e1c3425e81bf043a1c4438682bd0e1e171c141837d016e15f45728c95194e31f4596809b03be3982141c70f0b8e3c647338ec51e5a3c9c25383b30b7a338a124c1cb010e008c7198e4d1c6e38e402f80eb098a0df410080c30eea22343da828105260a5c71292b706fa1c3c04b821d89c638720c1c70d0d223ebc7418fbf094e362a0a0c57d1406125a05bce7d1da63ea40d084a715c5025e38785c70046491c7298e4d1c5601ce2de8ca680731c3c386803901222dcc1618291004e01cc04b8eab1d623a8c75f8e5f016e516498c8eb31d7212f475e84a70e52180c6c940b78d6601cc35d8623012e3afc75180231c523ac4755803916e61c3c35f870d04da0d2475484bd064e0baa04bc073007202441618291004e1c3404b8f6f016e106ca2c931927de3d9c3488f6d0cfa2b6a05bc03904f6025c9d682a51dc6010477f805f00e64df47b2808701220b0c14881fd1ec60f0c05b8e9101fa072400b8745111a1dd406180df1ecd02de35980231c7e00e404882c3052200c401386bf0ccd025e0438073007202441618291004e0a341498b73054a)))) (q (q (ReplayFast.packedGroup 6 0x1c3434a8eb305c203ac24b8685090e1dcc445881109ea49620bfceb926123aac31c8ea300be3a9c0118e291d6603ac24b81778ee61ddc445887d10221eb40bb817f1d7a1a2c0f241779d46017c75586bf0d660d2475483af064e24dc3318a53059e3a9205fc0b71d6200e47538e9f02ee3aac751819b0d7e1acc05f84cd09123abc1d084ee817f022c0fe80bf1d6507f607381c500be4afa0bbc039016e3aac7518ea71d3e039c758808b038a017c75c930901861dcc445881107663ae474f80e71d62066c3878eb30b8e16f4687848724b202fe3458ebc816f00e4011870d010e02dc71f8f651dfe3cdc02f80bf02ee3dbc9be81fd1ece1a54075868505060aac14087730eee3d24445887d10221e0c0f2815302e63a441958d1285073dbc77f86bb0d660724748857b0c463d8c4b9860703163262140c0231c7e09ac77181ff00be223c96841fd83fa05de77f8f3700be021c35d86b30e1a0a0c271817703923a442bd854882ef138c2d785b51ece03ac26280231c7e03cc1558773111620440bb81e5258213ec0f68293094e0a02141ceff010e1d447b584cf05063d2435f86b3069215f477f80231c7e1aac7b487071eda1bfc6288d1506560d6c7488173157d0a0e79b80231c7e09ac77181ff00be1c347b380eb25a217fc14182cf100d0a0e79b80eb1dc63c7414a8177258102fe05b80391eca3b2405f8f6f1e6e1aec359870d0d26186c7b6867f07764c020fecf6b0afa3dbc79b86bb0d661c34349861b1eda19fc56d40bf83fa02fa140d3451cd507f6271870f1c3905de3458f6c817f3b2479b8f6b0afa1c3c7b385c70b7a0eec68740b7810e00e401181cb016e05dc05f8e491e0e3cec7d18f9900be132c075868501861dcc3bb888b10fa20443c181e502a605cc0bf8e95091e344a0f2c0f300c607ec02485b5068102fe05b80390e1a05dc34a86bf0d660a0417180bf06920ed409dc1e50d0a04ec78541e5990e34f41cd8c26827728e434286591ea60c9c61540bf807202dc0bb828105c6134438686950396021c0118283017e38cc9a88f0b00c603cc0bf868503f601242da8081088a13f440b87ed0efa0aac4b58395147d02fe04381cb007202dc0bb80bf0e1a1a5414084d103ca0b8c14186bb0d660b5c079817f04d607cc30d930f036a017c04881cb010e1c4438681e10582034c1478b810b6607f416d852525a204ec30182eb25c10b5e02f84d100461afc35992f11c9a030c342877710fa1ff416b83511c4e0cb4607839518e10b5e0118e4d00be13442bd8e450786181c212844f1ca10a0e35d86b30c364c3c98041e5807202dc0bb80bf05021afc35982d703ca0e3c1a483ef05063bda1f7c37d0b390a0e1418f1a873f3c9c73b8f5306fa0a5c1d78b24871f1c3434a8281030a03cc03187110e1e1afc35d86b302fe09ac0f981fb057208540cf80490b6a0204222861b261e4c045c082db0e96023405680d5094612dc26f83ef265200dc07d879512cd0a060e580871e8e3c5c7d7805f098a03ac06187730eea1ddc445888d10fa20443da87ad050202441c7849d1ebe0ebc96f87a704850e3e07580231cb603cc031817f03f63efc02485b50d160d06040844509f90a060438f3326f208041408293052e4adc74142eb8af63a6a171c70d0d2a1aec3598ef91e7a186c7a286030cfa0d020c2c0231c6e39341be863d163d02fe05b8039017e3e8c7ce87291f463cec78386bb0d661c3417540bf82ee02dc01c8185017e0b8c1c74283875e0c9c141438f9e1e1aec359870d0d26186c7dc867f0c060d069808c99072a385a171c6bb0d661c3417141858396021c01186bf0d66396c78b8fbb00c603cc02f92b50afa0614165817f04d60c941a88ef524ca07fc0fd819f048616d43d888430f2621040c885a101f614940a542eb8d26186c7d0867f0c06385a171c6930c3615f43948adb1bd6195c6f340bf9e8e3d0c2be87291e8e3be435d86b3263602fa143c2951659092658692c52705087663e8c850afa18f47dd4177807202dc0e580870e1e05dc7838f3b1d9a017c1d980e7043a09247ce8e1d09860a1a124cecd1f46072c04392b50e52030c68b8c8b0ee60624445879f03d216e47cd421d9e763b341d98fa30e1a3c941be8c851916064e32c8695190d05de01c80b70396021c3878193043a05dc1248ec31dae387402f93890122034c1468ecf052603ac64b42838e4a30aa124c70f07660a0c70e8f170d761acc38684df0d2a3c2c31182488507039c1d981cb010e1c3c14184d11c3a0a1e02f809101a60a3414992c285070ecc0e580870e1e387402f809101a63c841468293257505de01c80b705060b8c1d982871e2e167c787857d130e05da171c70d1dae3b4c2be87290d260b8c76a4287850e039c02f84d102ee134402f81cb010e3ea43428b04850f039c02f81cb010e3eec95a857d018606142778777064a21f43d6826b048607fc77a42838046396c71592471ca60ecc3948d16843b072c04380230e1e38e477c8ec706823d1c02f81771e86087470e424580be091210ec05f1d8e024406984df05223cf479c81fd01d250820f0c0910e221c3496d828c82ef072c04386bf0d6615f439481850596345c1a881771582078c0f085a301862dfc41f4193807202dc0e580870d761acc38682d703ca064c0ca8063043a023407680d509be) (q (ReplayFast.packedGroup 6 0x211224bc7ed105d124e3f68816891f1fb43fb448b908621c2244c86f1059110e43787a2888322343f9443f90f61a9a21ec8750d4d005e3a980168877017c529420f8dd2083a214c0912529107e364870887df015494440b1811a02c2056c08d01590ee636585f6876f024c24d43b58126127a12cc06704b10a46048829085170244145428d81220a32144c09105110a3e048828e876301a421e414f80ca053a0a8c06502a1020603180808157023405540a9811a02a2057c08d015d0536032814c829701940a543af8d9617d21d0c6cb0bf90e7e36585f8873b1b2c2fd438f8d9a148a191c6cf0645065e0478196868301a421f42eb80d21102171c06908750b8624080b685b71b9c94e42d7879a49b2169c06724710b2e0118e5a8567008c72842ab80463922143c0231c790a160118e388507008c7154281804638fa124c0231cad087626f85b083cb0acc38f417582c6079a0a4c06502ea05220cec06502da2df20cdc5bf08d21d1a0cac0ff032701940a44187854206163ea818390e61f020bfc64d0e3d05de37487028283194425b413b8396017c1968d1281cf01a422140bf817e42ec1949152817f0cb419390c8816f0dfc01c40978fda202201cd311007101ce01984168073008c388870d0072384c0398eab1c523a949ee82d3012e3a9c132825f26b63aa475082b91d720ebc14a87271691025e03980390046098c71440738072384c01187110d561afc359870d00e638fc7b28f1d012e3cdc132825f0e0a3d2477182b906460a5405b857d1ed6067405f40b796262d9c1b18b3a812f008c0bf407380e600e470987110d561afc359870d012e02dc1be813b04ca097c38282b9064605040738699033a060c0c2834b07de05da0c2c70d0d321aac35987050d7605cc2bd8619030a0ebc6448b9b06ca29d20c2cf5f1ea6331464c41839e8a2c347a38f3d0cfa32fa0a0cf3b1e9e060c77440e78d7e1c44355832306fa05040c2857d165a039c14a8ee0830b3d647778183875e0a5459241419e863cd42be80e6827702dc1be80970072384c0118e39027605040c1825d1c7a0ebc63e4183804638e4388870d1c5e0ae414341779ebe3a741d7832917f90506011819d248d04ee0118e391c921c3472d8695030902de01c8e13012e072c03992f300461c443868e371e323c94132825f1e360ae41d792b71cce1d2c06e8b431676238424492c2812f00e405b809704c6008c72493cd1cb502de01c802302ee00e4039809704c602da061c035082d02de1be80f700461c4435586bf0d66030c046825b04c238f43828323016e039e63e8caf06c62e72061c0231c9a03dc387870d1c4a12f42538955192a02de92384e328b9025e01c8e130046098c71b40738072384c04b80731eca3c7405b80bf9ede18f47b78e131e3a3cdc0118e3f0e221c3412f86931eda3b8c15c867f052a2dea05bcec90e1e3d9c99784e30b8e3dac2be85bd1bba1ccc6874073812e00e4709870d00e63cec7668f2507660df46458c85076e06740c98fa280e701cc01c80970e22061c0e58e1300ce1aac35d870d0186039c1be804904ca097c15c85f7017e107c05b80ed0e1e1c3404680ad268a12dc23983c50102046c20a40b78072384c04b807301ce0df4387870d097a02dc4ac8965090e254a05bc7110e1a00e47098097030e097c15c86ab04ca1acc382807301ce0df40e592f3027602dc129824907de4b5c1cf40bf8d7e1c4435583230e1a0ae4359870500924bcc35d93330c3202fc09d80ed011a1c3c359870d0d7a02b425b814100fe0fec09885cb01fe0a020a0c70f0d661af499b8547274104ee35d86ab0e1a17dc38784bd030602dc31e868081cf1c3434a8f191e663b1479383b30d0a1c9469e40c3850a05041be8f431da60ecc10e40b7816e030c76380dd1cc1030e07380db1cd102fe030894f07723ce205bc0c30ee6222c3b380b71d8e3b7473481a100820a6404e40b78e964b02039c03905a6025c0c38e1325e61c3499784e3050a122c403870f0b8e384c05b80bf03ca072c129826504be0b2c09d80730afa03ac14a92ff2585061e70980231c72061c0ce8194812f00e4011817f0072008c0bb80970072098c0cd42818a8e16b20fec4350a8d066e70980231cb64f3471b40978072008c0bf8039058a025c27186790bfe19d433d80b71c264bcc0e5819b1f3212847c28fa100c2131c22880c30ee61ddc445887d10221ff427e939b084d066e0e58039058a025c27186790bfe02dc70992f304c6066a0f2c4cd2895066e01184291c9a391472b84c500c20f0c228933a812f00e4011809702ff098c71f417784c6392204bc0391c26098c04b413b9d9e3ea47938f530afa0df41d88c7c817f1c3c2e380611e463e3c7c48ecb06fa16f44af40b789c24e42039cedb1dde3b041be857d00e5025e0118e3706fa025a01cc6bf0d661c3401c80b71d563ac4753808b017e05fc75984c501d605dc75f86950d0a066c1a48ea9075e04ea0cdcebf1d46017c0118e290d761acc1358ea10c363af40ff86031c2e4b441ce8c9882ef3a9c75980eb098a3a8c02f808b1d56138c2d785b30b6a149475b81770556073c742857b1d5e0f0c227934108460b3c74382011d4905de75980eb098a008c0bb8e2882ff02fc05b8ea300be3ac404580391d5618e475c817f1d7e3ac40458ea70336) (ReplayFast.packedGroup 6 0x46a2194c329223d303e33c8696981b46dc86b832b22c92dee2c48b7a942b1cb450a443f887e301e291851697fb148c21f4bf38c8e1c7a5bdc64916f52e762f58b9389421f5240dc22f056d19a617f831483fb1bb40fe448b8cd2122c40d4b81a10e0a648994b7f85320a548384b7da0a60a5c8944b7b8126023425e4b758ba217aa5b9c5d104fa19022bfc4870afd2d9e37292a496cb140c2a98518969f09f4243919321860cb48a34b438ba209f459fc4870c852cee28c8b2f862a2cb62cf88228fd70234015801b011e1faa0a4c1490056064c0a88171160e2ca64d18b278e66291a58fc64b05790e1613e83850c822c1627387e6906b12842f443e7899a20d21d6c39b134d052606583ad005606740c9817102920f9c39c893687cf0f9c39c88ca87cf2c141f34b13807601bc6fc8666829328440a44b0f81960e92586c7070661284639c83e78e5a269a0a4c02b032605c45868151019605241c58389074a0244583894b13462414495839106aa461413e8a36829300ac0c98151161a0f9c0a481ed160e268c342c73f14210f9e015819302a2046c0cf8153011a023c0df811902e205bc2c88b07139628044a589d912560f9c1aa89a287cf1414049808d01220ba43eb85230a360f7c1f38a37090e41ec802918704fa1a12586c02b032605440b88b0d0e722542586c971160f1ba45b84b05811a0d745838b0520ee06848834b07811e43c4582c391072e25d257fc0530159084610882130d8d2bf607e89de95df443c0d090f495d7074c99e4ae589c20baa571c04b01012b6e1f1920c95a31cb439c8d3294a718d43188d668c5718ac31786271abd28fe51c8a3f0e5e1ccc69d4a3f9c421cf469f4a398e6a1cb439c8d3c945b10b401b4a278ba217b2511c81d10c9280e86e90df0c0642e24fbc03b094e027a3b7c2970edd27ce234845f21b11dbe04e876f196927c616383aa93db042c5ae49df80ba4bf24dec059006d26ee2ee86ef0d8d26a626a86010849264e26f82ea92b313644ac436d8dd60db45b84987856203c405649738b9e17aa4b5c49d1091259e2e7843c92cb162c2e249618b0e1c7a4afc587071d04d63758b70825f04d400e812e92b71b041d74959879a0ec24a9c5f910c9253e1bb870a92770c5c35185ec9017191c34c42278bb6089c1dc4419901612ba207c40f00421062498c05309660f1c20848e1a53a230e35a83b89127167c189488f8726212c2f486a10a2d16162cd8584911b1bc41a5488b893e1ef2441c407073921f63788145069521ee03f847e9017127c40548758de205142a2487388024a42438c5db006d21be220881290cf176c2ec803690c30bbc9da485f83de035242cc59d0541215e11983228f2f1f843cb485586020e1240bc2050515203e0458089109d02fe40b80bf101e458a427c5d10c8521364c987331459211e0ea85ca908b14142c14843811a03bc06a484180a602aa41fd4131e1a0f1c9284839a6aa1fea41ac3c308b220be212875f00e120b601f80e308ca01c2415d09b0c0e4232410c0470155205e05f90d2901f0cb419591b2901b042c0cb480982e2064a403c101035a065a309c03302060414073860f8c1e184c36348058bc21b1a400c58f0e3d1ff607f853d02951fe61e883cf0d8d1fde1c483228fe7162425b47219186091209dc32d0e4204ea3f7c2b508211fb632486908fd704c42c781be8fd3142c1c747df8c7220d42bf47d9a4c6170a3e3c5050afd1f1607b81f2848707fc9cc88c304851e1e18283228e431e1c39082428f83137c07347bb8992169a3dcc03b08be12ac03787b79bf2027a3dac05501fe0c7c0b8812a8f6705b493f47b180ca03523d7c5cf0bd901b606c803b00d91eb626585a68f4f04b409a810306451e8e28592a88f3b16fc27b479b877e108a3cac0ff02a11e3e02c84108f1b0ad420a478585aa4982123cb3f048d1e0e9ce93cf09ed1df623485bf273a1d0c0f3477b86020e023bcc4ab013d1dde30290988eeb16fc0f347738be61c7a3b4c3c508211d9e01a84128eaf1b2438f47558b7214a40f38bf302791d4e1e280e68ea3163438f474f840e08f221dc8c308751d3633280708e9713841e283b0857710f43e742b785761c6c15b41bb837602a23a4c2d507551d1e16a80d48e8b19949ce4741878a104a391c3c5082906f60dd81bd0e3d0ad61e583c90d8d079615a81e48e1307342d347078fb61f3a1a7c6f106910d1e1a386b9069d1c161238703a65610920cdc05b03351bfe030874e844b047411246ab81123302353c0e528b51a362c989de8d0b0214704468381d6496a340c6c924cd19ee0e193e28cd7070c9cb4667810a2c3a331c46924f5198602a925680e3016c038406d80b601b2037c05b00dd063e043818e8487017c12140a1810a02820c8c087032110960308424813b021404e442380c2108a213c061084d091e02f8246827b017409e413f80ba04fa246c08b091912460458490813f021404f40a3810a028a0bbc6c902ed18e644192a28bfb220c42b45fb91061f7a2fcc883109917de43e885e8beb21f441545a791164f0a2cfc7ef0fb116763f787c48af71fbc3ce4549908e20e2291c847104113ee423880e89eb211c40244ef908e1e6a273c87310cd13464398858899f21cc40644a190e6213a21ec8930879127e4498860893b224c42a449b8fda))) (q (ReplayFast.packedGroup 6 0x192c3278a1b101e21a427d84ad0b7623ca2c0c6330e32022c0428089146623bc3238a1704360a843de87c3253e13ec25783d907ca27541098a0b071e142c47543bb810e022442a42138e32170a05dc0c701920a2c01a83b6801b207448d8087011602140448593001a28cc4778647142e086c15087bd253e16044fc400d923620742c986330946021c0458085011223cc481897d001a43bc83280bb00a206cc05840bb8116022404290650c8e18cc2c988f30946020c89280bb01e2261c8d2919f15fe0064023919b1ff6117c2f389af08f20bc426f80d48177164c479808b011246040429065016602ec10980ef01da467c8818ffb23420eec0b1819a84270224045808520ca021c8778633094606cc057400d903a164c479800d004f031c146400d923620742c988f3041625f44818647001a022c04289911cb6009c83989c5040a08f41459099009601641678fc72116426c41686030e41009e042808b0416396c34782c32132426c1458603004e084c426942309be18724e2c08304e6018c34b89bf89c6267616780d49323082c31984a3015a007c023805105160b0c139497d923618cc251892d89b6504a492c6070c462132490c08b010a02240c184cf09ce0a842578643042e0f642e6839e92130b6c426490394821ccc4ce48fd8e622902479c0870116193c3258a1b101e21a42a4858113f923be519864b11f9238e042808911c6222c4c848eb8116279491b89f891d302140448909143e222e10d82a0903b1cbc39e89a48c6718cc323864d11d6271a319c633137e192450d872f143d18ce04280890c66207444586491466240442cc80f04362164435488b903a021404488e904362714150888b101d20763258651138d18ce40e86330ca223ae39e897c903b0224042821b05421ef424f880f0e7a265a319c63311ce23a447e880f10ca21a440e854911d61cd448148eb91e623ac0bb88ef16ca22666f1889891e7021c04592a90a02160c47946338c661cbc4848651139918ce31980850112086c15087bf0fa617e42f586a3062d246e48d892d124d2476622819c923724943238923101e21a427d808b010a192448d84af0c96235c044886b0b3a24742f382a0923b191c4918925101e21942fc85d10c92246c2f488690a921c64043808b07b20f9448e8921071d39ee35b929c925b1cbc49649218a02160c49041bb81de06ea37fc6c50699001e00386fe9cef01540994e71a392475431e918a94b70d9c1b18a5a9cd70f945134e698dc21b5c36e8e189ccb03dc2e44e638de21bbc1a04e038c6618b431b8e029c7b35946b586571ae1359632d86591ac938ae715928294bf297c5d2836514f5297e1b1836714bd198e71590310cc640d2715ce3d1c553576378853d069918c631286330c6235a2315cd610c563572730c53716c1208607688209c67012407f816f025933062ef8036885307b442f85a90295082e10584288f6703bc3d943eb808a11742f383ea9973162c1c58e32901300841e38cb9060a3302339c0ff066a2022338c67101a619ca72fc053015121be22d84ab0086037c26383bf10de33143fd9339088220541f4856509ed21be22d84ab0086037c2a9855907d221bc27b4e5d8aa615642af8da8848b181c12245178a0a145a72dc0850116416a72bc1d10a5a04f2729c4651ee13946196866a9c9b0a6c0504e4984fa48ea722c8230b3e0c6271cc3a9007138de71b8e3d1c7138fe10d8319172617ba71ec45708b2114c9144e399c6e01a47154e3780d2018c941902b00d2018c941903500d2018c941844f206138ce325871e9c5f0e9480742e19c9e115472142ab85c20aaa715ce2b08d211ac90d4e2ba42a11b490b47598eb21c02005c7ff267249c499e800b027938a62eb83b89c4f1b0435a85469b071b3c6c146218c421ad430e4e258ca2029c26040d1a84a123200ac0d10052005257ec1c915f920be10d85ee802b19241db4007802a001c41749ad8e7e26b270ec647075d385e2e785e89c1f1d6c9678422907320e404f4e098e7613e26f5c64f0e3d0dce375837316e137a644989728f931f241734de58a16151a6f1c3790e1537667e4815f1fb5375e6eb917922de18048bd4dd79bae487c30192209baf181430392329b171f4418a4d83871249126bec2e90fae148c5b24d5f8bae187a689c7610ffe114c211800900dd344637887f88dff1bfc1224d0f8d821b1410a4cc5877e11242114cc1826204ac2c7838e8e9b13dc3a68814997f011c0768080949749bc1d84a4989c20ec23c9ca4d14960d8c524476f8192031c33c418f896602761e383b680230df414b809d031e0014008876e813b1e4c3c893810eda1aac003809c99731444658c3d50d8d32be0b6814a995b015c655c47d08250a2616282a7051132a61c58ca7a62206fa651c4e7106d326624f87ce9063120431f45e58f9e167c21e88890bca1c020d3c831034d30e604d8c38992f142c64ac6f10d8d323e375837116e132361f18c878ba217a259dc6f10a891a7634e869f167532161f086350bd131ae38d8719037e31a602780ac989f175c1d74c4d89f62142622c6f10a8110161c58651014e0af21f9c3f3080a00da61cc1ab2542146a039c01d00e530de02980b0986b45048a9863d22b930ce2e885eb1127224c4294237811a02443278237057d304e862914b065a) (q (ReplayFast.packedGroup 6 0x4b5434c4eaba6fe1a62754c6ef06993a9e5978b6489cb0be42724e819d022eea752c2ff06aa0c4a751c2ff06aa086c189489387ca086c2e782ff06aa224c2f64c4d895e31342f64ea1895e31346434e9f8dea20da74ec2ff06b20c4a658c3d319613a6e37a8cb697eb2fd43998bb49d3338a4310825b0d2d3a5e010813296ab2d543998b349d2b1cb495c4e938baa197431f4e91813612ba6dcc72d1b713a3e2cf83169d17086c744c2ff062d014602880aa8ef31cdc3bc4e8797260c5a715ce2b13fb1ce44fe4e7d90a2214c2cf85231cfa0c5a474c36311d13a16129861e9d070bd411782b89d0319745d94e7d8d4a146a72dc5230a39393636b8d0c9c572c443998af09c4b33a43998d989c2709e46fac821058136ee17a86989adb1bb430c4d6788ea013423e4d6589ba19e269ec2d50d29347e39f87311349247648e85429a3b045401b4c5b86b2316a4d8ce37136125e671b897890b32164399872d1a29216668b87391bdd20de42c8733106d216667e87391b791df642c877c8e771cec39e87390e7e37ea39dc73b0e6e1cd468f473b9a761cec6904d138b12170a65bd30b0e664daa64bcc9719531cdc39c872d1a45325e64b87330e7e37fa64bcd3f0e623482634cc690d1b1ce43464c6997f61ccc5dc477798d21cdc3bb4c6997be1cfc5dc4c59806200cc14880d31e193036019802102612fe6288803697d705142a14be1910e1dea5bfc51b16fb148c42843d587aa0f1c1d74b798d821ad42a04b0387fa313a579c3d9075d041e08381969467175c5194aeb845e0e82529c6e90a8129062cb923294671b9c30c4a1fa35644142de91ac9437196432e8d66942f196432e8df48f8715943e14a0d8cb219745f54a0b8aae15b46a24a098a261b1a4a9c5d112a63232331ce2b0cc527f63968af293f3166c60649e58d9228fa4ebc795030127563998739198d254e4a98642939b273467e872f19f12736399873d1b7527164e289c78e661cfc6d549c599e21cc467e49af99da1ccc6d146458baa197432249a98c72219432148f393521cf439f88f2935326a4398872f1a3d26a669e873b1a4526761ca8cb6932334343988d00905720ac5f08733175d261e1f1928e85bf0b7c3998c5892fb35946b642df85be34d2490c9210e662de2490c9211a3925b61a98b70924b0d5433449218e6234e2481c63910c92406480872f0e7a2eea480cbf90e662eda47ec72d0e6a2fe247bc2f5051523ce6fe87331a3d23be540841d151123ae2b085631ac123a61ac8c2491cf4a6418c48e39c8a147242cc73f10ab33f441bc72d19f520b63968d2a90571cfc3988bba903b040409947cd8ac2158c2a68d4e8f8715842a68a948f73155c554477d9b521cb46d547798e5a2c0a3bbc72d17c11d56365871e8e9b15842b18bc48e4f2ee4346c72d1775199e072874c8ca7162c6544633838e1d5230ec0e50ef9066e072819a8c27137478645bb81ca344a2c2cb7f16f9160602f8aea82eb03840ba44ad89c2184a020c0411c990eee3668c968563189c52942ad81be1de2154c5070b090a2e3248698846f037c3dc40bd826e1a3205dc5911c4902ce06c86668047008c9354027810e022c75892871d5e02247528e131d46506475f86bb0d66249200ac387046d003640e891b0c66128c0458085001a16041568015212e009c05989010ca624843f383bb12d902ce04280890116419431980b3017a0a4c32782a9143641cc40782e710d21f3427d8493095e12b41f084fd0b6e4252013c2ad010a022c00a808920ca192c01380d30519009e156801501760214156808901160054832864b004d02ee042808b212602ec8468069010a022404590650516508c34b40bb810a022404590650c96082c20d8e5b0116021405d8fc700c60a2c415862110990a2e042808b01124194041899c817702cc05e808b010a114c3bb8006802b246c40e800d0b0218cc2518719010e022c2dd80151202194c490883713fa0ed442283c707a60e3c4eb40159236207400685bb055a18cc25180850112191c00a80c901760edc01a8021078e0f3411e906120c6413c83384470c3a01f423c40158c8e246c40e800d0b760ab431984a30e3202cc0078003010a0224158828b002a137426c906720de418c416904f0f861c9c7e0482d810a02248338087208641ac0d6904b0b8e16f447b821b14111c9e22980710eb64b3c4d4906c802b0ab40448085123618cc251800d103a16ec145906b002a191c04183b7006a00841e380d5047a418482782f1010a022483686970bce0b5450f872720bd0a2ea0980d3051600d41da42b185620ab40428089010e066482147c384d21a5a390c26d0d2d18764d7821b11cd0ac648d881d001a16ec10585810c66128c30e80d3059e0edc1e682b08c3b082c31984a3051600d41db84dd09b20ac6323808b0112188442682b110d61674474873311c50ac62ea8642855b246c40e800d0e32187415880ef0b8e0ab447e8a0c855b0ac438c80ef0b8e1604156808b010a022432380272346467c88185bd11ee216450442b18b020ab431984a318d10ab631980b3017a022c04280890526193c32582b1055a286c8d19181101e21a417384fb0f9a12bc256849307c213f42db91a08c3b246c40e800d0c66128c30e80c92825187631984a318d216ee2c086330c96084c506808b010a) (ReplayFast.packedGroup 6 0x3e0e8c28dc18d2636ae9578038952736ac54985711a8d36ae2b58563152d18760b1861c9b5332241cd8c288b3316646e04a639b56298c7c18da8a2cb0ea41a44e81984a19746114bb59d022ed262ad16f22c92af63788513061a1b1a559cabd1566315290fc6f1255947d60a28346a1eb311437890058d8a0d226add0f51ab640145fd50f5952234fc1b28bba9ab70d8c87a4c05872a0e5c6024bd197a2336c67d85611a412f465e885670ac6334255ecd771b7a15846ff4ab38ace158c6ad4a79872229e2554cab3157a166c55a47c38f862aa28f9cac11577165455d51ad80ae10440988305056931e663c839b183130461cb839518211d5e2c58756a357040c08286c6a34b0c341a451a397c60e545f0519f80ca0ea41a35187970a0e6c5cd51858b161c7a8c0cac10ad2355a6a5cd4b230215a42a78aba9a97368c558855d1a9545968b28cfaa2df45bc2a8916f0ad62a028c0cd510aa62a728bdcc8f147d2b5e8bd873d0e662b5a8bdca8d0e5e2a428bcc4df08f945be676855f14fd458e8b1925ea2cb342c2a98a8ea2c720fc24a8b2a9e933d2437a83591711424e0159092a28f332c2ad8ceca25307b483351258b66171288acabb0e662a02888c42d08f9443e2d985c2a20b064c2a34c858ba23212881c3fb255214342c585cb0b8606d459584b8a1eb2eec1b38a6494b31bd452c836706be2e12877c6b7071d437e1e28340972f3cc45cb50d98ba218fa6fec4dd1bf92ee613b8ae304e12e5e52c8bb906b62e5a869c6291c2943264408700a18b0bfc7ce50c39ff60c8a5a2c7390e6a2d1285dc5050a0633fa84dc7350e7233e282dc3e520b5425e1f28e24a127006c098508d9aea1ccc66c5073968e1ccc5c150719aee3db63998cda8a2f3db428b506f86e22c1a835c1ed0b9524ee40f88230942167c49d50678b16172a830c0c90b65416e1f18d4285771b9415d8ea29947328c9204fa99f520c4a743c21b1d0e289a79ac92d1e69414e37686c719831774660504f8c920fec25b45e58db21792825c5df049a187a802cd3f06c22b62628cd1506aa31427fdc221046200da7edc6ef04a61774217861e9f9310d423a4fc78de20dbc9564e6b87ca396c7354fc18a2226ea7dfcb9f09ed179617f8359087a10fc2f2887f0626179c3804fbb85f21a5a7dcc56b0aa22ad27dbc3930a313ed6240884e965b2cb428d4ef58a023bd27d8cac11f5f0bfc1ab8ea69f5b2df47354fa99726289a7b6cb7d144d0aee17f82ba9bfb024c99f4a17942e3db46fe4fa78b1e1fa27d1c37716e12ace2cb859915653e862e886408543086c1508185063116762ce88529f3b086c6194f9b8a362df464349738c5225ca7ccc21b1d61005e24d80169f2f1a6413484789f271fe40734f8f87ca145c2f7cb7d0bdd3e261f28ee29f0b15142a38f7589be16ba75ec64711c2361e75e870a9a8b338c3998d8695532aa46a28559152535367ba8d4d0aa62a5a7c1c56f1a913e06084814c9efb08cc1cf4f798a221b1a7bac54f0ad22ad2554c5550ade2aa27b9c6b916e13dbe2438e929edb195c6fb4f6b89b60eda7b4c3df251d3d4e3768f529ecf10d423e4f658bae0e7a7b1c6ef1ea53d7e3238e289eb3191c1d04f53886a187a7a7c01f006a10427a6c23507413d261b18c189b5736ac5314f338ac6159c2b58a96971f2ebc1ae8b8e9e474a1c2a04dab8aca15a46ac4c559b5615b46a54bd198aa33c23a6c74d178a2f7c2b08bd48e9b2f443a6856d177d2f465e0856717a131562b68cca94bf297c5e28a9b06c2336a531cac7153615845574a599e62296452e835d14c52e265ea8ba906ba2e22505cf2318a9245e71b89168f9b3ccc3e68a0b1e913cce7a78f331e993d3e6cd8da90ab6351a799c5510ace3532798cf2b1e663cc27a6cd590a9e37127a4cda10aaa35227a3c14b068d3d162cb865d090e489254ac5710aae15b454a4f43818a07ec3f54f419e82157c2b98d4c9e832a5c2ad8ab49e7b03242d54f3b9e7647d42df91149e7716e42db91109e73444c8f985bd23f13cde36c86d7183506fe0fd81be9e6b4a1c0c9854a9e670d8c1aa836114e13cc66148357151d3cae1ac836506c629a262acc5506aa34825f9c6cb17e53c9e37782530bae186a18ac6a506293c8e1ac8363183d3c8630f861b1e3b13841714b038c9a2c0a78dc3c70769294e2858a529e33013c0544f178e321a42789c407071d3c1610d8f049e1f166c2cb8dc49e17161c2e14f0788ce118422a92029e0b1f4c18b4f01878e015c2094eff8bb6088c1dc4ef98c8e313a77bcceb01362d2277ac3d9071d3bce1aa8b209d5f1bb4363460b9d5e289a2fec8650bfa182a1eac64707a93bbe32386909ddb191c1ea83b49dc73b8c6434ee98a063b9e1f18c8d1dc7301c4284ee18a0a140c6e04c398a0a30e276ec36114a9346639b87391a313b6e7608e249db335dc3988d589daf38343998d289dab016420a488f87ca223a769c07f08f93a5e0198e969d9f2c8c5b1813914ad3b3604d81aa9d9703bc0544ec98d521ab430c4d659d5a35926f4c739166e33cc67a8c190436189c17f83591bd13b1e1a9870a9d8b36c43998cf2965f2cbc28e4ec39cfa289a760c73919d5396e72d88509d7f1ccc5f74ebd84ce1a6275cc2ff0dc610f2759c2f90d3121c61d083b9081621c2758c2ff06253abe5c983189d5b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc9e859832721593cee32783ae8eeb03a43ba4f399e763ce2153c2af054e08526c7c0491b1d4ace0248130a56303cc0fd52a389b20f34073479d889e1e72950c3c71ed52e1e9508c1706c62e1a950c35d06b22e9a94cc14503011f2607187c900e1030e02c80c304794a5626284f8a523016411e48c386ee08cc7b983230e36230a947c3230e360ee293fc5dd086e187a91bc64704663bfc11d83b90796015c917c10f006d486636286b90a893c8e91e838e9187230c5b84cb58a26151a632cb2b1e4512362be90ea81473194698835517d9025e1e184cd00c2022c0e493d326e2025c5189355091a32d40c480a28f5303ac3d451a380b64faa8b2c4a507d53316263852b198916e626683c3084509162dc81c702e907fe26a81ff0489451e2008e1c989f191c2008c4e8b77131c2dd504f8b12172a657c58d209d2bae3278aea91071934441404181ba0102113c64f044d202607f8cae8e074a1c01c44bb87a62022005c05d001512e625d8719097109163038703048944ee22f803f00dd2bf60438afca1eb0bd41158278a12b161c2e55033809202027c1c38704560c8a7a4c3af1dfe0fca755c3870e3d309602b8410935b0b24a3043d58e7230920dfceab0d21001e3658647000e0e24119923307720dd435d91850246049c89d8591037e26b491241bf811e02340df400787aa191c0038591192e2dec3ecc69905f21f6225fc08d012612fa776c1470a8e495c2a24e838dde094c6b6c14706993046917921908b240ca3aad16f246d0cee19d86c6804b1d5461583591775006600c80251759050e0a1834c971b093c1d44917887219b46b640cf85e219bc34b402586b2307200cc36306ba2e32003c6471dfe1b2c003838b045e0bd47418e2907420ee416080910d761b0c35a85d900a61fbc06780251a39001e3238eff003200a40338007122e046c68e8b999ab61cb445e89a306c224aa5cbc6ef04a63c82214cc731a7e0d545fd40bf81da02b2033c5d907f20eba00cc00700323be43b48b97192d006632386990d96191c00c89b7192e3bb46088711000e0d4c5cc806705e210a405f4f318e5a356a608cf83230a09a41554b99992e001c5cbd12913612e3e06e801095ff282c5c749b787420ee42ec841093632e5c7988a58922f26c448b836312f11d561ae8363173117167a48b888033191c00383531dfe006411a8f4d009a0ee413a82790d760b1412c8429192d001e003880a87ab25e439c89b08053191c2068f4c800f00a42c7800721ea325a003c647000e38a41348267050e00a42c78754800f0b0c00383d50bb6088c125830b04290f5617c864705e2001c05f8aff0052163c64b811b081a0fe416186cb022a147c9378a4b07aa30440db85c5136e00dc03285b30de2151a4dbd095228e291c45f8573136d451e3968733134542565088a47120a25c44d1892b146e425410b91a2a12b24144e58a01146e121c84a4c11816e4612187cd330baa34e205fc3a1075e096c1339164800f00a42c78647000e0ebc360838e800f49fc1348267050e191c3658c97230a08d4014858f0236096c11183a707f217c400381150a3e06dc9378a4b061e17141ea86c70de614fc8a389b1017e00dc60889a2a28f1cb48a34007a4fe00a41fc826904ce0be411a80ad04b6088c08a926f14960f54003527f85e20be4014864707420ee420685db04b2046c1bd808104e900a63238029075e1aec3658c97230a162c87ac1b70b9500a632380290d31352e87a8d4aa38f141428d50f58e5a1ccc93f8836885344a417882f90b16191c3659067075210a41dc86c30d6a1fbc00d87d888534a2c11a825b04ce10441a3802f078a052c21490f480530be464b858b0c8e471c11a8411005e00a43ec4a67872a299a8e3c647237f1b2c1dc86bb0d861ad402b87ee8ed3191c71485d704a64a2411a8768800f473c8df907f2012471c8ab84cd08b2181406c800695671ccc55952898dde187a4d6c9791c6e26b27a1c11b1e85459636186b522c94a0e06381fa9bb7015c09845999e1e16646ed52818d761c7a924d2491a7d3de63788f7885df0afc16082ef052149fe66d854f1a15451e39c8cdd0ae6046c548429d84fa0a72897d1470aa2159c6665107a25e420414c918a98230e9c60891b12006441c0b18457153546863968739152145f664c8640850b4bac14248898b3e22243804a098dda282289dd27f0bb20ee284ad09522760a648d051218c8e0ee282ed17d22420a6c82e45858b0a45fc82f829b224506fe06281bea4cb024c9324b19872e0e5458c527f8742048c208527b87222e62161c2c305190f561ea83b6a4db09f41c0526b8ede1a4a8d4d1a920ee0a6c89642ad80860ab2933c205051d49961e38036a4c30b34148525b9e1a00e292cc14b0699495e26f83b08cd7446c81a90e50cd645da91cd239170549362968afca493331c1c88c72992b0c1464a40cfa4de00dc0678c0e9493292434b51a384fa468a923c7b106994916377916f0d8d36a66088da8817f31cc70f8d991bde121c05f4bff872a2ffa920c49f0c8148fe645827d1a713d061c8827d18d92a5654a8f4082130d3408486c6a473387c13e8cc6a46f1bc4504523387721b0c1915225877217642ed9221822600da8cfc307061200da8b7c30b22dd019e03380cf233d15865a58b6b0ac22d628b7c30d006d) (ReplayFast.packedGroup 6 0x28dc4d1814912e21eac1c88fd71fee3f0c8088ffd1f9a09f413f80dd099a0f0c0e480fd012e0a945af84870f2202640c8481b8276054440d868911be265240dc13b02a2033406586890cf2237c40d86470d25237e06580cd0cf200b412c84252651206e06580cd0cf228a45178943144a19641cb90188d1303340658a330d12191c33a47ab8122023c7fc87ab1fb11a262eb86e70c3e38a412e8b7082a32ca4344881b0e66253446f81511215237e1c88a3b011a024413e923b20be45fc3f2829b0fa6448c7528233125d206e0a8868911be206c323896f05ba24cc0a4808d0122230c488835512820de413581771146255c09c90b1217e0a6481e4941819600b45b88c130dce096240dc933019600b4461891106aa25045b889750dce0e5c12c92d112c51a264a88999126e0544472827d1036191c4cf83ad01221a248bf481b9332239413e881b128309ac470481b93320334065809116e2269c373839b128226520a8c08d0122206a09dc13b13922ca4385815126461c820a8c8bb00564a743748151019600b437382590ce202441d58093011a1c2c136826b06f20ddc15b89451a26270c8b989c113ce121c4f7862513fd279e50c86251469270e065802d04b2024c04889f512c6250c4e18a25169e23ea4a2c01b018a020435b86e70056251495492b2928b19c44a249e393c624dc1ab88a893c70d541b088a09393323c5944945928a278c4e0c9c10c4a27224f1c09313c6290c5078a351e8a27fa4f1c6250e5e28824a2ca290e5e28ba4a0c6790cba466209dc13b1282251409d89e30c52323c99749e3991e28724a2cc8f145504ee4a0813b084b032c0168259075610944a28a25147625a4302839b1fdd10960a480cb005a096406680910cf210944f189e70c0a250c517839b12c5279e7f5863d1fe9278e7fb863d20311096065802d04b2024c8088fd11fe645ac196894281a30f0c266844b0952034421249b98342079a4a0c2db165124e640192c8917703340bb85b2916f3d0448548ad872e0d5480140118342004244dc9a30e7a28f23d5c37d201d1aae06583a8827704ec3558a3701223fe404990230c7a40b406680cb205219d45bd932c8d571b9c5b880911ff202341bc837706e21aac130825d115a3ffc15b8fe5052a226a355c5ff011e3f640488ff90196006c0168ff104024c943d58a31116e3f9411e82930d5522de0488ff90402023c7ec808d1f8a032c14c86ab8d5638ba456c02b06e20de40c98fcf01223fe4046826104ba3ffc15b8fe5052a237409c817711e104ee06580c5005e00ac00d802d264e4cc499588ad116e0de41b8819304b23f3c7f88603205a04ec45d8fdf03f62dec65548bb82b2409a09dc0911ff2080401581931f9e023c7ec813b0e92403a45bd32b005622ec1bc8371116e064c4a08fcf027205dc4f148bba65600ac312837906e2064c45d89491f9e04e40bb89e6915b024c0468fc52046406c25484b900560de41b88177032622b449c89b902723f3a998ca1d0c524cbe23e89b2a65b272c2438a00a05303342d7808f1fb2024c8148a00a6572dc406680cb005a1bac33c8259265340b43018ff0a64f28ac3858a2f01960dc44ca83ab12860e5c8075323819a032c16d8678a64302447fc8093204640b431e8a3714662892438c64d10e136ee38d8dbaa51f1ad435c928ea63f256425e531d8c9a0eba98dc2f50c961a6298cc2bf01e202aa98bc38704560ae278bcf170b854c5639a8d08a6273954986d30d1f551676151859d0bd94c466fc80b29d0b1ab435484351d094c3e3898698a61b114c7c8530b8e5a3432984c4310a8d4c1ea2e861aa5ff1a8c189475f8ebe16e2925cad922771ccc5474df18e2a4bfc06a47f1a59e1fc269ed24b0b712e262e78eb89073037c2dc84a7107123ae072913a8e9b129c33345c58b8a2e24620835519f51abe1d482f11a79158636786c90d9a1d343658561043636bc4758df080cb1c4c3488ead00ca1aa4357926301aa13842a053058d961b347bb8e4b1f0e013439153018d961b3439152ff8b52170a97ec6c9192d4bee03e847ca5f310c423e40658d521abc03280690a8d4bde3998dd4a5eb0bc41278276a5e71c5438987d8a3e726b43484aa9955247cc56448018d9a0e2c40052f185fe30ca1e9c3d31e1944de8d580369fcf3f9c22b91368ecf007c3b352ef809e02c2975c73915094ba6117864f07713c4e07981f49a5b163478947558eaa00da4d6c4e31359320e5a08d2d04fa320a973c03b234507a62de81e8a5c7142c791c6f1028a151a05fc58f1e45011e02380bea5c3496c1e38038a5bf142c43a52db8b0e4b6602b838ea5af0e6c18183808aff141c2bf52d58c9a0e823c3c3690f0d4b468d88605229937363968a909b67373456985531b65401635b9004a0971bb4825927f006d4b366998c830736308a965c0d900e14b260e280e927a5484e1298270a4230f842f451758d4a14ca8b9d16b22e648443039226a2d7484c8b5860122e9484e30286032425433650e8905043624aa804c03d00dd3f2e16a867482c305847e5815902ae40227e5c1611f9605947e9416182c605840aa90cca58b00c409552c3805e104a95fc0fd027940a6814857d2045428e0e290a2a57714ac2ba52b9807601ba95ac64b0c922d2c04d8d42a15b0074856438386060e0a856c0330825)) (q (ReplayFast.packedGroup 6 0x28f6285850d172d28ee7a48eff10ce0fcc7a64a3587ca17a243ec30506d621f2519c43504a61882518c30506d6487a1bed1b923160df48794a2f870e08ac3c34a2b878e3c322b8c033004204aa2b1ce5d0ac615ac2b88d9a8f73024c26d80d48c6318c483a9057052a41b22b1ce5d1b8a39742b28da08a9b158c5638aaf0a9a2ae22b1c5631f722aaa2b1c5630f7128a63658dea8bfb3a4c2ea85fc944b262c22f90269293021414b92c082c305844a44a218a1634b250ec6cf1d5528661ba90f490e71ad435b8872942b45dc19690e4941f09f496b49ff8d861ad41a4494d8c9e08bc714481b80c634723ddc81b129a0e5c1cd8a748c6318c48c18299225518c614d8297224d18ae07487ba856318ac15886311ae516962de85a493f70f14171499d807e117c4ce49f988a62672123c4dd048d241e483813c93eb184430b86c6937b071c4de49ef89964cf24f5c0e102c601ba4f3c2630c41002e005842293c727442e5413f865a04fa4f0c0210101277e223879a920f241c9ce49d384220a424e8c7190d31272607291a29387138407347b181ee1ec246fc68b11bd091e16489b2827f091c09f49c1878245924dec4c926c926ce03180f501a9267e15a89bc933b0394038499981d61a2c27e43d389b60f4a4cac7850b85262e4c5901f08a648224c5c447089a40ba4bfca6315263ccc2b9856d155525d603b847e92df0c8c4b4c055025924a6494896906ca0d846744969974e0d9c5e649638e6e4baa4aec64b05ea4c5a4adc99d1a51255e9668cbd0722319a4aad2cd072e0e54605494f929e2c6c592839b1691253e58c8b2307222cc24a6c81b14f22a4240dc81b14e525264a48fe12216056c85449499bb205740b390a4928b36a49244943983e0e6c63f494192820a6414a903c928340e414b90b0926f45bc446457f99de337c2bf8cec9267164425b4929954a29841b18a7c922b06d447d490f80b2105a485c0d9162523ee027813291eb015c09948df894a4a52465c083057d22fe45f86030c0a3e5245fcf150c023c0a45dcb9f09f122de0299300915b4c4c228846b1c8522761e38414912b277c005886d8026108a40dca6714d11ef61ca839718111eae1cb8bfe8f23310c650839119f91c1e6528c4b07223432344cbc70e662e92342c73314f51a0622e9214896312c4950462d8caa3bba2abc25304ed0eb61d688e48133006c016823d0106026228cc5190aa2158c4f0451993a2155c4e94425819a0f9e06586788787140c2a8851886b719341ad43ad919626644c5897f12a20e9613e8093011a0244047809b20ca410c243818912d10e661198f5e870b10044ad895e86b7163420384be854b10043f4427f92ba2554243896882771cdc50a4083803600b4041409987160a9200aca110029025e39c8735133d020e17a823c802b0054066802f0d022ca200ac099002a323c4d140158132323c3428083012e0eb404c8c8f12e20da41828f83120a28ac035813b046628dc13c87f704fa0b6400a88d306b62dec04d89ca82770eb4515809700d64cc204cc0830132253c4b8409981060eb404b806b0276268c04c899482770eb4041809700d60e64593809981960e940168259019a024c048808f06ee09d413f822b070a2dc437485b30cf245cc04c91ff0afa04ec47a43998196020c1d283ad005a096404b806b1456250c1bb839104ea0e6411588fb04fa28921d6c08316520ddc20f427f84fe0eb449b4399811a024482f803b01b2024c048919307ce46421bcc6b90d8618621adc5d5011a024414f90630f7a18049204083812e020c59442a5811a024458f408381060de41524083991e109420f80cb191e0eac1e1806b019a0244016808f04b209dc1ad808305ea19e404c8385073222dc4ba4399872a0e5c4994385a1ee18148764083991e01ac065802d04b209d410b835b07560f0c0668677010625bc4a48a4312520d54436435b8e6628ba041c6250c5a020c49789751476288418085d50cae08bc1c2890a8107024c0468083011e196c87c90fb209243f41cc84cd06b50f0e15283790786323c212c9a712a2032c1d480cd005a052449b8b7107361b9c37482590b6626144fc898a87871ccc152892f06f2032c1d48c8f12ea024c0468083029225341c88355236646c4863907708b213340e4835b81b24b9a152c02b003604c464788bb14a60a941ad8733129a24bc45f89eb12ea0c0c1c882e90dca04e4586435b93c622741ad890e854b2454454893712a2269c4f1830105d21c1c36f839b11760cc45298139130909fe1c88395129906462838eb882a3006c015812a8277257413e89fa813302643018601228902668ce86052291025e4e48096802b323c51580cb018a0234015801b01220bec51e80150c9e08bc31682bf074226cc1c584010265025e09d80cd0196025c04c815104d2098c7af819082a3175c9748b0f02a1064633a862082a3032c06282fb1ebe099c1198689129624ac4d188ad148d026609d809701320334065867911be1094990409982a20054974826d01310546065802d04b20244134826d02a2230c4a58a37120a25c45158149161e09f44d1839125a24304195914282a3032c06282fb0c8e0ee404cc6b516e2032c1d2802d04b2252c4d1892b12e228ac1aa839125a1025e587813b012602340418091011e054440d88951296) (q (ReplayFast.packedGroup 6 0x89c5c38295129e2dac3968b6c929f46a48838a0d142e10a46f9862f19ad0a5679c8a1f129e2c9c82e829520a12e1e0128019170e196450588e90b2e13cc9154cd9989611cc43a8263009a0f1412f806314960834066824d1b1d23661d38038841b0f1452586170c2a4c04171850b083e04840888cd9041a00dc9328091011a005415b863111b223fc48288dd06b239c266cd24f25c1312e2398263009a4c041e28081018a032493c83b10c2a18441268a71016a4b82525c41508221934714487588e601346258081009a11cc12583c504a6292c86f851324ae21d2625c3c508e6398c0268063018a45bc5a9834a8d03112c3404895a41a486c2239228801f003c66c873519b5003e39c873d1ae5002e44a800f0015226e042808b208d004606d8010812f025c44d44d589aa109a3aac6d71895158e7bc87548a9b158c2a64c7f810e31fa7cacf950a5a14a48f14f95a3ca14ac8fc4f738a0e33ba705c19f032d374e32892509b131ccc6e94d799cee23d41ce44b5896a210207cc1f101f1241e0ae890691bf237c0e481c3039e43a246fc8df0382072c85348dfa146428243cc20b10f20d22075c0eb08ba237a4dfc091137d1c2604387089a8314a460547519a8235e41f18d8886571b343a8432986560ca261fce0b24b929c60318049226d29b6026841694d729ac61f8a710aa229b261fc5530ad63122535ca6b187e157c620433ba2de0cea7a7d27318152a6e2928a951ab2156454d46598cb2009232bc71920d510a621486569e9b162434c84bd01e2397a7a4c3e51cb628d27a2ca951572353c2b78dc49e87149c29490d09e83136c5ae80331e193cce35c86c30c35397e25e8e5f096d18fe28381890c7d1f6638e871b0fb13cae26e809c9e2b18a42e792109e0720242e54eaf92be21ec755c50f02552f362878bcc9a5b34b436088829d33378c53f4e2f8a1638ba444c88905d138be1c792e31c5e4b7a72ec07f253138be1e292569c37142c9718d8f078a0e3a649c7ab1925385600d92c29c1f0bd44054dbb9b762e860bb8a3e94b7296c5d0836114ed2446488836312e1382e92b8e2692f301a423e897885a3032c0a28ca71b524b8c0bd83c505a1380e06582d1a2de0b42700cc2b0e5a30a26f5c21f045a00da49bd28b11e90b4637882d1126d37660f985ca9b53142c4af4da1888a01c25d1c17710b12e8652d8ba095bf05dc64b4adda4f62e8a09fc1cf027d1e4e19a854686cb1e4c1b28adf06ce2b721b2c79306ca0d845784b8786a62c1c5c34cd799ae1eac6b84bcd814a04aa5c3cb87179a33a41aa8c3a93a71ae435886bf0d8a274a297c5070b3614ba625c6d90da6312a6cdc5991bdd363e088811f006d26e60e089b88e8700fc3a140e381c64e723d4c4cb0f5135360938f42971f072c5c74bff8d5a2ffa4efc4c713bd091e04982469a8f05bc6c747f38c921fca69dc0d92571337e01d92ca99571bb493f4a69836a29a2653c50b25b5328635986bb0ce2187c27092871f9600e264ad28b235912ee37884ba98ff134c9264109861a0422177c64b05dd31be3888ca68337058c0cd4c638d9e325252ccf2b14b1314616b84bc803300646288bda983f046c0cb4c1380aa4aaa4dcc0db1371302e0e492be80a7014c1e384b30825302616788168c67056431946ff8d6e1bfa245c1d30e52122a512c6470cda10cc74c498b944a262c22b844f08924072512ca251812118c22d90249813480c234901a944b28949024bff8d6a1b0c35d8a6297f3049408a8cc0906b173c3138551106905c60b8820e97ef193420380671c3a176c0928d1c906b20d49464bf188fe1d4c23e4be986062d9a5efc3f1071d1da63b48ef892c31b344b04835906a207a5e1c3d91df128965129214972b103c20a805324bd28368c69083052e46ba474c8e9176e2fdc1ae8b9491d323a4613836318dd23a61aa83591a7519662148a0d0cb2196c4748be8941b2f0c506865d06b2318a5e1c8e917e110a62148e150cba386a214c6590cb63842012c0250851195e70c8e210cae387a5dfc6ed0a8d1c1626a86070e092aae8f986988f871f0c6a68d47155615746cd4b318b1a0e3a4a0cb31128240ea5dec5d71d5d1e5e2a380ff22090cce09c83328707440485b81551fd906960c481db072206943cb83828ce73dcc191463f890e328c31f41718a160e3c02b841300660f2c1e383c50a8e05c497281930ce600e41dd4b9f8436212c3e892ff0bd527fe4ff861a865b4474896832d21652e5e0e181e696ab15c42f09297003e04aa5a7c3fd25a928b659d8c45028e28b2515c4db14552cc604a8941215e0a6c85f4b27812a0a5c82e4b25803e00c40964b1f806200d47a7887108292c665e18b13977a0f945df478d80ae1e32587cb0f16aa0a6c14b9122961f12ac25491ea961b03bc0574b0587220e6c66e474388c60916122874313d52bfe4fc84c71c1d2a4e06281f894f70f947cd4a79820a2fe2320c5a90b910e063208b05070129ce21686f10a161b34201847322de0924088921f041a00da534c0ef14cf013c0554a638ff20d02530c6ed04a64ab48fa81450d8a1afc35886c30a8a151c5a984df086e035492282c700ea01541374a53980a306a505caff1415291e2cc8dfe85630ac47018a470c6a18bc7004a479c06291c7054a0b94162f7a523c5e31c06434a521c6492485) (ReplayFast.packedGroup 6 0x138c70d85c69afb01dc3238ca90c321a6400a8a3b1d5a40a48168fcf070a1bec39c872d19fa2eec6868a911afa322a816c6470a26051c59d85a9037d3f3e7e78ffea0530be451280d4a04f0e248c250258e723bdc4fe46198c3201dc65486470d221da480cc5870f1f138c2e147698c8e005434c82f91d5a035230cc0771c1e32a403b86f5000e40643778ef90bae094c3b483f70c323c82142c285007118667af86470d320abc37885d70c321e3c41f8f4c97af2f5c1b18cfc84af1bbc33782570c35408e4e186909ddb1bc4776478f8c8e38743c783b8a03703fc09580552035014602882bca03700541d083b9081a219a80cc72d0e72406261fc5d9187d4066699862f19b9404606481f890631fb432488311e99400661b8047015e02c423c8fbb0042270a03bc0771b3f1ce44164ab7986e011c23f4aad956e367c2af8aac956f15ac2a88ab69fff3b4c43d875309be138478b40778e72189c03b872d1a6535963f686491aca3d327fec7ed195e20c632a88309ff70c144b7929715792e1e1f88b869ff313847694ff78a16152a30cc66d08721862155c32906990a1615582849feb19247a64fc382523f0a7f9c58d1fe60e3c1fa8d489fe714346a445dd8bbe17746a449d193a2170a7f8c0151fdf1924722cd131556413a03bc0771c893f8665384131b5101de51c807704a610d45198fef0cde005497d80d480ef01dc722c7390e5a3f8203bca390dea3fac634873900ee0d4c51c8ca92636094c7f78ff10e5a33f46868d2b1692086c72283c290bf162c42f85ca9fe316cc78540779472094c7f780cf1fb61bbc00a807709ca155a7a3d1a51e8d01de03b807d16d6491a7f7c66d086618827f5c2530dde0c141b48fdf06913f8666e86351a553f7e06783a894c30dbc5304fd9a54611e27ebd36124b53f3e0a2836f00fe4a640f88fcf049e0d1c7e8c37f04ed3f3e00a80d51f9710c47694fc586de01fc0f692989f87045c01b49ff8dde0b1c16489fe82870c340a14fb984aa4a227cac01517f23d125f3cbe706c634aa7bcc0ff06993d8e08492589e8b094c7b1436b89be0352112c387060a0dac11283229e7f1c641c74f298a22336a76cd0371da332fc84f4c93a0e22c16396873919b928762c48a1c8f571eac60a87ab160a31d23d5cc9307221eac6184ca3a1aa40540aa91128c87084414744a98ba21f943f385f90306139c2f6888b0952190a4d4c27d1351160e0c485071945069e0d385829947328c5a14eb58a16336a73cc27d109d0bce17682f301a939c680083b31fc538de06381f89c3703240f94e039c06386c25384a520f1386e8dd84ab20f5380e83e91c5095246f20c6c38b031937ce13a827101ea020251ec6c1147937c62c7906a937f03c4057406380c626fa2b1c0630ac537ae0318e1a85a3018c1684c1380c6304a6c7c0631bd535260318d8e8677018c19d47d980c61f6268ec0631c052fe60318bf89557018c5554bf780c62fda272c06309c929ce0318a728f73018c3dc4b1f80c62c7a53cc06314f133060318cc099b7018c8294a2d80c628b2530c06314c1267e031899e8e8f018c3a3499580c6265266cc0631be1335e031924490cf018c43340bf80c602fa668c0632095330e03192f29897018c91b4c1f80c648ba4d6c063135928ee0318a3a97a7018c9124bcb80c649925c3c0631a392db6031919e96d7018c8b74b2b80c63fea438c06310e10fce03183f2964f018ca30486180c62182421c0631085217e031885e8f0b018c3c24b1980c6498a112c063044908a6031822881ab018c06a403780c600da587c0632479288e511851a95372d941b08e44943b194450e46e18a061b842e7843e910f221c7514a49860610fa447c88f2191290676c87390e6e334250bce5f142e02a250fca43037716243248d130b96458c07781bb1cbe285e0108b2a831b194405382be8317062c0c68b5e941b352482d8d60936b018c861497987ca332a4a7ca9b1e892396324925091bf018c04688fb006e48f446ec3f516610cb6031812324410ca607f814a864f0cb4194832721690a561df83e880d315ac7a440639c6e01a4031829508fa26d243ad20122d218148f442958e660a5232cc38b057118c67ca90d68c4b192c50e46118a5a439a20fcf9521a90ade2e786250bd10a56031897884a30b344e9424da40247c431e9196802308340318075049a0044046803704a20b5c14a87130e2a12dc0868820852b094416b8295049a004404686110c2e29c2128c06300220234128807908720352008c25104a6098c03c82650c2a097c0318011083e03540488093002a0adc31888dd11fe2414738835d11c9004693b816f041a136425c8263052a093403a926f0872137c066825104a60994308861704be018c5388d8f0202107c2e486590f9a0eac1058f3f1da23dec73c8f291d6a237c0088b0e8e532c645e983df1795196638b871304be098c1604295a49e00e2106c265052a19641298295041a05bc0a7420d88e6098c14a8659009a097c0318439041a065232cc473009a0f141d880c902de020214ac473009a0f1412f806310ea098c6258cd905a6437c92b83b112b21d2c52480cd01a609640188b1f183e142c08d854507561ba40bc81210c820a5420382b10e52009400c86591482282a394c37d23a646e48ea8e710e52330a14ac7671042)))) (q (q (ReplayFast.packedGroup 6 0x1c04440884b03ae07641ec8c871b3d07664af850d08ea1f0478541d7910a134444088630fa2212c39b87390dae1bd439d8d19150a34044c7898d1a362dd42e88c87027218640228ffd19c60f745d7877903ee0d5c3bb82d3167a086404d9001209a40fc0eb81d9029a03ec5af4baf824e0c545d748838baa0c521cfc40108fe0e7c13591ce8cbf2a041ab8baa85a73ff416946198baa197c2108608862b22043e8887f062a3ae21adc88306b61862312cce50fe6320c7da45d38c960bd42c383a70c4a1a521e7c341079e0e3a157c5d3055d2c7e2eb8c3e93ff0b144ff452f8dba14ba556c02d1559169626485a48f3b03a43ce41e981d207a2438cb1f10e131be28f8d7c86af0d5c3344bf78e1e31ba58fc5d920ad226e043889a92931c4438682ec897700cc25d41718dd205c206ec0dd129117f632e85fc92df0c144b7481b809a206a57fc45315fd2ab600f8b1e8c57071c31545a5838e1692471caad1b651e76263879c83d3071c0f440a391c6028a2e9c35b17ed0f6e1ed85d30bd142ce3aa90b18dea0dec52c828d239d3ede7db8880a077015c3d34fb78a063eda7f5c64b12c10bb616082bf05da0a427c4c2ed04e1391602b84168eab1d546b3d31b1471339e7c181290d8a23745b64adb818a032c17d47558eaa287e37a82331ebe28fa3aac7551fd628e23aac755147232a40908a1f12ae2c14146840f0dea20dc6cf856715b5287e03f847f1da610bc08e841712af19245bd8e44920740ec4af4755943e28e4654895719ce1fb432a87550dea1ce439688371b3e32dc8518d0d09ae322c28185d11f420c0c4814ce7851a1bd46b3872d0e7220dc6cf8cb71a1a33ac2818f8892af255c67387ed16f63f06145866d09c9339e582828d0dea1ce439688371b3e428c5488ceb0ace1b641af888e92af10d423a847d12ae01f43248b7b1632344a66dc6cf0a16329c08b8cda943f32a451c8a1f1f812cd66738b349f83049c7e050a5906233aa7e0c587212a170c537ce1b0b65287e36786ed0a16049c5fe83a70f2e4a1c21b8039143e3f82161c2c304e10d9e1b3835d06be2a321b3cc2706ce29ba515c3050dde0da4129834d0d9e051c7e08b2a8a9700e49438a2b0a9541fe09c917516cd3dce7b98cec983f0dd45b68c1ea0d714344da503b87e23f0a7becd03078633ca60fcc1f006226d21f9c07f10f6444420b430984660c241ba8323021e40ea184c6c3060e0c241f98f7ca0d30f2420b500382f2172a2f2c5510a0617924abc0731ece1bb421a895714d92bae2008aea9fe303fc0c04df5a18e05748014d678dea315639c8c54851b1bd41468a3e99ef10047ac4bdf97be35224aec43519a1255e1e4910492ab11f423f842f082d0b4e17a864b070e2574169822b1be90a3698d828c8ed325544ab457f8afe33da36bc6d50dad0a3614687691ace191c654858b0f1f1a443c781be9f7700541198bd29cd70fcc70e47698ed20a346548d670c8e1a440df84e11da61dbc27181f30b91359e146872d0e72367c3138d3297231dbc7dd48e391c60d641ae8bb291c7308c1b18b90851b1da4146801511c632a264dc11b17fb1bb421a8ab78a161e5a4f3cceb0722326a26bd23f16910cb626b82210659238e067885f0cda10cc34b89e708f91bee36283092209135e3fb812316d90a3647183990dea38ac39c86f90ed232a4067828d00ee1bec3968c8b1a5630ac5a48d390606174413e84d7188e2adc77b906889af01dc61586d919fa462426b8d0d0786140c5fe44d7802a10d47b38fc91ace3fc4132807319a1122e26b848a99cf31dc5078ce6989f008405448e38d1a1da44718f5f042e3be41ec8c4f0dea42941ac86f9195f41ac41b48e38d1a42941ac88e3195e1da403b86f50e5a1be464b9025212a2adc83f817b06f531b602a823c91c73a7c3468c6d06b232bc73586f90e721cb44718d2b07ca33aa735c3590cd21f5c29183c30ed21be417f83590e5a2cbc1ec85e71f923722636ccaf216201dc37c872d18be31b47358c3ca16301dc3968b230436317a657c769188e32ba857cb37043633ca657c6f5106e429437a8c6906b20bfc33487d70a460f0c65783d90df22cba657c769195e4bb423c843521531ce498550a580ee428e39c8f3f8e5a30aa657cf3f0971311e1fd8f3f195d26a618189a895a30e1c325895d04560bd416982c104e609c41ba8cbe8daf1b5c36c8c46855f191c203828b24a20abc7ac405180a20ae23a8c3df0ea11da658287690c5e2b42850c0ef0579427e33680d48ed31da458250838cda1a5a195c65106551da63b48a38a0f70fe483cc3071f8541de22a900e8c4b18944ae941900713ad63668eb4a0cb142c46e8d488ed3419432386910cda1da283ac35d06be2a1a835c8e318d130b63988c2c98b70d6462d50658c6a367a62dc35d17612f9662d8be4a0c7330430d505d8cda10e43104df59bea09ca82bc3f72639414e03e847e9abf175c6af83c51e41414613c833704e5412e17c880aa08f144c776503d961e0e3a287c95f073e14342879028a0771c6c51d4af38b9a2bca81cc2330f0d01de03b8a38a05308d411180369f9f38a477f8235006d3cfe94384749afb04146ed439f873e0e843608f3e8c3317642ed8fc280ef01dc3238ca90c323ab43488699002a3bfc51d803320523f3c6be8233065a1e1c0df871d205b) (q (ReplayFast.packedGroup 6 0xbda2bfc6f50e5a009431643db8e720f6a268c64b0122023426843db8dea28fc14683db1c1e157e39686f5106e34ac67588590a0a29ea268c8cb05790f761f0897887b732a401486f51b5228fc785864b254236ec46c896087271bd439b8d190eee2cf450590c4870b1cdc50540298e7200a2055c37501561afc7c1421983da413a022c0e500dd00a651c80451952005c10c80290eaa08cc6258fff1eb2006c0178b7b0821086637a872d004a086217bc6471dfe019c6a44219808a32a41e18017051a383c01486d90dea0e148978701110222143e884d107b60bdc43183930c8e0f7410c86191ed21a8c17f8831174d086667a85d504310f766658ba505fe18621edcef91ebe0f6410b8cae870b191c7ff904b1d5a289450880d4805301143238ca9070a005c77f80671a9226144bd855b008a00a414683c31952383c15780b107b50d7e32383dc85ef19a45d54045808a367a055c6cf070e192c11582f51f06290c08e82c105ee02aa152cc4f097101163968045054a343437e8017051a140c32f8ee30bca2c12152c35f1d3d01166cf835f0db20a3439a855f002e0f0c654804506be0a9439686d9051a3a7c2bf88810e021544686457f8e5a17444258863146a4292152c7350db20a34152855f99f234242af85511f6d0a9636c828d054a2204380877d225d0a96146884b16ea085c1c3883307261744146862510ee0bf4191817b209e17242c9857f14f60a92312d0bb1ee50d7e0228121002d011600b828d0dea01141af835918b617145d5865f0a0615447718ba50bcb0f6443d435f808a0d7c34f87d70a463df21afc28d008a1bd41af862518d2174417f8c330bca42ba1afc7350dea31a42e8835f0bca4c6c68440458dea01141ac8c68808b32a414687e3160a01142c386d9104a203c4168d031762156c4448c80905b17442f48ef50879203e36c88530942167c442880e904b1b643e7887f101f19a4380855b17551f8e00b8ca9051a1bd44078d9f190e0f643f1480f90a6167c3348c688fc7161c2e5817908fd1df603f8a188ef303245f847598cd21dda36bc3fd10f51a7e3348bb08cbf156c77446198726140c9468af310ed157e380855126290f0e00b912919510d7e98d8cf8854b0f0c67040179d36428c39c8dcd0c321ce46e6873906be005c2b9855f1952161c32f82a51609197e666840112be1b0470e8a3886bf1ce400b85730abe0d7c6b3828d0e5a28e45828ca9212a18b409381f31a1a2ff45c8462d8e5a1bd46348d9f218a2d22312cbab167243146814619802e15ac74f404585fe01122e9d31b147d168e65c8a3e8a6b0c4c34f870085ef192c06382f713a60ae2284c64716f60f767a6828b0fda3ab417c84dd01a9005e39c80171e7d04ee1df8afe802f3a6c51c8739027642c400b82331eb20f643aa8e0f07ba0a34284872d13fa359477b8c372139142636c86f50efa258c1af87590a390f76707823300520d6c058828d07b71cb4812909c86cf19c48e8413b8dea28fc00b8647216208cc89086bb03a604ec0eb4017802e28e2022c3031735005e6cf80451ace005c146873906cd0f565c88dd886cf1b641b385d10e02223c4408863195220c41ea40459b3e005c6b390b1008a1d5436c828d0e02223c440884b0fc6218c64383d90e720f6c32489330902436442784d70cba320a1edcb3519d50f563968cea802f3a7c39c801706cf0d7c6e64017802e20b414686d90e0222044258366873f36a464b4367990e0f646d48ca885a71ae437d842d16d9005e16983d506ce1d5436b82d3002e36e439c828d07b61c044408393073d0f6e1ae835f15150e7e1e18d0686cf0b4c1ea8bf514b20a3436c82ff0e02362c44042d38e720b4a18ac2c504b10b4e85187351e6e005c1698a5906ce0d7c3aa8a7f12c62a24540850326361754528831520ea09041ec8a4914e90c562ea8503106a0f941ec8a7d0fe629d424089a885a71cb4686828d1e6e1c044408393002e1bd41e188368483191c11d41d9829e43920ebc12317a5074e3679026802f1bd465b801721460116396873906be2a4200bc7350e7242cc36b828d0e0222142688017008a308c60d8c270baa0e7c10c8c14808b005c14690b30dae1c0444284d10e721bd41cf8a3f0c8e3bfc022840703a6049c1198ad1186e44842e6828f03b2075c10c8ce516822bb4641809b20d9075e59c8ce115d2075c63d4219883a18b430441d9966633245738c7503af026c13e906c83a70a3437a837b239d011637a86d70e721cd4380839f147e191c11d88810fa21bd41bd8045176e220c69740459eb2387410b8bff1d3a47045d28bb3083a2eaa00bd0a3051a42cc36b87011102212c0eb81d904322c146cf8c8707b20a3485986d70e0221fc41287db110a1344440886310961cb439a87370e722dd46438c8507b6011400b8d2f0ba6189200bc80f0ba2074c5468d091336186420e860d0482005a0e9c80f0ba2049c2e981d3167233843f984811cf231ea0e9c619083a183402f8241002e20c453e4017827241fc29985350a12141c0e980170b45086614686d70e0222043e8873905a6174432f821917660d5c5444219910a134418a821917490b4e69288831761086620e8bb50c11076643f88251102212c39b87390dea290468c8a851a02346c6438c85027210741ec8ce30a66140459841d78dae) (ReplayFast.packedGroup 6 0x228419385e723ae07fc8af48a1a3be179c89a4705a402479c89981ff22cd0c9e88f9131064e1c1236bd1e70dae47da44ad08723ee12ac8ee43e7865a49bc1f343919966348c1c88c5687af049c1eb8161065a00548ee42fb85920bea383c8950e0d225e23a84f319252256529839b180a31ea42ec07903e206023f1cd310e663862340c62f0c6a36b2339c72d1ed913ce3398f0709e6482c22792068ce72254340920908a24812279c45b0892485a058c0b1045619cc0588f830d7e325c50e80b10456228451f447ba6320ae20b0c47b09e636ba058c7970e1602c4119885c81631e5c4d483a702c2047436780b116f6290c3248c1f0072005c24a883f128a4bb414040b182c204744d481210f2e225c1f98c93081e02c41d380171152251423d90851206499c3f1490388f63d8436783230d8a1ae432187e287e70fcc7ff48c39b3e3b5a45ec6350c5211ec8428d9116ee026c584489782c2048408e8897115f01fc4aa489782c20484454840f112e324a454c0171dad225e00b894502c204740588121074e11ec8ee9085002a307c01a828f0fc7463c3d3d2391c561ccc5a3809b19d11e463c88c79072a0e5c601431584f20c5413a462d8e66334a2bfd1db0afe46522f2c47b12e6289c708457f8fc611ec31684f387be0f8c6c6447b87c20f8c6bd4285920a09f44b84167a46a13ca0b0c70b02c2492c8d0816182c20a144d48a3f02ce0e9c23d814f002e25140ad807d04d207cc4f1447b82c20a144d48a3f02ce08c41d3847b0afe005c1ea89450e32056c134869882cf40ec4ba87a682b7056c0b38df483bb07740ed8d2082af43940ab91ce88f717940a480ff05a60532142c161112e088411889a9050a01f423d48a3961e240a142c70b063a0a14062847b83e64252142c6cf1f862c3c1f8897d050a11ea450c2f50c96384a0efcac703be2a3a44bc323060e1b140b088970b0e240c0628dd8912f0c8c35c8fa3192d05864d48161206649dc07a89e30f2f1c2c51f46d7888e47722c1c73d0e6635d20b0c9a90b06006c01580c5019a07cc096858702c22c1c89241618b0603140f983a70292023c0b088a911421eec4518897115e22f40c4835d21e1160e36b83a70efa27244618233064640ec7ac86c50d723d940ca8583002e19c43cb89450852352c8fe49c98dae1df4412870b10ad26d68f691950c7a47f242bc75919251b5e4d48587022e04a44da838f0dae215c20983c51392386c4f9910e82b7435480a815b236927ce58386631925059e0af81671f99272684a89a890af41ec42b49b58d8a41aa36bc3f50dad26a63858c9692c3031c12c458392c20d02217cad5149a2ae455f8a7715962a942c18a5486f310bc1bc499b84b60d1a4c2c0d5086611f205ac671016a09a4124497d87e210b423d43d1860609f432e8380850b10bc95183d10de60a1436345998b32291c6cd85951ba9055e0ab911a92f71fe42a349799e520cb24b4c033208d258e6d483c51fc1258692b92188f8b1c3c386803925c21f124a7c1950a89232e0ce854690673cd401983b48eb3232c419846d08c2119c80e445f929e1d64226845f23c1253e8ec900d08a6475a465c8331196118c22d903091974084234920a911f00cc20a4889871e1c641ce4885a1c227cc7e948339066221422e845f206922168178465245113ce6b98d4309e63562441c867224121fe78e86908cd747ec50a866a8eb3403c22390128c331d6461845558aaa253a284c6190a11155654a855490ef21dc8ab815d216d21de0b3815b2179218e4e491a301b241f2430c8610c0618148e14861a2a218048ae485d8c8e48ca0aad11b206a05548724833a41a4824235901e905b3fa489e84532271209602b84148c2b1854572480f81b64b4a3f1cdb707be36523e2c4c128251df6019802102591dde06381f485570c1437782aa8eb31cbc61746199c7a18620f5c0e103d51bee26f89fa8db314341c745558db215bc2aa8ab88db32b1c2ae8dc48daf41e44da469f8d860f5a316cc9d04fa2d5a312c3e31cb6323230cca1b1ae917be13e8b5889db13b46cb45e586460154929457f886a1bb437d85470646144c4b4455f959e318409c8dca86cf10a41b3450f87c617bc4c3450992fa35c2267c7c50b9512be200850e87b7219c5b583ba8787344c42e87f2875b257c7858e6108e90e168b18d1285ef26ec6608cd6802f005c85142bf86c6306a00bce9b0e72005a055c091011a0afa014c649099d005e055801700520bdc1c283ad195228e40ddc5890d9e19248278d1303760e9c0f8871f0b52458c627925a875b0bdc1d680168157005c1c28119195202ac51c4385870a28e21c9c50b16610e1617b8029002e0a341e1839314420f6c36b85090dea2f441c286d90dea1c0444087d10eb10f6e00b82f707261bd41ed439387860bdc3248017051a12bc1c984cf8b12413c68981f1142e458a257c3c305ee005c146821907250f0e70783c287b71b5c00343c3805236ec17b8649002e0a3437a84d11952413c68981f10b52218434a80630572085c3968d9f18d2009497843ad8dea086464b42f794721ce400b82f707b60464090828d075a312c2af42f794721ce41e183db0db20a3437a857f05ee1cb441b8025177621648128ceb05fe19a428284870faa1f3c267843d095e2f0c18742f7851a005c1ed857f1422))) (q (ReplayFast.packedGroup 6 0x32dc32f8d0c85a70b4c091807707a2085c37a8c5506590dde38d871d07310b4e091807707a232a451c823105a60dda1e8c123060a28e40d287870fee1c741e886f1049a093c1c386f507aa325a1e8c1230f0e1c7438d8305034a1fdc03b8a3919520ddc1ccc6911ffe40b40df4387875221f21bbcb0506ee1bd4396873910b232dc2438cea86ef1bd43968d9f0e7220dc65b84d712a50dd6182828112dd0cbe12d828a865b1cb437a8d9f0e72216441b83239f1e33aa126c3050fee093218ec11702521b3c01b82b504550936182834906fe0932181cd0d0aa233f2147ca910ad633f2140c01d028e223468e83a8849b0d34719826e83af3f6425b41a586d2048e12680ad06ee0cb40d28233002e251489085cd0c8e3bfc1cc8f59074e0a3c09183871aca30dc0eb873317062c4491c8d990136417a0ebc017128a2d1c6988d37185234fc1e88c88824708cc0eb81231f76023418e8904849b4c6c19641a5815a06941bb8378834b0cb498d832306060cb41c383a7015a0ddc1978cc71c1a2e0c0d282810c92093470f8d990fce139c5a18dee834b02b41bb8c7306ea2b646638b11034a2162140c1d3050209b434c432f8e660c0a191c73906070cb498d80ad06ee005c6948b47185232241818d3f0dbe0dd454789a3070e0e9c19683530d9e34dc19185d104fa1f943f383810bf618e427386550cba2fa41978501109e34c4685823f09023ccc31086ed00721fb466d84350c8633a420783dd231d0f5e6d4883687230e443de894283bb07741eb81e316010fce314907087cf099c34b43d7951e077457843c38b0e257c96c8740870f02b41bb8c96865b02b41bb8a3e864f0f945bf8a348647005c69b8c29168e283c644431b8636058c0ac8fcc86373f740ae90a6860f0ffc4ba41df85e609ca0ddc1df149902b6056871b0f2e0c1c0dd807f063608cc7af832c863702b40dd830702421e5c4d487d900362dec169c8af07e506ee1838797015a1c6c19389a9037608cc625801b16f626da0ddc0ad0f2e0c1c4d4870b19261c6c38e8389070e0c9c18d92ed00ea01e41e1840f06f20e9c16981bb072e1b5c19191d708aa476a1e1d251113a397a18dc7970e160b4c0dd86f3015a0c9c1bc8c93074e1c6c1cb831b08bd0e5e572869086371c44367831b0f1906ee16980ad07120e1c3cb8307064e26a4385837919260e9c0dd840f072e4bb400b8161115222f48ee4397881e215a169c0ad07120e9c3cb8307064e26a43858c93070e0de400b839705a64bb493b904f02c2103c0cc908523b62bbc57d854f15f10b4e05683a70f2e0c1c19389a90e16324c1bc8397070e0e24388871b0d9e0c6c190811d04ea0f0c22f840f05a6292a1e1c6170ff221fa1cbc387002e324c1c481bb02c2103c8ed91dd08ce47621bcc01712890cb677f8314864f0484183432382c21a043178750863b2e048cb4307815a1e5c1c4871d0e3626a4267869885fb013404042d3878e3d32126c0171706005c70f8cc71a7e3924639422b825240f20ffd08d0e5e1cf466e41658e3a033e93b85ca816302c41cd839718ed02c66008395182d02b605889a90d9e1e5c1d380ad019e290c5bd8039065a0f1c1e140cf8f2e0594067823103fe02b438586f301621b3c00b894504420e9c089831d049a09a434c86970e1a0f9c11582b508e90936140847d04571fe49378f9283ff02c43cb8165024e26a405680cf046208cc2c585c312aa16cc134908282cb02c406782330456046405692670e160e9c00b8945024e0b4a056c9a90f2e255c4d4879702ca02c42c585c30b52164c2e5819d03de033c1198127160e005c118822b04420e9c18e80ad0f8a22a408981ff106e2164282824d128a085c367802f085a14444bd84e5112e1b4434b83d90caa146c40f881909422244513872b1c3d07fe7e4906903f9059605889a90d9e1e5c00b8b07128a0e9c08c81650c92290c5bd803905020cb424a8cbf107d059658380cf0466324c0588017128a049c11592670462085c1d38119081e05848c785ef063a044c0b281611152179442885230a3614742828569157d05967b086cf23ba00544bc40cf874e02c44d4858b0d9e1e5c00b81190646049c36286bf0d720c1c65c918514862fcc5b88643128a059416980cf05fa005c1d3894505a6162c45488371dc207fa17ec0b113521e5c2c586cf002e0e9c19186bf230a290c5f986b916e225140b28119024e32e4362864305a6033c18381130246093619683e7049907fe222814f05fa0de40ff83d9078e146c2e188190b66138c2af88e314d61b8c4b341ff83fe0c9a1bcc42b221d07fe1de83cd2826034c26e825903fe1c12067c6cf0d7e32e4089812707ae033c35c8b71024606d40f78379065a105c00a889513950de6017909f06f10f5e2c585c720c22d7463542d3881e324c6a5857e82cb02c44d4858b0f2e0c8c35f8bf3024e1ae45b886cf002e251452183070d8a044c09183a7023220cc454883702ca172c169819d005e09340fe83e682cb0c8c36286b916e20c1c3618123024e005c2078c9320b622841eb91dd086e0054196415782ae44340ac90ce82bf055c0af81652155228618a8df312c240ca1d5c0d30755093600a809301220e9c51b8945049917be6db85ef193d157e8fd91fd21aa26d48f186010abd1a7e301860122c10c9e362869e83ff) (q (ReplayFast.packedGroup 6 0x11bc23884f100d6090c7858993105917861a980771b52157c1d289a706c624ba24ac7390b8e1cb41ae8353002e01dc37a86fd0bc2094c24a8b05106e189465b45e1802e01dc37a88371a66173c7a445c78e5a0d7437a80691ab515fe1f2851a8abf258c971407980f203521aec06906b9154637a83d907c20d64582435d8e72005c34680770e5a322c69c83011f3a359c5a44359875a325a15fc35d06b20afa1aecbab06ba2e2a28ec72d1d81146637a89d51915135e034868c899f026c24390988953094c24ac07f04e910be10d809b20a910ae03f898487bb0dbc72e43db8a1a23721e8c873253902de94380b68317021c0c543a594e64b8a1c4d01b025d0e1e034874e86ef013c46f437581d226f21b6c21b09510da67ca8c9a86970fc440d4349972620ba1a2c939084501ee03d80f8815f26fc057876f0d2d0c3e39a873921364a3468442fb9ebe484c1298f2704ea03d417d41bf837e3d7c51c41bf8dea325c37a8a3f037e162c323878e837f28e465481bf00d2161c3238e0f071a0c3a126c04f04990c262c38e2f06110c0e396873906050d0e37a8f30837f01a40df812e865f2c7c89041bf865e1bd451f86470d223fe40df432f8dea28fc7ac8a39002e1b2c89086bb0d861ad42ec82ab0fde0d04026866316090c8620683f907b50c7628586f1028a3e12187c6cb25020ee216ac50b25b20b52184cca70a160b562b88eed02550aae0a28b1e853b2cb4334428181ea0b02036d31100d9093623d8a67018e0a42120cd7b01362d6211fc2b5034908ce016802f0bc108c692f8843209d074e29e8476834b081c40241298136121c626412380421f02089c8671cd501a60918369060a01a412981130dda0d243558069060a1bb41b4825306923aa49b081471456093408ec1291d69046633f829c8227046403481230dde0c140d2825306924d843678113023a050c12686ab07522cac66082d50ff2188a08cc1210227048c03481a504a60aaa034c123191e08c408981230de228fc034864907121e1c1828369065e1a449578348822701a41188123147e325c324811307121e1c08c830506d2074c19786b324b108c651f8123145e01a46b28c96815b209c2994069834a02b409a806880e7097c215808080d306940568a2f00e60e243c382172072049c1828069046608fc64b82170b1608c41ec85c308ea11fc12f8d5c847f325c03481a5015a28bc03983892072049c3c382170466162c51f8b910b96170c404823b04be09a41a386970d56265211dd17917e108ce0b08231847e3b5a115c0c5010108866478c9682cb04d451f415f84be0d1a0adcfff147d01ce0d280ad00e6057c647815a82bf02b4182816482b70694056807302b61df411581a5015a01cc378815b164a08843be85e11c8a0f740348a2f0476057c36787870e22318c5388c970b86398423c422b86420dd2110c15f034a02b40398305145e01a4119903904761c6c1dc8a3b0bb20a020afc073034a2c1c0d280ad00e60c140af816587a2487a0afc06902be056c2078161034a02b451780730de20c1443c92ef0efa0ed424a415f82b6069405680730de208cc126824f070e069405680730de2056c81c871102bd056e03981a5041e04841878a3e80e70694056836d034a02b4517806902b60884119823124ce3b5c0b280730456425c41b422b82ca28fc9778c97092a3ffc3be83b480e728fc0398c971ffe04b2110c06902b606940568a2f0f0e08840b28377147d059676b8165106e08ac7708a228443069405687870e36056c0348a2f04760c141108a3b01fe4a3c1a58b8d049908860d280ad0f0e1c6c0ad8a3f237e09020adc069034a02b4517823b0252056c11083091146325a184c06902b608cc76b81a5015a28bc10b8165047f0c24424849f04571f8c65b88591c4a121c7499239109d056e0d280ad0f0e28fc1bb8069034a02b4517823b02b61e1c38e823f049608aa11fc121025206946f941659dae38941f0907082b7325c0d280ad0f0e1c440348a2f0476045c0948a3f11061d9c38e830502420c7436883d9085e05946f9823f068a0d0c0ad83a5099e0fce1f987e2899f38ac3f18cb710b238942438ea1013617f45c1437786ee325a0b0c1611419125665b88591c4a121c84587a723350e964ad8e0c847728dc4698971120a272c1d28a0082bf40e438d86cf192a08ea0abc15f02ad0d6e288897a861317b451385cf1c210b9653485ca80d301a45178122815300dc53c80ff0a8901a60348a1f00d2048c81c871b047601a4119830906b6048c81c871b060a0da43fb807700ae0fdc24a84cf14723acc6258d650152024454982e4899f0da40a28d1d070d0b96047851921fe44fc8d3909d22360a64172430980d20c241208a38861301a4119812320721c6c24a8121237e2844184449580d208cc091836900ae0c143fb8495025a03fc947926906951256034823300ae045c24a8a1110cd125637a9121147d117e01e89f888ab148438f40698eaa01a2215cb5306910f76367870f0e3a3fea034ca3900d2192465486911aca06fc6c184dd1b550f5617c926a80d328e437a8069024e0484187cc970b0e0f52169d36100710a3e3968739051d01a609182d300ee0f7437a8d9f0e5a1ce441b830f19d601a454843dd94620f46127838687331cb439c8837061e3d24675432d906e) (ReplayFast.packedGroup 6 0x17f2061c5ef02ca191c77f80670442323c0038309025e0aac4b4809b8bf635e2033c5ef06a6059432380670abe042451d40678bde0594323822100ce323c04d8fff14761a4412a8209018600cc734850313860c1c09a89291ab6056c0eb85d50b360db209ac647169e0ff47cb409b8bde05940338221191e001c1af835d0c8e14340038837015e41cc8388e251c5616743f140678bde08841a984af026a05942af86471dfe14340338d4904aa12bc15786471dfe019c6a48a5f0412107418e8d5b2276297c2ae8929000e0d94057809b211d05961a981648bf7161c6f545ef80ea323c76b459d883a026c1ef89372111042601986cb0dde289458182530bae0edc1698108846b08d41298cab16d63a0c814455f8dde3be41298d5e8a1f1cb45f3450d97fe437c1d7417f8b2205fa205c3f708162daa1c0cbcb0979047641b8cb70702389208bc117023913b672d8e1689531ccc6e3442b8d8a0c2c18692d90bca04aa091c3050fed01d6034807502460c8e1918b9887e70c346b643c3824a17921ccc6c10d8a3d8a1cac3e31791048e09183238dd625b2091c12300d201d419180c3192e28fc0ad81d70a0a4c6c18e8c6904360e047f7892887033eb42bf436189ca0a2a196c07d0ef10c8e64b807500d2048c1a9832302b628fc1b0830700ea01a46ad8123041219741964361994e142c37886cd04a601e44ae905d1956190c7eb8c12864701d4091832300d20824034815b147e356c32e8307065b0d8413e8fa118d20cb4432432386a601d41918a3e86db121c3ef830118d10d8698d831c865b0c04782432384a61bbc7ef8f46863b2d1c76e8b14860f296c644425597b22ae41b08d0a84132b4c698836117d9075e5ed8abf06c234520adcbf515aa0d8469b40c3955e33ec1b08bd480f30c3407f81d680eb01d40918373165101d61a985e300ea088403c80c306e6056c0a1cfc504a9030e0348639095221ec0a180c280f301e41b9812307e60c74104837300ea048c2f188f702c201d41b6837310b232dc2828f9a80f308241a9831d0c960bd434985570cda19bc03c420986e601a46348353024601d4110831d065a0dcc2f1836d0fc641cc2e7821b060e082442c81610a0a2dfc2f643078fc60d7419183070ce50826034820900510db61b98836865b0dcc034861706da31a42f18161065a32dc1ae90730436289c4288523130e41c21b6cfc10fd90dae281854f1dcd0d7697b8d0a865b33ec6de8b59193e17bc6db8395060217441c0877b0caa0db43f68d7a864735dc6ea8e19060f18a428742d9969a086c5e34075860e01a41a9831d1be201d47f9904f049610ac17a821f02f209ba03ac353060e0c7416c85870bc6157c03a864b05ea443c80c869485b301fc785909503e24bd41b58ed280eb0c1c1b986cd0246178c1a9855f0646092c12982d90d6e1af43628b0f14c601d4331907085b30d4c0918307063a0c8c12985e31be2161c034895f07860f641d282d904c605e44f142d986e601a413c82d905f2170c3318b19178a2bdc5a58d69256a086c2e7859c8647178c0348323065a257c1d28274865b161c34043238b0e400a18ec373147d0c3e687838e82cf059c6fd84ed1ae50c1e1b98c968247284409141d784a63aa2091c069068601a437e83531ace048c65480770bc6075c18386170dea28fc0148398860f1ce439686f518d220dc5a488590432086c1914255828a21742fd824f01aa16a42188bea8413080c0a2885d03da190494c8075047a035412791f506fe09c2101c30b0496487a0ebc1d70c4a41941858255243d075e03b835d0639048e03486fd0a1a080c6b380771952075c1838b0500fe3ffc09183d904110c1e1838ca903ae1ce439683e3065a0d8a183c72d0a1a2f5a0ebc2030a1a0d4c0a1830e824716240eb84770cae4a8c82785c30972048c765414380fe155c4ff86ef04a6050c4ab8ed3060e10cc33a90628bbb1b4c726450d8406359c37a8ca91be228fc215c6490b1a1b341ed904f1a2607c472f84db1fae0e34521420380d2080c6b386fd00ee1ce439686f5106e31a45a48ceb1a1a0f94946821b0c450cb641a8d0c861f01dc196420991fa2d141878b7d105d080e0348ca90b0e359c2f183530486080c02a85dd041228e42e58fff03e2095c215420382360e944af850d1a92080c80286ff1a8e3f42340c6ff02da172a33fc7f10529197e28880368c8709d40248df28c731bbc12981431fb6363c25445dd8b0e1772317c24f1f1118963d1858d1c5d188e37a881f09422dd465b43ff814a0ffc6e9461784a647d43558a6086c72fbc1b18d32865b1bd43968739065a2c12306c01b005e105425f43998dea0e622fdc07f0bf647d41bf826e8bfb035466c85a9086228b45bc86c50ac517ee3788069028639da2f2cb87017d178675592a88bbb2c3c5ef45c780d20fec9548dd310f62f322a8cfd91265147608a8d8e89eb01fc0c044f19bb6130224ed1e70c0e459a24ac2d9051511c62c483fb1e16257c2e583d3256e12e2237c3fb07590e963b3929086bb36a41d2855e848706fc1218d9e849b093417642438a3a32a4396835d002e12542e386f70dfa06fc09085e106a61bd451f824309523ffa121c1bf0aa2284439c815300ee0c9458282430dde094c2ee861f147a0f0a121cd0d1a66173c78a841d1092214424e84f50c1a))))) (q (q (q (ReplayFast.packedGroup 6 0x27ac3ae93550c7f455427882ac8a6f03b40799059220213c4076905922aa14dc8a784ab22ae03cc88085bf01ea452c2ea80d7055a1dc4249863f09fd14de321915101ea452c00185d522aa032477d8efd078a11cc92b82e30a6e456c307868b0d2e4232321c0ed20b2455c00191550c86453c330866d8946129c31c4661a2aa131c079910122ae17543ce881510264ce49aa86570012108c29286598a5642dc0b783288caf03b482c80f30aae4402321c0f3220203b482c85d522aa035c25580430f3a205440993390fea4d546628295013e42dc28a819f1c65117e8a5911d08be37e40204639a542454a2abc0d709e2027a1bac5250b7101c62658556800745548ac80030b6e455a001d159000645442d3905900e2440407983750c72454a1bac0f31fda00ec8aa84c90baa199c8aa80c9094612ac04e914e80e3021403091550992175406b81c706ea4cf40388fed01ea452c31fc68b22b501c601d85d50cca01c22d3c0f101da09da22fcfed08be447203ec66519bd01c64f59156800745548ac84c900e2416407680f101de452c03e8fed220245542ea80d7069e016c40a88110cca18ac001806e80fb175431f915480e345548ac84c90baa035c0428071216e01740e885a680e345548ac84c90baa035c06480c7018a01f488080f30f623fb48a5803b00e21d94320c4930c7f26648ad46399fda00ec8aa84c90baa1d3214dc29305360a5c88e8817228101f68ac81c7010a455426485d501ae01f42d3c5a7102213dc318c4a30b8b129c2e2407d83aa175402d8fed00fa17244d545d5a2aa455c2e6c46722b5171624c91528aff11b48ad44f1833e06860d084ef833243aa20fc19721d5101e485804105260a5c88e83f7981245021a7c16322ad05fe0ca8382826b2dac1a740bb817605fc1c5864f045e02ac086813482ff0fdc2ec8f3a817701a411780bb0062029c365838b129205fa05dc0a70c9e164405d840709e10ee635d92e886db019c18c424180d206ae2e48d131e16170c2c581ab0e32090c34c812f0cc205b400b86af133506ae1dc81ab0b861c646c341ab8772085c3118f0b1a2606ac2f1816118d209046bd8ec31b2909066348f0b1a26188c0d585e302c20ee410b893b048215fc3508e7d0bd9090612088530b3e0c6418b806705fe3102120ca271b6d06ae6348f0b0772085c3118d13083e0ee410b85c30b163c2c68985c903aa06ac6898f0b0b86188c12084ef07b23be41dc858b0b9217146b4836d10d6344c6a18d6f1ede35da2e2cd131e16170c311824109de0f6477c83b90b16172432a83df1b220db4411885b254e11242308d951b32175436d860889df36946c083df1aa909061208d150e6637ba120cf0b0772170c68985c9042e162c0ea836d1046471c0d5caf9085e0c643eb84ef035608bc120442f80ce17121b6c21703aa15ec2cf8319062e019c17f822f06d9107e0b08ddf1b5e141428d88230b3e0c6418b806705fe3172142c285083d0ee631185c30b161c647858d130caa10bc4708f59136e0ee4714874b0b9910be2e1858b0b922744732842f1bc607ca217c5c30b16344c2e489d105ea2c343118f0b081e10bc270863909c9173602685cd16f2198c6a78d4315ee35546b7863f192110be2798f59178a35846a18af71696058421746239a26170c32085c90b160f6431881f10c46090c38c8f0b03aa4c6c34c8de305e23b4c27080d511a6272c4ec8a0118722412320c87b0c6118e600d802b026518c62e1858b0e32172434c82f903e5188e2e1858b0b92274473281f313a239942e1858b05923c2c76984e101aa00ac73b42bf80ce0afc5ec8c4906aa342a128c44504a2437c1a08033029a22122fec64b0cb117be0348c688b3b007c96245578cfa13e22a6c7a1260614ee60585250b5914b68e484a7210114365f082e889a7163c0b8427d84fa45f417443fd9aa21ccc66641e183c210121f9c5270a5a43921eac82d1fce11a42278fe48457006c115438d836e0e321ccc555228e15321b6cae116423b3461d4365a2da14a485c4363856a304a12bc0170dde284400b825306c6186c94484e104ae217c654436394222fe21afd02308f10d0e0ac815d1fc50c8e03389b08147019c051431d840a01a411e431b85ae437c25b430784361eba17dcdbb06550bae29c853f040d0b0e29d8537040d0af626284a50d4d0abe3bf92cf0a5a134c4368e5685570c6c65142859e8618c212ac01d111d094617583410192278211cc57102562dac7bc4235861a4a6a113d2670585082635b8398828724444a840678286019c1b981d794222ca20b2c285146d050e034832300cf01a40334135844e00dc11c887080a342840284109a5c610b46a4409b84a20af203ac6f107e5019e033917b1c1e042403a8c8f0e5a026a084d17b00ce383c6478075015f34a4399809b97ce3832033c109015e088403383530c2e080c2fd8135028625a489482030052090c63682ab0c8e026a057c10904420d4c09a80af00fe3ffc2ab92f505f22612057c221026a042403381650c8e157c894839706be02bc03b872d06c61ce458290251a1a1074848416580ce01d46cf415b8b0e352458783f9071d04d651c806682130d0c03340c38802257a033c3530bde019c061823505f5030e03385ef0442059432383d51dfe030c34c869114760bc46fe801d05a6) (ReplayFast.packedGroup 6 0x16dc880915909be16ac7d38f1281e31e8c07540ed85ae454a075c0030b5a2aa48ac40dda2b61c2c3108861051a1f8a020c4570081030660590ea80831d7c69d4003a2aa03ac00180c1036a4402001c0dd216e0104001914f20b2030488080ed22ae21dc7f6927722b6111423980f113e24532078d1510a56005406b805d01be02140e780f122b226b48ae886113de4ce426a40f1a2a2037c04285b701e2091c8a984a71a7903c68ae88610cfa122a076c37f068d037606091011012054c06e819481d703048808153000207ca06ec003229e015c03a804120b2030488081531dfa456c00a8077016600d41e483cb078e0f14631915322a24a146ed84a708a22c1c2f283f51a8502ce02b837f026902862928efb1dfa12ec1e2915310724542030c09322a23bec77e85411826117c25192a08083452c060910102a600040208277177209c405990b703e603048808003229e455c23991510a56131c030815322b61a2c00a806920b23bec77e819f035a43ac0e480dd228208141a58c0d01d629b42518683014103ae0dc81b70ee502ce001914f04ee00040a98bb922b6005413880c1220201a477d8efd00f9028606f88bb013d01f6239804d101203fc942813118de2474175834a8083054c00084451771000e001845d22b5000e82c84ab00860284020800300fa024c8a983c107d201a428a802b0036054c098407d9fda12ac02180df0182440406b899d0cce1d942498e08800702847f69059091e000a020c0a11fda452c82c807d09561dac40a80b300821ea41498297223a0fdc8ae40a18092054c000808120b212ac02180df22b60284134911d0bce03ac8ae867d00e220543fa85f707da18ec2b5915681d70304880915b002a054c00080810142035c82c8269223a12ac07587f507d627041de861322a503ae25580df102a1a1c27c40d7899613248ae89ad22b102868ad806920b212ac1ec80df018244040a98001229609c434580a121d6035c27c881326aa0ab40cf81f51d5e207206bc4c7098a4544062d28722a5028634580150956037c060910102a6000405080eb0f5213fc27c915322ba16d426184c90e8e45648a687b90eee0b3c0cf8b8f22810286255804301be205440987f526aa0ab4050819f05260a5c8a0812f063a14542f183ec8183066c1a78fed02a6000477d8efd009203fc0348081256604ac06080c50326052c6478fa707e2456c00a807706d204d43f1878510c1031677e8efb02a60d3c7f680010092020403480ff256604ac060915103aa45640628c6f22aa456c8ab85c90b7a149c06b8c450329035e0a68dbf191e01dc7878dfe818b03fc0a9834f1fda0124034812b25663e9c19440c18b1e11cc1c78fa704123e0203dc069025d016e034813080071d9466f4001818a000c35c80f50002416407680c1033e016c0a9817f060a013c11c405b800241640768fed00b601ec8ac80f52202455426480030baa035c9cf875b13da1c2487540c180024164078914b00f6456407a910122aa16f426485d5018219043d240c18002416406080f1229603b403d915901ea44040e391550b7a000c06b81e903ce0ecc0a9914d067e05fa000c07b22b203d488091550b7a13242ea80d7010a190c27b881310224d54085809f000218aa085c0f509e2440207ac07b22b2201c87581cd018e03244219059010a03cc7f6803b22aa01ec8ac84c90baa218a077c4ab1f7e0ab2060d15500f6456407791010b7a03b406b90b707062e5c3d0866501e901ee830800322aa149403d914f018204ec7f688eb0eb61d84967877f0886277c8a8853d22ae42dc5a98c0b229a43ac0e7810b02ea201c88041758b7e382c0ba413b818201ec8a785250006455406b80ed01e604ec82c910122a214f48ab90b70b7e18fc3b5876d2606110c6058b9721d6067c40640c1818203cc880813b22a214f40cdd15702b242da09dc07b229e03b482c804322aa12ac29289df0ff64d5432b40c18a4a01ec8a791551fda03048a8803f0275030629e887680f714948aa807b0182131c8a8853d22ae42dc5a9834703963fb443b819a839745342ea84730f55066e8ad85d522aa035c06480c7018a3fb40cd910110862c9c82c914b00761a2c48387c901fa0a4c14b90eb26de45020cdcfed22aa16fc07a875b0ec21dfc221867b181605d407d8e0b21d503d67f685d5273d01ee5a9914d0336416403d910101e603d40e581c5900e43aa07acfed007602142ea80d7234501ee8a6829b1fda01348ab829b1fda03d48a583b3038a066c82c80850a4a000c2ea9155018a16fc03d815302b242dc29e819522a22dac03083bd068901ee042880f131a25dc03d88a4853707140cd9059010a175406b805b0076455c95e89ea8337455407680f101de3fb48a59101076607140cd91568007000c2d39058800714dc7f6915700064554330914f0536054c43b886f0ffa454214dc643018a0324063855722022c9c8a585371fda175414d46618c86031406480c70aae4404593914b0a6e3fb42ea866105370a6c485466d898a454a330c643018a032400180c70aae440459385371fda455477d8efd02a621dc19480ff0a7e14f429c82b51826117c8a846438006455425184a70956454c950914e8aaf14dc7f6803b22ae000c2ea915513d61d749aa8643229e19b42ab46438a6e3fb48ab803b0baa)) (q (ReplayFast.packedGroup 6 0x455403080ef033e001485b814d1fda040c07e91008207000400290b702da07ea07ec1c70c390016077819f22aa455c00484450006074429481031fda03f43bf813b027a440400282448207455c294813701de067c8aa85b70b2601048a78009088a000c23991510a86040c55a8179220103be8aa91570b6e164c020914f00ae0024030800301de440492a90b70a5204ec07e8fed08e605e42a18ab481fb111400180fc8277000c3bf8d41038903f6072875b273903be004806101de01ec0ea84f481df01048a7806101fe03b2062c745102901068ab9155001211140308003027645642db84c90082440406290b7029a3fb447587430eca067c24980f50d4d031607484c90b6e000c06290eb01fa35043198789033e124c07a84f6818b04040cb819f036603bc82c4041838a04ec8ac915722aa010485b8529099216dc00181cd1a8204343c49151093616842be80c480830184000816d029a07d40208fec8277000409d910102ea05fe0bc81fa82eb018400483d9027644040ba90b722aa000c7f688eb0eb61dfc403853b21d505d6404814d03a504ee1ec800900c204ec85b814d24fa11da0a6c0ff009205bc02d413b801204ec7f6814180fe070c8ab915500c2000c034812f2566067c08087750a9a43aa09dc13722aa455c2df80e903aa0184001806b11d606043b08443172e067c03d41219fda000c3a2410d9e9e277a081c0e90b7a0abc3cf8b9681eb000425184ab0177299c82c40418006067c0da823720b10026020800922ae453c050c46122b501065208b0722ae0184020400980c200248ab87cd0083378c3e140098a4a02848a880030002455c07a8fed08ae010425180bb24e24554263810301ca440400488030eca34ec82c81b503f1002625180a122a2015c0308003000216e42119153001224c403790590eba01c49aa90eb013e302c0cf9255216d040e26384570f3a205499c8665084600244f540418142454422b80610006000461283c722a601042dc90590ffe29a442081b3088644040cf90eb03821dd48aa40f580ae0004040806122ae378c5598bd08177000c2dd91548143015c0308efb1dfa1c8c1e284110946028487580bb01da00c408180ff216e03d42eb8a0923561b9c3e6915681eb0f14001895906820ec492b874b22a6149406984c322b2302c2be8781270a12441488c3481db01a447a40bb817603ae00a915a8177018402b8723078a104405d800300023bec77e80eb021a40cc7f680ed0be2456c8d5927909b213848aa822708d630d454c40ed80020434819827481d7018402b8723078a00dc55683c52051028603080570e46023c0808867078a104432680a10b2206cc7e7931e8143015c39183c5082219340348d7880e306b40fc4061800614548aa915700e201848a880a1216e173407a8fed01ca03ac1e280ed152e048408d818117822bd40ea810b0aea20a4244877f0ec2302c69d900911ce068a085c5250a520b8c26f915881db01848a880eb078a455407a8fed01ca455c03880a1216e173400180011df63bf42df85b72202456426f82e30a4a201c8758c0b24e21d8469d900920b2447404681b5058635240fa40eb81ea3fb48aa915700e201848a880a1216e173428a8003229e23ac3ad877f01da16fc07591010a4a04ea076c00311d61d942498761091215d415e852501d903d68aa915700e2173493b91010b7e456c385828d1ab102868ab91550b9a455c8aa807100c2454493e91590b6e000c54b811b02de03d47f680a105ad03d68a991591aa6041c24640a1a2ae4554234806122a201c428a80030a4a14f48ac85b7152e15d40b688290bea440441e87a1038e169439981ea80c301c48ab91550a2a000c000841b089e03d4292850b028203fc08585bf0b6e44048ac92770f6605b40ce853f1fda416445581f5008600ec020819f229e02848a980b300c1050607a850b22ae4554227841b00e2151c3748a408277302c0e2410b81ea14948ab9155089e01c428a8003152e15d40b784890b763fb207ad15722aa113c03883fd0a4e16b48ac40eb8b6e08748ac40dd800634ec3b2849301ba149c2959159216e2024880879d094e3dac8a940dd800634ec3b08489008215d48a985b71ed64562021c9df008612ac33f4071888a455c8aa8515000600048ad801501ba046c03887a3160e299c82c8ed3085a352407a84890ec234ec7f6847302f244042df80ea81eb14940018efb1dfa15d42bb85b704860b0c8ac407181ba3b4c06e807110f503c625c814125d903ae41084991c060a346c2407181ba046c8ad844522aa000c00083fb07e2210423990591fda037c69d8765092603ac95189c322a64574253807081d711147f680031a761d8424491570a2a10cc2d891590b6e1be42bc40dd81d603c407a84010a3e456c222915722aa14540018525160e03740a6915108fa01a46a38543177e042c09d8638829b00044209059000610d42e2810a81bb2c1c07880f50802456c8ab91550006037423e8f67021612648a984a720b229a488085bf15862b143138ac681bb0454583852501e203d41f8840100ae456c00a844522ae455428a800308e633448a8810b0276454c1db84dd01b904ee00185b9094e1ffc82c848914d215d42df910082172a845528627154503d68ab91550006453c23f84750932454c2528a9f0b7e) (q (ReplayFast.packedGroup 6 0x4164046804f1e32299c0968ce702550176005914f001200140008efb1dfa01748ac85c122aa03d40388fed00fa010482c84cb1e32299c8ae8a1d03ca018c48a830f06ed01c6024817900df01a4095405d80b643ac8ab8009000a16d400185291a821e2493884970ec215d428a805d1fda05e403d405d8012001400180011dfa34ec82c8f1900ba299a02dc0090331011601f89ea8027002c8a79157001200142da80030892004c28a8587071e041402290b70a564aec414877f1816107a022c0050026161c005838f020a36a428a914f22ae112400485b5000600044048107220243ac0a5816f1fda00fc070806f0eba1d842208443052a26e425180ba8027002400280011dfa011400990591e32016c85b80ff00bb287447d405b8012455c005914f000614ac8aa810d09dd0116000800914ce4164009d15522ae002c8a78449001200142da84c701ea037c02084f71fda20540a69339198a42da005c009000a000c0008057002612d42909059008a454402d800b22a612c48aa91590b92037c403925521d631fc85b405b800a004c2c48521001211140348936808b001400985890a421c7438c805700120f1402e841711ea48cc8ad80150089002e0048001002612d482c80050a42455c2da8003099a002c7f6814d00f642dc0bc910101b6068402d400b899a00240008013096a41640018d3b0eca124c00591548027004c8aa4045845204ca009c07122a2455c00480030002131c2278045016620544088665013a454c05c90591a763fb40a6807b02f242dc880852b0386004a05cc4b314cd02ce0389151008a02cc8ab844f098e00142da80b91fda039427b84a308fa309205cc071008a0024002900300f502ce00480691d2d002e00285b501ca002c08184f6813b455c2278009000a16d400193390cca16e4292852b0cb242dc7f688091a7644040749058808b45448ab844f098e002400285b50002011401983c707b6454c420905901be129c03e84f71fda2054059933906e9011628a915122ae113c04e80b31fda039402280e522ae113c26380050b6a002c27b905909460372059c51522a2455c22784c7000a16d400186590aea20a42fa915b259e20544cc85b9084e452c8a9824710c1027628f851522a2455c22784c7000a16d400185250aea20a42fa92cf102a16e48a9809d013f24742e4409d89b63dac0c784a320b2037c27b407180ae455c00480050b6a000c00083c500ba01c47f68473010203b40b78515216e042c8aa85cd0aea20a43bf8199018101c68aa807120b20174318807d8006455c2348d3b0eca124c3b084430eba4d5406c8009000a16d427b84cb098a45748a981970126101c875914b1372035c8804071a2ae000c8aa80711fda039423480c5001501c60028473019d01761e2805722ae002400285b500060004018802b01f603fc08090b721d6072402e90591e32299c8aa8071021604f43c4849300163fb404092771fe6172420a894d24ad002e00491550002299c8ab80050b6a0394234800a80e3000c22284731fda039407e405d81fe42dc08090eb0392021c02e83c500063bec77e8061088a11cc7f6915501b234ec3ad877f1816149425687ad22b9018607f90b7020243ac0e480fb22ae00142da8003021604f498192710f421d844dc910124ee3fb42bf8d3a808b048440a4041801200142da800301ea23ac9e786a6801300140049059036a419a005c4a3096619b427b4009801601048a7819f000a3fb42da915522b600ec06c800308d6002469d84a3094e1d948a98493013a3cac261915d0cfa13f2005c041229e00140018efb1dfa455c022915500c244040f681ad24ee43ac222847322b6454400a84c700e242dc29581c9001501c60349277029a0674404807d07e202cc1384061800a162c423405b83862e5c29580130f3d0106020804581be4552020d15707b200142c5819f1df63bf402090b7008a3fb40a6816f1b52053c104838e808b000c11b915480830104292852b0a5245445b091588083067c020876d055a4552020c19f000a16d400192710886302c5cb90eb035a4402004cd3b01b21eda002c06122aa455c020914f00ae01142df9101000a03fc0b6805a800b03ac85b9157000a00248aa80450b7e4404000817f08f9001600491550082453c02291570b7e4404038800522b2137c07785250b6101c622280030172132c26384e909d6035c8ae9151229611cc7f680e30eba1d8c9aa87cb080e0b9c1d19058808b00148ac8041229e4554004806100063bec77e809f00e242dc02284c7098a45448a984730126035c13b407180ae03fc92a816d033a202409888b30de20c14091853906c50116002915922ae0114292852b043a4542022c09f000203bc8a88045039201c2081c4a720b103be020914f22aa0024001800108e63fb40728afd00e301c48754045a2ae45540048445000649d4009875b01de01147f640ef813e00040bf409f800a456400480612202027c0a68141216d004e967877f0846004c09e409fa2aa440400291590082453c00484451fda03bc074905909e2027a074c0e90006000453380fd894612cc8a984c50f0503be7f69155220200148ac8041229e0024222819f013e03bc82c409f81d2000c01d8d3b0eba4d5404f89f7094618e2077c19f1fda455c8aa81b321d6070430e4005a2ae) (ReplayFast.packedGroup 6 0xce431783a881b7007c0278fa707e2049408a80df01b600da06fc01f009e049c03a8dbb01960334268809b8cea28ca027c50b009e0e3c96c80a4809f007c03a80211b761c64387852101560eec027805780d22d52027c50b03fa10d408b8d4708ed010e35d8f4480630ac402185090ce2489c90784a52459007e00f906f012d007e6dd8031003e013c176403180ae36ec01880231b5241bc3ac8a40804736ec055807500421bc4285854716760f142c984df24ae104c04d80b724b6008c15c82cd046216ba04dc50b0d9a0eec17b8bf90039015e6dd80ab00ea008437880670a161b340a3808100ae00c404d82b5082600dc108818d014b01a4028409b81360f1c632409b850e4b9401c40819b5241bc64b4079828e01ba03acdbb0c9e0ee411780ab00ea051c19083a080eb00841dc83bb15d62c7a028c01d02550086837802100a20c2c6dd850b00ea051408d839306de4a641c780df0e32093403c8269013501d60288075024a0c2c1828dbb0fd6008405f4075860a0c341858dbb02560fbc02782ef147d008635f8dbb0d9a0084325845480430084185830d0102023401b83c500ea28fa040c02100a20c3418282210ca604ac1ee836f0c2e0c22010c30b004101461858051004300846dd8651014a015417640218042006c6dd850b25b21c642c78d4907de0932028c30d06160c1435f8dbb0d9a0cac040803700a236a42c385fb085615c419081710b45014618580810d7e36ec19580510e32192c3278deb03ee0f0c2698a3e812f192c51f405181021afc6dd832b100238dc80889d3164e0142040c6bf1b760cac04080cd00ce142c2d78b3b067e0cd409140818d7e36ec36685870e3e192c647809680f309ac0af40758de2142c3c9820e806332fc1408080805736a40a3850b0de232d47ba8b3a803b051c378822100f201d4034812f005612bc3668513003a00c409081fd00663f5c11a40f983ba06ea03cc07500f2051c3788cb512d200749808069025e00ac0198513006202a426f830d1fae01841c382fb215901e603a8513028e0c34019801d005600c43788069025e1b342908cb501520b5426f807906e23f5c30780f90e4228fa07cc069025e0b540a386f1196a00cc03c802b003a00c405484df04a60dc413984e5147d03a60aa8343021901d6018802b0066352403a928b04aa03a43268e2912d103a6186801d005600c4033812d06de3f1c12f828680eb0c347e38075028e1bc465a847300ce03e436585f1157a03a414340f9828e00ac018807504b61bc465a837308e6144c9848545006635240879291121e0f7412786511086035407c8aab0e7501d61b7814700ea00cc00e8d1d006200ac3788cb50152137c1068ff101aa03dc13c412d8d96102c2f88562824700540498091011e0df413f91c881b710d406d4121886232d432f8546821b3f540b190aa820f0d247cc4105820e0412085ccbd0e5e32ea083c571025e495c285894e820b2adc09741038cc6437c3ac410180f628fa07ecdcf0e66341207ac0f5215103ee0f8909481eb01a42ad801700ce0c0c65486f5160a11bc65b8a3f18d20d6403d83d91b3e090c10b860a81e3171c23840df811a3fcc4104043856214243389223245a483c263879b077e1fec99c8441102a037c2da80f10a2a0fa4021803f1db1037e35384f7206e037c76840f192fe48c2077c6990d221c2c16d826d04760902076c06906f503ae98d8a570e662942074cb510e0503963428a9c81c734b40df4043888e010a012c067004903761208f1681b7177c7dc407386de080a00cc0670031012e025807281af054c0ec4029843200a2067c649070903160338be4801f03040628c8f001e01ec6478a40818b186461880c100f630b2060c62d1ac502ee180821b17c61f543e784e70fc22dcc392926c817339547c8844d1efd02ce2c38170814329fc3998ab0813b32dc712848710b101ee050864700f61a4440584e3059219e47af85d704b63d4c04e407b80f6191c04ec09d019a16ca03dc80b00f605dc0038e0f0b5224b427289bf016502768308b1880f7413c04e807b0c8e0284555869901220234049801516f601a4133825b04d202e400b894b1346272c49583550a5a473205cc32500ce473480591cf2102462c00084690011028632380a08167284400a890511a628dc4e584cf140102861208690813b191c77793231556090203dc0691dde06ac7af864700f63bba03ec5d9073901ee2128aaa80e301c4236845723cd01c683b901680d745c486e911723ce394481540618d962ef202ec1530091016e3988c2a80933b1c022c0690645010603388e8806b29743998a64802700d4010823c8017271c67840098876337a002c0c705924c1a001c8211972011a000c001000a0024005914f0026454400190b701fe455407a80451c663fb403e804120b21324262808d009e3c6447d915922a64954096853d079a08944eb40458b0e36a47814003a2aa01247f68045020243ac00991510016453c0018efb1dfa010447584cb0eb645743bf84ad0a4a302a024c045000a002c082895f001201ec03f801322a20004002800b001200cc030905914ce4a1c2c480f0808b002c8a79157014204dc004800500b643ac02e80451fda0124034909502650116880800b229e455c00480050b6a000c000806b008a06043b084431372)))) (q (q (ReplayFast.packedGroup 6 0x378c6e18fb118a5012e033835518a500e639f8ddc804f046413e402397c632645a1400f82020c7c2ce815100aa04bc58787b50be209ac00786b300460acc7c28398801f0c7c09785f10b3a040402a812b0d9a1ed40a88571235600e439d84010be209ac133825d0aaa178c58786cd01da07dc192855f0676398c0138077001e16642d68c1080731004376896901d9008e12e8022804f03a4335806b01ca01c422b8e7111dd008e35986bb04923284146861b08520b2a006c00d0e72003439689a4801b008c01c88a700d2244c013800d0f321f4c1ab8c8f12690036042800d010e06a201ccde3004d008e0118039009601a446b404b8072008c01388990072008c0068027010e02140ed81a30f321f4c1ab8c8f11b500e60138de3009600e40258069105600340ed804b004e021c04281a30f321f4c1ab873f191e24f2025c0270096013c39e805100ae378c0294057810a022444581851d4501466478de3113d013e025800d004e021c042808903b6017439e82a103461e643e98357009e323c03d893e809f323c4a3404b804e323c034891b004e24346f180350e7a249c03d81771246247c07781391232157416d884d0c52035a006c00d0096231c64780268097003403488c51192008c46080850112012c02781871d49013e16e88d10436233c03d80508097003401188c1119201a4462808501120a7c3df87d31249008e0068087011602140258a0511aa008c4ed8845107615ec0d44023804e347c0258a13001a2354502804f010e022c0428587004627a428381a703aa4252025cd1f00961ccc4c7404b810e022c02588690a92016442282a90e66009c006804f1302015c4c140598e662622025c0270116022402586451211015e2c3802280a31cfc466404b8e66265a006c00d004f26843998a44801b003401340398e7e22c2013cd1f131e1ccc509400d801a0e2c01380690095009e04580850112009c01c8e6700a239ca01cc02726d2029c0d7805724c20a4401c80d32825015e01392c7011602247468f25017a3d04796400d81160214044800d004e4dbc7338f25035e3d044b2400d80d2003402b82db0eae21342c586c9010e021404485cb0b8607bc0de81b12086226c031820b2092410430384992089015e006904f071a1d5a029c8b500f622e2028cc5916b9013e0cc8026809700343ab404380ee019c38085350d362e7201bc6cd12fe3d52019c14f04a2436a018c587006236ec00f8a211b523c6c46c8a28806300c43288da90042142c019805322c64a1c04f4033803e00c46dd88d9065500c6010839f1e02325c51f801f1b7623647f5402b8a1e02ba011cdbb065600845148170804305dc0108dbb15be3fac51f40218f46007c38787e91e36236200fc02100ea007c011802b0f4600c402c83f100660ed401c804300d2087c02883c30132005405a40338056008403a801f004600c41f880590de2142c3668207047e07f40a3899f24de032c01981270132026a019c01f004201d4011802b0062016405240318fd23e9c38780550776015c285807903f900ae025802b003e01d483780210de2019c28586cd006e00c41338081047e1c340198bf70562014c6e04031806e00ac00f807520de008437880670a161b34018823f0e1a00cc1338699056100c601b804b0056008c00f807520de00843788dbb0a4a1b346d48d4d25062c2c0da851d04ce013c71c87f90061013e65881e1282500c6135898b0cf20f9c01840378096007c03a850b00aa1b343788021004600dc103802b047e0eec11980be809700ac011801f00ea41bc01086f10a161b3402581a500d215c2025c6f100ce01a418481f7006e09ac141803300ee03e201bc06700960a1a019cf5d04d60922015c01f045a00cc6dd832b00561b34019906f1b76025c38f402b8a1600843668033137601d420980230b1e00ac037403380ce007c0118055006e013c017803300e60a1c12e801f004600dc655804e80e7097c668404f8a161aec378804f00e6496ca0d8de480e71aec378806701922b8c143861f066e0cf42a5404f8d761bc40338da9009e0324819828704ba187a027c6bb0de2496c2d7941b1fed00de387850b086e10e41c78023006e00541158248806f01a400f805500ea104c92d9287006e16bc00f80550de2087c0544037803e015438680230462014416382cd0809008e03a802125c64b7c26f8023006e10dc027870d0b5e3c347f0823105a2413a027d2e30a161b344fa8fc6806f4b7c97184df0d9a38bc1d8870f1a21008e96f92e309be051400f807500421bc428586cd0f4607f421681a50e1e02dc92d85af05ca4b7200fc07500421bc428586cd003e0514011804f03fa00dc03981088047008c00f811b028a00843788dbb0a161b341c7811f0e321c3c055847b06b608446a4404f8046007c97180750ece38541e28d488047007c971814500421bc43d186510726189420483f5004605f4008834c803f01d401086f10a161b3406d801f006f00b4046823312921b1a00fc01f009e3e9c1f88125022a00dc125850b003e013c7d380df188a10c423981de81bf007c0278fa700421bc428580df06a2151c218847305e6414206fc01f009e3e9c09283f10a7a037c09a810d04da11f2086c50b003e013c83787a31f4e0fc40928115006e1b3437892a105a608442fe8a3e81bf) (q (ReplayFast.packedGroup 6 0x1e400d8f5a80e701bc009800900b21b2c3648073056222fc17a87e30c6a2dba039c06d04da01bc36486cf1f223ef47888f5b0c0e028a036c06d005e0a3472a406d80de00bc00480050e2a1b2438987e300da0c6c039406f8d5a1aa430d804d1d9101b601780090d961b24366806c809b1c4c0028009005e1c5436586c90d9a098c12d8e591caa38b4146804d18a201b620781611c810136146802f000a002416b8e470d961b2445b82891c8238d42f3863d1c0d00be0178009000a1c4c16b8715009a01b4628404d8d961b34004840f00dd00be0048059261a002402c846d08b23e2a009c00900b2001436586ad0d521b343678293005e004c1348ed504b63c841a0804c80eb118472740718c6e0312037c05900de11b42318f7e80df3dec2328fb2809b02e401dc03b1ca6390a01dc44b08b23902017c02f0526002400287150e26013403a803b04c609b40238f5100de3c247d586ad0d521b243678f870c3e1814051403b80ea00bc026800900b201c4725803b1f0d01d6017804d0526002402c802b115a01c60048059116e1d62015c009000a1c543898047005601be16b806d916e12da015c26d04c6002402c86cb0d5a1aa436486cf0c3e01b47c88f4b014618a4015406d80120164228844f1f65017e20e80a2809b002402c80050e2a1b2c36687131cea017c736840f18a212f473783c708a610540268e2280bf002402c845d1cfd00be36586cd00121c540028713012a00bc02f802d18a2103c02c806d08c211747d2406d9eee119c7bd402d80b21c5436586cd0e263e1c22e846b1ee200b4721405f805e02540048059000a1c5436586cd0e263eac7c88c51081e3dfc22d8fb2805f002402c802f08a600ee22b8fa4805f0254017800900b21c5436586cd0e263eac72a8447005a3dfa017c0950012016438a86cb0d9a1c4c22584511eee392c016c40f04aa2ab402683808037019c00b401980121b2c36686cf005a024400d802f011a105400c823d007601b402f8e6c80db002436686cb0e261c5430680590d92058439689dd07be273a02fcee505323c7a01dc0190d9a0024365801500b2001447c88ff11e20dac4764019800a0334004802f05c61c4c00a80590e2e02ac134931280131c5c36487130d9e02040478091011a024c00a800900de0a4c055825b04d23aec7978e7f1f3e3d6c7888e55007601740a1801900be080406c806d090a120c0c5406f8012020400a80710d9e020400d802d0d9608f403a806e8013020404887130e2e005404684450d92098413682671e2239547978e7f015605940048325002d020e5668733150d020697e8cc313c901966548598800b0194356800513ca0bc417c891700ea035201bc6c90d9e2c547798b46800b019435686a9006e032c0698004806f019435686a90d621b34367803701ee094c7e3909301aa10e430f40378d6201941298fc71d0a019c38a85cb00b2019436586c90d9a00dc1368cab104a1d6203cc6c90ce210a47de40658d92019451f407180ce3d6a032c07105f21b34367909300c901d600b807480e301c417c801700ca01d617a86cb0d921b3c00a8083219a3bc2039ce311c86181c72c407180e21ac47e3407184c6096c16282f504c20be4039825900ce3d547ad8071002a330a039c2f9005a0192038c0671dbe3d6c00a80770ac24be406a406f8e2e1c4c0558ada80d71b741cd92a480b3016416d8c9280b301bc035805880df324c16d8d6b00d7324c0358ebd03fd01ae03480c10d1201ac399806f0b9e324c6478de302ee305402483fd1d621f3c0c88cce80df01ac397908d0e661a24060821b26362cca035c689018233742c1806b26360b62035c0c10b9e324c647817718620ff475287cf032200ca02cc73319a9015e293861080a70a1407e804390ea1a7c24e401f939a271498d807b008633ec00f805d1d31007e03d8cf3166e01a45d4804319f6007c67a85cf191e30640bb8f9919da1f3c0c88cee808701a4679801f19ea189c37a8b37175210bc5cf8de91102007200fc2db10a9007639687390e6e348c03b8067003a1ce4038401d947201ec39c80770e5a34ac00e801f19fa0a3c2b38145160a00cc035850500de34ca00fc07b1a5601dc033801f1b522d241ec8e3f00d22eea00eca3900f601dc033872d0e7234ac50880570e021b5469980590a16007c12b8ca71b52014c5a489fd03320074021818919822eec75b8c6280b31ce403b80670e5a1c0437a805919f9010e10d804280e3177407a870080df173c37a8c97147e1ce467e807b1a5628441938ceb1f960d82035c07b03fa255c7e483c9121e090a02cc0690d3a31a202bc72d0a310036006858080a32c4c1f08394809f086c5ce8ea480970bfc743403984362a6a019cd17007201446f780331aae013c1e88de100d22f7468b804b00a6314c16d8de7253a1adc4af866907b21f5425082b7060e37b498d8b68809f013c6d3405380a2323c6f740338066014c028c6f510b100ce42c817705b6323c6e18de7083a2b040288c53027200ca028c051158215cc2ae8def02ee370a028c05100a7378c6f7405180a2378450385670ada156c6d38ddd1b86038c653822302b5014622285e300a22b048c085730ade15746d38def1bba370c2c382db0dd236a4059906f156e170c1fa925680a3378c42c404f90b201a45ee8177191e) (ReplayFast.packedGroup 6 0x1fa00acc97106e01ec461931b00d200540098c69011e001c01c808a802b0f6403d887b0165003e51f8007804202d464b400182ee023405f81770172142c02a80c101960004003807b071e003c009805d03ee025c886910b015e0312000ca2100fa018408a81770196030405c83f90002004c02e801501da473200ac015205100060bb801300ba02fc05c808901da0e9c1bc8001015e46d2030c1770196004c02e80c1017e142c1f780cf07f2003c2f980cd01a6030c0578f5700c20242069c01501fe08a41c440cf819605dc05f80b91b52022406240cd80260174007800101124732065c0550fd20fe40bb81110182075c81440c19742030405f832e818b011407681f7012e4422061d0cb239605740ac900724ee4422060cba10172052407f807d081a220a03ec7e900ab02fc05c850b0e32163c29080c100aa222403e86b50bb6175c0a48d491f86041202ac0c101fe148438c80b900aa0ebc0a48866818302fc58f80c102ee161c39d40c18a42387205fc0b90a162e8405f80c3228e33dc2ed80550182497471384310b5d030607f8149022502fe0bb808c8173323c05c80bd8202325a05cd06f011902de281851a816b01ec46140b38056230a036c06d00561b82052c5d1011e027404381291c5501663998004809301a45d94011809a2e4c183400180924734000900b014a473a000c049239a1c2c00982fd01e600048e785c902ae016429e91c0800301248e68001238201648e74001a1be27ec37d91d3019217fc27083c5239a473c2e480a520160bf4008817302a600047998ea9219e0eac294813f237101662278058815f119c02c40ab88960162054c56900b1029623480588147157402c409f883a016204ccc5f0e66308202bc057013e0264501409f8c020fca02bc057140614a490e409986ca14a4301921a812b11d42798058811b0084461403782060162018c8871c9100a610d860b009a0f643ea88e50306025424a82a2804328fc0468c97004201642f1809f196e289c42884fb003200a40438099006e20dc6d4803112c6425404792771d220f547158127074900de04f808d144e214429191c6805332dc00c809f011a289c424929f192e008402c85e30c9216242e1904f019e164c05188370f8e145c24085690fe62e540098511078a3c8c01488d91b7600da051c031256d027e64b802100b20f641f183d68137275404040938bda208c3518e8e811b28fc65b82170042016404e808f0c9636ec00c82f505720b0413d809501360a2c0434021992e01a451f8019013e31a44ab808d004236a4052808f07b2024c18388530b3e0c6418b80250d4a1ccc051408d906e141404640a59b520f6484a850b086a1bb465b88cb00ce182a051c5cf060e21244298eb90b3e0db4700409f947e4c6c047809d843617ba04dc5d1090e2cfc1f08418804f1f441744017802e009a04cc0170139025e00b80f88127005c3f14091802e0d9a047c01720e5023600b811c8117005c1ae4089802e059a043c0171c49021600b92388103005c644407f802e33a203cc017168d01de00b8b8280eb005c69f4073802e3752038c01717f500763148058802f32a451c807b1b3e28e498d801709ae086c74a401780d2005c00e88810fa2212c03b80670dea17ac351831318d101be19280b113cd01b62a7805880d71ccc0124065a252011202fcc070fad013610d8318800b001402e8a811bc60132002cd0d009a00146848c8f183601a45d5805f0c92019468187311a0203bc47b80591672086c7cc87d5094225cc017405f9322338402f80051a1201ac98d8b3880d7013416d80651a06013407e85cf191e306c7cc87d50f9e128475c83070a020f641f2895f003d01960268ebd000a342202fc069175501369858d0a800b1cbc6864003800a000a01dc005197100de0028a428037006c73d92a880671b94199401b992e03c488187a30b5a046c00d8065074e01140768379236d009e7108cc717f638345c180271c3d006e2c683fb006e12fc00d807f06de046c08f81111fe60e3c1ed803309822dac12586c11e320a9c6c7826e803701a401d801b044100ee6238c8f22061cea013c5d105d21f540c183010436009c7ce40378ca211c4110403387f6414a00cc8591bc600dc00c8c1d00d22eb417f8033150601745d18cff1b161f740358c7c806f323c42c402f85b603f2016c3d907c20eb402c402b87c6016200dc47107fe178200cc733006500164f28005261d004e8d0924a80131ccc00f400580120014017801300b20064015801b09c227ec03a8e40802709b400482690056001400d84e113f60b5c20d8019005e016438a86cb0d921b3438986cf096e00b49828eeb1ea2179c0b0801300e100b60048005003600ac27089fb00320164233845d1ef500ae01d8019005e002436586ad0d521b2430f82b105ea00dc7218f8704d200ac016403780120064017805908a200dc725826d1ea100ee00c801b005e002402c80050c2a098c1704019803200bc1318e548033006c0178009000a00645728e551f2209b47ad80378012016400286c90d9e017c15f401980360b2401780190d5a1aa430f8e5509c226ca009c06700260bd400b8036803701bc017800900b21b3400d825b04c609840268e551c7600ec0338aad0629006e0378009000a1b2c364871300da09b403983970562))) (q (ReplayFast.packedGroup 6 0x8c0128dc88047001c004873300ba004637182ff0a0604e404f8091015900260148043013200a400880010012310a008c5ff00220f6401583e5008200d2008c0132636008c028804d000e00440148021149e154c58e4023802600a42ff8007004600b447b804107b2004401d8b228083004c14582f9010e192447b80250aa211e41af92a3054900b60148007008200441f2802c8083004c01d802926362c8a01dc0130e6600a498d8b1a806b00a4016cc3d0e66305a011c02b003a13b200dc02101d5005e0158096800f20ac00989570002004c00380170046103c0108035004a006c0148057074e476a00bc82b002600940148017005a00e498d801500c2255c06e87490d1e08ec0318085008e015c2c28733162d005e00b804900522e145dd86df00862ec401280050082173c00e8045013e17a44b58608802f20ac5dd8021006a00a401c80250026005c01b80150e92053c01d90d48093000441580431762007c1f28ba712ae004a021c0070025010601c8048802700840098ad6806f000400f85530009006e00080a901462f3a009c0130035008e0008022803701a4480401780d200a45c281390009004e01480170036004c032401b8e66005a00cc0010011005e0098017005230aa00bc0130e7a00a4638401385fe004c000801f011e0172009c001139a24943eb852316ca009439e8d88800300a40008013006d000600080170b6a16b400b83a71e72006c00b80010e0e165400c401b802e0e9c79c801b074e005c00087951e721c1c2ac911921c6078c09c805a806f005c2da800100a2012c0208795006e0224043808b2066031c0648f3d181e19dc0294017802e0e4484a801700aa0e4200dc0210f75005e00d8055002d006e84a80178002005c25480048027010c0094017802e006c02ac0390b0e170c0358095008601ea00dc017074e01c401c800100e616b40338284802f0e9c000909500aa00e4037801b002635143ca828500324a8c23982ab1242121c010801723dd01be01c800100821e541424055800216b2022c73300a9004e028801321dd00563488213002a011202ac0550bfe00a4740405580d2015432e8bf480ab1ccc012800500de01545c487cf013501be283801880ab197439980551a4d0176012800480ab1ccc32d865d000e34d2021c3f1000200e4040804301ce1f047858b0a80870fc4040840300ba0214043808b005201a400c8079022a010c78592b08087006c000803900ea16cc02a805109c6136c93786b90d2e085413d80ab00de010c0528ebf009101be3b4806f00ee45ca055c10b22e6010c0378077890e0b7a008c0770021029e03b8106806701dc01940a580ee143204ec0770539026e03b8668812f01dc597409380ee2d9a048c0771b15023e03b8ea6802b1c8400a408d80ee05a2045c265002902260be8014810f09b400a408584d60052040c17b002901fe03b816a80fb01dc198405d80f6006c1f8805d195901ee000803924ee00da03cc00103ee29bc785407786a6005203ac3ab0b6501ce585811b202101c6000879480a70e9c029405780762b745dd405380a61da438380571bad01be03780b1187901ae26f80678026000407387530db101963978c26800f3af4003406181de001a02ec3d1000d0156949800680a34a74003404d8dd2001a025c6e7000d01160038177047500be0038177005d0106009800121be0f3a01dc733230d00e616d8006805b001c16d832c8053323c0034027935e00960bb8006804701443944017802e2aec56440178b36005a005c5590aa6002a009c587002623ca00bc5971569004e003870b00021c6434c801704da004a00bc0070e321a64385826d002d00866f18006802f001c94e86e700021c64348847d09c22fc200ac70b000d004e003929d0dce00da003c0bd192e01a4634800700d6005c0098015010d005e2e9808e800f174c0348013118601fc64b80790e4e001c016801500ce380465b804b1185005600388c3005a086c3058cb68027325c51f88f700d2230c0478017002600540128c6900ce001c2c68cb700420e3c39983d900963802010c0070b1a1cbc02086491a2603ec1e98e5e802b31a404788c3002a32da00bc08f196e01144618017002a1c9a00bc733196e0114461807100ee00560148a3e802717bc64b80650026005403b8311118632dc0148016802b1ccc0104013800e006c08d8013000200843998073014619442c680a718a2005451f8f8d00750086003801b002a000400280750102325c032811b004e004c41380a30a5e006200ac5d301360084003803900363b6c2f788c3011e086c00a8be30faa139c0c18301196e02142e88fa9186609f473c80231116180406840398bde0c04461808f0436005465b8fa9015630ca010c08f0bde005446180bb196d005600a8065192d00562e98015010e005400c88c3000e325c01680a5196d00560108015118628fc64b808f013a32dc2e88b751092127c4184021802a001c00d80ab147e230c64b87ed1fea19542408cb721b21744432808f0bf202742f6401591ee28fa007c5030dba10f2003ca3f001e00540348c69192e20dc399800700f6009441188c30b3e174c026808e800f001c05b808a801f007c2e9800f000a140c03c80690e4e005464b807b1186086c73e80930a35005600a801f192e01ec46183e512ae) (q (ReplayFast.packedGroup 4 0x13c0164005800a000401340058022000c0048007000a0044001801d000e002401580a70036004a002c0a905fe005a001c001002200240098007004a0034001800500461ccc6d185651b8e4c6c4ab8b63112635fa001c00d0022173c003800905fe004c01080030aa6140c005800f0e6600ca005c0130042001c548931b0576295a001c0010026003402886b30bfe009419680090052008400c8ab1001604e498d801500c2255c3118b5b0d1e053c11d8063010a000c4a0400d800200440048021000e003405080130046173c17f802100622a440078033a6361f3c7458a508063008c2e786e30e66140c17f8021057610fc52b83e511ee2a9a011c02500424452006c013004a004400486e30052001c011800d000a1ccc49287cf0fb61c1c012800505fe00a4010807d26363b3c65280311ba1008e0008013004a0044003800905fe00a400f87331b46008c04987dd0fa23a8c016d31b16b5008e00087908023000400480430042001c00880250046020c016800d1d8900b602c8dc8801b1b8c17f8503027202443c587dd104e01fc0468093006614c429980e1084200343328da1007a00fc02f8e888047020c00080370e6636c42a98dc8802300040218023002202a405180251b39008e02180210105004600080431d8a001c00480430022) (ReplayFast.packedGroup 2 0xd2001401c80030e66010c00480011c0a37dc0348007002600a4017895718ce140c6c983e501390026034873f0009000e0348002800300046da40058002007c0018007007200840148a8918463ebc02e4003800e002417f801100060074002806d0002173c009801f0032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39640 : (runProg 6 (evenMask 217) (s39640,get4 s39640 0) p39640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h64 h74 h79 h84 h93 h96 h104 h108 h109 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39640 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R Z6837 u116 116),(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4644 u109 109),(R Z7796 u116 116),(R u1 Z823 1)⟩,⟨Z1752,(R Z5420 u93 93),Z1752,Z1752⟩,⟨Z2619,Z5854,Z2619,Z2619⟩⟩,⟨⟨Z189,Z3859,(R Z6999 u116 116),Z189⟩,⟨(R Z1044 u23 23),(R Z4829 u96 96),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1871,(R (R Z5515 u93 93) u96 96),Z1871,Z1871⟩,⟨(R u64 Z2886 64),(R Z6096 u116 116),(R u64 Z2886 64),(R u64 Z2886 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4243,Z7413,(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1242 57),Z5040,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z5618 u96 96),Z2083,Z2083⟩,⟨(R Z3095 u58 58),Z6420,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4431 u96 96),Z7637,(R Z597 u108 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5311 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5730 u109 109),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,(R Z6624 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3713,(R Z6861 u116 116),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R Z4692 u127 127),Z7831,(R u84 Z892 84)⟩,⟨Z1782,(R Z5437 u96 96),Z1782,Z1782⟩,⟨(R Z2664 u116 116),(R Z5872 u127 127),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z270,Z3992,Z7173,Z270⟩,⟨(R (R Z1101 u30 30) u54 54),Z4853,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5550 u93 93) u127 127),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),Z6240,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z482 74),(R Z4283 u109 109),Z7502,(R u74 Z482 74)⟩,⟨(R u74 Z1331 74),Z5220,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u74 Z2180 74),(R Z5636 u96 96),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u64 Z3217 64),Z6464,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨Z654,(R Z4463 u96 96),(R Z7674 u108 108),Z654⟩,⟨(R Z1577 u23 23),(R Z5338 u93 93),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2423,Z5759,Z2423,Z2423⟩,⟨Z3471,(R Z6668 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3755,Z6919,(R u1 Z41 1)⟩,⟨Z932,(R Z4727 u127 127),Z932,Z932⟩,⟨Z1816,Z5471,Z1816,Z1816⟩,⟨(R (R Z2741 u54 54) u61 61),Z5998,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4055,Z7229,(R u7 Z315 7)⟩,⟨Z1128,(R (R Z4882 u109 109) u127 127),Z1128,Z1128⟩,⟨(R Z1976 u104 104),(R (R Z5582 u93 93) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2961 121),Z6296,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4348,Z7568,Z519⟩,⟨Z1384,(R Z5242 u96 96),Z1384,Z1384⟩,⟨(R Z2236 u108 108),Z5658,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3317,(R Z6520 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),Z4532,(R Z7752 u116 116),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5356,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2484,(R Z5794 u109 109),Z2484,Z2484⟩,⟨Z3531,Z6719,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,Z6974,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1001 84),Z4788,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1832,(R Z5499 u117 117),Z1832,Z1832⟩,⟨Z2839,Z6044,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z339 7),(R Z4201 u96 96),(R (R Z7283 u104 104) u108 108),(R u7 Z339 7)⟩,⟨Z1202,Z4964,Z1202,Z1202⟩,⟨(R u71 Z2022 71),(R Z5599 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6364,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z563,(R Z4396 u93 93),Z7598,Z563⟩,⟨Z1406,Z5282,Z1406,Z1406⟩,⟨Z2253,Z5696,Z2253,Z2253⟩,⟨Z3355,Z6572,Z3355,Z3355⟩⟩,⟨⟨Z775,Z4596,(R Z7777 u104 104),Z775⟩,⟨Z1724,(R Z5402 u127 127),Z1724,Z1724⟩,⟨(R Z2556 u117 117),(R (R Z5827 u109 109) u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3589,(R Z6789 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R Z6844 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z4651,(R (R Z7808 u104 104) u108 108),(R u65 Z847 65)⟩,⟨Z1756,(R Z5424 u93 93),Z1756,Z1756⟩,⟨Z2634,(R (R Z5859 u117 117) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,Z7009,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R Z4833 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1885,(R (R Z5519 u93 93) u96 96),Z1885,Z1885⟩,⟨(R u64 Z2896 64),Z6180,(R u64 Z2896 64),(R u64 Z2896 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4251 u127 127),(R Z7448 u104 104),(R u65 Z428 65)⟩,⟨(R u121 Z1271 121),Z5049,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2099 57),(R Z5622 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6430 u104 104),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z609,(R (R Z4439 u96 96) u109 109),(R Z7648 u108 108),Z609⟩,⟨(R u126 Z1545 126),Z5317,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u126 Z2388 126),Z5738,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3430,(R Z6636 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3725,Z6866,(R u65 Z27 65)⟩,⟨Z899,Z4700,(R (R (R Z7844 u104 104) u108 108) u116 116),Z899⟩,⟨Z1791,(R Z5441 u96 96),Z1791,Z1791⟩,⟨Z2669,Z5968,Z2669,Z2669⟩⟩,⟨⟨Z294,(R Z4000 u96 96),(R Z7198 u108 108),Z294⟩,⟨Z1106,Z4859,Z1106,Z1106⟩,⟨Z1931,(R (R Z5561 u93 93) u109 109),Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6256,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4304,Z7513,(R u74 Z486 74)⟩,⟨Z1347,(R Z5224 u93 93),Z1347,Z1347⟩,⟨Z2196,(R Z5641 u96 96),Z2196,Z2196⟩,⟨Z3231,(R Z6478 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z4472,Z7688,(R (R (R Z677 u10 10) u30 30) u46 46)⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5342 u96 96),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2432,Z5772,Z2432,Z2432⟩,⟨Z3498,(R Z6680 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3775,Z6931,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z943 u23 23),Z4735,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1820,Z5479,Z1820,Z1820⟩,⟨(R u126 Z2812 126),Z6008,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4071 u96 96),Z7251,(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z4888 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),(R Z5587 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6316,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4360,Z7577,(R Z540 u79 79)⟩,⟨Z1389,(R (R Z5246 u96 96) u127 127),Z1389,Z1389⟩,⟨(R Z2240 u108 108),Z5670,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3321,Z6536,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z716 7),Z4544,(R Z7757 u116 116),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),Z5363,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R Z5806 u127 127),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩,⟨Z3547,Z6749,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R Z6978 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4800 u96 96),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1836,(R Z5503 u117 117),Z1836,Z1836⟩,⟨(R Z2850 u23 23),Z6060,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨(R u7 Z343 7),Z4211,Z7298,(R u7 Z343 7)⟩,⟨(R Z1206 u23 23),(R Z4982 u96 96),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2032,(R Z5606 u96 96),Z2032,Z2032⟩,⟨(R u121 Z3047 121),Z6380,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z569 u10 10),(R (R Z4408 u93 93) u117 117),Z7604,(R Z569 u10 10)⟩,⟨(R u84 Z1422 84),(R (R Z5291 u109 109) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2257,Z5700,Z2257,Z2257⟩,⟨Z3373,(R Z6588 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z782,(R Z4619 u127 127),Z7781,Z782⟩,⟨Z1734,(R Z5408 u117 117),Z1734,Z1734⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5832 u109 109) u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3608,(R Z6802 u108 108),Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z6850,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),Z4668,(R Z7821 u116 116),(R u65 Z854 65)⟩,⟨Z1760,(R Z5429 u93 93),Z1760,Z1760⟩,⟨Z2655,(R Z5864 u117 117),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3880,(R Z7020 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z4837 u96 96) u127 127),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1895,(R Z5530 u93 93),Z1895,Z1895⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6200,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u74 Z470 74),(R Z4260 u93 93),(R Z7456 u104 104),(R u74 Z470 74)⟩,⟨Z1288,(R Z5056 u127 127),Z1288,Z1288⟩,⟨(R u121 Z2123 121),(R (R Z5627 u96 96) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3199 126),(R Z6442 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z621,(R Z4447 u96 96),Z7653,Z621⟩,⟨Z1554,Z5322,Z1554,Z1554⟩,⟨(R u126 Z2394 126),Z5745,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3446,(R Z6646 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,(R (R Z6876 u104 104) u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),(R Z4709 u117 117),(R (R Z7851 u108 108) u116 116),(R u84 Z904 84)⟩,⟨Z1796,(R Z5453 u127 127),Z1796,Z1796⟩,⟨Z2677,Z5978,Z2677,Z2677⟩⟩,⟨⟨Z298,Z4023,Z7204,Z298⟩,⟨Z1118,(R Z4867 u127 127),Z1118,Z1118⟩,⟨Z1955,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1955,Z1955⟩,⟨(R u121 Z2953 121),Z6272,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 Z490 74),(R Z4313 u93 93),Z7532,(R u74 Z490 74)⟩,⟨Z1364,(R (R Z5234 u93 93) u127 127),Z1364,Z1364⟩,⟨Z2212,(R Z5645 u96 96),Z2212,Z2212⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6488 u116 116),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z681,Z4506,Z7734,Z681⟩,⟨Z1612,(R Z5346 u96 96),Z1612,Z1612⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5778 u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3505,(R Z6692 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3782,Z6949,(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R Z4771 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1824,(R Z5486 u109 109),Z1824,Z1824⟩,⟨(R u126 Z2818 126),(R Z6016 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4111,Z7258,(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),Z4895,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),(R Z5591 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6334 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4372 u93 93) u96 96),Z7590,(R Z545 u79 79)⟩,⟨Z1393,Z5265,Z1393,Z1393⟩,⟨Z2245,(R Z5679 u127 127),Z2245,Z2245⟩,⟨Z3326,(R Z6550 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),Z4556,(R Z7765 u108 108),(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),Z5375,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),(R (R Z5813 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3564,Z6758,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,Z6983,(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4811,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1842,(R Z5507 u127 127),Z1842,Z1842⟩,⟨(R (R Z2872 u117 117) u127 127),Z6076,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4220,Z7353,(R u71 Z363 71)⟩,⟨(R u84 Z1215 84),(R Z4989 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2043,(R Z5610 u96 96),Z2043,Z2043⟩,⟨(R u121 Z3060 121),(R Z6394 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z575 74),(R Z4416 u93 93),(R Z7616 u116 116),(R u74 Z575 74)⟩,⟨(R u84 Z1429 84),(R Z5302 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2261,(R (R Z5704 u117 117) u127 127),Z2261,Z2261⟩,⟨Z3380,Z6602,Z3380,Z3380⟩⟩,⟨⟨Z802,(R Z4630 u109 109),(R Z7785 u116 116),Z802⟩,⟨Z1740,(R Z5412 u117 117),Z1740,Z1740⟩,⟨Z2596,Z5841,Z2596,Z2596⟩,⟨Z3632,Z6811,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3707,Z6855,(R u65 Z19 65)⟩,⟨Z871,(R Z4680 u117 117),(R Z7827 u108 108),Z871⟩,⟨Z1764,(R Z5433 u96 96),Z1764,Z1764⟩,⟨(R Z2660 u116 116),(R Z5868 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z265,Z3983,(R Z7025 u116 116),Z265⟩,⟨Z1082,(R Z4845 u117 117),Z1082,Z1082⟩,⟨(R Z1919 u109 109),(R (R Z5538 u93 93) u117 117),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6224,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u74 Z478 74),Z4267,(R Z7483 u108 108),(R u74 Z478 74)⟩,⟨(R (R (R Z1314 u10 10) u30 30) u58 58),(R Z5208 u93 93),(R (R (R Z1314 u10 10) u30 30) u58 58),(R (R (R Z1314 u10 10) u30 30) u58 58)⟩,⟨(R (R (R Z2159 u10 10) u46 46) u58 58),(R Z5632 u96 96),(R (R (R Z2159 u10 10) u46 46) u58 58),(R (R (R Z2159 u10 10) u46 46) u58 58)⟩,⟨(R u126 Z3207 126),Z6452,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z4456 u96 96) u117 117),Z7659,(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1563,(R Z5326 u127 127),Z1563,Z1563⟩,⟨Z2407,(R Z5752 u127 127),Z2407,Z2407⟩,⟨Z3454,(R Z6656 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z6903,Z35⟩,⟨Z909,(R (R Z4719 u117 117) u127 127),Z909,Z909⟩,⟨Z1808,(R Z5460 u117 117),Z1808,Z1808⟩,⟨(R Z2691 u20 20),Z5988,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 Z306 7),Z4039,Z7220,(R u7 Z306 7)⟩,⟨Z1124,Z4874,Z1124,Z1124⟩,⟨(R Z1972 u104 104),(R (R Z5577 u93 93) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2957 121),Z6284,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z503,Z4328,(R Z7548 u108 108),Z503⟩,⟨Z1373,(R Z5238 u96 96),Z1373,Z1373⟩,⟨Z2228,(R (R (R Z5649 u96 96) u117 117) u127 127),Z2228,Z2228⟩,⟨(R u64 (R u62 Z3277 62) 64),Z6508,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u74 Z691 74),Z4520,(R Z7739 u116 116),(R u74 Z691 74)⟩,⟨Z1623,(R Z5350 u96 96),Z1623,Z1623⟩,⟨Z2461,(R (R Z5785 u117 117) u127 127),Z2461,Z2461⟩,⟨Z3522,(R Z6704 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,Z6961,(R u65 Z71 65)⟩,⟨Z969,Z4784,Z969,Z969⟩,⟨Z1828,(R Z5495 u117 117),Z1828,Z1828⟩,⟨Z2827,Z6026,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z335 7),Z4192,(R Z7268 u108 108),(R u7 Z335 7)⟩,⟨Z1182,(R Z4903 u127 127),Z1182,Z1182⟩,⟨(R u71 Z2016 71),(R Z5595 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6352,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z553,(R (R Z4389 u93 93) u109 109),Z7594,Z553⟩,⟨Z1398,Z5275,Z1398,Z1398⟩,⟨Z2249,Z5691,Z2249,Z2249⟩,⟨Z3337,Z6560,Z3337,Z3337⟩⟩,⟨⟨Z769,Z4584,(R Z7771 u104 104),Z769⟩,⟨Z1712,Z5388,Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R (R Z5819 u109 109) u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3570,Z6772,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3837,Z6993,(R u84 Z184 84)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4825 u93 93) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5511 u93 93) u96 96),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6086 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z386 u104 104),Z4232,Z7369,(R Z386 u104 104)⟩,⟨(R u84 Z1227 84),Z5019,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2053,(R Z5614 u96 96),Z2053,Z2053⟩,⟨(R u64 Z3088 64),Z6408,(R u64 Z3088 64),(R u64 Z3088 64)⟩⟩,⟨⟨(R u74 Z583 74),(R Z4422 u96 96),(R Z7630 u116 116),(R u74 Z583 74)⟩,⟨(R u84 Z1440 84),(R Z5306 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2268,Z5712,Z2268,Z2268⟩,⟨Z3386,(R Z6612 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4635 u109 109) u117 117),(R Z7791 u108 108),(R (R Z808 u79 79) u96 96)⟩,⟨Z1746,(R Z5416 u127 127),Z1746,Z1746⟩,⟨(R Z2610 u116 116),(R (R Z5849 u117 117) u127 127),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3642,Z6822,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,Z6839,(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R (R Z4646 u109 109) u127 127),(R Z7798 u104 104),(R u65 Z840 65)⟩,⟨Z1753,(R Z5421 u93 93),Z1753,Z1753⟩,⟨Z2620,Z5855,Z2620,Z2620⟩⟩,⟨⟨Z194,Z3861,Z7000,Z194⟩,⟨(R Z1046 u23 23),(R (R Z4830 u96 96) u109 109),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1873,(R (R Z5516 u93 93) u96 96),Z1873,Z1873⟩,⟨(R u64 Z2887 64),Z6100,(R u64 Z2887 64),(R u64 Z2887 64)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4247,Z7428,(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1248 57),(R Z5041 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z5619 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),Z6422,(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z599,(R Z4435 u96 96),(R Z7641 u116 116),Z599⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5312 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5731 u109 109) u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z6628,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3715,Z6863,(R u65 Z24 65)⟩,⟨(R u84 Z894 84),(R Z4695 u117 117),(R Z7832 u116 116),(R u84 Z894 84)⟩,⟨Z1787,(R Z5438 u96 96),Z1787,Z1787⟩,⟨Z2665,Z5954,Z2665,Z2665⟩⟩,⟨⟨Z271,(R Z3996 u93 93),Z7179,Z271⟩,⟨(R (R Z1102 u30 30) u54 54),Z4854,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1924,(R (R Z5551 u93 93) u109 109),Z1924,Z1924⟩,⟨(R u57 Z2946 57),Z6244,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u74 Z483 74),Z4291,Z7503,(R u74 Z483 74)⟩,⟨Z1336,(R Z5221 u127 127),Z1336,Z1336⟩,⟨(R Z2183 u108 108),(R (R Z5637 u96 96) u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u64 Z3219 64),Z6468,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4464 u96 96),Z7675,(R (R Z673 u10 10) u30 30)⟩,⟨(R Z1579 u23 23),(R (R Z5339 u93 93) u127 127),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2425,(R Z5760 u127 127),Z2425,Z2425⟩,⟨Z3472,Z6672,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,Z6920,(R u1 Z42 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z4728 u127 127),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1817,(R Z5472 u127 127),Z1817,Z1817⟩,⟨(R (R Z2744 u54 54) u61 61),Z6002,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4056,Z7232,(R (R u7 Z317 7) u23 23)⟩,⟨(R u71 Z1158 71),Z4883,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6300,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z522,Z4352,Z7569,Z522⟩,⟨Z1385,(R (R Z5243 u96 96) u117 117),Z1385,Z1385⟩,⟨(R Z2237 u108 108),Z5661,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),Z4536,Z7753,(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),Z5357,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z5795 u109 109) u127 127),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R (R Z2501 u104 104) u108 108) u128 128)⟩,⟨Z3533,Z6722,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,Z6975,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1002 84),Z4797,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1833,Z5500,Z1833,Z1833⟩,⟨Z2842,Z6048,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z340 7),(R Z4203 u96 96),(R Z7287 u108 108),(R u7 Z340 7)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z4968 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u71 Z2023 71),(R Z5601 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6368,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z564,(R Z4404 u93 93),Z7599,Z564⟩,⟨Z1407,(R Z5284 u127 127),Z1407,Z1407⟩,⟨Z2254,(R Z5697 u127 127),Z2254,Z2254⟩,⟨Z3357,Z6576,Z3357,Z3357⟩⟩,⟨⟨Z777,Z4600,(R Z7778 u108 108),Z777⟩,⟨Z1726,(R Z5404 u117 117),Z1726,Z1726⟩,⟨Z2560,(R (R Z5828 u109 109) u117 117),Z2560,Z2560⟩,⟨Z3591,(R Z6791 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z6846 u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4659 u117 117),(R (R Z7810 u104 104) u116 116),(R u65 Z849 65)⟩,⟨Z1757,(R Z5426 u93 93),Z1757,Z1757⟩,⟨Z2635,Z5860,Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,Z7010,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z4834 u96 96) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1888,(R (R (R Z5520 u93 93) u96 96) u127 127),Z1888,Z1888⟩,⟨Z2897,Z6184,Z2897,Z2897⟩⟩,⟨⟨(R u65 Z430 65),(R Z4252 u127 127),(R Z7449 u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5050 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),(R Z5623 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R Z6432 u104 104),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4440 u96 96) u109 109),(R Z7650 u116 116),Z615⟩,⟨(R u126 Z1546 126),Z5318,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2390 126),Z5740,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3433,(R Z6638 u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3727,(R Z6867 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),Z4704,(R Z7847 u104 104),(R u84 Z901 84)⟩,⟨Z1792,(R (R Z5442 u96 96) u127 127),Z1792,Z1792⟩,⟨Z2671,Z5972,Z2671,Z2671⟩⟩,⟨⟨Z295,Z4004,(R Z7200 u116 116),Z295⟩,⟨Z1108,Z4861,Z1108,Z1108⟩,⟨Z1937,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6260,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u74 Z487 74),Z4308,(R Z7520 u116 116),(R u74 Z487 74)⟩,⟨Z1349,(R Z5226 u93 93),Z1349,Z1349⟩,⟨Z2198,(R (R Z5642 u96 96) u127 127),Z2198,Z2198⟩,⟨(R Z3237 u61 61),(R Z6480 u108 108),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4485,(R Z7692 u104 104),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5343 u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5773 u127 127),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3500,(R (R Z6682 u104 104) u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,Z6934,(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z4738 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1821,(R Z5480 u127 127),Z1821,Z1821⟩,⟨(R u126 Z2813 126),(R Z6010 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4072 u96 96),(R Z7252 u104 104),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z4892,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),(R Z5588 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6324,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z541 u79 79),Z4364,Z7578,(R Z541 u79 79)⟩,⟨Z1390,Z5256,Z1390,Z1390⟩,⟨Z2241,(R Z5671 u127 127),Z2241,Z2241⟩,⟨Z3322,Z6542,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z719 7),Z4548,(R (R Z7759 u104 104) u108 108),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),Z5367,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u128 128),(R Z5807 u117 117),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z2506 u104 104) u108 108) u128 128)⟩,⟨Z3550,Z6754,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3809,Z6979,Z141⟩,⟨(R u84 Z1010 84),Z4803,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1837,(R Z5504 u117 117),Z1837,Z1837⟩,⟨(R Z2851 u23 23),Z6068,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨(R u7 Z344 7),Z4215,Z7322,(R u7 Z344 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R (R Z4983 u96 96) u109 109),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨Z2038,(R (R Z5607 u96 96) u127 127),Z2038,Z2038⟩,⟨(R u121 Z3048 121),(R Z6382 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z570 u10 10),(R Z4409 u93 93),Z7612,(R Z570 u10 10)⟩,⟨Z1423,Z5296,Z1423,Z1423⟩,⟨Z2258,(R Z5701 u127 127),Z2258,Z2258⟩,⟨Z3375,Z6592,Z3375,Z3375⟩⟩,⟨⟨Z783,(R Z4620 u127 127),(R Z7782 u104 104),Z783⟩,⟨Z1735,Z5409,Z1735,Z1735⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R (R Z5834 u109 109) u117 117) u127 127),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3610,Z6806,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R Z6851 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4671 u127 127),Z7822,(R u65 Z856 65)⟩,⟨Z1761,(R (R Z5430 u93 93) u127 127),Z1761,Z1761⟩,⟨Z2656,(R (R Z5865 u117 117) u127 127),Z2656,Z2656⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3881,(R Z7022 u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z4839,Z1076,Z1076⟩,⟨Z1897,(R (R Z5531 u93 93) u127 127),Z1897,Z1897⟩,⟨(R (R Z2926 u116 116) u128 128),Z6208,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4263 u96 96),(R Z7457 u108 108),(R u74 Z472 74)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5200 u109 109),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u121 Z2125 121),(R (R (R Z5628 u96 96) u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3204 126),(R Z6444 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z623,(R Z4451 u96 96),Z7654,Z623⟩,⟨Z1556,(R Z5323 u117 117),Z1556,Z1556⟩,⟨Z2401,(R Z5746 u127 127),Z2401,Z2401⟩,⟨Z3447,(R Z6648 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z6878 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z4711 u117 117),(R Z7852 u116 116),(R u84 Z905 84)⟩,⟨Z1797,Z5455,Z1797,Z1797⟩,⟨Z2678,Z5980,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z302 7),Z4024,Z7205,(R u7 Z302 7)⟩,⟨Z1119,(R Z4868 u109 109),Z1119,Z1119⟩,⟨Z1957,(R (R Z5571 u93 93) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2954 121),(R Z6276 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4316 u93 93),(R Z7537 u116 116),(R u74 Z491 74)⟩,⟨Z1365,(R Z5235 u96 96),Z1365,Z1365⟩,⟨Z2213,(R (R Z5646 u96 96) u127 127),Z2213,Z2213⟩,⟨(R u64 (R u62 Z3268 62) 64),Z6492,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u74 Z683 74),Z4508,Z7735,(R u74 Z683 74)⟩,⟨Z1614,(R Z5347 u96 96),Z1614,Z1614⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z5781,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3517,(R (R Z6694 u108 108) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3783,Z6950,(R u65 Z68 65)⟩,⟨(R u84 Z952 84),(R Z4776 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R (R Z5487 u109 109) u127 127),Z1825,Z1825⟩,⟨(R Z2821 u117 117),Z6020,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,Z7259,(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z4896,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),(R Z5592 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6340,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z546,(R Z4377 u93 93),Z7591,Z546⟩,⟨Z1394,Z5266,Z1394,Z1394⟩,⟨Z2246,(R Z5680 u109 109),Z2246,Z2246⟩,⟨Z3327,(R Z6552 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z725 7),Z4564,(R Z7766 u116 116),(R u7 Z725 7)⟩,⟨(R u65 Z1703 65),Z5376,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),(R Z5815 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3566,(R Z6760 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3830,Z6986,(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4812 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1848,(R Z5508 u127 127),Z1848,Z1848⟩,⟨(R (R Z2873 u117 117) u127 127),Z6080,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4223 u109 109),(R Z7360 u116 116),(R u71 Z365 71)⟩,⟨(R u84 Z1220 84),(R (R Z4990 u96 96) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2044,(R Z5611 u96 96),Z2044,Z2044⟩,⟨(R Z3069 u127 127),(R Z6396 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z577,(R (R Z4418 u93 93) u127 127),(R Z7621 u116 116),Z577⟩,⟨Z1430,(R Z5303 u117 117),Z1430,Z1430⟩,⟨Z2262,Z5705,Z2262,Z2262⟩,⟨Z3382,Z6604,Z3382,Z3382⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z4631 u109 109),(R (R Z7787 u104 104) u108 108),(R (R Z805 u79 79) u96 96)⟩,⟨Z1741,(R Z5413 u117 117),Z1741,Z1741⟩,⟨Z2605,(R Z5843 u117 117),Z2605,Z2605⟩,⟨Z3633,Z6812,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3708,Z6856,(R u65 Z20 65)⟩,⟨Z882,Z4683,(R (R Z7828 u108 108) u116 116),Z882⟩,⟨Z1765,(R Z5434 u96 96),Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z5869 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z267,Z3984,Z7026,Z267⟩,⟨Z1088,Z4847,Z1088,Z1088⟩,⟨(R Z1920 u117 117),(R (R Z5541 u93 93) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6228 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u74 Z479 74),Z4271,(R (R Z7484 u108 108) u116 116),(R u74 Z479 74)⟩,⟨(R u74 Z1320 74),(R Z5209 u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R (R (R Z2161 u10 10) u46 46) u58 58),(R Z5633 u96 96),(R (R (R Z2161 u10 10) u46 46) u58 58),(R (R (R Z2161 u10 10) u46 46) u58 58)⟩,⟨(R u126 Z3208 126),Z6456,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4457 u96 96),Z7661,(R (R Z650 u93 93) u109 109)⟩,⟨Z1566,(R (R Z5327 u93 93) u96 96),Z1566,Z1566⟩,⟨Z2413,Z5754,Z2413,Z2413⟩,⟨Z3456,(R Z6660 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3741,Z6905,(R u1 Z36 1)⟩,⟨Z910,(R (R Z4720 u117 117) u127 127),Z910,Z910⟩,⟨Z1813,Z5462,Z1813,Z1813⟩,⟨(R Z2692 u20 20),Z5990,(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u7 Z308 7),Z4040,Z7221,(R u7 Z308 7)⟩,⟨Z1125,(R Z4875 u127 127),Z1125,Z1125⟩,⟨(R Z1973 u104 104),(R Z5578 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2958 121),(R Z6286 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z514,(R Z4340 u109 109),(R Z7553 u108 108),Z514⟩,⟨Z1374,(R (R Z5239 u96 96) u109 109),Z1374,Z1374⟩,⟨Z2232,(R Z5650 u96 96),Z2232,Z2232⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6512,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z692,(R Z4524 u109 109),Z7742,Z692⟩,⟨(R u64 Z1626 64),(R (R Z5351 u96 96) u127 127),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u64 Z2462 64),(R Z5787 u127 127),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3524,Z6708,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3792,Z6965,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),(R Z4785 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1829,Z5496,Z1829,Z1829⟩,⟨Z2830,Z6028,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),Z4195,(R Z7274 u108 108),(R u7 Z336 7)⟩,⟨Z1196,(R Z4936 u127 127),Z1196,Z1196⟩,⟨(R u71 Z2018 71),(R Z5596 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z6356,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z554,(R (R Z4390 u93 93) u109 109),(R Z7595 u116 116),Z554⟩,⟨Z1400,(R Z5276 u127 127),Z1400,Z1400⟩,⟨Z2250,(R Z5692 u127 127),Z2250,Z2250⟩,⟨Z3351,(R Z6562 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z770,(R Z4587 u127 127),(R Z7772 u108 108),Z770⟩,⟨Z1715,(R Z5395 u109 109),Z1715,Z1715⟩,⟨(R u121 Z2542 121),(R Z5821 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3572,Z6783,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z185,Z3840,Z6995,Z185⟩,⟨Z1023,(R Z4826 u96 96),Z1023,Z1023⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5512 u93 93) u96 96),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2878,(R Z6088 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4236,Z7382,Z387⟩,⟨(R Z1232 u96 96),Z5027,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2054,(R Z5615 u96 96),Z2054,Z2054⟩,⟨(R u64 Z3089 64),Z6410,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u74 Z584 74),(R Z4424 u96 96),Z7631,(R u74 Z584 74)⟩,⟨(R Z1443 u96 96),(R Z5307 u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2308,Z5715,Z2308,Z2308⟩,⟨Z3388,(R Z6614 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4636 u109 109) u117 117),(R (R Z7792 u108 108) u116 116),(R (R Z809 u79 79) u96 96)⟩,⟨Z1749,(R Z5417 u127 127),Z1749,Z1749⟩,⟨Z2611,Z5850,Z2611,Z2611⟩,⟨Z3644,Z6823,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3658,Z6842,(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R (R Z4647 u109 109) u127 127),(R Z7799 u108 108),(R u65 Z843 65)⟩,⟨Z1754,(R Z5422 u93 93),Z1754,Z1754⟩,⟨Z2623,(R Z5856 u127 127),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,Z7001,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1047 u23 23),(R Z4831 u96 96),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1876,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1876,Z1876⟩,⟨Z2888,Z6172,Z2888,Z2888⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4248,Z7434,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1265 121),(R Z5047 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),(R Z5620 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6424,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z602,(R Z4436 u96 96),Z7643,Z602⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5314 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z5736,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,Z6632,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3716,(R Z6864 u104 104),(R u65 Z25 65)⟩,⟨Z895,(R Z4696 u117 117),Z7841,Z895⟩,⟨Z1788,(R (R Z5439 u96 96) u117 117),Z1788,Z1788⟩,⟨Z2667,Z5956,Z2667,Z2667⟩⟩,⟨⟨Z292,(R Z3997 u96 96),Z7192,Z292⟩,⟨Z1103,Z4857,Z1103,Z1103⟩,⟨Z1925,(R (R Z5558 u93 93) u127 127),Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6248,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4299 u117 117),Z7506,(R u74 Z484 74)⟩,⟨Z1341,(R (R Z5222 u93 93) u96 96),Z1341,Z1341⟩,⟨Z2189,(R Z5638 u96 96),Z2189,Z2189⟩,⟨(R u64 Z3220 64),Z6472,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),(R (R Z4467 u96 96) u127 127),(R Z7676 u116 116),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R Z5340 u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨Z2426,(R Z5766 u109 109),Z2426,Z2426⟩,⟨Z3475,(R (R Z6674 u104 104) u108 108),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,Z6925,(R u1 Z45 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z4731 u127 127),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1818,(R Z5473 u109 109),Z1818,Z1818⟩,⟨(R Z2745 u61 61),Z6004,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4059,Z7238,(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z4884,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),(R (R Z5585 u93 93) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6304,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z529,(R Z4356 u117 117),Z7571,Z529⟩,⟨Z1387,(R Z5244 u96 96),Z1387,Z1387⟩,⟨(R Z2238 u108 108),Z5663,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3319,(R Z6528 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),(R Z4539 u117 117),(R Z7754 u104 104),(R u7 Z713 7)⟩,⟨(R u65 Z1689 65),Z5361,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5800,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3534,Z6724,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,Z6976,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4798 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨(R Z2848 u23 23),Z6052,(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4204 u96 96),(R (R Z7288 u108 108) u116 116),(R u7 Z341 7)⟩,⟨(R (R Z1204 u20 20) u23 23),(R (R Z4971 u93 93) u109 109),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨(R Z2024 u104 104),(R Z5603 u96 96),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z6370,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z565,(R (R Z4405 u93 93) u117 117),Z7602,Z565⟩,⟨Z1410,(R Z5287 u109 109),Z1410,Z1410⟩,⟨Z2255,(R Z5698 u117 117),Z2255,Z2255⟩,⟨Z3359,Z6580,Z3359,Z3359⟩⟩,⟨⟨Z779,(R Z4607 u117 117),Z7779,Z779⟩,⟨Z1729,Z5405,Z1729,Z1729⟩,⟨Z2563,(R Z5829 u109 109),Z2563,Z2563⟩,⟨Z3593,Z6799,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3675,Z6848,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z4663,(R (R Z7813 u108 108) u116 116),(R u65 Z851 65)⟩,⟨Z1758,(R (R Z5427 u93 93) u117 117),Z1758,Z1758⟩,⟨Z2637,(R Z5862 u127 127),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,Z7016,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4835 u96 96),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1893,(R (R Z5524 u93 93) u109 109),Z1893,Z1893⟩,⟨(R u64 Z2898 64),Z6188,(R u64 Z2898 64),(R u64 Z2898 64)⟩⟩,⟨⟨(R u74 Z467 74),Z4255,(R Z7451 u116 116),(R u74 Z467 74)⟩,⟨(R u121 Z1277 121),(R (R Z5053 u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),(R (R Z5624 u96 96) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3197 126),(R Z6436 u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z618,(R Z4441 u96 96),Z7651,Z618⟩,⟨(R (R Z1547 u93 93) u96 96),(R Z5319 u109 109),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R u126 Z2391 126),Z5741,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3443,(R Z6640 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3729,Z6868,(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z4707 u127 127),(R (R Z7848 u104 104) u116 116),(R u84 Z902 84)⟩,⟨Z1793,Z5447,Z1793,Z1793⟩,⟨Z2672,Z5974,Z2672,Z2672⟩⟩,⟨⟨Z296,Z4008,Z7202,Z296⟩,⟨Z1112,Z4863,Z1112,Z1112⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5563 u93 93) u109 109),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6264,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4311 u127 127),Z7522,(R u74 Z488 74)⟩,⟨Z1358,(R (R Z5227 u93 93) u109 109),Z1358,Z1358⟩,⟨Z2207,(R (R Z5643 u96 96) u117 117),Z2207,Z2207⟩,⟨(R u64 (R u62 Z3265 62) 64),Z6484,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u74 Z679 74),Z4486,Z7694,(R u74 Z679 74)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5344 u96 96) u109 109),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z5774,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3501,(R (R Z6684 u104 104) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R Z6944 u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z947 84),Z4749,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1822,(R Z5483 u109 109),Z1822,Z1822⟩,⟨(R u126 Z2815 126),(R Z6012 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4095,(R Z7253 u108 108),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z4893 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),(R Z5589 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6328,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z543,(R Z4368 u127 127),Z7588,Z543⟩,⟨Z1391,(R Z5257 u127 127),Z1391,Z1391⟩,⟨Z2243,Z5673,Z2243,Z2243⟩,⟨Z3323,Z6544,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z720 7),(R Z4551 u127 127),(R (R Z7761 u104 104) u116 116),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),Z5371,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5809,Z2507,Z2507⟩,⟨Z3551,Z6755,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3821,(R Z6980 u116 116),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),Z4804,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1838,(R (R Z5505 u117 117) u127 127),Z1838,Z1838⟩,⟨Z2857,Z6070,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z361 71),Z4216,Z7323,(R u71 Z361 71)⟩,⟨(R u84 Z1209 84),(R Z4986 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2041,(R Z5608 u96 96),Z2041,Z2041⟩,⟨(R u121 Z3058 121),(R Z6384 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z573 74),(R Z4411 u93 93),(R Z7614 u108 108),(R u74 Z573 74)⟩,⟨Z1424,(R Z5297 u127 127),Z1424,Z1424⟩,⟨Z2259,(R Z5702 u117 117),Z2259,Z2259⟩,⟨Z3376,(R Z6596 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z797,(R Z4624 u109 109),(R Z7783 u108 108),Z797⟩,⟨Z1738,Z5410,Z1738,Z1738⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z5836 u109 109) u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,Z6808,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R Z6852 u108 108),(R u1 Z17 1)⟩,⟨Z859,(R Z4672 u127 127),(R (R Z7823 u104 104) u108 108),Z859⟩,⟨Z1762,(R Z5431 u96 96),Z1762,Z1762⟩,⟨Z2658,Z5866,Z2658,Z2658⟩⟩,⟨⟨Z247,Z3966,(R Z7023 u108 108),Z247⟩,⟨Z1077,Z4840,Z1077,Z1077⟩,⟨Z1898,(R (R Z5534 u93 93) u109 109),Z1898,Z1898⟩,⟨(R (R Z2928 u104 104) u128 128),Z6212,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4264 u96 96),Z7458,(R u74 Z473 74)⟩,⟨(R (R (R Z1311 u10 10) u30 30) u58 58),Z5206,(R (R (R Z1311 u10 10) u30 30) u58 58),(R (R (R Z1311 u10 10) u30 30) u58 58)⟩,⟨Z2136,(R (R Z5630 u96 96) u109 109),Z2136,Z2136⟩,⟨(R u126 Z3205 126),Z6446,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,(R Z4452 u96 96),(R Z7656 u108 108),Z625⟩,⟨Z1557,Z5324,Z1557,Z1557⟩,⟨Z2402,(R Z5748 u117 117),Z2402,Z2402⟩,⟨Z3449,Z6650,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R (R Z6879 u108 108) u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),(R Z4712 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1799,(R Z5456 u109 109),Z1799,Z1799⟩,⟨Z2680,Z5982,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z303 7),Z4027,Z7206,(R u7 Z303 7)⟩,⟨Z1121,Z4869,Z1121,Z1121⟩,⟨Z1968,(R (R Z5573 u93 93) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2955 121),(R Z6278 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4319 u96 96),Z7538,(R u74 Z492 74)⟩,⟨Z1370,(R Z5236 u96 96),Z1370,Z1370⟩,⟨Z2214,(R (R Z5647 u96 96) u117 117),Z2214,Z2214⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6496,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨(R u74 Z689 74),(R Z4510 u127 127),(R Z7737 u108 108),(R u74 Z689 74)⟩,⟨(R u64 Z1615 64),(R (R Z5348 u96 96) u117 117),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2454,(R Z5782 u127 127),Z2454,Z2454⟩,⟨Z3519,(R (R Z6696 u108 108) u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3784,Z6951,(R u74 (R u65 Z69 65) 74)⟩,⟨Z958,Z4782,Z958,Z958⟩,⟨Z1826,Z5492,Z1826,Z1826⟩,⟨Z2825,(R Z6022 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4119 u127 127),(R Z7261 u108 108),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1175 71),(R Z4899 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),(R Z5593 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6344 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z551,(R Z4380 u93 93),(R Z7592 u104 104),Z551⟩,⟨Z1395,(R Z5267 u127 127),Z1395,Z1395⟩,⟨Z2247,(R Z5685 u109 109),Z2247,Z2247⟩,⟨Z3328,(R Z6554 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z758,(R Z4575 u117 117),(R Z7768 u116 116),Z758⟩,⟨(R u65 Z1704 65),Z5380,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),(R Z5816 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3568,(R Z6762 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3833,(R Z6990 u116 116),(R u84 Z181 84)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4813 u93 93) u96 96),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5509 u93 93) u96 96),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6082 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4224 u109 109),Z7362,(R u71 Z366 71)⟩,⟨(R u84 Z1221 84),Z4995,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2047,(R Z5612 u96 96),Z2047,Z2047⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨Z578,(R (R Z4420 u93 93) u127 127),Z7622,Z578⟩,⟨(R u84 Z1434 84),Z5304,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2264,(R Z5706 u127 127),Z2264,Z2264⟩,⟨Z3384,Z6608,Z3384,Z3384⟩⟩,⟨⟨(R Z806 u79 79),(R Z4632 u109 109),(R Z7788 u104 104),(R Z806 u79 79)⟩,⟨Z1743,(R (R Z5414 u117 117) u127 127),Z1743,Z1743⟩,⟨(R Z2607 u116 116),Z5844,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3635,Z6817,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3710,(R Z6858 u104 104),(R u65 Z21 65)⟩,⟨(R Z885 u20 20),Z4688,(R Z7829 u108 108),(R Z885 u20 20)⟩,⟨Z1773,(R (R Z5435 u96 96) u109 109),Z1773,Z1773⟩,⟨(R Z2662 u116 116),(R (R Z5870 u117 117) u127 127),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z268,Z3988,(R (R Z7032 u108 108) u116 116),Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4848 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5545 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2940 57),Z6232,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z480 74),Z4275,Z7491,(R u74 Z480 74)⟩,⟨(R u74 Z1322 74),Z5213,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R Z5634 u96 96) u117 117),(R (R (R Z2162 u10 10) u46 46) u58 58),(R (R (R Z2162 u10 10) u46 46) u58 58)⟩,⟨(R u126 Z3209 126),Z6460,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R Z4459 u96 96),Z7672,(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1569,(R (R Z5332 u93 93) u109 109),Z1569,Z1569⟩,⟨Z2415,Z5755,Z2415,Z2415⟩,⟨Z3458,Z6664,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3750,Z6906,(R u1 Z38 1)⟩,⟨Z915,Z4724,Z915,Z915⟩,⟨Z1814,(R Z5463 u127 127),Z1814,Z1814⟩,⟨Z2735,Z5992,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z310 7),Z4044,(R Z7223 u108 108),(R u7 Z310 7)⟩,⟨Z1126,(R Z4876 u109 109),Z1126,Z1126⟩,⟨(R Z1974 u104 104),(R (R Z5580 u93 93) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2959 121),(R Z6288 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z515,Z4343,(R (R Z7557 u104 104) u108 108),Z515⟩,⟨Z1375,(R Z5240 u96 96),Z1375,Z1375⟩,⟨Z2233,(R (R Z5651 u96 96) u127 127),Z2233,Z2233⟩,⟨(R u64 (R u62 Z3279 62) 64),(R Z6516 u104 104),(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨Z693,Z4528,(R Z7743 u104 104),Z693⟩,⟨Z1659,Z5352,Z1659,Z1659⟩,⟨Z2463,(R Z5788 u127 127),Z2463,Z2463⟩,⟨Z3527,(R Z6710 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3793,Z6972,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z998 84),(R Z4786 u96 96),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨Z2836,Z6036,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z337 7),Z4196,(R Z7276 u116 116),(R u7 Z337 7)⟩,⟨Z1197,(R Z4939 u96 96),Z1197,Z1197⟩,⟨(R u71 Z2019 71),(R (R Z5597 u96 96) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z6360,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z555,(R (R Z4392 u93 93) u109 109),Z7596,Z555⟩,⟨Z1401,Z5280,Z1401,Z1401⟩,⟨Z2251,Z5693,Z2251,Z2251⟩,⟨Z3352,(R Z6564 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z771,(R Z4588 u127 127),(R Z7774 u116 116),Z771⟩,⟨Z1718,(R (R Z5396 u109 109) u127 127),Z1718,Z1718⟩,⟨(R u121 Z2547 121),(R (R Z5822 u109 109) u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z6784,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3854,(R Z6996 u104 104),(R u84 Z186 84)⟩,⟨Z1032,(R Z4827 u96 96),Z1032,Z1032⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z5513 u93 93) u96 96) u109 109),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2884,Z6092,Z2884,Z2884⟩⟩,⟨⟨(R u1 Z398 1),(R Z4239 u117 117),Z7387,(R u1 Z398 1)⟩,⟨Z1235,(R (R Z5032 u109 109) u117 117),Z1235,Z1235⟩,⟨Z2055,(R (R Z5616 u96 96) u127 127),Z2055,Z2055⟩,⟨(R u64 Z3090 64),Z6412,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u74 Z586 74),(R Z4427 u96 96),Z7633,(R u74 Z586 74)⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨Z2310,(R Z5717 u109 109),Z2310,Z2310⟩,⟨Z3390,Z6620,Z3390,Z3390⟩⟩,⟨⟨Z811,(R Z4639 u109 109),(R Z7793 u108 108),Z811⟩,⟨Z1750,(R (R Z5418 u93 93) u96 96),Z1750,Z1750⟩,⟨(R Z2612 u116 116),(R Z5851 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3645,Z6830,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R Z6843 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4648 u109 109) u127 127),(R Z7801 u116 116),(R u65 Z845 65)⟩,⟨Z1755,(R (R Z5423 u93 93) u109 109),Z1755,Z1755⟩,⟨Z2632,(R Z5858 u117 117),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,(R Z7007 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u23 23),(R Z4832 u96 96),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1879,(R (R Z5518 u93 93) u96 96),Z1879,Z1879⟩,⟨(R u64 Z2895 64),Z6176,(R u64 Z2895 64),(R u64 Z2895 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4250 u127 127),Z7444,(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5048,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),(R (R Z5621 u96 96) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6428,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z606,(R (R Z4437 u96 96) u109 109),Z7646,Z606⟩,⟨(R u126 Z1544 126),Z5316,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2386 126),(R Z5737 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3428,(R Z6634 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3718,(R Z6865 u108 108),(R u65 Z26 65)⟩,⟨Z897,Z4699,(R Z7842 u116 116),Z897⟩,⟨Z1790,(R Z5440 u96 96),Z1790,Z1790⟩,⟨Z2668,Z5964,Z2668,Z2668⟩⟩,⟨⟨Z293,(R Z3999 u96 96),Z7193,Z293⟩,⟨Z1105,(R Z4858 u127 127),Z1105,Z1105⟩,⟨Z1928,(R (R Z5559 u93 93) u109 109),Z1928,Z1928⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6252,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u74 Z485 74),Z4303,(R Z7510 u116 116),(R u74 Z485 74)⟩,⟨Z1346,(R Z5223 u93 93),Z1346,Z1346⟩,⟨Z2194,(R (R Z5639 u96 96) u117 117),Z2194,Z2194⟩,⟨(R u64 Z3221 64),(R Z6476 u104 104),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4468 u96 96) u127 127),(R (R Z7683 u108 108) u116 116),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R Z5341 u96 96),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2427,(R (R Z5767 u109 109) u127 127),Z2427,Z2427⟩,⟨Z3488,(R (R Z6676 u104 104) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z6926,(R u65 Z62 65)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z4732 u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1819,Z5476,Z1819,Z1819⟩,⟨(R u126 Z2809 126),Z6006,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4063,Z7248,(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),Z4887,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),Z6308,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z535,Z4359,Z7572,Z535⟩,⟨Z1388,(R Z5245 u96 96),Z1388,Z1388⟩,⟨(R Z2239 u108 108),Z5665,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3320,Z6532,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z714 7),Z4543,(R Z7755 u108 108),(R u7 Z714 7)⟩,⟨(R u65 Z1692 65),(R Z5362 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z5801 u127 127),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3545,Z6725,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R Z6977 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R Z4799 u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1835,(R Z5502 u127 127),Z1835,Z1835⟩,⟨(R Z2849 u23 23),Z6056,(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨(R u7 Z342 7),Z4207,(R Z7289 u108 108),(R u7 Z342 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z4979 u96 96),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2031,(R (R Z5604 u96 96) u117 117),Z2031,Z2031⟩,⟨(R u121 Z3046 121),Z6376,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z566,(R (R Z4407 u93 93) u117 117),(R Z7603 u116 116),Z566⟩,⟨Z1413,(R Z5290 u109 109),Z1413,Z1413⟩,⟨Z2256,Z5699,Z2256,Z2256⟩,⟨Z3372,(R Z6584 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z780,Z4612,(R Z7780 u116 116),Z780⟩,⟨Z1730,(R Z5407 u127 127),Z1730,Z1730⟩,⟨Z2576,(R (R Z5831 u109 109) u127 127),Z2576,Z2576⟩,⟨Z3594,(R Z6801 u104 104),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3677,Z6849,(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z4664,(R Z7817 u116 116),(R u65 Z853 65)⟩,⟨Z1759,(R Z5428 u93 93),Z1759,Z1759⟩,⟨Z2651,(R Z5863 u117 117),Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R Z7018 u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4836 u96 96),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1894,(R Z5527 u93 93),Z1894,Z1894⟩,⟨Z2908,Z6192,Z2908,Z2908⟩⟩,⟨⟨(R u74 Z469 74),Z4256,Z7453,(R u74 Z469 74)⟩,⟨(R Z1282 u93 93),(R Z5055 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2119 121),(R (R Z5625 u96 96) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3198 126),Z6440,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z620,(R Z4443 u96 96),Z7652,Z620⟩,⟨Z1553,Z5320,Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z5744,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3445,Z6644,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3732,(R (R Z6874 u104 104) u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z903 84),(R Z4708 u127 127),(R (R Z7849 u108 108) u116 116),(R u84 Z903 84)⟩,⟨Z1794,Z5451,Z1794,Z1794⟩,⟨Z2674,Z5976,Z2674,Z2674⟩⟩,⟨⟨Z297,(R Z4020 u109 109),Z7203,Z297⟩,⟨Z1114,Z4866,Z1114,Z1114⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5564 u93 93) u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6268,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u74 Z489 74),(R Z4312 u127 127),(R Z7529 u116 116),(R u74 Z489 74)⟩,⟨Z1363,(R (R Z5231 u93 93) u117 117),Z1363,Z1363⟩,⟨Z2210,(R Z5644 u96 96),Z2210,Z2210⟩,⟨(R u64 (R u62 Z3266 62) 64),(R Z6486 u116 116),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z680,Z4491,Z7696,Z680⟩,⟨Z1611,(R Z5345 u96 96),Z1611,Z1611⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z5777,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3503,(R Z6688 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3780,Z6947,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z948 84),Z4769,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1823,(R (R Z5484 u109 109) u117 117),Z1823,Z1823⟩,⟨(R u126 Z2816 126),(R Z6014 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4099,(R Z7255 u116 116),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R Z4894 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),(R (R Z5590 u96 96) u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6332 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4369 u93 93) u96 96),Z7589,(R Z544 u79 79)⟩,⟨Z1392,(R Z5260 u109 109),Z1392,Z1392⟩,⟨Z2244,Z5678,Z2244,Z2244⟩,⟨Z3324,Z6548,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z722 7),(R Z4552 u127 127),(R (R Z7764 u108 108) u116 116),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),Z5373,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z5810 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3563,Z6757,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z163,Z3823,Z6981,Z163⟩,⟨(R u84 Z1017 84),Z4810,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1839,Z5506,Z1839,Z1839⟩,⟨Z2858,Z6074,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z362 71),Z4219,Z7337,(R u71 Z362 71)⟩,⟨Z1212,(R (R Z4987 u96 96) u117 117),Z1212,Z1212⟩,⟨Z2042,(R (R Z5609 u96 96) u109 109),Z2042,Z2042⟩,⟨(R u121 Z3059 121),Z6392,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z574 74),(R Z4412 u93 93),Z7615,(R u74 Z574 74)⟩,⟨(R u84 Z1428 84),Z5298,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2260,(R Z5703 u117 117),Z2260,Z2260⟩,⟨Z3378,Z6600,Z3378,Z3378⟩⟩,⟨⟨Z799,(R Z4628 u109 109),Z7784,Z799⟩,⟨Z1739,(R Z5411 u127 127),Z1739,Z1739⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z5837 u109 109) u127 127),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3620,Z6809,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R Z6854 u116 116),(R u1 Z18 1)⟩,⟨Z864,(R Z4679 u117 117),(R (R Z7825 u104 104) u116 116),Z864⟩,⟨Z1763,(R Z5432 u96 96),Z1763,Z1763⟩,⟨Z2659,(R Z5867 u127 127),Z2659,Z2659⟩⟩,⟨⟨Z259,Z3976,Z7024,Z259⟩,⟨Z1079,Z4842,Z1079,Z1079⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5537 u93 93),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6216 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u74 Z476 74),Z4266,(R Z7472 u116 116),(R u74 Z476 74)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5207 u127 127),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z5631 u96 96) u109 109) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3206 126),Z6448,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4455 u96 96) u117 117),(R Z7658 u116 116),(R (R Z646 u79 79) u93 93)⟩,⟨Z1560,Z5325,Z1560,Z1560⟩,⟨Z2404,Z5750,Z2404,Z2404⟩,⟨Z3451,Z6652,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R Z6883 u116 116),(R u65 Z34 65)⟩,⟨Z908,(R Z4716 u117 117),Z908,Z908⟩,⟨Z1805,Z5459,Z1805,Z1805⟩,⟨Z2683,Z5984,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z304 7),Z4028,Z7217,(R u7 Z304 7)⟩,⟨Z1123,Z4871,Z1123,Z1123⟩,⟨(R Z1971 u104 104),(R Z5575 u93 93),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2956 121),(R Z6280 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4320 u96 96),(R Z7547 u104 104),Z493⟩,⟨Z1372,(R Z5237 u96 96),Z1372,Z1372⟩,⟨Z2226,(R (R Z5648 u96 96) u117 117),Z2226,Z2226⟩,⟨(R u64 (R u62 Z3276 62) 64),Z6500,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u74 Z690 74),(R Z4512 u127 127),Z7738,(R u74 Z690 74)⟩,⟨(R u64 Z1616 64),(R Z5349 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2459,(R Z5784 u117 117),Z2459,Z2459⟩,⟨Z3521,(R Z6700 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3787,(R Z6957 u116 116),(R u74 (R u65 Z70 65) 74)⟩,⟨Z961,(R Z4783 u127 127),Z961,Z961⟩,⟨Z1827,(R Z5493 u127 127),Z1827,Z1827⟩,⟨Z2826,(R Z6024 u116 116),Z2826,Z2826⟩⟩,⟨⟨Z334,Z4191,Z7262,Z334⟩,⟨Z1177,(R Z4902 u127 127),Z1177,Z1177⟩,⟨(R u7 Z1997 7),(R (R Z5594 u96 96) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6348,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z552,(R Z4388 u93 93),(R Z7593 u108 108),Z552⟩,⟨Z1397,Z5271,Z1397,Z1397⟩,⟨Z2248,(R (R Z5686 u109 109) u127 127),Z2248,Z2248⟩,⟨Z3333,(R Z6556 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z759,Z4579,Z7769,Z759⟩,⟨Z1706,(R Z5381 u127 127),Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z5818 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,Z6770,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3835,Z6992,(R u84 Z183 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4824 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5510 u93 93) u96 96),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2876 u127 127),(R Z6084 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4227,Z7363,(R u71 Z368 71)⟩,⟨Z1224,Z5000,Z1224,Z1224⟩,⟨Z2052,(R (R Z5613 u96 96) u117 117),Z2052,Z2052⟩,⟨(R u64 Z3078 64),Z6404,(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨Z580,(R Z4421 u96 96),(R (R Z7628 u108 108) u116 116),Z580⟩,⟨(R u84 Z1435 84),Z5305,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2266,(R Z5707 u127 127),Z2266,Z2266⟩,⟨Z3385,(R Z6610 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z4633 u109 109) u117 117),(R (R Z7789 u104 104) u116 116),(R (R Z807 u79 79) u96 96)⟩,⟨Z1744,Z5415,Z1744,Z1744⟩,⟨(R Z2608 u116 116),(R Z5846 u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3641,Z6820,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3712,(R Z6859 u108 108),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R Z4691 u127 127),(R Z7830 u116 116),(R u84 Z891 84)⟩,⟨Z1779,(R Z5436 u96 96),Z1779,Z1779⟩,⟨(R Z2663 u116 116),(R (R Z5871 u117 117) u127 127),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z269,Z3991,(R Z7036 u116 116),Z269⟩,⟨(R (R Z1100 u30 30) u54 54),Z4852,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5549 u93 93),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z6236,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z481 74),Z4279,Z7492,(R u74 Z481 74)⟩,⟨(R u74 Z1328 74),(R Z5218 u117 117),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u74 Z2171 74),(R Z5635 u96 96),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6462,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z652,(R Z4460 u96 96),(R Z7673 u104 104),Z652⟩,⟨(R Z1574 u23 23),(R (R Z5336 u93 93) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2417,Z5756,Z2417,Z2417⟩,⟨Z3469,(R Z6666 u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R Z6915 u116 116),(R u1 Z39 1)⟩,⟨Z917,(R Z4725 u127 127),Z917,Z917⟩,⟨Z1815,Z5464,Z1815,Z1815⟩,⟨(R (R Z2740 u54 54) u61 61),Z5996,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4048 u127 127),Z7227,(R u7 Z311 7)⟩,⟨Z1127,(R Z4881 u109 109),Z1127,Z1127⟩,⟨Z1975,(R (R Z5581 u93 93) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z6292,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z518,Z4347,(R (R Z7562 u108 108) u116 116),Z518⟩,⟨Z1379,(R Z5241 u96 96),Z1379,Z1379⟩,⟨Z2234,(R (R Z5652 u96 96) u127 127),Z2234,Z2234⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6518 u108 108),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z702,Z4531,(R Z7750 u108 108),Z702⟩,⟨(R u1 Z1663 1),Z5353,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2472,(R Z5789 u109 109),Z2472,Z2472⟩,⟨Z3530,(R Z6712 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3795,Z6973,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z999 84),Z4787,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1831,(R Z5498 u127 127),Z1831,Z1831⟩,⟨Z2837,Z6040,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z338 7),(R Z4200 u93 93),Z7277,(R u7 Z338 7)⟩,⟨Z1198,Z4950,Z1198,Z1198⟩,⟨(R u71 Z2021 71),(R Z5598 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z6362,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z556,(R Z4393 u93 93),Z7597,Z556⟩,⟨Z1404,(R Z5281 u117 117),Z1404,Z1404⟩,⟨Z2252,Z5695,Z2252,Z2252⟩,⟨Z3353,Z6568,Z3353,Z3353⟩⟩,⟨⟨Z774,Z4595,Z7775,Z774⟩,⟨Z1723,Z5401,Z1723,Z1723⟩,⟨(R u121 Z2548 121),(R Z5826 u109 109),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z6786,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3858,(R Z6997 u108 108),(R u84 Z187 84)⟩,⟨Z1041,(R Z4828 u96 96),Z1041,Z1041⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z5514 u93 93) u96 96),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨Z2885,(R Z6094 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4240 u117 117),(R (R Z7393 u108 108) u116 116),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1239 57),(R (R Z5035 u109 109) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,(R (R Z5617 u96 96) u109 109),Z2056,Z2056⟩,⟨Z3091,Z6416,Z3091,Z3091⟩⟩,⟨⟨Z589,(R Z4428 u96 96),Z7634,Z589⟩,⟨Z1464,(R (R Z5309 u117 117) u127 127),Z1464,Z1464⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5724 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3422,(R Z6622 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u1 Z814 1),(R Z4640 u109 109),Z7795,(R u1 Z814 1)⟩,⟨Z1751,(R Z5419 u93 93),Z1751,Z1751⟩,⟨Z2613,(R Z5852 u127 127),Z2613,Z2613⟩,⟨Z3647,Z6832,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39640 ok39640)
