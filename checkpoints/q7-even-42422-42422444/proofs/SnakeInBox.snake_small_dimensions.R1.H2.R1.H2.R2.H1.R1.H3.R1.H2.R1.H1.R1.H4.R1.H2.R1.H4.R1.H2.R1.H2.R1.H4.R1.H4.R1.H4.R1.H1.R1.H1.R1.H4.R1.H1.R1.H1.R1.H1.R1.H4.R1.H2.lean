import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s34463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 76972793528332) (lf 57349)) (node (lf 14966579355) (lf 1117009264881107028) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 9372062976718496792620) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708908190) (lf 1103458883646619656) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 684626317392527492) (lf 3490135) (lf 82470351667222) (lf 684626317392527492)) (node (lf 127005875298467) (lf 8486276976612030644248) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 9371954894725486215220) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365720846502) (lf 134701181108260) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14026940557) (lf 702645113813434392) (lf 999917870841004064) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 774704901707366428) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6510223377) (lf 1008922871206674490) (lf 6510223377) (lf 6510223377)) (node (lf 1657386792662138960) (lf 6493920521460625080328) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 48930482233367) (lf 1008905279020367883) (lf 8781623065464292442182) (lf 48930482233367)) (node (lf 16711688373) (lf 9371927859933582409756) (lf 16711688373) (lf 16711688373)) (node (lf 8120901717) (lf 8265096220299510841420) (lf 8120901717) (lf 8120901717)) (node (lf 1720444884563640414) (lf 7305676339897124077576) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1335429) (lf 3211569) (lf 675621310113693716) (lf 1335429)) (node (lf 1335331) (lf 1035947767908483083) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 981883680853540916) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123709890961617) (lf 1103512759717183496) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 95117487743109) (lf 3514795) (lf 882787997316579350) (lf 95117487743109)) (node (lf 10994520702000933650442) (lf 819738698957897752) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1495239061920055308) (lf 1026920777309962294) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906463915) (lf 1103503966308384816) (lf 15906463915) (lf 15906463915))) (node (node (lf 12013723795) (lf 1035911486239457304) (lf 882796793409601574) (lf 12013723795)) (node (lf 16174686353) (lf 8264952078723155656732) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 1117015860944044090) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 7231799291609604079624) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 100061329932299) (lf 14563877013) (lf 14563877013)) (node (lf 532533) (lf 8043591158634331406380) (lf 532533) (lf 532533)) (node (lf 1117015867454554264) (lf 1144030862041071700) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3318163) (lf 7305793433487435923464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 7674593213570546450452) (lf 4630585349)) (node (lf 1351717) (lf 1080990361923141643) (lf 1351717) (lf 1351717)) (node (lf 126457663250566) (lf 9371810779537410097204) (lf 126457663250566) (lf 126457663250566)) (node (lf 15504007331) (lf 1103475377126588436) (lf 15504007331) (lf 15504007331))) (node (node (lf 385055) (lf 3408241) (lf 882790196339834906) (lf 385055)) (node (lf 130304007577741) (lf 8412580072309605793816) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854109071898132620) (lf 1035927976699150390) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175177901) (lf 1103500669249847366) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516339658901) (lf 981870489734168604) (lf 7969930285327948841008) (lf 99516339658901)) (node (lf 12148056213) (lf 1026906483658801180) (lf 12148056213) (lf 12148056213)) (node (lf 121510599237781) (lf 8412634137495366893632) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007221) (lf 8191047997842755108872) (lf 2007221) (lf 2007221))) (node (node (lf 981871590655615114) (lf 125351036928011) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 96114251527134608588390430) (lf 1026915279751823404) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 999920078253801626) (lf 1117012562409111638) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293453) (lf 909801898499457032) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 7674755343157132083220) (lf 13221798021)) (node (lf 15369412773) (lf 702645110525100056) (lf 15369412773) (lf 15369412773)) (node (lf 5973254153) (lf 9371900851529957670964) (lf 5973254153) (lf 5973254153)) (node (lf 57731273252903) (lf 1103490770692259866) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 3187075) (lf 891817184522125344) (lf 1695903)) (node (lf 7449468967) (lf 1116976278525362200) (lf 7449468967) (lf 7449468967)) (node (lf 14966989007) (lf 105558888153146) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735783) (lf 5682227753418909384712) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447000599) (lf 1026915279751708683) (lf 891820485338775620) (lf 47832447000599)) (node (lf 105015642841255) (lf 8855355975473992138780) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 1144019866924793920) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577781943) (lf 7453223270889304653832) (lf 16577781943) (lf 16577781943))) (node (node (lf 120956816408716) (lf 1035933476740448320) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362477601) (lf 954857684774584364) (lf 4362477601) (lf 4362477601)) (node (lf 69825498701911) (lf 9371972930014716657754) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293463) (lf 7231790286609372577804) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548869) (lf 3227941) (lf 7010555458514021908492) (lf 548869)) (node (lf 53328528793625) (lf 119856096297046) (lf 53328528793625) (lf 53328528793625)) (node (lf 5704884293) (lf 7822239241346715402292) (lf 5704884293) (lf 5704884293)) (node (lf 1144036915530023070) (lf 1103472077786349576) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 352267) (lf 3473755) (lf 8191102048734865047574) (lf 352267)) (node (lf 11208532105) (lf 6715425574329711493144) (lf 11208532105) (lf 11208532105)) (node (lf 14698537163) (lf 9371972909123995729972) (lf 14698537163) (lf 14698537163)) (node (lf 9076870067985174806694) (lf 1103500667102363686) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 936845489248239752) (lf 810731499300257803) (lf 7674701308757696561188) (lf 936845489248239752)) (node (lf 132503030849709) (lf 774704903586414620) (lf 132503030849709) (lf 132503030849709)) (node (lf 132506252353743) (lf 1117009263874179130) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192107217) (lf 7453151213295266594824) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48929945329673) (lf 1035926877187244043) (lf 972891875701358672) (lf 48929945329673)) (node (lf 1581209) (lf 9371954881531346681884) (lf 1581209) (lf 1581209)) (node (lf 6510288921) (lf 1117004865827684428) (lf 6510288921) (lf 6510288921)) (node (lf 140204310388927) (lf 7231916385199915925512) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597575) (lf 3522869) (lf 675621314945531924) (lf 1597575)) (node (lf 3422871587) (lf 1035951066443415563) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276964839556) (lf 1080962874132086836) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 123709958062288) (lf 1103472078054785036) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 95118293049477) (lf 3424613) (lf 891795196571336726) (lf 95118293049477)) (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 7527136373262611120182) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 1103496270666399806) (lf 15235375275) (lf 15235375275))) (node (node (lf 7748434236364146507923) (lf 1116976279532273688) (lf 891803992664358950) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 9150395794262824747036) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 1117018059967332410) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 50031738724379) (lf 1035927976698888203) (lf 50031738724379) (lf 50031738724379)) (node (lf 434205) (lf 8855247897879028072492) (lf 434205) (lf 434205)) (node (lf 1558297154224275482) (lf 8855446078252865290324) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3514795) (lf 8191237149027105013768) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483200005) (lf 3260743) (lf 7674701299961603538964) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 1117019160754192486) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047012421) (lf 8265060178308352278580) (lf 7047012421) (lf 7047012421)) (node (lf 57731139018789) (lf 1103490770289606676) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1187979) (lf 3506545) (lf 891797395594592282) (lf 1187979)) (node (lf 1062946280693907596) (lf 9371810764144247308312) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465227) (lf 9150593966940080570422) (lf 5436465227) (lf 5436465227)) (node (lf 1957999) (lf 1103496271471706186) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670533) (lf 1026906486276390940) (lf 7674728344649111994430) (lf 117108525670533)) (node (lf 34638307581975) (lf 7527136358968959959068) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002018649834406036) (lf 9371864829330008408128) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147479) (lf 855758700152094728) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143888236565) (lf 131948912001035) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551833775) (lf 1144008871808286764) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853205) (lf 1144037459110920278) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 8191327221019652587528) (lf 3260687) (lf 3260687)))) (node (node (node (lf 319495) (lf 3178833) (lf 8781587009179482718228) (lf 319495)) (node (lf 125906229436549) (lf 8855139800492854706200) (lf 125906229436549) (lf 125906229436549)) (node (lf 7047094281) (lf 1035926877187522612) (lf 7047094281) (lf 7047094281)) (node (lf 61029808136231) (lf 134703462531104) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 3383707) (lf 104460584468512) (lf 1140957193)) (node (lf 12819243183) (lf 8486511163792654336024) (lf 12819243183) (lf 12819243183)) (node (lf 16040714443) (lf 1035933474257109050) (lf 16040714443) (lf 16040714443)) (node (lf 17114718439) (lf 7010393326728413020168) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517546408279848181766) (lf 1080958477897957420) (lf 7969930296323065118788) (lf 84023517546408279848181766)) (node (lf 9076653868811560468630) (lf 8412670146501176623132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 8855446067257749012544) (lf 5973401685) (lf 5973401685)) (node (lf 206716307161192) (lf 6494001586253917896712) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214846491) (lf 954875280248963148) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 9371900847131911159852) (lf 1597507) (lf 1597507)) (node (lf 69825364418639) (lf 9150612004428334268512) (lf 69825364418639) (lf 69825364418639)) (node (lf 3522841) (lf 7969660049559096819724) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 7453376395475658784780) (lf 548875)) (node (lf 53328528777233) (lf 126452897726550) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042086981) (lf 8486322028001467220020) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332689952801) (lf 1103486371437723656) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1400971) (lf 3277151) (lf 7305766419586253045782) (lf 1400971)) (node (lf 1450149) (lf 7822230218754297856024) (lf 1450149) (lf 1450149)) (node (lf 44535388921869) (lf 9150666023434607001652) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642343) (lf 1103489672254357546) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 918817895927611416) (lf 8191246171619522560036) (lf 1812127763)) (node (lf 12953460909) (lf 9150359765465805717532) (lf 12953460909) (lf 12953460909)) (node (lf 132506252353681) (lf 126450683002938) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124990128) (lf 666607518621007880) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10330573015638421454856) (lf 1116991672695062580) (lf 1071975465952804952) (lf 10330573015638421454856)) (node (lf 1116998272919437464) (lf 8855473069064303984668) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 123709622493337) (lf 9150593979034708475980) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204243140798) (lf 792708308187611144) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1335443) (lf 3522871) (lf 882786895388737556) (lf 1335443)) (node (lf 12013838499) (lf 1035953265466703883) (lf 12013838499) (lf 12013838499)) (node (lf 5839118407) (lf 7822284277342989189172) (lf 5839118407) (lf 5839118407)) (node (lf 6778806339) (lf 1103490769752735756) (lf 6778806339) (lf 6778806339))) (node (node (lf 6346382602072256233604) (lf 3457383) (lf 972859989864153110) (lf 6346382602072256233604)) (node (lf 3288703013) (lf 83568655548440) (lf 3288703013) (lf 3288703013)) (node (lf 130306155323589) (lf 8412580088802280210486) (lf 130306155323589) (lf 130306155323589)) (node (lf 129757540335786) (lf 1103492972534120516) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 46732801155093) (lf 810733698323546119) (lf 8191327237512327004198) (lf 46732801155093)) (node (lf 12282388643) (lf 7822239228152575868956) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 1144040757645852730) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 6125012661583527231496) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 105557411708935) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 7084369473998944649260) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610379350171) (lf 8855464092651374805076) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211529) (lf 7674737322161552801800) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 7305793440084505690132) (lf 10000343173)) (node (lf 15369281699) (lf 1117024658312331376) (lf 15369281699) (lf 15369281699)) (node (lf 5436399625) (lf 9150503893848021368884) (lf 5436399625) (lf 5436399625)) (node (lf 1099008066820260036) (lf 1103489670912180246) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1695889) (lf 3252619) (lf 855775192826560544) (lf 1695889)) (node (lf 3288719403) (lf 954846689658306584) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 9150611981338590085174) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143398363182) (lf 1103512764549021776) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822122132367603810436) (lf 1116978478823964700) (lf 7969930293024530235454) (lf 7822122132367603810436)) (node (lf 12819292339) (lf 8265006121918684200988) (lf 12819292339) (lf 12819292339)) (node (lf 52232775721031) (lf 8486457142587358347328) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 936823494652723208) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214830101) (lf 139646432919559) (lf 2214830101) (lf 2214830101)) (node (lf 1144019871287656606) (lf 8043645201829859950636) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305037) (lf 1117019159478976598) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 5534689831825006821388) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1368199) (lf 3391829) (lf 8191048005539336503318) (lf 1368199)) (node (lf 56628540203047) (lf 774702702684110872) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101532535097922191368) (lf 8412697181293080428596) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 131407143526599) (lf 16442523680) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 83571943604235) (lf 972885277557686304) (lf 2214731785)) (node (lf 16040452267) (lf 8855464059666025971736) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 954875276826345530) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 7674476113383164837896) (lf 17114718383) (lf 17114718383))) (node (node (lf 819738705199775878) (lf 98959939239947) (lf 972885278631592004) (lf 819738705199775878)) (node (lf 1581239) (lf 9371900838335818137628) (lf 1581239) (lf 1581239)) (node (lf 66526963769431) (lf 8855464081656258527296) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708437720) (lf 7453232278088559411208) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2080595991) (lf 1035940073541779532) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 1116987273641639980) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 9372063005305799114848) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 7305586270103599759372) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 909804097522712588) (lf 77978150488493595035746308)) (node (lf 87045020344130017658339344) (lf 136348502523990) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747289221) (lf 864790088797077556) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401054597152) (lf 1103496267042521096) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 42334217805837) (lf 3408225) (lf 7305793441184017317910) (lf 42334217805837)) (node (lf 96768164659336) (lf 8486313005409049673752) (lf 96768164659336) (lf 96768164659336)) (node (lf 12248998395249496195084) (lf 918834384642457654) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584161893) (lf 1103489672657010736) (lf 7584161893) (lf 7584161893))) (node (node (lf 10403094675) (lf 981868290710913048) (lf 8191210143922015158310) (lf 10403094675)) (node (lf 132504104607917) (lf 7084360458003596869660) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670224) (lf 1117012562409111610) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 6124994647185017716744) (lf 974947) (lf 974947))) (node (node (lf 119307280507017) (lf 1144013269854748683) (lf 119307280507017) (lf 119307280507017)) (node (lf 532539) (lf 7084360466799689891884) (lf 532539) (lf 532539)) (node (lf 123159866671256) (lf 9150666036628746534988) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195139) (lf 7674701293364533772296) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3244351) (lf 81370840039444) (lf 1089541)) (node (lf 15235080355) (lf 1080989264223535204) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 8412580087702768582708) (lf 127007486173379) (lf 127007486173379)) (node (lf 15369789635) (lf 134699570495500) (lf 15369789635) (lf 15369789635))) (node (node (lf 253969) (lf 3285391) (lf 8191210137324945391642) (lf 253969)) (node (lf 95119232770189) (lf 1143997876692008984) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 9150503894947532996662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941709) (lf 134703328591940) (lf 1941709) (lf 1941709))) (node (node (lf 86321931657363) (lf 85765799510027) (lf 855780693203468336) (lf 86321931657363)) (node (lf 3557072917) (lf 954848888547131420) (lf 3557072917) (lf 3557072917)) (node (lf 1531270608053633044) (lf 7822338327135587500096) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1108019663920054450) (lf 7231817306008113594376) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407060603027) (lf 116553870163979) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 918828887084318764) (lf 69823216672815) (lf 69823216672815)) (node (lf 122610245001371) (lf 9372026969911710318676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 8781541966586139164680) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 7674737328758622568468) (lf 11074117765)) (node (lf 12148121765) (lf 6715317487938654404632) (lf 12148121765) (lf 12148121765)) (node (lf 5973352517) (lf 8412670159695316156468) (lf 5973352517) (lf 5973352517)) (node (lf 1099008066820014244) (lf 1103503964563554326) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1302663) (lf 3449251) (lf 855780690384781344) (lf 1302663)) (node (lf 3154468903) (lf 8855392002071987912728) (lf 3154468903) (lf 3154468903)) (node (lf 7449731143) (lf 9372026953419035902006) (lf 7449731143) (lf 7449731143)) (node (lf 16175194343) (lf 134705073422430) (lf 16175194343) (lf 16175194343))) (node (node (lf 7822230220957885309060) (lf 94561892663307) (lf 972881980096708670) (lf 7822230220957885309060)) (node (lf 12819292311) (lf 9371810766343270563868) (lf 12819292311) (lf 12819292311)) (node (lf 65427317907479) (lf 981890277923536960) (lf 65427317907479) (lf 65427317907479)) (node (lf 17114800375) (lf 1071931485487104008) (lf 17114800375) (lf 17114800375))) (node (node (lf 121506572230797) (lf 1026926277217255488) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 8855301941074556616748) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 8412724223781565628506) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1677860873) (lf 3539285) (lf 891795194289324054) (lf 1677860873)) (node (lf 88859811120685952352403462) (lf 774702704563159064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 8412724202890844700724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941351) (lf 1103490771363348516) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436088337) (lf 9060401163) (lf 972886377069330464) (lf 5436088337)) (node (lf 1450033) (lf 9150620972045170425880) (lf 1450033) (lf 1450033)) (node (lf 7583965261) (lf 1080976068271767610) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 5534689829625983565832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 18143619768341) (lf 954862082686615559) (lf 8191291226307494019142) (lf 18143619768341)) (node (lf 2039991) (lf 1144000075715493916) (lf 2039991) (lf 2039991)) (node (lf 66526426882073) (lf 9371981922920320254016) (lf 66526426882073) (lf 66526426882073)) (node (lf 16376496348) (lf 747672311913824264) (lf 16376496348) (lf 16376496348))) (node (node (lf 6375596055) (lf 1008922873824018516) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8855473077860397006892) (lf 13624729795) (lf 13624729795)) (node (lf 140202833862815) (lf 9150666049822886068324) (lf 140202833862815) (lf 140202833862815)) (node (lf 3522845) (lf 792710503452639244) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90117) (lf 3326241) (lf 7010501415318493364236) (lf 90117)) (node (lf 12819095703) (lf 1117009265149542484) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 819754092120686644) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479582) (lf 1103463281693196296) (lf 1144037465621479582) (lf 1144037465621479582))) (node (node (lf 1138699) (lf 3359067) (lf 7674584207470803320854) (lf 1138699)) (node (lf 8486322024707295297670) (lf 8855211858086892765208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 8486529193584326639668) (lf 13758980291) (lf 13758980291)) (node (lf 1071983720075411622) (lf 1103489671985922086) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456905) (lf 774702708119928856) (lf 118754235842592) (lf 11879456905)) (node (lf 11216124835161333678096) (lf 7084324429206577840156) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 1026937269984591930) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662138928) (lf 7010429355525432049672) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48929945346057) (lf 1026919677798285323) (lf 999907975907491910) (lf 48929945346057)) (node (lf 1482905) (lf 8412724189696705167388) (lf 1482905) (lf 1482905)) (node (lf 5973385241) (lf 8486457149184428113996) (lf 5973385241) (lf 5973385241)) (node (lf 1720444884563640382) (lf 7453250292487068925960) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597573) (lf 3244337) (lf 6493929535256949604372) (lf 1597573)) (node (lf 2617548835) (lf 1117012563684425818) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 1008905279020417076) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1013431976714764496) (lf 1103463281961631756) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95118293082253) (lf 3539297) (lf 7674737329858134196246) (lf 95118293082253)) (node (lf 11745468587) (lf 7084369463003828371480) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082885) (lf 1035927976698921014) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878283) (lf 134701986414640) (lf 16040878283) (lf 16040878283))) (node (node (lf 14161207443) (lf 1035911484024225803) (lf 7674737338654227218470) (lf 14161207443)) (node (lf 132504104607889) (lf 8412526031313100505116) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 1144037459110920250) (lf 6107619411) (lf 6107619411)) (node (lf 1666396739890462770) (lf 7305586267904576503816) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14563877001) (lf 1008906381149601846) (lf 14563877001) (lf 14563877001)) (node (lf 532525) (lf 8264952087519248678956) (lf 532525) (lf 532525)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 7453367386077380771848) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 747678908983590932) (lf 1409392645)) (node (lf 55528894341157) (lf 1080990363735162982) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 7822338320538517733428) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859779) (lf 1103478675661520916) (lf 1859779) (lf 1859779))) (node (node (lf 647199) (lf 3441009) (lf 7674737332057157451802) (lf 647199)) (node (lf 130303739076749) (lf 8486367048604578218008) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1116992771199778870) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 1103503967784779846) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108525703317) (lf 1008892087498440732) (lf 936845486496284720) (lf 117108525703317)) (node (lf 1098977826827436180) (lf 1080949679992553500) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 8486421113790339317824) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023543) (lf 693629116385280008) (lf 2023543) (lf 2023543))) (node (node (lf 981870491076804746) (lf 125353654517818) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140200686117047) (lf 1035922479140782124) (lf 140200686117047) (lf 140200686117047)) (node (lf 990912328639266970) (lf 1026943867054456918) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 7969930263337716285448) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3440973) (lf 7969930269934786052116) (lf 1105927)) (node (lf 15369281669) (lf 8264843990133075312664) (lf 15369281669) (lf 15369281669)) (node (lf 7046995977) (lf 981883680853770292) (lf 7046995977) (lf 7046995977)) (node (lf 61029808365639) (lf 134700510019610) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1695919) (lf 3219847) (lf 936853181466918944) (lf 1695919)) (node (lf 7449600047) (lf 1143997876692238360) (lf 7449600047) (lf 7449600047)) (node (lf 16040730831) (lf 981890277923356730) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058031) (lf 630578716770140168) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832446984211) (lf 1026915282369413164) (lf 8781541999571487998020) (lf 47832446984211)) (node (lf 105015642742935) (lf 9150503880653881835548) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215052822) (lf 8412697187890150195264) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371723958) (lf 7674584199774221926408) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 990878240020267148) (lf 1080969472745799744) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1441187619047604256) (lf 8265096202707324796972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825498701903) (lf 9150666044325327929434) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326231) (lf 7305577262904345001996) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 7305793435686459179020) (lf 548871)) (node (lf 18143888220177) (lf 123154362794070) (lf 18143888220177) (lf 18143888220177)) (node (lf 6778626117) (lf 819754093999734836) (lf 6778626117) (lf 6778626117)) (node (lf 1843297) (lf 1103473177297993736) (lf 1843297) (lf 1843297))) (node (node (lf 614411) (lf 3490139) (lf 747680008495218710) (lf 614411)) (node (lf 1450151) (lf 810731499703140376) (lf 1450151) (lf 1450151)) (node (lf 14698504387) (lf 8855473082258443518004) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 134701315325990) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1204243) (lf 819738704125280280) (lf 7305793448880598712356) (lf 1204243)) (node (lf 12953460911) (lf 8264916049926136627228) (lf 12953460911) (lf 12953460911)) (node (lf 132506252353741) (lf 1144030862041055290) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 7674512142180183867400) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48930482233353) (lf 1035926879670681652) (lf 8781623070961850581072) (lf 48930482233353)) (node (lf 2040001) (lf 8486529180390187106332) (lf 2040001) (lf 2040001)) (node (lf 66526963769369) (lf 9150566957436944203852) (lf 66526963769369) (lf 66526963769369)) (node (lf 140203773386943) (lf 7305703361494888349704) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1204363) (lf 3359031) (lf 7305604288900155785236) (lf 1204363)) (node (lf 6644097059) (lf 1080987064931844192) (lf 6644097059) (lf 6644097059)) (node (lf 1630279) (lf 1116991671687921716) (lf 1630279) (lf 1630279)) (node (lf 123709823844560) (lf 1103475376589717516) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 112710479093893) (lf 3457381) (lf 7969930271034297679894) (lf 112710479093893)) (node (lf 26941055131685) (lf 864774695634288664) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 7822284278442500816950) (lf 130305886871749) (lf 130305886871749)) (node (lf 130857723248842) (lf 1103500668712976446) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1220629) (lf 1116976279800709144) (lf 7674755353052736733222) (lf 1220629)) (node (lf 12282405043) (lf 9371756723147742019612) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 1144039658134208570) (lf 14698569923) (lf 14698569923)) (node (lf 2007219) (lf 8191029983444245594120) (lf 2007219) (lf 2007219))) (node (node (lf 50031738740763) (lf 1035927979182309430) (lf 50031738740763) (lf 50031738740763)) (node (lf 368669) (lf 9150395803058917769260) (lf 368669) (lf 368669)) (node (lf 1558297154224209946) (lf 9150593983432754987092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3547567) (lf 882780300735184904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3293511) (lf 7969849205141493235732) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 1144040757645852683) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4765294601) (lf 8412634130898297126964) (lf 4765294601) (lf 4765294601)) (node (lf 1603338648727339076) (lf 1103496267847827476) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1187975) (lf 3359091) (lf 855774093314916384) (lf 1187975)) (node (lf 1062944631225090188) (lf 7822338305145354944536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465223) (lf 9371954895824997842998) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574823) (lf 134703731245130) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136348821) (lf 1035913685262712860) (lf 7969876249829001691198) (lf 117110136348821)) (node (lf 11437512784544503578662) (lf 7822284264148849655836) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9002984002601856041108) (lf 954868679890862144) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 882780298318970888) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888236557) (lf 131950724382778) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833759) (lf 7527136367765052981292) (lf 140200551833759) (lf 140200551833759)) (node (lf 14832853197) (lf 1080989262411497558) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 972852293282758664) (lf 3293455) (lf 3293455)))) (node (node (node (lf 581639) (lf 3211601) (lf 972858890352525332) (lf 581639)) (node (lf 8412526040113556504708) (lf 9150287705672744402968) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047159817) (lf 1080962874132316212) (lf 7047159817) (lf 7047159817)) (node (lf 65427854647335) (lf 134704133701664) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 2214731789) (lf 3441023) (lf 1071961172301299744) (lf 2214731789)) (node (lf 16040468655) (lf 8855446045267516456984) (lf 16040468655) (lf 16040468655)) (node (lf 14966972615) (lf 1080969471201902650) (lf 14966972615) (lf 14966972615)) (node (lf 16040911055) (lf 7231754255613330292744) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 1116987274648551468) (lf 8191291225207982391364) (lf 84023517546408279781031942)) (node (lf 12953510069) (lf 8486457122796149047324) (lf 12953510069) (lf 12953510069)) (node (lf 66526426882133) (lf 9150593972437638709312) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 7010510420318724866056) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214846487) (lf 112159246434380) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 981879282807259180) (lf 4765294659) (lf 4765294659)) (node (lf 105785658228184424664121374) (lf 9371972933313251541088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162395) (lf 8191020978444014092300) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 7969885229540465754124) (lf 286739)) (node (lf 53330676293661) (lf 126450683002891) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747289283) (lf 8855256909476329340980) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332287299617) (lf 1103489669972656136) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1663115) (lf 3318163) (lf 7674701301061115166742) (lf 1663115)) (node (lf 11879620745) (lf 810731501582188568) (lf 11879620745) (lf 11879620745)) (node (lf 42336231399437) (lf 9372026952319524274228) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584161895) (lf 1103490771766001706) (lf 7584161895) (lf 7584161895))) (node (node (lf 3422740499) (lf 954846692946640920) (lf 891802893152731172) (lf 3422740499)) (node (lf 11879686289) (lf 9371720694350722990108) (lf 11879686289) (lf 11879686289)) (node (lf 1080987069898670284) (lf 136347495612474) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367919390896) (lf 8781316786604770230280) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268893333) (lf 1116991671687872523) (lf 10268893333) (lf 10268893333)) (node (lf 4228341787) (lf 9150666010240467468316) (lf 4228341787) (lf 4228341787)) (node (lf 136903762026649) (lf 8486529206778466173004) (lf 136903762026649) (lf 136903762026649)) (node (lf 140203706269886) (lf 7231979435594699227144) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597587) (lf 3391803) (lf 891794094777696276) (lf 1597587)) (node (lf 15235063971) (lf 1035953267949748324) (lf 15235063971) (lf 15235063971)) (node (lf 6912860231) (lf 864790090273521716) (lf 6912860231) (lf 6912860231)) (node (lf 6778806307) (lf 1103496267310956556) (lf 6778806307) (lf 6778806307))) (node (node (lf 7526974222789667537028) (lf 3162479) (lf 999881587628425238) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 1008889885857628184) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 8486367065097252634678) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857051963562) (lf 1103496271069052996) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 46732801187861) (lf 810733698323546123) (lf 972868785957175334) (lf 46732801187861)) (node (lf 12282388627) (lf 9371765730346996776988) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 1117024657037197370) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 6272586614173472079880) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 105557411708939) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956091) (lf 9150404810258172526636) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733373595) (lf 9150611997831264501844) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227913) (lf 7969885227341442498568) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3457353) (lf 7674728321559367811092) (lf 11074084997)) (node (lf 99517413499043) (lf 1144050654123114616) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047159879) (lf 9371864822732938641460) (lf 7047159879) (lf 7047159879)) (node (lf 1099008066820260004) (lf 1103490770423824406) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1302667) (lf 3375481) (lf 891803990382395424) (lf 1302667)) (node (lf 3288719399) (lf 8265096191712208519192) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 9371972910223507357750) (lf 6375989323) (lf 6375989323)) (node (lf 13503584177088541343790) (lf 1103503968992739416) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 7822230220957885309074) (lf 810742494416699403) (lf 8191291221909447508030) (lf 7822230220957885309074)) (node (lf 12282388647) (lf 8412580074508629049372) (lf 12282388647) (lf 12282388647)) (node (lf 52232775720983) (lf 8855392024062220468288) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 972852292208558088) (lf 7986798679) (lf 7986798679))) (node (node (lf 10477894764999764770828) (lf 139646432919563) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1144019871287591070) (lf 8265006130714777223212) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101304989) (lf 1117024657037197398) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 5682263784414951669772) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1630343) (lf 3424597) (lf 792716001010778134) (lf 1630343)) (node (lf 10846928735012479320070) (lf 7084324427007554584600) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101532535098593296392) (lf 8855419039062914973748) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 131407143526567) (lf 1103475378200330276) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 105562176487435) (lf 999906875724562464) (lf 3288473609)) (node (lf 12819226791) (lf 9150611964845915668504) (lf 12819226791) (lf 12819226791)) (node (lf 6510223439) (lf 112155958018106) (lf 6510223439) (lf 6510223439)) (node (lf 140203773452495) (lf 7969624018563054534664) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 819742003801809030) (lf 98965375107124) (lf 999906876395864132) (lf 819742003801809030)) (node (lf 12953510041) (lf 981870486714236956) (lf 12953510041) (lf 12953510041)) (node (lf 53332287348761) (lf 9150611986836148224064) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007277) (lf 7674593206973476683784) (lf 2007277) (lf 2007277))) (node (node (lf 4228112411) (lf 1035940071326973963) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1144008871808516140) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862875) (lf 8855473108646722584676) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293467) (lf 7674521151578461880332) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 936825695286984716) (lf 1106053)) (node (lf 87046200935750735069642768) (lf 136348770959446) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840311429) (lf 918833285130829876) (lf 125907840311429) (lf 125907840311429)) (node (lf 123710025212121) (lf 1103500665089097736) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 80999653353768227677749252) (lf 3440993) (lf 7674728322658879438870) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 8855247886883911794712) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 954863182198292534) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8121032805) (lf 1103490772168654896) (lf 8121032805) (lf 8121032805))) (node (node (lf 12013707411) (lf 1008889888475185176) (lf 7305793449980110340134) (lf 12013707411)) (node (lf 132503030833297) (lf 7527082315773431414812) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898653840) (lf 1026943867054456890) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 6272568599774962565128) (lf 974931) (lf 974931))) (node (node (lf 14563877015) (lf 100064886734902) (lf 14563877015) (lf 14563877015)) (node (lf 483381) (lf 7527082324569524437036) (lf 483381) (lf 483381)) (node (lf 1117015867454554264) (lf 1008922871206690900) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227907) (lf 7969849198544423469064) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3309887) (lf 7010501419716539875348) (lf 872488965)) (node (lf 12013887651) (lf 1117018060974129252) (lf 12013887651) (lf 12013887651)) (node (lf 113263053914246) (lf 8486367063997741006900) (lf 113263053914246) (lf 113263053914246)) (node (lf 15369789603) (lf 134700106776596) (lf 15369789603) (lf 15369789603))) (node (node (lf 385041) (lf 3309935) (lf 7305793443383040573466) (lf 385041)) (node (lf 130303739125925) (lf 7822284261949826400280) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 8486457137089800208438) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941677) (lf 1103512763743715396) (lf 1941677) (lf 1941677))) (node (node (lf 99516339626131) (lf 85771235573788) (lf 7969876242132420296752) (lf 99516339626131)) (node (lf 1387137825643986964) (lf 85767678803996) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 918839882871832640) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2040053) (lf 7305604282303086018568) (lf 2040053) (lf 2040053))) (node (node (lf 120407194820755) (lf 5771837451) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823216672799) (lf 954857684640153644) (lf 69823216672799) (lf 69823216672799)) (node (lf 120410684874907) (lf 1008926169741606998) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 7674755336560062316552) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221601413) (lf 3260747) (lf 7969885233938512265236) (lf 13221601413)) (node (lf 11611185285) (lf 702645108646051864) (lf 11611185285) (lf 11611185285)) (node (lf 7047094341) (lf 8486457135990288580660) (lf 7047094341) (lf 7047094341)) (node (lf 1892455) (lf 134700241584150) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 3473785) (lf 891809487940616224) (lf 1433735)) (node (lf 4228243499) (lf 9150539907251877609496) (lf 4228243499) (lf 4228243499)) (node (lf 7449862223) (lf 9372062982216054931510) (lf 7449862223) (lf 7449862223)) (node (lf 17114734831) (lf 134706147213416) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 94567328596012) (lf 7674737355146901635140) (lf 1237015)) (node (lf 12282290327) (lf 7822338307344378200092) (lf 12282290327) (lf 12282290327)) (node (lf 65426780905495) (lf 1008911876090413120) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 7010501413119470108680) (lf 16712130791) (lf 16712130791))) (node (node (lf 121506572181645) (lf 1026926277485690944) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592305) (lf 9150449846254446313516) (lf 4362592305) (lf 4362592305)) (node (lf 1826911) (lf 8855446081551400173658) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9739988966106397196292) (lf 3359063) (lf 936831191234117654) (lf 9739988966106397196292)) (node (lf 15503515811) (lf 8043555118842196099096) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 8486511179185817124916) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 131407143297191) (lf 1103496268921569316) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436219409) (lf 123154362793995) (lf 999907975236206624) (lf 5436219409)) (node (lf 62126769446957) (lf 9150666008041444212760) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192781) (lf 1117004865827602490) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 5682263782215928414216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13745439023113) (lf 954862082686615563) (lf 936857581124190278) (lf 13745439023113)) (node (lf 16711606425) (lf 8265123215508996046876) (lf 16711606425) (lf 16711606425)) (node (lf 6510288981) (lf 9150666030031676768320) (lf 6510288981) (lf 6510288981)) (node (lf 2089087) (lf 8781397851398063046664) (lf 2089087) (lf 2089087))) (node (node (lf 6375858207) (lf 1026937272333533268) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 9150620983040286703660) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 9372026978707803340900) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178785) (lf 855760899175350284) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 7305658327697637818380) (lf 155653)) (node (lf 14966579351) (lf 1144030862041055239) (lf 14966579351) (lf 14966579351)) (node (lf 5167947843) (lf 7084369478396991160372) (lf 5167947843) (lf 5167947843)) (node (lf 9371954918371161129118) (lf 1103464381204840456) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 106507) (lf 3391835) (lf 7305658333195195957270) (lf 106507)) (node (lf 11879637157) (lf 9150359763266782461976) (lf 11879637157) (lf 11879637157)) (node (lf 14698520779) (lf 8855464075059188760628) (lf 14698520779) (lf 14698520779)) (node (lf 1108012517094375590) (lf 1103490771497566246) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14026940553) (lf 810731499300257799) (lf 122052770775072) (lf 14026940553)) (node (lf 11879702701) (lf 7527046286976412385308) (lf 11879702701) (lf 11879702701)) (node (lf 123709085573325) (lf 1035944469373550650) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792661942320) (lf 7231790284410349322248) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 18143619751945) (lf 1026919680415924276) (lf 936859780147445834) (lf 18143619751945)) (node (lf 2039989) (lf 8855446047466539712540) (lf 2039989) (lf 2039989)) (node (lf 66526426865689) (lf 8855392030659290234956) (lf 66526426865689) (lf 66526426865689)) (node (lf 1720444884563509310) (lf 8191120055436793167880) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1204359) (lf 3309873) (lf 7674521155976508391444) (lf 1204359)) (node (lf 2885984291) (lf 1026943869403299936) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276495052932) (lf 1026919677798334516) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 123709958095064) (lf 1103466580496564236) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 112710479126669) (lf 3375461) (lf 7969885235038023893014) (lf 112710479126669)) (node (lf 11611234467) (lf 7822239225953552613400) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 1116992771199549494) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040878251) (lf 1103489673596534846) (lf 16040878251) (lf 16040878251))) (node (node (lf 12013756563) (lf 1035911486507892760) (lf 7969885243834116915238) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 8486313007608072929308) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698586323) (lf 1035953265466703930) (lf 14698586323) (lf 14698586323)) (node (lf 2023669) (lf 7453160220494521352200) (lf 2023669) (lf 2023669))) (node (node (lf 972861642219094152) (lf 1026920779927552054) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 532509) (lf 8412526040109193527340) (lf 532509) (lf 532509)) (node (lf 52232909840411) (lf 8412724220483030745172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 7674728314962298044424) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 7010528441314304147476) (lf 2483134469)) (node (lf 10773132750418740527108) (lf 1117019160485757030) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436399685) (lf 918833285802065972) (lf 5436399685) (lf 5436399685)) (node (lf 1859747) (lf 1103486372243030036) (lf 1859747) (lf 1859747))) (node (node (lf 647215) (lf 3457393) (lf 7969885237237047148570) (lf 647215)) (node (lf 792728653582860428) (lf 8855301930079440338968) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8707854109071898083468) (lf 1144014369366655030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676909) (lf 134703462809670) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 1026906486007955484) (lf 972874283515314224) (lf 117110136316053)) (node (lf 1499191) (lf 1116978477548388380) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 8855355995265201438784) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 747672307484590088) (lf 8523817079) (lf 8523817079))) (node (node (lf 981871590588432522) (lf 126450682773515) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117039) (lf 1080958476085575724) (lf 140200686117039) (lf 140200686117039)) (node (lf 999919527894007962) (lf 1080987063388209238) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 8191291192222633558024) (lf 3211535) (lf 3211535)))) (node (node (node (lf 73735) (lf 3457357) (lf 8191291198819703324692) (lf 73735)) (node (lf 99517413499013) (lf 8412417942723020161048) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047159889) (lf 1008905279020646452) (lf 7047159889) (lf 7047159889)) (node (lf 61029808365607) (lf 134701180551200) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 7600842271574581133446) (lf 3416479) (lf 972881979022753824) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 8486484142194890063896) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1008911876090232890) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735759) (lf 6124949611188743929864) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84022336846697872777953286) (lf 1035922479140667403) (lf 7674755369545411149892) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 9371864809538799108124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 8412724209487914467392) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 738665112659066888) (lf 2039929) (lf 2039929))) (node (node (lf 120956816359564) (lf 1116998270033264704) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575601) (lf 8855392013067104190508) (lf 12953575601) (lf 12953575601)) (node (lf 69825498701855) (lf 9372026973210245202010) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408153) (lf 7453151215494289850380) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 155659) (lf 3162407) (lf 7969876222341210996748) (lf 155659)) (node (lf 35736342732825) (lf 123154631229526) (lf 35736342732825) (lf 35736342732825)) (node (lf 6778691653) (lf 8264961099116549947444) (lf 6778691653) (lf 6778691653)) (node (lf 53332690018385) (lf 1103475376321282056) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1155211) (lf 3211615) (lf 7674638250666331865110) (lf 1155211)) (node (lf 11879637129) (lf 7084360455804573614104) (lf 11879637129) (lf 11879637129)) (node (lf 8043708269824413548682) (lf 9150620987438333214772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500755045) (lf 1103512761730449446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1543675923) (lf 83572212318232) (lf 7674728330355460833316) (lf 1543675923)) (node (lf 16174686383) (lf 8412490002516081475612) (lf 16174686383) (lf 16174686383)) (node (lf 123709085556881) (lf 123151745466426) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057660081) (lf 7969660047360073564168) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573015638421454868) (lf 1080962874132037643) (lf 999913473465630800) (lf 10330573015638421454868)) (node (lf 16711688345) (lf 8855464061865049227292) (lf 16711688345) (lf 16711688345)) (node (lf 8120901657) (lf 9371927886321861476428) (lf 8120901657) (lf 8120901657)) (node (lf 140204243271902) (lf 7453277314084833198088) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1335435) (lf 3408183) (lf 792714901499150356) (lf 1335435)) (node (lf 11208532131) (lf 1117015861950873696) (lf 11208532131) (lf 11208532131)) (node (lf 5839052867) (lf 1144013269854797876) (lf 5839052867) (lf 5839052867)) (node (lf 1859683) (lf 1103478675124649996) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 3506533) (lf 936831192845123606) (lf 112711552835717)) (node (lf 26941055131661) (lf 918817891968040984) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 864791189785149494) (lf 112713566560397) (lf 112713566560397)) (node (lf 130857723248810) (lf 134702925938750) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 29139004497941) (lf 1143997877296545816) (lf 8191291208715307974694) (lf 29139004497941)) (node (lf 12148170915) (lf 819740897981153308) (lf 12148170915) (lf 12148170915)) (node (lf 14698569875) (lf 1080990361923141690) (lf 14698569875) (lf 14698569875)) (node (lf 2023651) (lf 675614717875765256) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 1080963975187660854) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11658630516849915559964) (lf 9371756731943835041836) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 1558295504352788506) (lf 9371954912317672259668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 8781532959386884407304) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3342663) (lf 855765300040679444) (lf 4630814725)) (node (lf 11611185315) (lf 1117024657037197319) (lf 11611185315) (lf 11611185315)) (node (lf 5973352519) (lf 8486421107193269551156) (lf 5973352519) (lf 5973352519)) (node (lf 1603338648727339044) (lf 1103500665894404116) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1302673) (lf 3424627) (lf 891802890870751264) (lf 1302673)) (node (lf 1062946280693858444) (lf 8412634115505134338072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6376005711) (lf 8486529194683838267446) (lf 6376005711) (lf 6376005711)) (node (lf 69826572574799) (lf 1103500669920936016) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 117110136283269) (lf 1035913683047514123) (lf 882809987549134910) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 864776896133988380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9003002017000365523092) (lf 8043735284817523802176) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 891787497707929608) (lf 8523800679) (lf 8523800679))) (node (node (lf 15944730714125) (lf 136347495383051) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 7822284272944942678060) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853149) (lf 1117018059967332438) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 999873891047030792) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122439) (lf 3342673) (lf 999880488116797460) (lf 1122439)) (node (lf 30239724199971) (lf 9371648634557661675544) (lf 30239724199971) (lf 30239724199971)) (node (lf 12101532535098593296452) (lf 1116991671688151092) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 108203214782563847118798918) (lf 134704670638112) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473613) (lf 3473791) (lf 891820483057057824) (lf 3288473613)) (node (lf 11745452199) (lf 9150593950447406153752) (lf 11745452199) (lf 11745452199)) (node (lf 16040714439) (lf 1116998268757737530) (lf 16040714439) (lf 16040714439)) (node (lf 16040911023) (lf 7305541231908302716936) (lf 16040911023) (lf 16040911023))) (node (node (lf 6715326495144419672198) (lf 1116987274916986924) (lf 936856481612562500) (lf 6715326495144419672198)) (node (lf 1499317) (lf 8855392004271011168284) (lf 1499317) (lf 1499317)) (node (lf 48934106603545) (lf 9371954901322555981888) (lf 48934106603545) (lf 48934106603545)) (node (lf 206716307046488) (lf 7231871349203642138632) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 4228128799) (lf 1008918475777507404) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1008900880974135340) (lf 5033730115) (lf 5033730115)) (node (lf 105785658228184424395685918) (lf 9150666047623862812768) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3195163) (lf 666609717644263436) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 8191246158425383026700) (lf 548883)) (node (lf 53328528744465) (lf 126453166162006) (lf 53328528744465) (lf 53328528744465)) (node (lf 125908377182403) (lf 9150404814656219037748) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315920) (lf 1103490769484300296) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1155085) (lf 3342687) (lf 8191210135125922136086) (lf 1155085)) (node (lf 1351817) (lf 8264952076524132401176) (lf 1351817) (lf 1351817)) (node (lf 44535388872717) (lf 9372062981116543303732) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121032807) (lf 1103500667370799146) (lf 8121032807) (lf 8121032807))) (node (node (lf 5570224147) (lf 954846689523597323) (lf 936838889426518052) (lf 5570224147)) (node (lf 16174686381) (lf 6715425576528734748700) (lf 16174686381) (lf 16174686381)) (node (lf 1008921229322190992) (lf 139646433148986) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507124760752) (lf 5682272789415183171592) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 119307280507029) (lf 1116991672963498036) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576050203) (lf 6715425585324827770924) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930329) (lf 8855464088253328293964) (lf 136904298930329) (lf 136904298930329)) (node (lf 1148553160883421374) (lf 7305766411889671651336) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597603) (lf 3178813) (lf 936830091722489876) (lf 1597603)) (node (lf 11476983971) (lf 1080989263955099748) (lf 11476983971) (lf 11476983971)) (node (lf 6912925767) (lf 8043645206227906461748) (lf 6912925767) (lf 6912925767)) (node (lf 15504023779) (lf 1103500665357533196) (lf 15504023779) (lf 15504023779))) (node (node (lf 7527046280383705464964) (lf 3211631) (lf 891797393312579610) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 1026904284635545624) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 9150449851752004452406) (lf 121510062301325) (lf 121510062301325)) (node (lf 1974509) (lf 1103500669115629636) (lf 1974509) (lf 1974509))) (node (node (lf 83417800140907063963435012) (lf 810733704162213916) (lf 999890383721447462) (lf 83417800140907063963435012)) (node (lf 819754100241744018) (lf 864776894657544220) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1531272257522516036) (lf 1144046255204073530) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859763) (lf 6493947543058389352456) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 105562444922938) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 9371765739143089799212) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245066955) (lf 9150621005030519259220) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260681) (lf 8191246156226359771144) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3490121) (lf 7969876226739257507860) (lf 13221568645)) (node (lf 125905692565667) (lf 6346382606463792283672) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973270537) (lf 954862082821095476) (lf 5973270537) (lf 5973270537)) (node (lf 1099004218327990436) (lf 1103496267982045206) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433739) (lf 3408249) (lf 91266444738592) (lf 1433739)) (node (lf 4228259887) (lf 8412670144302153367576) (lf 4228259887) (lf 4228259887)) (node (lf 7449731147) (lf 9371981917422762115126) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 134704670769240) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230218758660702340) (lf 810742500255236140) (lf 936853183077679166) (lf 7822230218758660702340)) (node (lf 12282388631) (lf 8855301932278463594524) (lf 12282388631) (lf 12282388631)) (node (lf 48934106488855) (lf 9150539929242110165056) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 999873890375434248) (lf 7986798647) (lf 7986798647))) (node (node (lf 86322065875085) (lf 139647305891898) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 8412580083304722071596) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 14832804045) (lf 1144046255204073558) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 666609712812425228) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3473749) (lf 855766396733489174) (lf 1122313)) (node (lf 10847144907794593103878) (lf 7527046284777389129752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532535098593280008) (lf 9150566944242804670516) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 127008828350631) (lf 1103478676735262756) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 112159246352395) (lf 107759119400992) (lf 5435957257)) (node (lf 16040452263) (lf 9371972893730832941080) (lf 16040452263) (lf 16040452263)) (node (lf 7583965263) (lf 981896874993221690) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762097385646) (lf 8190984947447971807240) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 819742003734659206) (lf 864790088797028363) (lf 1071964470836527172) (lf 819742003734659206)) (node (lf 16711688375) (lf 1008892084881113116) (lf 16711688375) (lf 16711688375)) (node (lf 8120901719) (lf 9371972915721065496640) (lf 8120901719) (lf 8120901719)) (node (lf 2007261) (lf 7969741112153366380552) (lf 2007261) (lf 2007261))) (node (node (lf 6375596059) (lf 1080976069815566412) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 9150593961442522431532) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195679) (lf 9150621013826612281444) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326235) (lf 675616916899020812) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 972854492306014220) (lf 1138821)) (node (lf 87046201075363972919787536) (lf 139647037456470) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125908377182341) (lf 954862082686664756) (lf 125908377182341) (lf 125908377182341)) (node (lf 123710025212113) (lf 1103503963624030216) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 81000833945388945089052676) (lf 3473761) (lf 7969876227838769135638) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 9150395792063801491480) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 100061329965110) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8121098345) (lf 1103496269726875696) (lf 8121098345) (lf 8121098345))) (node (node (lf 14161191059) (lf 1026904286984699928) (lf 7674728331454972461094) (lf 14161191059)) (node (lf 12953460881) (lf 7822230220953321111580) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 1035951066443415610) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 6493929528659879837704) (lf 811091) (lf 811091))) (node (node (lf 10268876937) (lf 864791193073483830) (lf 10268876937) (lf 10268876937)) (node (lf 483373) (lf 7822230229749414133804) (lf 483373) (lf 483373)) (node (lf 136354006204568) (lf 1026937269984608340) (lf 136354006204568) (lf 136354006204568)) (node (lf 3260675) (lf 8191210127429340741640) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 7674584206371291693076) (lf 1409359877)) (node (lf 15235113123) (lf 1117018061242564708) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8855301945472603127860) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892579) (lf 1103472078591655956) (lf 1892579) (lf 1892579))) (node (node (lf 647185) (lf 3342703) (lf 7674728324857902694426) (lf 647185)) (node (lf 130303739125901) (lf 864774697110732824) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132676) (lf 9150539923744552026166) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 1103492972668338246) (lf 16175177957) (lf 16175177957))) (node (node (lf 117108525670547) (lf 864776899690758172) (lf 8191246178216592326704) (lf 117108525670547)) (node (lf 12148170917) (lf 981870486714007580) (lf 12148170917) (lf 12148170917)) (node (lf 119311307530437) (lf 8043699256020504772672) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007269) (lf 7453178234893030866952) (lf 2007269) (lf 2007269))) (node (node (lf 711654513434574986) (lf 119852807700491) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96111964126363120197550110) (lf 981879282807029804) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 999920078253867210) (lf 1026940568519524438) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7969903241739952013320) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074183301) (lf 3293515) (lf 8191246162823429537812) (lf 11074183301)) (node (lf 15369347237) (lf 7084252369413516525592) (lf 15369347237) (lf 15369347237)) (node (lf 5436383241) (lf 8855392017465150701620) (lf 5436383241) (lf 5436383241)) (node (lf 61029942616135) (lf 134700509429786) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 3506553) (lf 972874282441244704) (lf 1695879)) (node (lf 7449468971) (lf 9371900836136794882072) (lf 7449468971) (lf 7449468971)) (node (lf 14027448523) (lf 918839882200645690) (lf 14027448523) (lf 14027448523)) (node (lf 16175194319) (lf 5460866824533992112136) (lf 16175194319) (lf 16175194319))) (node (node (lf 30238247673875) (lf 864785695783780396) (lf 7969885260326791331908) (lf 30238247673875)) (node (lf 16577388711) (lf 8043699236229295472668) (lf 16577388711) (lf 16577388711)) (node (lf 103367511432038939215151174) (lf 1026926274868330560) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783975) (lf 7231862342004387381256) (lf 17114783975) (lf 17114783975))) (node (node (lf 86321998758028) (lf 1035933476472012864) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592289) (lf 9371810775139363586092) (lf 4362592289) (lf 4362592289)) (node (lf 53332690034775) (lf 9150593986731289870426) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227927) (lf 6493920523659648335884) (lf 3227927) (lf 3227927)))) (node (node (node (lf 10268778629) (lf 3408215) (lf 972859988789952534) (lf 10268778629)) (node (lf 15503581351) (lf 8264916047727113371672) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500821782538) (lf 8855446060660679245876) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 135805189808295) (lf 1103500666968145956) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9731940489) (lf 126452897726475) (lf 108858631045152) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 6641602571436743295004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395921) (lf 1144026463994478650) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856716849) (lf 666607513789169672) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 48929945346069) (lf 981883680853491723) (lf 8191327255104513048646) (lf 48929945346069)) (node (lf 1581237) (lf 8486484144393913319452) (lf 1581237) (lf 1581237)) (node (lf 66526963769429) (lf 9372026958916594040896) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826975096895) (lf 7010528434717234380808) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10671579287) (lf 1035944471588290644) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 9371981911925203976236) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 9150666050922397696102) (lf 140202699612319) (lf 140202699612319)) (node (lf 3211553) (lf 891789696731185164) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3195173) (lf 7453232280287582666764) (lf 286725)) (node (lf 14966841503) (lf 1144030862041055243) (lf 14966841503) (lf 14966841503)) (node (lf 6778560579) (lf 7527091336166825705524) (lf 6778560579) (lf 6778560579)) (node (lf 1144037465621381278) (lf 134699301470216) (lf 1144037465621381278) (lf 1144037465621381278))) (node (node (lf 221195) (lf 3440987) (lf 7674593214670058078230) (lf 221195)) (node (lf 1368229) (lf 9371720692151699734552) (lf 1368229) (lf 1368229)) (node (lf 13893198019) (lf 9150611980239078457396) (lf 13893198019) (lf 13893198019)) (node (lf 1108016365720617126) (lf 1103496269055787046) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14027202705) (lf 810731504870522904) (lf 7010555471708161441828) (lf 14027202705)) (node (lf 106114751783085) (lf 7822194192156302082076) (lf 106114751783085) (lf 106114751783085)) (node (lf 132505178595533) (lf 1080980466318344250) (lf 132505178595533) (lf 132505178595533)) (node (lf 1657386792259289136) (lf 7305577260705321746440) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 48930482233365) (lf 1035926879402246196) (lf 972888577166475338) (lf 48930482233365)) (node (lf 16711590041) (lf 9150593952646429409308) (lf 16711590041) (lf 16711590041)) (node (lf 8120967257) (lf 9150539935839179931724) (lf 8120967257) (lf 8120967257)) (node (lf 140204310388959) (lf 765686710423339016) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335431) (lf 3391797) (lf 7969669061156398088212) (lf 1335431)) (node (lf 2886000675) (lf 1035951068658057312) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 1035926877187293236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 123709958095056) (lf 134699569905676) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 112711552868493) (lf 3391845) (lf 8191246163922941165590) (lf 112711552868493)) (node (lf 783720904639398026) (lf 8264961083723387158552) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323595) (lf 1144014369366425654) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040681643) (lf 1103490773108179006) (lf 16040681643) (lf 16040681643))) (node (node (lf 14161240211) (lf 1080947482513244184) (lf 8191246172719034187814) (lf 14161240211)) (node (lf 3691421747) (lf 8855247889082935050268) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 1080989262411497530) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 7674521149379438624776) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1035927978913873974) (lf 1269787) (lf 1269787)) (node (lf 434221) (lf 8486313016404165951532) (lf 434221) (lf 434221)) (node (lf 1558297154224275530) (lf 8486511196778003169364) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3482023) (lf 7969876220142187741192) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 7674638249566820237332) (lf 4630618117)) (node (lf 10773348923200854310916) (lf 1117019159478976523) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973270597) (lf 8043699249423435006004) (lf 5973270597) (lf 5973270597)) (node (lf 1876069) (lf 1103489670777962516) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723245044590002182) (lf 3482023) (lf 8191246166121964421146) (lf 81605370723245044590002182)) (node (lf 1062946280693907620) (lf 9150449835259330035736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695823) (lf 9150566945342316298294) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 1103512763877933126) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 1026906483658555403) (lf 7305793463174249873470) (lf 99516339626117)) (node (lf 34638307680279) (lf 1144000075715264540) (lf 34638307680279) (lf 34638307680279)) (node (lf 9003002018649834406084) (lf 9150503900445091135552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147495) (lf 792708304429383688) (lf 8121147495) (lf 8121147495))) (node (node (lf 1286173) (lf 126453166161978) (lf 1286173) (lf 1286173)) (node (lf 140200686117023) (lf 1116987273641410604) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305051) (lf 1117015860944044118) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 936823496263729160) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3490125) (lf 936830093333495828) (lf 188423)) (node (lf 125906229502117) (lf 8486204919017992585240) (lf 125906229502117) (lf 125906229502117)) (node (lf 5973352457) (lf 1026919677798563892) (lf 5973352457) (lf 5973352457)) (node (lf 56631493189671) (lf 134703328296992) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 3359103) (lf 999903577189629984) (lf 1187857)) (node (lf 11879702695) (lf 8412724187497681911832) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 1026926274868150330) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735727) (lf 6493884492663606050824) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 84023517438318590189256710) (lf 1080958476085461003) (lf 909834883848290372) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 8265096193911231774748) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 8486511185782886891584) (lf 53332287348821) (lf 53332287348821)) (node (lf 1693419988264484952) (lf 6272640657369000624136) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1302559) (lf 1144019866924613639) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 9150539918246993887276) (lf 12953567408) (lf 12953567408)) (node (lf 69825364451415) (lf 9372063002007264231514) (lf 69825364451415) (lf 69825364451415)) (node (lf 3490073) (lf 7674512144379207122956) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 286731) (lf 3211559) (lf 882782499758440460) (lf 286731)) (node (lf 53328528777241) (lf 125353654517846) (lf 53328528777241) (lf 53328528777241)) (node (lf 6778560517) (lf 8412535051706494795828) (lf 6778560517) (lf 6778560517)) (node (lf 53332690018337) (lf 1103478674856214536) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1269899) (lf 3244383) (lf 7231979443291280621590) (lf 1269899)) (node (lf 1368201) (lf 7527082313574408159256) (lf 1368201) (lf 1368201)) (node (lf 1679437) (lf 9371981916323250487348) (lf 1679437) (lf 1679437)) (node (lf 7047274597) (lf 1103478677137915946) (lf 7047274597) (lf 7047274597))) (node (node (lf 1812111379) (lf 864774700399067160) (lf 7674737337554715590692) (lf 1812111379)) (node (lf 132504104607919) (lf 8486276978811053899804) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178579089) (lf 125351037157434) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124990160) (lf 8191020976244990836744) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10330573011789929414664) (lf 1080962875944468532) (lf 999917871512141912) (lf 10330573011789929414664)) (node (lf 2039961) (lf 9150611967044938924060) (lf 2039961) (lf 2039961)) (node (lf 136904298930389) (lf 8412724216084984234060) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243271870) (lf 7674638242969750470664) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597579) (lf 3424567) (lf 855765297221861396) (lf 1597579)) (node (lf 11476967587) (lf 1035953267681312868) (lf 11476967587) (lf 11476967587)) (node (lf 6912794691) (lf 7527136372163099492404) (lf 6912794691) (lf 6912794691)) (node (lf 6913040483) (lf 1103489670241091596) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 3359079) (lf 8191327228716233981974) (lf 112711552966797)) (node (lf 24741897609229) (lf 954846689523875864) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 8265006136212335362102) (lf 121510062301381) (lf 121510062301381)) (node (lf 130857723052202) (lf 1103490773510832196) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 46731190542357) (lf 774704907143184412) (lf 936839988938145830) (lf 46731190542357)) (node (lf 12148170899) (lf 7084369465202851627036) (lf 12148170899) (lf 12148170899)) (node (lf 981901281160872082) (lf 1117019159478976570) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2023635) (lf 693629111553441800) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 1116992772475125814) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 819749694074175532) (lf 1564735) (lf 1564735)) (node (lf 12765570287405265141786) (lf 8486529211176512684116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178761) (lf 7453376393276635529224) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3375433) (lf 8781505944386189901844) (lf 9463472261)) (node (lf 12148056227) (lf 1117024658043895920) (lf 12148056227) (lf 12148056227)) (node (lf 7047094343) (lf 8855355988668131672116) (lf 7047094343) (lf 7047094343)) (node (lf 1603338648727093284) (lf 134700107366420) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 1433745) (lf 3506547) (lf 90166933094432) (lf 1433745)) (node (lf 1433647) (lf 9150503878454858579992) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 8855464076158700388406) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574767) (lf 134704133898320) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6641530511650192507012) (lf 1080949681804935196) (lf 891817186803892286) (lf 6641530511650192507012)) (node (lf 11437512780695877238806) (lf 8043645193033766928412) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9003002018649834291348) (lf 8265096213702441074752) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 909801896485847048) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 136348770959418) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656622) (lf 864785692227010604) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305045) (lf 1144039658134208598) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 1071931485487693832) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1237127) (lf 3375445) (lf 7010456384819777716246) (lf 1237127)) (node (lf 56628540137507) (lf 6641602569237720039448) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101460473105837752328) (lf 1144013269855027252) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 108203214782563847118798886) (lf 134705073340448) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5435957261) (lf 3506559) (lf 936856480001851424) (lf 5435957261)) (node (lf 12819226795) (lf 9371954879332323426328) (lf 12819226795) (lf 12819226795)) (node (lf 16040845519) (lf 1144019866924613690) (lf 16040845519) (lf 16040845519)) (node (lf 17114718415) (lf 7453115184498247565320) (lf 17114718415) (lf 17114718415))) (node (node (lf 711652314142883974) (lf 819754091852234763) (lf 8191327254005001420868) (lf 711652314142883974)) (node (lf 12282405017) (lf 9150539909450900865052) (lf 12282405017) (lf 12282405017)) (node (lf 6510288983) (lf 8486529200181396406336) (lf 6510288983) (lf 6510288983)) (node (lf 16712130777) (lf 7305658325498614562824) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375612447) (lf 1026932874287022156) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1080958476085805100) (lf 5033746499) (lf 5033746499)) (node (lf 105785658223678075989245982) (lf 9372026976508780085344) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244315) (lf 8781316788803793485836) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 891789699013197836) (lf 548899)) (node (lf 53330676293657) (lf 131950455947350) (lf 53330676293657) (lf 53330676293657)) (node (lf 125908377247941) (lf 9371765743541136310324) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457315872) (lf 1103492968507588616) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 24740957921293) (lf 3375457) (lf 855766399552307222) (lf 24740957921293)) (node (lf 1450121) (lf 8412526029114077249560) (lf 1450121) (lf 1450121)) (node (lf 1495239061920104516) (lf 864791188308705334) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66528037642341) (lf 134701583761450) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 83571944112152) (lf 972867686445547556) (lf 10134659219)) (node (lf 106114751766673) (lf 810733698726395932) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360118928) (lf 1026940568519524410) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132506990543024) (lf 675614713043927048) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10268893321) (lf 1144013269854748679) (lf 10268893321) (lf 10268893321)) (node (lf 11584834533905444192282) (lf 810742494819418156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 136354476007636) (lf 9150611993433217990732) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162371) (lf 7453340364479616499720) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 972858889278324756) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 1080989262411497483) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821735768159698950) (lf 8265006135112823734324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876195) (lf 1103503963892465676) (lf 1876195) (lf 1876195))) (node (node (lf 7527046286980976582794) (lf 3260783) (lf 7674701303260138422298) (lf 7527046286980976582794)) (node (lf 97318390292621) (lf 1116976278525132824) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 9371810780636921724982) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941733) (lf 1103503967650562116) (lf 1941733) (lf 1941733))) (node (node (lf 83418980732527781374738436) (lf 85765799510023) (lf 891806191687614506) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 918820090991296540) (lf 1482805) (lf 1482805)) (node (lf 1531272257522515988) (lf 1144050653250650170) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1728691) (lf 7010456377123196321800) (lf 1728691) (lf 1728691))) (node (node (lf 120407194837147) (lf 112155286781963) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 864785690750566444) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245066907) (lf 9150666041026793046100) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293449) (lf 891787499989942280) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 882786897804951572) (lf 10000375941)) (node (lf 125906229436579) (lf 6641530511643681980440) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047012361) (lf 8265096207105371308084) (lf 7047012361) (lf 7047012361)) (node (lf 9003074083391570215076) (lf 1103500666028621846) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1695883) (lf 3424633) (lf 93465468026912) (lf 1695883)) (node (lf 7449485359) (lf 8486457120597125791768) (lf 7449485359) (lf 7449485359)) (node (lf 6375989319) (lf 9150666024534118629430) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538181550126) (lf 1103512765085892696) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7822230220957683957892) (lf 819749699509993516) (lf 8191327250706466537534) (lf 7822230220957683957892)) (node (lf 12819292327) (lf 9150449837458353291292) (lf 12819292327) (lf 12819292327)) (node (lf 52232641372183) (lf 9371900858127027437632) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986667575) (lf 74773770272776) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506572230805) (lf 105562176667712) (lf 121506572230805) (lf 121506572230805)) (node (lf 1144019320927797406) (lf 8486367059599694495788) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14832803997) (lf 1144050653250650198) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 6051198665889813790732) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1677795333) (lf 3490133) (lf 882787994900365334) (lf 1677795333)) (node (lf 10847144912193109417990) (lf 7822194189957278826520) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1663051) (lf 9371927873127721943092) (lf 1663051) (lf 1663051)) (node (lf 135805726941383) (lf 1103489671851704356) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288604689) (lf 116557292929035) (lf 936857579513495584) (lf 3288604689)) (node (lf 16040583343) (lf 8855473066865280729112) (lf 16040583343) (lf 16040583343)) (node (lf 6510223437) (lf 1008918473160097850) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 630578721601978376) (lf 1974385) (lf 1974385))) (node (node (lf 1253401) (lf 918833285130780683) (lf 7969930297422576746566) (lf 1253401)) (node (lf 1499289) (lf 1116978477548617756) (lf 1499289) (lf 1499289)) (node (lf 5973401625) (lf 9150620994035402981440) (lf 5973401625) (lf 5973401625)) (node (lf 1941725) (lf 8191102041038283653128) (lf 1941725) (lf 1941725))) (node (node (lf 4228112407) (lf 116557292945492) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 9150611975841031946284) (lf 15235326147) (lf 15235326147)) (node (lf 140202833862863) (lf 9371981942711529554020) (lf 140202833862863) (lf 140202833862863)) (node (lf 3391773) (lf 7305604284502109274124) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 999876090070286348) (lf 1204357)) (node (lf 87046201075363972785569808) (lf 139647305891926) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1026937276964839618) (lf 98961818337332) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 123710025179345) (lf 134699302060040) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000834017446539126980612) (lf 3490145) (lf 8191237156723686408214) (lf 81000834017446539126980612)) (node (lf 10994466657705893576714) (lf 9371756720948718764056) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1495237412451287052) (lf 1008906378532044854) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040960203) (lf 1103500667773452336) (lf 16040960203) (lf 16040960203))) (node (node (lf 10403111059) (lf 1026904287253135384) (lf 7969876236634862157862) (lf 10403111059)) (node (lf 16174817457) (lf 810733700605444124) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 1080987063388209210) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 7010438362724686807048) (lf 811059) (lf 811059))) (node (node (lf 119307280490633) (lf 100064618528822) (lf 119307280490633) (lf 119307280490633)) (node (lf 483357) (lf 810742496698466348) (lf 483357) (lf 483357)) (node (lf 136354476007576) (lf 1117009263874195540) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293443) (lf 855758702970912776) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 7010510426915794632724) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 1080990363466727526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457193447558) (lf 9150449850652492824628) (lf 126457193447558) (lf 126457193447558)) (node (lf 15504007363) (lf 1103473178103300116) (lf 15504007363) (lf 15504007363))) (node (node (lf 253963) (lf 3375473) (lf 7969876230037792391194) (lf 253963)) (node (lf 97318390243469) (lf 8265006119719660945432) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 9371900852629469298742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177933) (lf 1103496271203270726) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283283) (lf 85770967367708) (lf 891809490222497840) (lf 117110136283283)) (node (lf 12148170901) (lf 1008892084880883740) (lf 12148170901) (lf 12148170901)) (node (lf 121510599237829) (lf 8265060184905422045248) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007253) (lf 7674539163777948139528) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 123154631229498) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251527134608856825886) (lf 1008900880973905964) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 999920078253867162) (lf 1080983764853276758) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 8191264170624869285896) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 891794097059708948) (lf 13221666949)) (node (lf 12148056197) (lf 7822122132363240767512) (lf 12148056197) (lf 12148056197)) (node (lf 7047159877) (lf 9150539922645040398388) (lf 7047159877) (lf 7047159877)) (node (lf 61029942616103) (lf 1103489671180615706) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 3539321) (lf 96764002959392) (lf 1433759)) (node (lf 4228243495) (lf 1008889885857857560) (lf 4228243495) (lf 4228243495)) (node (lf 14027448519) (lf 954868679756480570) (lf 14027448519) (lf 14027448519)) (node (lf 16175194287) (lf 5534653800828964536328) (lf 16175194287) (lf 16175194287))) (node (node (lf 30238650343447) (lf 94567328825388) (lf 8191246189211708604484) (lf 30238650343447)) (node (lf 16577388695) (lf 8412634117704157593628) (lf 16577388695) (lf 16577388695)) (node (lf 103367511432038939215151126) (lf 1116998268757917760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783927) (lf 7305649318299359805448) (lf 17114783927) (lf 17114783927))) (node (node (lf 120956816408724) (lf 1035933474257109003) (lf 120956816408724) (lf 120956816408724)) (node (lf 35738356162593) (lf 9371864818334892130348) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825498701915) (lf 9150612001129799385178) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 7010429357724455305228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10268844169) (lf 3424599) (lf 999881586956828694) (lf 10268844169)) (node (lf 15503646887) (lf 8412490000317058220056) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 9150593965840568942644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720846534) (lf 1103503965503078436) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456909) (lf 131950455947275) (lf 114356189265952) (lf 11879456909)) (node (lf 11216124835161333678124) (lf 6715389547731715719196) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7584096337) (lf 116554004594746) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 6124985639985762959368) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619768329) (lf 1008905281637974068) (lf 972886378143219782) (lf 18143619768329)) (node (lf 12953493657) (lf 9150566931048665137180) (lf 12953493657) (lf 12953493657)) (node (lf 53332287332377) (lf 9372062987713613070400) (lf 53332287332377) (lf 53332287332377)) (node (lf 69826438225983) (lf 7231889363602151653384) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12819095707) (lf 1035944469373550603) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 9150666019036560490540) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479630) (lf 9372063008604333998182) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3244321) (lf 999876089398689804) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p34463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x70e04781c2887f01cc21f444180e611020c9c19324f14bbe3ad8770a3b30fe48ec519980e24662976c2f724f5206640c829ea5d71b0c3bc52e783264b9a949d29300f506b6043810f039206b2974c643006d4b9e08b817180de05c2933c0f324cd4b9635a871682e701bc0b9524b85aa03dc1ef82fc9037492c40d51a5809e01b48d2443d804a00cc21e444380e6110a3bec77d0ed54b8e35d82c8a5c31b6c3c9483b912620ea42fc83d10bd4b7e3dc87eb91c21faa40ac08501da0acc022809a8f3f00643cf8814a5bb04340bc8164a5b700cc21352778066007c2125227a4ee0a828dec0552379031e06386fd244d09d60348274a5b30e7459a408180da020296bc69323e91f263e480c6a5ab01a41a49244a5a7041c26f80e4a5a3041c967c4e101c9497692e809ea59b2cb41da8b34a5970c2c07252c9861a03923eac8b90fa94b1e044926ca58b1fb44225287a50e0872961c3ef08fd491692280c6a45b0b6491652c1820e4af295fc84510b3238c42c52bd81220b94072431b86360392923c0c7248e059a95dc07105ce0392958c1f3010e4ac295cc24507420bf295bc4e10c114ad61a4923aa56713bc30452b182224abe1a4926ca55b0d141eb52ab8076027a954c50f01c91f363e680c6a54f01940bf8166a51305fc94447c38f86031a913d22706054a9618f83e6a45f48bc13a52a180ca4a82951c7b310454a8601f807aa53f05fc07882d324754a760329224a5370f7c181523b80ca4944449881504e6004c003923aa4a301943db87e124a149169228276a5331f743f7523f8032031c91f8798903b224c40e529780de08140b75295845e0b2293cc11724f1213641e884ca4bb497406347c58f8a031a920c395018e49040d65293a4e20862948c7b30f790a761ca829ca51f148c2ee85a8a51b17746f5528b81120a72419c8e510654a2603280f103d608640b292878fba1ffa3d1c7a310d91e7e449879ea44714842c292228f531ea443b52858a36185a941c7450ed12216472888491af236446b47cb8f96031a8f0c881114223ba438c8e510e1206640c91e105f94a062858712a4ff1d3c2f08784a4fb07fc1eb51ad8d1a46b2473c8e911ce48623e8c7d111c61ec293dc4e301c9496607e9258a4f301bc101835902d949de063923f103549d610380e4a4e7089c33482789023234440852718ffe1ece46887b2a4cf01a4933526f82fe0862936c067018e491c0b5526b81c20f5a934c81b24960c02933c03d00f51eee47187baa45348a418052658c9a48d639192351149495e0448069044e495c14f880f24c7238c40d5245a48a2042930c06924ad497e0f481cb018e027492ec7c311c21ee292dc0ed05660c0292cc08d009e02c2587cb0f164a090c5c547a3818e1e8c3e647c78f8e031a423c8d1108d495e1138274a4ab0fbc2ab8436a4a70394015816ea4a301ec0028164a49f026c17e924d8f76492e4718820a493024c26e80e4904b209406347dd91a21f72923c7dd248b23443e348258f9208cc0b247a18f4220923ecc8e10fb1489603d80c7244a1eba3f8c8b90fe1490e0f88164901b238440647ed91c61fb2920c7ed247f238c3e2523d81ee086406392250ff5070604781c08fbf1f7c45c8812a477059403d92398fb223843d7523791c61f4291ac8e9119548ce07b922aa4631e8440a522f902a031c3d087caa45b089c139522b85fa48a60639227903e489647087c2a3e30334476c0cf07ad231647687030f4f1e9c46251a581fa02020e2c08f03890f463a291a4879f0f4406f83ce90631b843c747ab8b0e13fc34e91f084731eac4184237846e08e439c52238a6e488643b876b0f531ea446e47ad8f5a239a90fc20f0c2d487605284c4a4371d1c34a8766a4331d143c2482791ca209a3d6c7ad11a61daa90bc753086a157290acbd507322f023b8c73b0ee1484e3a2876aa42321cc29b520f8ea21e12415c8e91055483630a887111ca2262905c14303bd48262e58778a40f15bc21a9180a40b05841a648cd919a1c8a439c8d910e5220e3ac878e8fcf1ea43f3482f91d2220a3d2c7a5105e0d32901c55d10de21ee474887aa4030f9c191830f01c947fe3ab857323fb05842af51fb8e4e46c28fcc2ef054d47de35c85cb090a12f28fac7810e0247ce47388e9117d47c63b391ef8c2a146e46b88d91135144e28980d10a3547b62b491eb8a3e14d28f4c01f006610828e4c3f92391479e8f38fc3089e3eca8f3d1dd1f8e114c7d851e58602478e40691e191c2207a8efc0cd01a218028eec465089a3eda21dc0730875476e424823391721f7a118c23104661ce28ecc07309ca10ea8ebc4ef01c947562e884c0a3a7132428151d18ba213128e7c6c70ef147362708518a3970bac37a51c98126139424651c78c3a1de28e2c74104c219628ddc09307e646ea8e1c4df0c0701cc1f8843c8bff180c07085fea383137c28c51bf80da137c21e51bd80da041404051bb8946137424651b989be10ea8dbc74b0b161daa8dac6c723671ca48d8c5d90ef146be11a82a6a35b1da432691ab91aa229e47288a6a35317443bc51a78cf646628d2c76923471e0c46991a191d2239a8cfc74b0ed546768ce8399074a2d0a8cecb55073e33aa8cdc5270a5200da8ccc23505da0a0a8cbc5dd0a46169a8c9c56f09ee464a8cac4f909fe36428c9c43508d9) (ReplayFast.packedGroup 6 0x484444353c782564f1a9e7c741279b1aec3bc53c78afa0c6c5258745278e13c4438853b08064f348fb89f2a79b100c27d8411148228c435e9346a7970bbc1e953c98bc2284a9e3c8d50ed54f1639e92eaa787226444d887111ae14dc38d876aa783085c30c53bf8c7618e401b53bd8afa14dc09581e4a77714942de539d8e5e16f218dd39d14524e5c2e993a486130c2418d45ad8b5a28829dcc50b0c4d4ede37386e501ca4ed62888626a7671b9c07253b182960d0a9d7c1430a914eb624285bca757248c0a28988a753021c04585c70b9e4e9e510938713fd4e7e04580850b964e7c4f953a5929a0e7c4e2539da73a4e5e9cb93a38ef21d049d0c989073627129cec087011602149ce894d0bae17342ec89ff144227cc9c3888910ca4e7e27b849ca73b4e741d289dea73b27149cb8087011602141ce839f12ca25342eb85cd0bb227fc51089f3270e22244329399093a290427886db27370c64389539394821b049c95399811602149c753978d764e4a9cac6c7272725949c8c39d13894e3e27d849ca71b4a3c443938b91ae1daa9c4c4e10a2203929c3c5210b5949f6177927ca70b01a4425884724624e0e3e3800f04e94e0604681e0a173172c2e1507180b602ca837d06f03e24e02837d07120de07e485c507183ee07cc0fd9070a70307d40f99094a3b7019c2ab88cf23b605aa9bfc1cf01354df631e86aa877b0b541ef87cb10760ef29bdc5d303c94de62e385d1037e007c0595377809e02ca9bac6c709854dce09281bca6e30f7c0f69292a6df07dc1a48164a6531adc994536d837a070409385bc853f0aac112829ea6d71e7c13a535782e24d5c8dc53698d8e4d9e3108778a6cb1c2c28c52e98c8a4ba29b1c5a30c0119c633886770e714d8632d8440a6bf17549aec73f0ef14d6e2eb8778a6b31d7c3c6535786aa0d7c1fec3fd07f61ce2920c08905b64902913c08905b60e549135355a53610829a9c37707994d46372878ca69f0fc48dc534d8d721ac29a5c6ef0f194d261f283cca68f18dc32853458d6a4d0e36d86aea6831c343bc533f81d200ec03d533d840e0f3299dc6bf0ef14ce636082caa66f0ba410392d0a3af081c8eb53358dea4cce31e86b0a6631b7407252ed840601bc976532f806610ea3fec21b013a1eec3fe531d89de4c72996c4eb0885475e17b91d6a65713ac22053298c6e1ac2993c7d30f794c9631e8684a6471ad43585271a4e2086a990c3f1263f13ac21d531d8f164c42953c7d30fba4a9a80cc49501394046808866120314c6e21286c323a94c661f8843aa62f00d421153158e761de28f2c2d30cbe1bec8f28274a627155c0b5531185ee1bd2987c03104d54a660b39299035d4bee97d83cca61b1ac431b864504d54c2e3bd83cea6131e2c1eb530786b24c16101817285870b0c3bc53038baa1de2980c4ed0c054bfe3a0873b0721014e0298080a5fb1e2c1e952fb85ee1e3297cc4df08854bde08b816ca5eb13b407252698d760b1a14fc2d124d20a7a979c6b90ef14bc63c582f707a922064408722a5bb04440f487bd0f7e1f74400816504320d141ec83cca5a71ecc03d52c3820212cc05a52b187e2109240cc2ad05a20224927800710314aae04482ab044a2062953c1370ad2059a94fd23900f54a6e1fb83f50e7149ce44f8614a4bf055492ec5d703c1495e07680450566493a921c17f248549561cd813490330b4440c524f810a493a922c08524b948be034922ea3bb01a492248e981d6497a472c05101010a76044829c91c70b5494d48e181164b0a46cc2df256123460359272919f134c92a48cd83d64b72465c07325a5231e0f592a6917b07ac94f48bb810a4aaa45cc2d924ad22ce23391dc80f7019403d427380d209ca04fc085013d0a7e044829e835f021c0d741b3810e06ca04dc085013511ee045847a886f01ac21b41b1810e06c213cc06904f109de034827682d7019c0b5416780ce059a0b4c06702d10596033816488f3022c23c447d811611f204ec085013922c627d849685430224150447f811611fa454c8d9119921fe46c887e91432364454486191ca21823fbc8e50fed1e6e468879a9013234440447d391a21f4a3e1c8e10f851e5e470879690af2384459484391c2215a420c843108120a642188288ff3210c3fc47e990861fa244fc8a1113d222e450888a910322844404877914221da433c8a110cd21564508854915f231c4584865918e2192429c8c710a522ae46388aa906b23a441a489591d222ba41ec83d1179224e41e889490db20f44364891912622ea405c89310151e7645c879c906f22e44484801917220023ccc8e30f31201e47188068e47233c391483591961c8a1d6c83507591e7641b83ac80331e7400c479b8f3600623ccc79900311e5e3cb8018a52703c40329292a4f301940f480f3030a00f40e49292a45b01a491652438222019c921520b8bae482a0d6c1e9035947e604891f8a37301cc8dc51c1820a4702246c093091902d604680b48ca71cf432943438e820d0a8d3c071234d0a0e0388282854f024415351af812246ba2a4c73f0a9105b6037816c82eb01bc0ba40b3811a02ca058c08d016102de04680b682df01bc0b746518e7a194232cc73d0cb1195639e86548caf1cf432b454f8e7e153a2a5c73f0a95151e39f85468a9b1cfc2a641bf811e06fa0dec08f0379)) (q (ReplayFast.packedGroup 6 0x4b4c3de5391a522026a932c09105de0392923c6b90d59484608681111fa5292e09281c4948f1e643d84a4180ce491a518c225055e4a2a40dc2d105fa206c9454a2983fa047c0ba449989ca1262510c1ff05de0f32509c5d927a927fe28b862693e7174c9e649df9246178443791a10f0127161d08c2c935330b41d38bc893132ce41d28cde92cb18bc32649238a3e159c29b488b8c5e4992439c5e124fe16be30b8429913e23ba1c0c87311d50dd62e986248637173c3bc4159823206f20a9c159003e054a0a0d3a5085216bc5108141148e0c6c52580870116222c4ef83811452177c2d5888710fe25944ff85931426248c29191ff06ea26a24b2c31b1496177c2b2808b010e16ac44288990c2a221c43f88730a4214d450985650636259452543818282291c2d78a211116277c2b285950b1e248c4ff921102620e02445c141148e0c6c525808701162624514858f142627fc3a785e7270e222c4778785076627124c4c31b149615940a08a47010e022c2ef85ab110e2214439887f1132185c30a82171246164c4ff8a130a4247b44b2c74f088a15724a6c5250a8d16be2e693968b5b1ad43bc449987f2110a214c31b1496021c0458085131228a4214849913fe17542e489f30b5e2882214c5ad0282291c21489ff129a0e2c4ef4429931228a49c8896508520504523873b0af61de436386c50d8227cc2898a311482102c27c916893130504523939512ca0e8c1d389df07030e044c453a38d8a1de29cad3950282291c9cfc73b27994e562e7849913fd10a6214939513fe16b42a2939112ca1b1c9d1539588524e444b286c709324e8a3fbc6bd0e2d10a62d684290a8a0504523873b0fee4f344b247f787560e9c3fb494d874a0e843fbc94d02962622214c9f30806022c04287f713fd107e20f802308514e4e2568428a3ef040405a48a380b612b4444c3f3084116b62d689ff09320504523873b0ef216b44ff808b010a4e544f984090fef228c24f4499893228a49d485d1110e27cc439840911111266043808b010a1fdc9c38a210b9627cc27b84090932228e4318873111347b450947f78116021444488650fee28842e589f309ee102424c47f7910e21cc2bd87770282291c29085350806103451886510e5a1dc22d6c31b1496021c045808503a628842d685d50b9e27cc51485af89ee16ac4448865093916b60e98a210636292c2a4851d0b5a284c443888b0e9e179c43f88ef0b5e157c3c28141148e1fdc491816106f226a23fbc141148e0c6c525837b071a1fdc4d445af8636292c3a78141148e15dc491837b13520e344ef83b50f09074e2e485250a9105060a088d503a505060a086b5110a021c04585af14524ea43bc873f27a64e9a2d7c1410d6a4e8c44288610636292c043808b0b5d050644288610636292c043808b02824ea451485afa73e4f420a0d3931462290434b888510c2229c0a0831b14961d1404580850b5e28a445189ff0b5a15342a484030aca22c4325876713e618b446d86b90f4e13fc38086c90d5612b4251901a91474e4c5188697110a21840a0831b14961d14043808b0afa4e1c9cc876714424e444f988dd090a259444f93db080647dc9ea84f1129a185430c85db03a2228c2de53db90e2229c325871d0a6916be9c98a31148221840a0808b010a16bc4f993db13fe4f76208849ea7b72214430808b010a16b42a6840309f2126a2d7d3931462290434b8885114e050418d8a4b010e022c35c93db13fe16b42a684030c96284c316871d0b5e288424286b10d5616f417885f10de916be2f385aea7b74e4c518840d142615ac28f88710a694f66292854ca7271adc0e988d5110a4e4c51493a9278f1cf43bc539383a62354442886102824f1c4ff939327b210244f953d98116074c46a8885010e050443093c713fe4e1c51085cb272225949d293d5815e07929c9c08b03a623544428087028221849e389ff270e288435b857d11a64684438831b149614d428e93d513e6172c3a28637090a16f49c986aaa7ab074c46a88610116021424f53c78636292c043808b010a16b42d58a210b921534201841713e613dc24c53a1863e1c429c9c6c90bb61e020e9c31b14961d143b58575142505069d293a103a62884095814b028227fc49185852421074e0e993c72725074e0e98a2927a727142e3839b13124f263a08778a78f4f1c433808b010a1ae435b86bb13e628c44b2849f07560e9c208894d1312052c4ff53c78636292c3a288dd0d6e28c434b8768a75718dc35547f7876a277a0e9c1d313fe15f409593c302561fdc0e989ff0afa228c9088a210116021430a85db27562354430849d13e64eb62e593aca7570c6c52581d313fe15f490948a38636292c28e853714261fe643885e10a37226430a41d383a64f544a6820f2755074e3fb812b0636292c3a28087010a1fe40e9894d0286248c2c586190a361daa3fcc7f911464f1c30c47f78fee4f1e2b88a128fef4f1c4ff831b14961d149e4876711aa237444f87f727a64f623fbd3c713fe1fdc0958087010a18440e993d9929a4f560a593a0a7930c6c52593c927a94f5e31d8036a7ab13c418d8a4b0e8a1dac46991a10f021b2437c8a410d6a1c3a9e9d21f27570ea49d553d1944216ae2ef85aa8b5b021c045851d0a4a16b29e3c12b0afa48449e38a20a423021c04593870a42) (ReplayFast.packedGroup 6 0x113c7e65101826214ea857c07300da3f24228917ca14b01cc0378451214a05fc87c5089923613fc493499f8af615a450547d18fa2267c9394a1d875e0da24f1c9e30aee162450549e3923615bc48b499f81ba03644f147d187161f440388a1d226201bc857899f13b2036c06c838f220205fc1bc890b0692455c1ea907f8eb21dc250ec7d1133e28744ec806f00e611548534a1d933e1f444ec8183071e15bc48d49d980e601bc0368fc91e5615547da499f8fa2036c06c806d1416528c8448a1d1f9241fc4eb9119122e0dec1ea89d9133d446603682171ea941fe037806d1e560e3448b81811ea928761c5806f2946287450580db01b2275c88c907f122e0dec1ea899f076a425283fc06f042e41fa88cc7d113ae282c1c78917042e060c880508980de287406d80d900e201b48988f772112060c48b838d06f6275c1ea899f076a4462a51c75924e71f443b849e38eb2181a3e8c7d124e6278aa50c2790fbe05aa4a5d1b11295527e79381791e1549ce06e80d90c0d42ce06e80cb0a2a524490449e3920e49cc036873b21663f144f1949da92244162a08778a16742cc039817f220a115c87d549b8a2a4c0ca48c0dd0196146435f8514a4e7241c0bb8598a16701cc03790b308ae429a4f1c06f00da3cac7aa81791e1d2766037806d1e560d247ce49a7870a0552483c38f120d26763c2890fa4e623ba483c3850716241a3e8c38f070a0e2c483890f0fa20de41c58987133a085c3ac80dd019601cc037806d141605847938f230a3210d4a4a8a26933b0e2c1bc890f130e1f444ce89dd00e601bc03689d702c252424cec75907160de44878987290a52544ec89e301ba032c03789d70a32058434c90ac930f268c10b899c921f1f44065875906f20374039807100da3d147ab8f511e9a198448789a7292a1462487c75907161f440368f5500e63d347ab80711e8a19840378f17070a0d247a4878b0d0e261a3e8c38f0fa21662483c90f0742241aa4cc17f030a40924c3c9dd0742261a3e8c38f01961d641c583790e7603743e885190a2a1afc98154979416085c4eb549580e601c437086868fa31f44039807100de4634897917b215a43fc0bf890b290e0d24343878b22a91f46298807300de115c23190a321ee456c078817f0a86246c487890b122e41641098163007a04dc3e8807aa92752142125491886a3c8aa47c4af0ef15236490948ba90a2472a44c5cd0ef1521e4908435122d52160398071290718d43425481a882146a440c7531102485aa3fc51f242e185443d8896a8fb04c4491547b8d4e1aa433f547985a648baa36c7330e6e08fa96fc19902dd406607781f5039a169480c92df28d951de111947585c209d2a39c4ed088551c6375946f8c7a19faa36c10f039a06baa35c75f0f1d16de2db81c4a8d316940d9546783e204440b5546580ce07e43e5546388021ce2a30c5b92391517e16c8278a8bb017c211545b83aa056294cc1f1022207240bc9298a8b31d048e754578a1a189aa2ac1e126f604640e25453a8a65154532813116d15156096813315a9514e54b8b23025e3162929c06f24a5514646a88a70c95513e370944d8eba1e32a25c527084551262e98626a88f1d7c1e18790a88b102c34d864aa8871d143b354418af61a64a1fc40d27b550f60f081df00ae02d2a1dc48509852226329865100c22222a1cc32f027e0d0aa1bc5df0b4d50d636380af05914b6e00f92daa86716440e953338126024499948c39142230aa18c08d01221b1413382caa85f02340488311285b0964162531b90f6157a25fc093011a00bc00e931b097d287e097941890631d744184951932a04cc4a84a0d89f21c02504ca09141a177c50f542b8126023c2e685c0a85346843c153438d6a4d0aa13c723284321dc29a54158d7a1de2a01c5d909814ff62e3942092bf05844af4829a84e20a49fe837d073625529fec311011a024497149bf8d3a1da249dc25d058920a6a13895b0716500c4cd8829137e24ea8dbc08d01220c64a0849bf86fa4ff2414d407282a26fc120942902560d044b98327067620a446f91b707122432a14c08d011e0772a13c39d06fa0e9c4b9542589aa508e36a88910f95441e1db83d0a0130abc1559008a007400c1569106a843024c04785f30b81507e3a59222a83b15fca0dc5210a6d505e049808f0b92505a902c7572409506628f856d0a6d500ea0189ce92db0e744b6525f811a00ac00e808f24be0772a01c37d2805505e29285c2a82b0234048808f0596504e3bb81e0a8231b04164540f8eee5036048808d28194d0e04980912685503618882c8a817096416547a58e96502a1a6c7a511d508e611c834ca8170d343b582398472237aa04c5190981501e046808f0ba60782a02c39913c9500e1cd8994a80300ac0698174a7ff1b6c38953fd875225ca9fdd23902c94fe602d80b4847708ec11e8738a57f13441f78437257e11fa9fbc06904461e5a9fac4d507de19a421b53f3822229029f8c08b09a61f0a9f7c2df03f61f1a9f6c0ed01ee3b8a9f5c60f0c263f129f4c22304894f9e0ff81bca7cb1d343c153e38ba212ac3bc53e189da110215ac2e5056a4f7e11782a691cf239c46953d58d2e193c8d58768a7a7466414c53d18e961d9a4f7c409081a27ba381c70327531e9c46d53a78dfa0a7a9d2c05d02a94e5e33d8282a72b))) (q (q (ReplayFast.packedGroup 6 0x16042cb905c944b04543e88a2d144a27e42c085970fa228b4039917f224e1a545134a25822a08ac3e88a2d202a01cc4bfc543082e289434d917f028b04543e88a2d0456163448d8143028a250c1d4897ea02b0374065807300da00a400d85150842150c83690150faa3ec2836c0dd01961454014801b0842150c039806d20bb1f547d9501580e601b445947d58faa119c90447d5a2ee11ac8bd422b80e601b41158f070faa4164789c46920bd3c2646a88710a751f56115811500da01cc783905d01ba0364065905f08d6416c30f87d1145a146434a90b5144d08ae06e80cb04561144225845708aa4054835906720ae41b430f90fa8d0f072c29e422b80da3c3c343822b0fa2278c2cf8f0c845701b40378ef91dfa3c243ea8f0c845308ac11488349e1306042aa89169dff3c342268f0a8d0f01b477e806d1e1e01bc0d286870fab187c3ea468780da3c3c08a80dd01b21f4447d8a0b0c0e18042cb84350a4a1724513854d0d0e1f564838f0a8d0f1dec037806d1df207ac0388eff01ba032c03185190a2a1bdc37084a309663c4c7848edd05c203aca12411581ba0364065806d0c16140434387d10faa04547858f0f1e1a146428a85970c021754292854d082e01b40388eff00e63c1c78890c7148b19845178a44822b1f5430587d10d0e1404039806d022a3ec4a4894bd1f651f5630587d493bb1b2403980710cba1a0c4908217274227727e7c4491f493eb67e784491f59522e494876b24361db43a189210d36522a08ac687022952be31a8652822b0454a4880dd019614543e894af297b06842d0873f220928be34a869b145d52be03694af0ef2387c2298e1aa95f009400d85d50bb24c0ca51c025003605540a888ff8e8246c2335c85511b9045628087d100da045447f8fc2822b01b428087d1295e3e942248fc682270b4c03187c50f9651e43cc92310cd6199c089811504e620d491f88d30ece24a2474c08711d1527642c880ea56b0b7c95a539581ba032c22a9189231e431c28c513da9221de2893c0dd01b2032c039917d22ee42d428c46878d0e140406e80cb00e6449c89e846b08c64e54760915d21f645da9cac7d100e652bc0d08eaf22b652742d053038706055a89ec7d111fe01cc8bd94911d8a1f448bf81a1220a1682893c6870a021f4406e80cb0896115c22a912722e23ae48b681a10a2a524498185a0a24f11543e88687295e115c06e80cb0a02462428a84af29223b543bc46878a02037406586870896115c80a906720ae43ee28a9491291d431e06e80d9216b525430346878a020374065807320b2392482f85152922118ca4790508d071a1c3968682a15f47bc3b650158052006c39f873d084a391a4f8c03b24491f563e888fe8da704dc29885968a0327c4039806f0a0242d4853450193e21b4ca51846900e6140482f453d80764e5404e45018fa2140427b89f10da642bca5e85970a6205dc22e80d9019601cc012801b007a043485a90fb22be14f429f8987202a1f540e381c90166431c25685bd037d1f560388073224e00f409b87d50f6a4a849339111052244f24c3c1cf130d42d636987d109fe13dc4f894a3297a165c39f80dd01b2180429285c90a9a4bcc014801b13ea108a7fbcff7216a07347fe4ff7839e07247fb54bd88d2119c039917ea9771db43d491eca9471b4c23390af034227c4039920988d245fa857c6d308ce27c427b87d101ba0364039859f1d8242bc85286011222528c90454b982fe43b24fac73d0ef21b0c35e89f4a96f01cc037907902f640caa59c7450f013ee624286aa8da71f4436988ff8b0e15bc50c46d389fe13dc4f8806d00e63ed447f80711ede01bc79184f30a02037406c80631f6652cc0bb81a11e0e3d3408681eb0c0e1deca5b88250f9a0d2441e8f950f161b4c7dc54b780e201cc0368f6f05c20b7c7dc878b1f2923fe03680731c2a022c04388f511fe3ebc79d86bf0b7220baa59c07313e201b47d987d10b3d131636380af098952b62928600a113088ca3c49f18fa213fc4f88a4f089e11343b688dd113e111422884f30a0201b48988fcb29563eaca578f11021a4224036844f00e211447bc94ab11fe037406c807302ee285c30394a7086a07ac51f94ad0eba1a1c16f94b2a96b1f442cb49f189e613dc28087d113e244c2a59c78b1f3d52c6014801b0d7e1af421154af8342150c2d049f180da113c03884511ef252ac2268fcb09e2037406c86070b3e05dc0d08f11294e04340f59495295e3e7c3c58fcf0e1e19a435f89f0a95f018c1a482df104a23e421a88fca92b1d74a4a54ad8ef601b40388f7900c620943e68349107a3e7c36a878b1f9d52a60d0859ea7e719a436a525583e24fca417c0d9004a46c40df41ad8a4214d4437882f0b52072492a81ac932317243bc496b92d626441218a3a9df7525c77e8edd03963beaa4bd4971dc607347975497839e07247705089a11205e430b5327913e185a4c3c09d264e04da47cc8f91481241e039806d1e22113c78347d18716241c3e894a9294e525ca55816106f2261aa55c07300de01b4796844f1e4552a6039806f08d21144854817f21f9529e039806d1eae113c7a654a58c5e192aa51c91b211213dc35f8910a4e701cc939845108ba4142939c07300da3c1c2228f04a47f057c0ae923ea26301cc0369119230611a47da511988a2) (ReplayFast.packedGroup 6 0x1a1c4fbd0591e263c1a4ebc22304e51a1e11580290036427a336c6cb0cd9151611586870c4215124cfc66b08d91a1e06e80cb0a2a12bc2a2d4bd29810dfe3f188930bd908ae8878029004a006c11585d10ba6173c210837f0a8a055c1c18150870f1d243b5437f804a006c1bf815702a20e1c50089f70b0228621bfc07300da0dfc783846120a10dfe22a84471e0908ae115910f01ba032c037806d0a2a12bc1bf8545034a278a2a2c07300da3c3482d844b20a90dfe88787770456037406585150eea42cc41784b50bb21754257848f09e20454037806d004a006ca51815702ee0e1c1bf86870a8a267c2ab8f29089642724cfca0b13ee24fc50c89d72786084c30c4687933e28044fb454580e601b47d990f92026431407886868457443c08a85db00e600a4012801b1dfe18a48b7822b299e45dc87c845d214a18448ae891b0a8a10842ec9302a99f01cc037899f08c2119c8ad90a30a8a154c4fb54c981e60b4c3e18a410f5e001403d54c193de1de2a5cc45308be3e82a54c45708aa41aa77fc0731dfe52a482d846720b152a622a942588a2418a77fc07300da3bfc783516f80e601b4a639424a21f443c08a506da0da45742359160a0db1184836510f80e645bc4f7910f27d7482476084611d5d4826225845708aa45c28b7c5db0ef21894a4881449233155c505422b8bb601cc037806d1e9a3ecc9f58f230aa6282a0a2c07300da0514459822b29523ec2115c45308aa3f1a0a2c145298252a20a2c07300da479c7e541158456051408a8919297211442258455299248248b7861d22d1532648c94b9022a5322a66c227245d5326225845529965324a6354cb93de3ad2a64c45508ae112c3bc94bd22e1531e22a94c188ae11448c454b9822a246403987d5028a045448c94b900e61874a608ec122fe118ca5f915ca98b197ca3b526185b24982a61c61d297d530648c846b08c2051408a94b90c3a01cc8b08ec5297f1de4a5ec0dd019612c4a588516940315d42b48a00a97301cc8be846b230552a603987d492330454039806d1232479c7db807300da50968f38fcb00e601b48f3844d1f8d4f164739282a41300a400d8545202b17442104919828a045448c80dd019601cc03690150a2e48249e2845308be3854a128fa0a78b4824a5493c4a95b201c41054a993de032c06e8517284b52c48e353c580e601b49cacfb7088e3eaa904c0cb01ba145c30e806d1c3601cc7d987791f9652c42248fa6a2bf006c8fb91118d821de280ac11500e601b480a9111218f431c7d95127902209d2888d01500e601b48888fa108be3eda891c3cd1f294446036844708a63eaa887c07300da386c70a84471c2543ce70d84531c2940560a28115123212c44f791c69e131ba43c749ef8052006c39f873d0849246603680731f6a3f242298fcc822b0514115807300da00a400d81151232187c7da81a11f9a11244f7497f8a863c2248cc115045601b4014801b123225fc7e28445034227be80a8fa892ff08ac0a28115123225fc30d89ef088a0684879510ba1f61de2784cf09294543ce0368a251f563c262a190fa93f7009400d874113f528969e4802500364d740aa49fb8e7e05524f7c919022a01b4115897f1f8d27a64f789e9081627ea4bfc06d0052006c2278449213e3e9248cc115045601cc036802900363ec40d0891908b640547d04919822a01b40398fb6822b15940a2822b022a01cc038806f12fe1174231844b144a16442c78f0922f2448c85190f701e205fc0f58929122e1d243b388d3234221ec2ae8523123217cc49692b50f093c260398f08944b112c231845d00e62894784c61f23052896039806f004a006c85181a102aa054487b8341038e03c40bf81eb144a443a4bfc22b034208ac0a281151e12187c879861b12fe442c2a180732222456c22b916ca22301cc228910d88d24582885c0f100e601bc012801b02aa05443a08341038e1de487d910d08a24264888910aa21b03c4037909b221a44460f58a24a1f700a400d84250d861082879c0730052006c84f90ed08a243ba784c02900363c2484f90f2a02b150c21290150841427e2a184250842068480ac6c329453c264bf807300de009400d80f11e12457c8538543034207ac0aa81510682071c51291109e13114422b918d0c423c242a191729e1345cc014801b084a4f142104a25a4e24a824bfc029004a006c0bb897f0a861094210815113f31cf436191b092ff01cc037897f08a252e484c497f92fe426c0bf90ee92ff187c84f817f21e50516115901512fe04540a289d988a2115c5129395144d05164fc81150fa228b403689d9144e1a540a28fca93b31f4451680dd01b2032c039806d141627642ba86071f96525428c91e6944b10d450549f992fe04543e88a2d00da27e42c08f09144a431e7d384491f95289608a87d1145a27e42c0806d1e123f244bf80730806431c8f38a24a18f0374065851900e201b47ba8fcb218e19845134f09822a1f4451689f90b0225fc225845713f22896784876c92ff04543e88a2d00e601b44bf8a2513f21604a5a8fb322ba41b6231917ea0bb01cc8bd4a258456289480ac7d129512896039806d144a05147d94a2592fe037406c80cb00e605148be915d08ba45dc28a85d5295a151a4bfc1150fa228b41158073202a28944bf84f10fa228b4039806d13f2)) (q (ReplayFast.packedGroup 6 0x9c0e38a130a8a3bb425984a91f423ebc02583ed026a022c00c833704463d7c9a3826a8efb022411387988a8b010c238c0eb013911be036807300de3c8c0be8565025608ae0d28916822b01b4039822b1f6204544598fb284df00a400d85cf202904560368073022601bc791811502f23d3208ac26f0456045423785cf00da01cc1158fb11c2a1de435c891109f21ad4493446f80da01cc70a846f0ba2442c483426f80da01cc1158fb1022a044c06e80d9019600a4012801b0b221654137861b0b8e17442e98fb5037e108424680b31e763e847d78eed00964062137c115045609bc313807100e601b47b7806f1e460364014801b1f6e241c21084710d2a1a7451f837707121a0c4d692f10a8909be03680731c2a09bc335c5d1267515660e787fc84df00a400d8421120d08ae08a806d00e601bc7918113025600a400d8f4d02f208ac30f86211f6a156413785910b2a19ac28584211f42427c9a389e88cd701cc0368fb701ba032c28b848f08e21a6c34e89f5146911c6039806d1f6e3854527869925d628ea137c06d00e6187c7da85651f6e13c413789290ede163c237850b124e1a4c34c948c88df244c039806d0052006c488842108123e82137c07300da3edc0388f130d2a1a742018921124e11bc3419495109e214c364892d2342236c3be8782845701b4039806f1e463ecc0d285530aea15a47da8929122618743b8872f0a91058e0758986822b01b4039811300de3c8c0b18fb3045603740658515292204542cb85d51c2a1de208ac38f022908ae0898115071e01b40398fb1022604540378f2302c63d3423886110ab228b41158403120d08ae038807300da3dbc0378f2301b60364137822b14561a545138377071252541ea89a30a8b0d247ca447180e601b40378f2302c63ecc089812b01ba03647da87d10a02181c3008597145a14942e487490a9a100c1378a2b04561a54a4a8a2684df1a74115c7670cd611c20b1c5530ade15d43e88a2c822b01b4039806f1e46278c7d9859f0fa204547d88f4d02f2184448d411580e601b44f18fb30b32385406e80cb2935044e06e80cb00e601b408a822b0a8a058c089910d0a2a524413789dd1dfe3c1a4eed49101ba032c28c807300e201bc03684d7221e3c147b68f211f5606840fc85570cc23d2c8898f890e161a0c7d689dd144d444e33082d301ee4e1421b8011002e51e2887c26f01ba032c28a949100da11247888eff83423bfa886c54502c6241a882c07300da3d2c7a884451e99241e039806d214a241c7d050a59f9e3eac2228fc6a13b11147b94a259f1211147c7411382c61514039806d02260aec7a649079f62116c7db42bb80da3d2c03684491ead044e0b18545045601cc036826f0576044c7d089071f6d285e7768a11a18a1de2483c06d00e6116c7d887790d6a03740658a24822708ac2a281630576045448385db00e601c484e8627214a163c08989fb0cc2155c5088a190d061a743848a16822708ac0b1826f0a8a0aec08a909d0bb6189c08990c581ba032c25b915f0a2d044e0b1806d02263bda852c1150bb608ac2a2816305764274313806d214a3c14224909f096e044c76e50a58456009400d81a102aa0e142ce509f81ba032c28b86bd13d10aee012801b0c42173c2e982bb0342054284ec22b02c609bc3bc505d80de01b479084451e4d3f3e2278fce857701b49398f0a84df01b4012801b0e821cfc70181a102a9044e0b1822b00da009400d81130b2a163c1c281551e21044e2a2816300da3eac0758085022a08ac2a28163120e07bc4fd855709ae1594036806307d6011c15d82911f223c4416981a10f9a044c426826e8577111406e80cb00e201b470f8f111f8e0a640d082bb26821de4512c6b90a2d27ee037806d134f3c842248f2c920f058c2a2807300e201b47b78f6d08923de20b1c07300e2241c4d384632252241c115816320ba27ec3108073144a39243bc4a25834228924fdd05d02c6269c2318907045601cc82f80dd019614540d089fb1dfd41764d3846308ba241c82e490b869222f22a0c17f24e201ea15dc025003615040a885d30b41058e4d38463120e242c0b18227044601cc00d8027226e444c15d83410d6e09aa485c07320bd09263d7807a82c7269c020846308ba241c115811500e601bc031802500360684854917b03f2524430590fd01e205fc478807b0f621ed440388010436071c0a7833706820db448b91131216058c12484070f314146159809e934f241c2a28073134e404e886915a934f01cc2a289070456414406e80cb134e1454a48807303423abc77fd1052945269e0398545120e08ac82881a100de4264012801b21da05fc77f8f131252163c4d34f138d2a1a7434d8921124e247435e86350ca13bfe2a2890700e64582483c90708ae112c2a2806f21ea28060bf90a0920f08ac2a2844b08ae241c0d09056920f04542a2844b08ae241c4bfc557122d241e03790a08f470d148ee45458456045406e80cb00de00a400d85450f4610842a1890708a2115c81490670aae14542c8891702fe40e2483c06d0052006c21085430a7e27bc48394bf1e151e8e11587a3034225fa3d1c7a30a8a3bfc22b8a0084df10dc009826f24d928064f78a0120cd3bfe03689ef1e162806a5e948e8f4715140368451089e3c42343c7a30a051516039806d0a8a) (q (ReplayFast.packedGroup 6 0x3c401e807b039e07ac078803d0f621ed43dd880101360e8c10c40c1810a0302217c45108ae43fa060c22301824a842168a468183088c04280e925421ebc3ec880d27ee059c21780c104e90696228844b01ba03640148025034a171c2e8826f0ba6186c0df848d21de45ac85e91650aae169494c422b83d603c401e8540834b164422b8451089645b4767910a828b00648b7822b0032115c225845522e200640a28113045605ec036812b00de06944bf890108aa112ca6594c29203006422b8455231d0516089822b02f600640a289190aae240248cc1450456044c0bd812b00de01b43e881a51251051600c814512322764115414581ba032c0a28515091e006411584550896532c089817b08ae1144095807100c61db446e889f241244cc4d189f5230e407426883ef0f36186250bc89f0c31240650c838f122d08ae0898901003205f42aa812b00de01b4115490182260064095806f00da285c0d289010862245a480ca1700da044c095806f034a3d4c70d80711eea006406e80cb00c628b47e584491f4e268c4fa8fbd1de60fbc3cd81cf091e24049bd8514945b01b4089812b00de06947a980191f8611143fe8fa7123609bc315483f913e20fa50bc06d022605e47a94a118b22245a3cdc043010a04340f5847101d61ef43dc87dd0f361f0c136816493eb52f406e80cb0966145413787788faf032c014801b084602d4490864705521f5c4058246928700a400d84b9128527760fc855702cd26b63d8807a9243032c014801b016610840e38920934700a400d84a32376074c2104941a0261174231917a880b0a44329411588c63aba00cc019022601cc08a894121b610144d190fd00e639a406e80cb08d611a487c90f7109e14524d1c073135a43f2202c07300de41e4086807121a604aca5b803d00c600a400d8ffd010a03a44ee89a30f7a02742478291219a4a8411187b10f3248dc202813721da14c421049a380e63ff4074812b296e268a4eec073038e27747fb49e383ee4ad24eec02501b206f24a0c11300e6045400c80d9004a25040e389dd037a3fda4eec113003204540398941038e04aca5b807121a6499c3db87a105a603cc065801b01620aa41d282fc935b11a423190f7096643b24a0c07300de41e4086812b296e01c486992670f6248dc3dd80f3007a04dc298894121ee26b4876846321f926b603980290036108424784b3013a3ff24a0c07308d243f2490c531026d045608a87fd003211a44a0811301e200f449089ac8ffb182c3fe49ad80e601bc854494583d64a4a08ac941022a0064089806f00e6428c0f5810d030a03c401e814500f615043d8860b246e04dc2988599071e165a4a0c115022603640398025038e07244a081bd2185250601281c701b2044c00c8469037a25024a1c53f084125060e48073219124860f5854092271ff44a1446f83d603c42a0411588de07ac037807303de429c729801902260614036812b1226471c30f861d022a069486281e51201244e0378073030a03c401e80dd0196145424790a908c6426403d84b30f623fc43dd847088df0064089818501e200f406e80d9019601cc012846f0a2a52442478913124225043bc85d90b9612bc0df8ff7128a118c4d687bd08e2405a4d6c18501e2268e01e92d2928b036c06c807300de402c84c90bb08e2043496e87bd228e1f749b74941825601cc037873d0eea27bc7298eaf1c62079408681cf130e10344a2492181ba032ca48851500e612cc25a87790e7e1cec75784610b2e3b02489c0dd0196145400c8073022601c448990050966446c2319128922701bc0398071210a043474280dd019614542479491030a03c401e81cf08e2261c3de87bf0a621f749538801118e449410d85970fa217743bc90b30bb22502237c01902260614078803d09ea11ba427c621142113d696987fe88df182c00c8113030a03c410d811581b2071c01280730226006408a8ff7037e171c0e7846f297a402c231901688df01cc7188778822b07240e3807301b2032c012801b016617442598115037e11bc7578a1088df032c00d80b309521744039846108de1ca4760861f0b7911be065801b01661744508411580e63984508401980e601b4089806f1c2a3c8c086811508de3ecc7a6817903d6059c3ee87ff003213d47d88621109e03ac50b484f8c42182c036807300de3c8c0f581791c2a086c0e78a1689eb182c036807300de3c8c0f5810d02f2059c3ee87ff1c2a0364065801b01f2086c0e381cf03923bb479d80b301624de48e7401980da01cc0378f23022604547a681eb021a05e40b387dd0ffe1f843d082330fb600647d880f90ffa086c0e381cf09ea3bb23fec6110a0113d607c806d00e601bc79181eb021a05e40b387e10f4208cc0388f6f0196018c00d80b1109e3e043fe82b709fe13d47c588fb05a61f22427c0f900da01cc0378f2303d604340bc81670fba1ffc0388f6f01b2009404482d9148213cc10d81bd03923cea00cc06d00e63d3406e80cb0a2a524428c86f70032213c021804b1dda12cc7d0484f891e1eec036807300de3c8c08680711ede018c2388eed09663e8425487fd1f5e3e041f6877c8ffb032c00d80b1055201c4039806d1ede0adc7c582d301ee0c02238c1cf08e1006624792370f7601b4039806f1e463d340bc810d00e23dbc09580630036) (ReplayFast.packedGroup 6 0x18c2168043012a0214086806d004a209421883490f763d2404e81c727ce525a216c043010a04340f580eb085a11c210cc177021a037406c807100da018c10c854112423bbc7718ee5091e022c26883ef03d610bc77380f705a620bc218855710b23bd423c85018c3e4d8a217c921095e27bc202d341085d08660bb810d00e201b47dd8f731ea23bc426883ef03d608640b387e3109a10dc3308fc68433155c10c894313de16448854219928627bc065801b0fa2165c20b93a30169036e013809f028a05dc089810d003204ac06e80cb00e201b4014801b01b60864210848d0a6214fc2c885011ee63d440f584051f1e151416980f71de202cc0ef85b91f8a135c2ab88f8880b086400d80270052108c31b86b70809140600c870d13da27ac2ab85008e1b01cc03884f709f2282c5158435144e1b6434145458086168c0868f5103d6073c09b87cf0fb21fac4ee81af1f8a16e479f4219828a009c06d809f02ee044c086801900e201b4031848f095a1c3410c87991ee63d440f581cf01d61514216c7bd0f761f742188167018a10b43cd47998226010c04f817701de529c0f587fd0ab1086604f801900da0862386c06d010a0866778844f1ded06960f281be81b7128c4904027813e05140bb8113021a006406e80cb00e201b4031870d04321e7c01382bb03d6036c28a848f095206947b68f891dd60b4c07b81cf0a8a1eec21841a581ba032c28a84a9091e07ac086806d00c60fac0258449034a031405e84310f7611c477b41a581ba032c28a84a900da3bdc06e80cb0a2a123c038806d00c61e6c7bc40db82ee1e7c15d810d0c16187c2c880db07d6012c0d289e90e7a427c9b341a583d601b424784a9034a02f426b85591de90696038806d00c606947b4879b1dcd06960f5810d00e201b407b85591dca23dc77a40db83d601c40368f6d1f123ea416980f70aae135c52040278032051404f82190f3e1c340bb8113021a036c038806d00c6009c0d28f4f1ee23e8c7c681eb07d6012c07b82d308621eec3cc877d04463e0c7b082a705520ae49bf8eee905f07ac07b8a40834b00640a2809f04321e7c386817702260374065806d034a213c28a949109861dd42ec85cb0baa20bca4b89010fa2155c49f49018b2e0512427c06d0c42187c2c8884f03d607e47aa484f909e1de426886b900e201b484f8f6d1e963e247d48fab0aae444a427c06d0ee61cf470984c313d10696268810d00e201b40d2861f109e38747038e0b1c1e23de0fc855701ee0b4c52041a581ba032c28a9491096a069247ac07100da3e441698f78834b01b40d2877891e71cfc3ffc73b0b2d1e7e3cf808b00da1ffc25a84a9096e385c3bc47ff81ba032c036851511ea164442788f70812384a3cfc08500da3bac2248ef688631f6c21887c48433006404f879f00da1c3451282d3220a03dc0f5817702260434031890104321ff410e88fd071223ca10cc79f05a6441407b81eb02ee043406c806d004a261c9b787dd0ffe08640e381c9037a3cfa4c3c06d220a05dc7cc838903d6043403188f311fa241c10c490180da027c3868019144a44141ef83d90f3e0b4c07b81eb02ee044c06c8025120211143fe8f93130e086c0e381c9037a3ce24c3c1eb021a01b403187ff11fa1f740448087119a3dfc79c896b868a2882480d10507be01b44808f98920f01b401281c703924f9c79f490187b2036c06c93528da704343e187cf0da523f63ff87fb0fba1f0c218c43102cd1c3604f81450032044c38689068f3f01c4036909d1ed91c3603681a5085e1c2c7d6807100e61a0c386838f00da04340388063062a0a441c1865912023de47d58f650cd20fac025822311fa1e7ca3b490180da1124517896b1eb910be06e80cb0a2e14649b480c0834b387c2248e128183036c06583890649027e00c844b08ae0694217809f0a8243d204fc42f0032115c03890d5085e0064089803d021a027c22b817700c6400407480c10522433a04fc42f034a051400c81131202027c07480f31ff1027e490848f02ee043406e80cb1346499c3d787d913ba027c4c38fff0dee187c28c492181ba032c014801b0a2a1644210409fa4ce1ec43dd803d1242027a4d1c45721bd261e22b926705a61edc3d0830120022486154810d24ce1ebc3ec936f08ae009c15690e923f2435a480c42f0032115c29ec44b21e910be0d2801908ae112c0898177028a0374065842f0c42145424784af096a14f2217c1a50032115c225811302ee051421794911202150448cceb90ef1240606e80cb0a2a123c22b844b120214f6078900f039e14f2480c9ef227910be0f580f1007a05dc08680290036182c30f85910fae1ee4210848f0ab210bc4ee901e8f7307ac08687b90fba1ffc10d81cf201d1f5e0788541253e1ee64ee91728a8327bc4fa442f81e24a7a0d6c471130e13441f787bd0f721f4c3ee87eb108627740d68478834b0064089803d028a05dc0d2842f01e215043eb807b08a2112c038911d007a043406e80d90f5e1ec43ec8843246e27744638921225a10b4218848f095a180489585a308f11f5e48080f108ae1144225803d021a018c8b6911500f6088c3d787b10fae1f6425688c7230a10b404587989203018c480845108ae0a448a1490183d603c4086926705a61ebc3d987d9101a231c21a84312705150622884572036))))) (q (q (q (ReplayFast.packedGroup 6 0x260c205808b010a13e424e886311421a64158864e8f3f1e7c35a898c8f5b0e744b8479f8d761adc4a98983074625d43cf86970716264a3cfc6b912ee1adc4c1840b0d76254c04286b912ee1adc4c187770116127c431886711ae2284464864b0e0e1c6427884fb13021e7c4c9862b0aca1d9a3cfc38b074625d23cdc3c328d51e6639a86848f2f18dc35b86528e1b05fc95a46d3830a00f49b846418556492a302c22728bd16de1cd83991519164e02e81568ab726241cc839f169515661cc839f1699151634b86911a4915061d483ab175514c62e785488a071a64349869d1be912b62288940885f10bc8f34431885e3f1c4598fca885f531c3ea421b8076086a216c1270b6d101611182df04e50f8607e937685772c145868411160d09be29285be84db190401b421b81d24e4403d421987a64d641e6414589ce16e430241138d72190c24186aa81bb174c88840db845a0a0a037c05b016101262b685730af236aa014c0550101009e3a3862f28a21da200dc66928e900660378019004e006c014845508ae42c2014c06f00da3ca42298f2c803701bc03680270032006c78b845700de420200dc0db00de009c00c801b0896114422b82190052012489e90ac809301bc02484af2141012603790ac8053115c228806f01ba032c28a90ac8037036c0138019022604ac06e80cb00de01b4014801b028a3b7c0e7821b0a2a01247938421122614fc0f2421b8226009c037806d028a3b7c0e780db003204ac0b189131e4e524410d84af134d086e036806f1c0a1de20b1c5d903c90516036802700de00640a2806d00de15044d340db804e006406d81630896115c10c862100de1de4a5e90a0843301bc4f78e5082c7036c037806d004e00647029367297a27ea06dc06f00da009c06d8145a9563c9a09bc7bd1012091a06dc019004e01bc228845721590126037905d0896114484d40278032036c225845108ae01248b680270226036c0bd8019028a058c09b41ad8baa15320b1c11301b605ec00c8457089600f40248145021a182c30f90f501e21f5c3dc40db8226006402480db02f20aea06dc027028a006406d8137826e167a06dc049004e051400c806d214a245c30f85571f5211247e640d98d861cf48d4409f8a4214d2024c049004e051400c811301b2027c0bd806d01b652f47a840db82f6036c29f94c081b727bc014801b084a108487d80db290a1dbc2ce40db80e201b406d81630cc23d120b1c9fd025e252a06dc06d1ead027e01381450032027c06d858f026d036e0a2809f0ede009c00c80290036036a04fc027028a1674013892901b201240a28565013e246ca458a1711b90366013814501b2182c2cf80d90c16044c0bc8027003204de4bf87d081b3044c0bc8027028a0064014801b123603643b7858f01b7524ca4340d9822605e4013891b028a24a42ce809f813e012401381450aca006403980711422105ca4385570ab62474341869b0d921d9c46d88d30f4e46843c0892d292a1c04493409f804e05142b2801900e601c4014801b0842108c2c78a11290e24a42ab855b0d065214364875d125a018e3d68780809327bc0138113013e05e43fe891b04de012448884f9124e52c43bc40498226027c0bc80270ffa23c407c81eb0032113c228807100da123c0608ef71ef212b47e080631f22036402482911ec9018e0bc82d300c5036600c83ef00da114422780711ef2044c0bc81eb01f21ff401388f1021a3e441488f6527ee1fec0e8821a8183010c2ac40bb901e09d204fc01908a2529a013c027028a027c2c890fb04de5302031c0f903d6043403188fd07c2087204fc0190226051404f802701b602eca5381130032051404f802701b602ec06e80d90ffa282c21a8557144e030427c8a2b216a44c2060c0190226051404f802701b602ec22787fd11f605dc0868063018223d409b40c1822600640a2809f004e036c05d87fd13da03e40f584cb02ee04ac0e889130436284c40180c110da1bdc281413781f207ac47e821d074a086a05dc177021a01b40318029003606b421284230a6216442c9848f02c608642028fbb1ea2022c1f78137017603dc7c782911f8e3d8c330804904464daa09bc1eb07de1344045810d00da09b47c782911f8e3d8c330804904464fdc91787cf05be04dc4838f9884db07ac1f784d10116037406c806d00c60b4c41784310aae21641368fc4880b05dc0d68029003610942c8859302c60864211848f021a037406c806d00c615047778ee3011613441f7842f03d63b9c07b82d3105e10c42ab88591dea09b69b18478843301c40368f730a823b920b1c01b0052108c24784250a620434038806d008608640b18f448433010c04a801b0052108c24780dd01b2032c0368063085a3d447a7851909a21bdc10c826d1e8e4fb42a281f903e207dc7aa8f2f1e92181c386877b0f1622d49f98f5884db01cc038806d0e163d5c3418a4484330b4c1708f470e163d620d6c177021a01c403680630052006c10c8085008606b47dd8f731ea213441f781eb039e03ac216848f084214c42c88593026e1b4c3e787d90f2e09b446641ad843227bc20181771242123c2578417080a010c2b2810d00e201b43cc8f451ee203ac0d64799812a01b4031842d1e8e3d3c9f682d309a215140fc8f550c3e52d2386c0250f7602740e393e68a8b) (ReplayFast.packedGroup 6 0x221c2af52f589ce180284cc07325e914be01a852ea10b42641d09084a133426461c539197960e9c617538d87fa110a9c5c4f9092d4e0e0ef81e126ff015c0aa53798ea6147ca1351a3a3461daa9bbc74927194dae0708514a6d3038c17893638c021e4a9acc12302e14d5e3ae878ea6a715a42c18adea67715bc2c48ad0a607051c13483428ff315ec3fc91ec97d735641d18beaa5e3102427b857b241a027a464c89f119147fe29185dd23fd4bae0688606a5bb10248f652d382625072964c6bd0cb147be204809ea21747bc3b550df804200d421050db84c61962805d0db21bd30c6805910b18614a9e2c38d4ea53f4a7c63f857b18bd4a7e2c3858118ad49ce3349478a4e3023404980c901ae50226d5cdab0af6161c93840499b5615ec2c38adb0092367a6d5cdab0b0249ca6d5cd9b0aea36aa94cc43b0d0549ce2b48dc6a4e315bc6cf52678e8a1d2c3a38cd48a374a3c2ee851aa49f139c274906ca187430c5cd52418e961d24605523787462e52913cb9f074630ca910c69d0d26323290fc29107cd439e542857317e1184e2c6857515bd183630691530c26439a306c60f0c1a438a8a0c6112281455e87291510c22455a0f1c08f011a078a90ec76b24131d2c3a48caca27b175c89e8546a3cf1cf4a0a51db8e961eaa8e3c5dd0a36465a8d7c5e11ab146b62f394b28e071c0c94151ab8d961a4438051878d0a1a048c2c4ed087545be1d383a117a545ae2f0921ea2cb1574443c87f110d457e3648710a2b70e846b74f638bbe3d8a86fd0df187d450e2f385df1b8d44f62a681430b3d44de27b8614a2630e9c5eb512d88ca117c229915a9b87179c6e1512b8a822ca288ed1ab0ecd44562e485250a8e074c1f9945ca22718ec1288652a21f1af4200510d8d824e6a885c3a317394416a1088aca0bb147c6e05005a00a0e841d4905c961b0ea458650518bb24872802d00520a12fb61d38beca1df30ec1d18ba6a1b70e848774c37a1b630da87dc3a717ed43e620893daa1df0e9c5ed50df87462eaa86dc3a31745435e61a83a31741434e86983a1074e2f72869cbad07463102867c3a11ac943360978a9ea1931c94393867e963b2e741d58b1ca18b04c47ffcfff1159430e1d18c2ea17b17843c050bb87562c8a85ac72f0f21225644a88d2a16718bc3a391aca14f0c9c3aa8834a14b0c8438b50a38cb2194c20d93d6a13f0e84591509d821a20ba84cc3a717a942161d18ba490f30c7c38947e982c221e43f4818ca0f30c84964506d8eb21e3282ec3a71605414657e83a31631407e27886c90e25406e1d38b10a0330ffca31501590120912802c3a52009404e1d38b06a0170e841d38bcc961b0e9c58650098e5e16fa802c3ab1731195e2108656a0070b1c164871704b6400608080b29fff21dc29d49dfa7b6277a7fcc3a916dd3fc61f082cc9f9f2c6c1d28c2e945713745154fbd8bc2319a7ddc3150e2d3ece6f485671b993eb620891ea9b7b148428f8dbc9f1f25ec1cd89b89f133e241d4839b12713e26499839f12e1011e02389109eff137428c4f79842608345734ac18126466c2a3854907e604f401b4a4f9582293a4d3c9a716a53da62c3858d15cd3d9607083d49ec717846de4f5d8e8a4e2a28dc8850a3528961cd8a249eb300cc01181549e9f0e646104f398afa3b9c3b64c278732309a505cc23073230da4fec9fd0736282a797c3a11e4f0e6c6714f1380620712782c3a11ac53bfe09892229de70c541664ef18ea20ed43c14eeb8e321d9a773c5d911aa21c49de4ee390ee22b2730c75d0d11100620083f30ca138762f08b729beb1a4451f89ed93da23aa692c69d0ecd2d36390853695830ea41d08b56949f2ca41d28c3e948f23543b64a458c6a28ea51fc74d0d961e0251dc75b0cfd10c6099813114d910be2178430946b4f6c46a4a2f826604c452e4a2d80c21092515c4e90e25289e910853a944b0e846764a178afa14ea508c3170599282e1d08cde93fb30741cc8c3093f7239c3b549f5881a47b24f7c311059927ae8d089ea93db235c94149eb8d964f924f4c3a916ed277e46a944293b310349ea493f91aa1d9a490c93f1241269e1078ac093470e6c689498998520e7c59349878eb21e424c0c2131af525fe1cd8a5a92cf0c4c166496592ca0ea41cd8b3e92cb308c1cf8b2092c3250c4a5c39b07522ce2493c9270c1a184c7374943963a0e7c60e493f87420ea41cd8b34925b1d143a58c1692432484494c3a507322c5a493ce6d0c223b4a490cb19073e306248ec5d328a9246e0cd9356922f07cc920491383e6489a488c0ed249d009e3468026818303ac060466d8e9a19b2483d0092005240603493ee91fb1d3c4ef48fb83f2476a40cc0ed103123e608288e4895b13c425648f7808a41423bec0690ef923d622b8fce91e3482483644bf8ba212fa471c1f528d123462e5943a919f00fc9f4429d85b60a72466c0f711c522ee26888e085bb0b7446848b580d6233a0a2c201028911c60218470898b176426248b38d162592450c2f5272d21b61da920e90cf081c978486380ce2332427c0e91175200e35b93aa885b080421647fd85da46ba3f5c4ef05e203923f1c4fb0c291f661d0839b13651f5e1cd83a712b11f5635d86b712c11f3e18883e68f730e9c4b3479f8262506224ec49d0d7225da24ec6bb12a61ad44c6879f0d6e)) (q (ReplayFast.packedGroup 6 0xe6c1df455d8a3e1572a9fc44b22d94ea69d48768aa7b05ec0bc8f56aa771b6c40155398d820c643885537aa321cd41b45535840e0f5a93cc17924f143c635a90f0a6eb02bc9ba5533874224a247bc0ed11ed234635c88d0a9271734a4942558d8a09524a6c5c9129948fe033923e904b019c41243bd83da0ef293cc1eb24f154c640987b52a5f01ec0038274a4ab021c92a4307862e0c1c07254dd8b8e53729aac05f26a954b602f91e902a154ae3ac878d05ee261aa94d50907cd549e99b8710aa4b017c21055238bf2189a9d9c6e5276554261e383c501c953762f9862691cf239ca214a118bbe483a31dc0a3142101fe35e807f04c2194c39a93030686052ca8485d9114604e600c94dc80ff1af431d807f015e0974779407f8c7604e42ec86bd222601fc20b86390ca21ccc2a6813d27024fde00c8036a703023404984c2a1b7023c04985c280ff1af403f9346a18f23c4863407f8c6e01fa7e4d18f22fa115c7e4407f8d7a194c03f93f70d7a18eca9186529147023c9c0441b8e5e1cc4094407f8c761af431b807f082e194209cc6bd0836436a03fc63b0d7a444c31b86510ca6106c9fb88a309461204a928019012653e409c80e5064201faa92c30d0dbe1c52a91c5d91146544a31dc6bd0c76097431b8652aa431d8413f9186aa2303f405a46398c72105432854e1aa22355281bc6590ca618e42104f1d830a05e478e463b8cae18ec2eb86bd0c6e19443298415083a094481b8019298600dc2a194e0aa3f1fb43d8551d81a6181a33cc6790e71546e290853895430ecc55046578d7a18dc4448656aa331d84342407f80fe0422a8bd29f2a2b0e849534333883a0cca31dc5d703c6050c92f42558c760954329551383ca078408c93a49bbb017c0aa4dc1a28637046ee54eda9da35faa88c5691abd540e36f95030e25517e1cc8b96a1cf1604a2f4bf5a1ce2fd2a87c1432865443e21a8dd6a1e31b643565037a7ee443c878822f206d5426a8486390ca554363fe95048caf4fdc32b4f139e260a9aa7cc09329f1542e1da83b3175d542632986590e6a4c0c21055078762305aa82d1d90d05524e0dc9492aa070b9417586acaa030b94153536b819a4daaa7fc3af07a145060fe816ea1bb450486e54fd83fa047c0b654fb83fe0712a7cc3f3006d53de1f98a2b091953d62c385811a01195e32b8802a9e70e9c1cd8bbea9bf0e741cd8bac8caf1af431b94df004200d432b503781c60a9a813cf29206e3c340bf9026a4f304340b3510f8c6e1af435686b10dba43c6887848ca0fb0c641664f299ea63ca40c2907c9ea705e40bd8f52a17f43c47d3913b20aa49e485f43ff87fe123291ac0cd246953c628591f6a9df155c92a54ed9a6e0ec466d53f78c6e1af440186b1045e537a82ed3f720ba368aa6bc1b70b7d533e38b94d70e2108e63a2823924250cc63b083310e7152aea5594cea9d70b9c34054e99a42539e2f08d12a9cb0fc4a6946138b0e184aa71c1230e7146368c19119231953860dc81dea9bf1ac436f82a6a9bb194c39a86390c760d0ca6dc13b006d534e196832f006d0cce20a94d286630cc419952c380b64b0aa6ccbf50af62f9aa6bc4e30a290cce1998036a9ab138428a51a38e8a468a031c74500c5532603494c8a9a7052ca4254d1842e532aa67cced076e32d2a65c4f70c3137062f08dc0a98f33bc1cd8c40a90b50e41a1832d006d36ee29a809f0a3e36ea0dad45d290904e60da813903b9530e2eb919b006e04f42a454c18bb627b2a5fcd0b07363182a5ec0af280532761d983b519394a9e9538d550af635aa953c581254d52de1d88ab8a67715ec99d54b58bba2b8aa58ccdf076e32aaa55c3b50766329208dc11b023a1ce2a04c7452811529e2eb81e4a6eb17649ba54a38b9a16f2489c2271225523e27b948ea5e3177c978549b81460782a4bc0e501462472a49c52d0b7d524660283b71831523e204857b22d1523612e82ca93db27b4a59548b8ba61de2a43d4870b0615a455e54879a9615dc55d5485a90a3552a2ed45d0ad651742c28abca8bb352c2bc8abaa8ab51742c19454a90b357c2b68ac6a903163454854798b0251d62c68ad0a8d315d42c68a78a8c7518c2b5858514f1518e5f0857914ed517e2ba8d4aa8bb367c2bb8adaa8ab15a45704cd98e8a1d2c66c54518d1a1a5c645543b819e03341ea542987e210fa6fec68f1bf928763a78a1ca3fb179c8fe5421a4ce1d9a6acc5210a3e35628fec52323f950765ff8243192150563a791e10f0150263a78751198548d60688608916748d445953b78ba64edc3c653f78a42148c6cf53f38a1a141407253ef8bae152253ec58d14f909b631f826c943b21ec8d085230bce157c3c2815b143937262ba8dc8a7db104c2a6486d8e9e058443691e1a3c2157a5e7c3a1179d3d76364878c93f71d144fd48eba4fe3d74475531ba636234a9bbc57126ed093e127825f006d4fa62f285e327a94f9e370944f0e224cdc38753d784be0d0a9eac0fb0dfa0b5c914521d874e317a8b7c8d524391c8e3ab83270e4522fea1488be815702ac0b14c37a2de30da9cbc1a703bd22b62bd939690ab215445645af8b5e1e12987c05d261d4ef60189382a757159c7d653a3874e2fe26dfc5df0bc236fa9cdc74f0ea2302a8d7c5df235d4e5e27f9480a51f052c0f2488782c21d5c29185dd251e) (q (ReplayFast.packedGroup 6 0x34c157895f853a448a4abc0d300560de41c7816d1e4602447c0808d05160a1c7c582c51ebe0aac4af8956923f5454511868f01a600ac1c78379123e05b44d28f2302c2283a511c68f147913d62e084f51445545652480d300560de44d5838f124a05b479181611429428e36190a2a5f3126497c84c0a8eb00d401983348ca31b0c32854518286284a9e3c6c5278d4a460488093265102ce16580ff016549e612c82c69ba31a64aae4aa59c3e3744767484fa522213a186c45108ba0c32544c4511cf129665448aa50266296284ec4810d550c361868ec49ba3114476246e3a8a2320c3488c8481eb03d40798e9c88e30e4c2d4407d88e201f437181310b021cec57044a98952040426e85168dc716046e8447180fa1cec39f94751b3d0c3675c80612b8501f6371847100fa0c34ae1873f0e7a10941f98177052e0a3c0cb8ec51d963a8c7388e8b1cb6022c26882d321390c36238830d0dc615943ba8297051e0a540cb8eb91d4639c47458e811cb6111c22c82d3044649e47628ecf0fc24704918862504ea196c9954471aa2a11c437190e788c23ae23ddc2230f630b4c13a4471a1ce571c39f873d083e12cc247840302ee11549a795271cd238c43d887bb08e1571e2b287750e761cfc3158daaaa4f1cf439f807b08ce11540748ebf1d5e538471855158dc6387aa70c4b3083d439e371803d1c3d433e8678c78943712cc8384a198e7a1cec3a08c8702662e3a4a8cc650742356a186c3892b8a159409587750e761d041868a1b12a231b450c95c72b26189431582012711286ea9395c52a2a04ac3ba87250e7e1d0487380191436572c3c8878f0bf24ecc0f195329437549c1bb873f21ce1b8c64e8eac861b1b8c39f830d06ee573436486e72b96286c8738c9d07a1286e39d873f0e82286ca7055cd8ee61c42ae5c73b0e7e375cae4c5811b41549e1bb85652b8a5724ae580192a4d572e06a83ccab931dd41038624aa4f54543b995c923ae1c3c3b99526ab935714a8a85650eea1c94311850901ca0bdc3c683ceab8f1cec39f8d9f02662ddaae2c73b0e7e36aaa8ac5652a2a1dd4288862a9f671d0439d873f253e1cf4a6c82431f6636caa8ac7410e761cfc94f83892a2953d61cd94f4ab871cf439f92b0ab831cf439d873f1b661a646db4dd18e761d042c18a9c9b4f369c2c58ad69a0b15f42c28ae895a32dbc0988b28952715f42c28aea940734141cd8c5a92a304ac3ba873b0e7e1d040f1895114051b8e095873b0e7e1d045498c6d1b3e04cc3718b7694370e8463646e38e76286439e8dcd143615943ba87270e4a1cfc6d5868f0d32189431595931ba2374c100938904fa1b8c3404a938b021cf439f869b1b3929865498a6102662b42adfc5550aa63b0a063c0fb018d56f63b08368ab771aec31e86aca9671ad436d870f29661c42adcc0a3059956de177933ca6b71cfc9ad53dba7b624faadac6e90cfd4c5e0109316ab6713e48b655b181e64a82ad7c39b156556b6374879aab570974362865293bf102434d89deab5313bc273937cab4f1d743748680ab4b0f7c16a9256a5474a8c95055a38d2e2e2a4c8c73f132152ce8369337110547862ef94b28f0b1d3c8f08784ab43147c3a7927f0bc2159c8f0559f8b22153aacec5c70ba606faa88c04f2a21480e8f5851f240543c631e90f0a573203c408880710464ae2acdc6c30cb15666254805723ed047608c811d0b7d565e2eb854ca3eb1a2c365874d23e9565636c937cab271dd40ef53a985be09da659cd7919d20edc6594e5d89be1102713d5090f2138962c78770839b073472e81cf1c4907360e681c91c4d40ae8158fe2a0674c9437a502ba066072c815480ba7521c1a09bc045056604dc47b47c190161f029aec5cf26b956460178422ab1f0bcc14c558d822206ba11dc23b054d3ebe0ff936c89eb3ed42d28fae843f13d410f558b87b24a4aac4d06708a2417a814c17f2051561e11d91f8a5474a8c17e5585820e145aac1c2df0f8554a69a085090a2254a2ac0c0cd01c2145aabec01f2af9408e1cd8bc49e3b08140b94f01a0463c74780557f80c200dc20a9560818f0b5c063481b844a0aac40d40bb85b202ea955cfdd1fae4aac7ed557d8066108aabdc03500660cd494d528783d64a1c0b251578d8a1942306c60d22ad450608f9140aaf301440aa557782e605c4066801f010155d60089573802e48ba536ca6d1ada2b241078b5894db29b45c4820d15dd29b610b821314d955c626d84cf0c2955be35e93a0aa971adcaa5556d89b61b5a3bec06700d20d3a05dc77d017555ae36082c6aad3121485c47818b8e17cc2df46cd8d9a178c3c0479f90e21e7aab3c3a91735036e17a80daaacb47ac3d48386aac70e6c5dc556180c209aa475c57111d5557e273848ca20f1b2c3489106aabb13e4205955b8e02230c32555598816192a515c27f07ad1b7651586dd0d5549d62879274933f267c3b35557891616f2590cb51167e0e6c1be8b20aaab0c641f3555380c253e2907c8a710e2193c19c8538869b1d441a6920ea59f04140368207259d554604882ed01c9553e08781e9035d08f6153823d0d554c4e0fc9312aa9b041430f94d4a04706140bf9022aa9718dc35655498db61c42aa3c6db0d5909be2e4826e90a321c442855458eca167aaa1c74f069a49faaa0c4770d554ebe2eb93ae877f) (ReplayFast.packedGroup 6 0x56fc03e496392c6197c3308ec692c73a3432e8e8492bb016cae1495b954a113c2348e1492af299c5b58131164916c610085b1038125565508aa2886310c48668b2a896b040425a94d4929f0ecc1da8c9e92930edc4ce493b997e342c1d88d56926b345466283b11ac1238e22884451f5522d622d91768fa300d421242db9f8a115c8bc40838d6a41fc9a186db296641b438785db0c3e1f42021c8b50706010c16d807f11c6020c80248e390520b6c8db836b120d010e021869b11c524ae0a5894891c7238c4c2892b0742276a495c8e3130a0b6c8db83a712c5238e4e182db12760e744b142db925624d416d88e312d125262eb81e29283024c04893229257010c34d869d1471245e27d861881070c5404148b5916a24ac021869d139522d645a892b122e24d44c79431073a25a249ac69d008524963618924916b24ac0218eed12821a5c45a839f129d22d649589351dda023404788b4928324ac49a8eed011a023c4a08949116b504c497839d11692506495839f1dd924f6290812f0a6d24d6495891712ad24ae948892b126a24f449d839912b524d6495837d074624d249ec93b127924d604890f1126924f61be895c9277023404886c1281524d602189db0d1a2782497c08d0122502a495d291122e010c04889850d1a43c44c549178752245a48fc08d011e497248bc917011a023c48f81dd1255247e19b802b003a247a495c3a1074e24f48db892e922f010c34e8916924b175420b9380923f497c0a74917866e0ea492f894e920f241c4aa839d12e5241e1cd83a712b523a604680912671216e00e802d10b5238e1ce89ca916b010c4b4869712c52236a3183a328b9216e18a826a8087216c021485d862a1c4242dc0d7005e10ea425c6bb2665212636391b08087010c1c28043012f273c04b942f2809025e4b689ce8087010c04b89950736273a423c08d01225042422d3350d5d025e1c7925f012d207622b8940812f0074015814f011a023c40e8457012d207649a838b074224f23ccd3670e2d010e948804285b71b1404680912919025e7fb902a81070234048893a8087010c04b808281a70354069879881070b6c041479990520f32041c8290106279227ac7310f310b6e1c7829d8192007404041cb9fae19247f041b18c0e171c2e140eb8346020204bc379147a025c528868b14921d8413f9324812f28f404890f10d1e2922041c399139d010e0418043012e0de4511409786f22922041c04309ea020c04b8661105227841cc89c6812f0354016828301a602440478f671e620f5c7b58829072a26d44cd83b513a9020e06a802d0506024c0488083012e3dec32e8a33268a1a6452140978cc228cc34c93431485020e0418661149219841c5838513c20e844c5408381aa00b414180d30056020c52489ab142a05d478c8161071e2492041c02b01a603540168283010605d478c408381aa00b414180931ee20fbc268808d1dca023c79880911ece1dec03580d701a604440f880831eee1e2c7b58395012e15547ba80eb0c02168c0d987f510be11fa075c61f1ee63d1407781cb122d025e3478a0e8107023c79881f101263dc41f784d1005e00742ab85a50bde223442c84790892123c2118f6c8087035406989030086020c3b083d6810718f43428043120603540698a2a8087240c27a806b01260234041802f003a0244047884b06f250044d2892b20de010c78a8edf1e363cac79285a509ae0fbc04b8479091e124c2118f20812f0b6c2d2839510ba216c42f881d0fe21f3447181b1012e004c14e404386f250044d281f70cb601ac049808d010602444228fbf1dea3e1426882db0086211c3e380eb1ea9010e0498fbf07de13440478f41011a3bd4035802f003a10dc2aa84491f923ea42118425091e150c787804311d23d52422c1f70eb6196c049802f003a024404784d70aae212479e8f83072a0b6c422843707d63e8c21294171c4a2822422c09301223e0c0468eef09ae01ac0418845108e498c3e38a3101da3d841488f8c9093196c046808f116a21143f68849120e3b841ca811111c5212645a8849106e08cc2ab84d703ee02440478f3302221694a33891f076e17ba483c65b116a211c26b81f700d6035c06a8083011e0b6c48387c701da03bc79a8f3f05161a0c3859032934b196c049808f1f2e3cdc4958f1f120e3e72495c75b005e00744958e25134a1dc2495c0d72a39241e2ab85a5257d212e06b80d501a60324425876104fe0ddca8c873524a60da2425c90314a6196c27a89af1e7627941da884b07422652425c0931f2e0fbc26880911efa023477489af066e0e0ca00892b1e3e058421b88451096201c91892611ed60a1c1458f5b120e011411282449e770dc44144eed93861a644e549a58c3e109447a495f8c3e47324abc9850d32263a48fc091011e3ccc78d8f85116a4b1447149038eba18f4ada44f5923e240c27a8777266513d627a895f0eba51bc3c5895692bf13d44af90db01ae034c304495f81aa034c397873328de1a144ab878b06ae0f5a27ac08f1e76024c27a4957811e3cec0488f811f2a0e544e7490381223e04046838b071e0e141bc895f05160a1c4ab8f8b058a3d7c155890292bf196c0478f3b01223e0406a80d3003a00b47b7822724c2203c93189a51ebe09ac154895e934b02447c08227011e3cec0468eed01aa)))) (q (q (ReplayFast.packedGroup 6 0x213400880151fd615442ab8eee802b08147f38d15089a3f8a008c4d905c219a40348fd5086e004400a84051fd608147f380f9089a1f2c0f48fe8880b05dc4ee8fd1033210147f444f385d649ea102cee11fda13cc2708105040a3fa430f85192a9a1afc17c871089e701b4270810501d6010c1028fe90c3e14649d98606840b08147f1840588a63fb2102cfed263e0fc47f0820508b63f9a102d31f07e23f8407583f9040a117c7f4420589d6187caa6860123821afc2e584c282cf48c430240eb83ce3e0c7ec81671fce03e47c08edd1faa03ac7f58205040e08047e88fdf1fa6484416f8349010e101441284f31f5110167c08edd080a3f8c07080cd1f4503ae7c08edd02ce3f9c06680eb02ee020402a82039fc207f622d8fec81d7059c7f38f811dba3f5430884cd01f23e0c7ec806903ce03ac7e8820303fa3f7c7e982df010e1f244008f9d043903ae0b38fe7099a10147f180e101d607fc7ef93611f2d03ae7c08edd1f063f6407582d31dc103ae7e981671fce13347c08edd01f210147f180e1019a49542a9843b1fd2008c0754f6188ba3d827d4cf9d250d3e8e0bb843b004602027cec3df1dc13e5e7c18fd902ce3f9c07c8f9703ce0b7c96a4f97880a3f8c070808b1fca0fe421d40f981f23f52202c16706032aa47f3416782ce3f747c081cb852e3b720b3cf811dba3e0c7ec80e1019a0c0428c95810c1617440e581671f2e3f7c14a81971fae3f441a484049f2f081c0d1862482cf05dc7ea80f71f063f6416981e701c203344098801034608747f483df1fbe065c1038fd11fd6154c0b341cb81c2033418085192b0217447c18fd905a63fb47c08edd237a020402981cb2b36008c01c8fd704463e5c13a880f100e091c1558fdb0d72130c3538fef25321bec6f94f978cb619847cb43019f023b7414a83009f2f46fc7f143018dee3fb47c08edd1f2e3fb40e583009f2f46f40d18fe908a64d3c7f143019f063f647eb82231f023b747ea80f705a63fb40668fe106020134224845f1fb63f8c7f481a30102008401191bf0cb609d44078811100e208c12388cd055247e47ef4f8d81e23f527c5c63d0d4e1a02386c70d1fa93e1607b8fd49f073e047ba4f6785ae3d9a7c0cfed01c2118c7f084571efb4c647f14f7b86ae3f7a7bbd3611fc53c8626c84d51e413dd61478edc9ee705fc7ea4f7185163f727b7cedd1fbe0f7c16a80f1050e3f5c95182ab1fb6469c7b6c4571fc53dae9508fd69ecf1bec1814f61a6323f827afc4df1eb711a47f34f558cf651ca7a2c2d505c63f747f7810709c64aea180c22705b23f847eb81cb009a0aac18094ad048d09e6231844307e23f82009c1f700ce0d247a287c724da204400982789e8b003400794a099671bf407d82cf05e60bbc7ec8fdb19663f5c93091e306013d0616782e705d23f647ef822706923cfe13c87df28cd3cf61b0821c86c707ac0f68fd106c63f7a79bc2251fc53cd609094e28b633f9424c8fe286cb0f94433436182ee05fc0b68fd0844b115c7f64169885a388c11a87fd0d7605a4450919926fa1de4a3085d90b6105a6711836106ca0ff439c86752659059e036880f1026498c403823302d2059c1a4800524223f7c047829503fe49947eb80e51fb60ba41128fdc9e670a547eb410380da040c0724f31838e06f278dc1ed05aa1f0a78ccf1903363c6a78cc1991e313cae16982d91fba4b047ed4f2589c61e2c30f86069e333c9478c8fe69e4b132c2648f2195923f8a78dcedd1fd23c642338fe69e333fa471181971dba0d7c1aa84551fc60ff48dc4f1587f246e2787c0711c464a8403d8fd7007208b4020803725363f8277ac35b1fa107a60f381eb03d23f447e98199023e05ba777cfd11ddb06647f44ee98cc23fb2669c4d719a63faa772c01304e53b8614b8fdc9dbf198413a430185560c02763c4491fc13a3603487cd245e217c00b847e9d0b0224a664e539fb634c65108fd2849309dc8ee880d00060922659c451196534560d18fe899ab010c7f64cd389a2132c7f28fe701264b3a662c6fb0cbe0b4c110800f04ea205c41e86d084430b4c034922f2452088411382a923f23f6a659c2951db9328e7e98bdb83d23f525b5cfeb03de3f52592d1d91fc52c1e2648ac9a3b23f92554c44f1fd92a861018a6782e6298e0cb819b1dba11547f44a5f9faa07a45148fd294ab006c7f143eb80861be437d8fe71fba0ba446542458cd20fac26c8436844b0894155824507364a2a529c0a303c9294607293b326a213843894a498b0216342c38ad29487297c531857d14d52716a638399138928f62c2858b1b4928e65ed8399178d28ce360831524f128c64d5839d07463062515ccb31a620ec466a4a2399a635d41d88d2a942b285465883b719cd28561da83b31941283e65983b50766328a504ca0917622edc1db8bdc9413542c5da83b1179127964aa94b7159125564aa8aa893c352aca7649db995e0edc6724183830606240c5902093ab03c493749cf87322eea4e5c43115b9271e4e389cb160e04c457e49cb825a04bc5ce49c794ee29540998a6e93871734a6b49af8cf64f824d5c3a1074e0e6c5db49a58bb212f22dbc5b715560e84545499b956a0e6c54b498f8bee4d424c5cedb1d8a19a4745498580b61cf439f939292e7017c0ab485b90b60b2a4b6c60b0b2d25a67298ec11c92) (ReplayFast.packedGroup 6 0x13ac7f5811f1fa2131c0fc84df1fce03e408582d909ca3f94045882502ee034400f808104e73b742348fec844b1f7c302420b85163f620d8cfd502fe48ea091c7ef1022089c1a48272823f00cc0d88fef041622dc09181b11fde0bd47ec82f11fb6089c16c811f1dd209d208fc12303623fbc17a8fd9023e3f4c17b8fdf05e23f6c1ca822705b22b22105c12303623fbc17a8fd905e23f6c17b8fdf023e3f4c32d8f3e8363048c0d88fdd05ca0b9c7ed8fd90416203c112865b24c10896105880f024606c47ee82e71fb20b947ed822714aa048c071843c8417047c7e9812303623f741748fdf05ca3f6c1ca82e71fb2089c16c8aa8836306c47f1820b1fb2048c071803304fa110a0d8c20b1fb2089476e8065023e3f4c09182f31fbe3e140d8808705b213643e587a105120d9e1ef8fd485133e147b38fec844b047c7e9812304163f641798fdf05da3f6c1ca8fdf1faa0f7c7c2881b05123f5a108cf850cd24224799420b806619e47c281b1023e3f4c04382d90246038c01980eb08763f8c33491dd068a299a0d8c11f1945048e019820b024610ec7f1412382463fbc015802501d6082c07280e703623f7c1128fd9023e3f4c16c866909b2244a091c02b004a03ac10580e501ce06c47ef82251fb201a408f8fd3010e048c09082d90066388c4708aa11fca297c10888370e721a941eb8fdb068a089c916880f1022498c42c87c7054206ac1b3421181d606c41088fde94bf388c0758121024606c47ef8aa11fca196c3388a5f1fc52a8635182110e71297e015802501d6082c07280e703623f7c1128fd9023e3f4c16c84d112272f6c04391dd068a2a82470c02b004a03ac10580e501ce06c47ef82251fb201a408f8fd3010e048c09082d90066388c3c4878b0e723fac0fa86a31fca134c2d287cd10be0d9e31e8f2a84231e241b383d684170844112811f024603e42d88fe709c213742e2820b09df3e3476e420b9fa603e47f384dd1fca13847f585a509be3fbc0ee86831faa03dc7ee8fd901f23f9c26f8fe30cd22df4105829315ca00447eb421183623f7c108835914bd084600f821109ca13747f18fe701a211442268edd1dda0202108c11f1fa6021c16c84c7044a3f6403487cd10be07cc7f28fef098e021c16c80690f9a217c3e58891100608442d28feb09d613847f18fe70cd20fbc36884f908f508462638033003e11fc23e83ed091e108c7f041f3898e13b427784e91fc63fac4708fe4836308947ec8069023e3f4c04382d903e608442d881b1098e13b427784e90f9a3f8c7f58fe510be23862d288e0836308442d8811f1fa607cc1128fd9010e048c09082d901d6388c489865b0ce23f8c79f8fdb03621a9c7f58fe509ae16947464f3f85b2089c1ca92611593203c554d263054106c635286a70dd21ce40d88f3e922700ac01280eb01ca08442d8811f1fa608947ec8123024200cc41b891315523f92489c03304222b24a398fe30b62047c7e9808705b207cc1128fd900d20484091802b004a03ac07288370f9a217c1f7806901d6388c23f85a31e7e1ce435289129e7f1e1c3044ac9842216c408f8fd3010e0b640f982251fb201a40198121024600ac01280eb01ca20dc3e6885f1fd62b247f285a51e5711fc1f788b695933f4c554c0690d4e244e4898fda906f20dc7f584d7116f51cc7f1483781d6388ca398fe309963f9c41b84d11fc920de41b85110db6181a41bc6f50d461e1c39c45b1804a00ac07580e701f203942718fe68423047c7e981f3044a3f6416c810b004a00ac0758fef0b62039c07c80e51fce137c2708fe31fd619a43bf8211116e55b2108c0f91fce13847f584dd1fca169405e87f1106e06bc2f582111fa916c67f78aa90b611e8eab984368b63047c7e9808705b207cc1128fd900d216c43e5889100661e8c7f58ac90cd210fc7f14ac98efe0b64ab647a38b6200cc9968fe30f46298c78e47a3844a3f64334811f1fa6021c16c81f30f4516c626c84d50b612aa67f782251fb201a408f803301d62aa4396875d0ec205cc33c865b1fde3f4c0f9808705b200c43e587c911221fc440086d70efe3fac56484e72b521acc35d82a6959305dc0f9810b01d6182430385a30c1606cc7ea83b304392aa609181211c4618f439c4679899e13647f391b91fc508961ad8123024200c47118283044a3f8c33ac6750cfa1ce2112c28f04490b6601582cf004a03ac33c8fef00620b6456482830dd603947f68aa91fc6113c777cfe7020a345622b8edc95930b641458fdd05aa3dea112c2251db92aa616c8aa90cf23fba554c0331ea919e616c82d71ee119ce5548fe287a719cc33c42d99fb20b4c7ee80eb00560b3c1e981031dba0b7c7ef802501ca204c7f382d91fb60b847f78033006247e418b93cb0dd251cc41cc4511fc50f4e7ec82d31fba0b7c7ef82cf01d620e41f283d290730b843778fee90270b847f780eb09c63caa2a9c78d0e5a1aaa2a8c1eb1fa9101617085570cd23cfa119c4cf09b213547f38fe31fca024c46542038ef63f540f5834501ce03247ee80eb00ea05fc08483571fbe3d141ef83c110721ecc1438f6a800b05fc0f5810b000a48447989292802b3f5427680150cb6110c1f88202802b0b4c07b822304ea48c400a8feb099a51940f4c08b15910056990820280233f641118fe30036204c40b92310466)) (q (ReplayFast.packedGroup 6 0x3f7433c816b0fb621640d9410383e63f6400d8feb001e3f8c08f8fd101d615547f481cb01f23e140818fe71fba038c30f867905d60b943008fef1fb619a4302949d0365072e08f8fd10aa207cc7ec800f1fc608947ef81cb05d20bbc17b8fdd1fb63fbc044822724e5072e10881cb043a3fba108c1f31fb208441a282251fbe003c7f18ee903e63f6400b8fd3023e3f4403382d900623a149178fdb044647e45108fd7056a0aa41ec922b1fb908460078fe303e608447ec4225801e3f8c08f8fd103e63f641a4821184223fbc0e58ee905b207cc8ee8fd8842308440f98fd9001e3f8c16c866923ba08760078fe303e63f6433486c900363fac00b8fd3004a00ac0758089011605047ed8fe509ce16e407292350d523982108c1f31fb2006c7f580171fa6003c7f180eb01c60844044808b1fb63f9417885b91fde182435486691cc20502108c1f31fb2047c7e8806705b21f1c40882111fde0bc49168fda8423003c7f182d90cd209da0f9c01b1fd6048c1768fdb01120b641738fdd1f0a047c7e8806705e63f7c0fb87cd10be06cc3e187fb0f9620ec3e387dd01c6042c0758fd507be07cc4638f7483e707dc30086090c161dec10e8161078106ce00b8fd3001e3f8c2d185b911763f92091c3eb00363fac0078fe3004a00ac0758fe709c20c0a081c025005603ac07380f901ca13847f3401b80360a247ec401b82463f740078fe303663fbc33481f3023e3f440758103087a0d1400d41f3801e3f8c08f8fd102160b941748fdb1fbe0d2411293128367072c0d98fd4839702240458fdb0d4e3f920d9c1231fba0bac2d8811f1fa207e40078fe30aae0b640858a4102fe072a091cf850207047c7e881f9001e3f8c2ab82d91dd24e14aba8436802f003c7f1811f1fa2019c16c808703e20a247ec81031fba07cc7c2865b002e3fac2ab84d70f9a21343d1401783663f7c0818fdd024603ac00b8fef05123f6408f800f1fc63f443c5821119a63b747ea92ad1179084600b8fef03663f7c3c581031fba048c07592ad010e0a247ec811f1fa207c40818fdd1f0a07cc32d82d923b906ce0818fdd05123f6408f8fd1069206ca081c0171fde0a247ec811f1fa207c4043800f1fc60b640858025005603ac17585b10422039408181071dba3f547f3817f099653bc4128feb068a0d241b28fde8423005c7f7800f04223f8a0f9c0171fde003c7f181f30423138c18041f39fba3e1408f8fd103e20b64043806704221f3444982891fb207cc1a48fdf068a048c00b8fef01d64c247f583d7001e3f8c08f8fd10aae005c7f781f10066388c3bd85ef0bda168c2d28fe5091a1a7c7ea87790c2212947f34211823e3f441448fd903e60d247ef83451fba048c00b8fef001e3f8c07584d726123faa0f9cfdd02460a247ec800f1fc6047c7e881b31fbe07cc6698edd117a3f520f9cfdd03663f7c7c280171fde047c7e881f1010e003c7f182d9021603ac93685570aaa3fac7f4931d1e4a4b920d9c1231f0a005c7f782891fb2047c7e881f1010e003c7f1806705b2009401580eb03661f143e588d9077a216441d85571fb63fac0f980e50d4e3f941f7847f0b4648d43bd8367078106ce0078fe3023e3f44012802b01d6131c26580e51fce041476e890b1fa9048e7c280171fde0a247ec811f1fa207c40078fe305b2042c07580e305ee0bc47ef8fdb06920e5409183bd0366135c2d18feb0de2182200bc2891fb2047c7e881f1001e3f8c16c866909b2005c1088fdd1f0a19f41a488e11fbd084600b80e3001e3f8c1448fd90cd2047c7e881f1021603ac17282e91fb63f7c1138f41072a0d24202855505ba19f47f58fe9101e03e43f68fe70a0206ca00bc00f1fc60a247ec8669023e3f440758673002e3e1421e8fdd00370d249a48fde802f003c7f184d905123f64334811f1fa207c4043806705b21f2c3e69231109a19f436a8fdd0422006c76e8017000e10dc0b092248dab047c7e882891fb2003c7f184d903e20b6404380670f9648c4334829128ee3f5a33ec00f1fc6136408f8fd103e20b6404382891fb219a48ee4673801e3f8c26c82891fb219a408f8fd103e2021c16c834523ba10f60078fe3023e3f440858025005603ac07380f901ca3f9c27084dd1fd623ec7f2430386063fb21f5c00f0ce50a261448fec877b047c7e8808700ce0e541de8fd486073bbc0724289801e3f8c1478d14801f047c7e8806705b2388c144843d0cb620dc0078fd90cf63fbc7f683031fa6021c0f88a550f961e8444883eb1fbe0a2c7ee86fb1ece0ed436a43eb823e3f4403388371c4610f40078fd906063f4c0f882d9010e3fb433d8fef04fa19f432d8289068a009401580eb07d6244a52ac43d001e3f6413e8025005603ac07380f901ca137c7f3491387ae1dec3c686d509d620f407280e70f990c0e09281270ce9003e08f8fd10066003c0fc931f1fd5003e08f8fd105120d247ef82d9087a196c41b88e1068a03ac00793491fb9003e00784ed265d003e16c8f85106e10f432d8e851fb6047c7e8828906923f7c1a283030442003c04383d91a610c0e7f780330dfa46e47f3400f9f0a0884181800f224e208a470c2e905de3f747ed8f851d0922de1478fd8906f00cc263843a90373f7c9328fda8cf3047c7e88025005603ac99b81071fbe4aec1a48fd8887b00cc21f4289a65e) (q (ReplayFast.packedGroup 6 0x1b43e387dd0f861fec3d7800d01a203147f080f91fb20d248ee80b90cb611443018fe281f3003400b8fd11fbe07dc0088edd00ca004c073806d0f861ebc0628fe101f200e401f81039fae08b400980cb0192004476e800f006e0fc479b40f9801a005c7e88fdf03ee004476e80650026039c036800f01d603e491240c580223b74020801301ce004476e800f01d603e403d406d9fbe3f540088edd010e3f4c00180171fa2003c075817f1e624dc2006c0171fa23f7c0fb801301ce032c0088edd001e0d140368fd9018a0224045800d1fb63f9411a81031fc2554c7eb8fd502fe042e0b292392541040e00980111dba040c7ee810708ba3f9a081c0c5010e3f4c0068345002e3f440088edd001e03ac7ea83df1e624a22062c345002e3f440fb801301ce004476e80650f861f1c3fd87dd020602e600b8fd103ee004c0088edd001e03ac7f381071faa3f7492183df1fa63cc44ea406d802e3f447ef81f70026039c008870d1db9005e00b8fe3001e03ac531816e802f003c075816f0336003c075817502de3c640bb83450026039c06880111dba388c00b8fe7020e3f547ee835b06b20d7c1aa8fd91fbe4e3416981ed0cb6092200bcfe90022119c76e401382163f8c009801709d62daa00bc0171fce042c7f180111ec23b72009c0171fce004476e801308ba3f82009c10b1fc60fc40858fe30876005c7f3801302163f8c036811f1fb23e1427684e51fde3f9437e808b087e196c09182211fbd005e009810b1fc601cc036811f1fb20b4c0088edd1f0a03ac26f80171fda010c07282f11fb602e4742865b08c6031205cc01702163f8c03984df01d63fb402180e505ee059a00bc10b1fc605b400b8fe51fde042c7f184df01d601cc0d9816724ca3f6c08f8fd9044e004c03682d3001e4984407881724c6216441e82a10da21bdc28b848f08fa168c0d580b88367005c7f2808b02163f8c26f801300e601b408f8fd905a63e1407581b31d0a048c40d41b382163f8c0b6c65b1cb9048e009806d023e3f6416980111dba3e14032800f01d648bc8ee8007068a0d2491281231fa1059e7ef81ed1fa9005e0858b248027059c7e8810b1fc601cc03680111dba03ac7908fef002e3fac26684d31fce3f9492480131fa9005e7908fef02ce3f440858fe300224c847f081fd002e3f9a0b3c00f01d605bc78c8174824f005c7f5412582063f9a08fc11f05da3f6c17a8fef00da3e147f686fb050e0a7c7eb411f823e042c7f1411f82063f9c03880eb09be3354072410b82163fb2081c01104e501b67ee806d1fd903e61b08fd480db082c036804301d6197c3308fef1fc60bac84c406d80223b7403680731ed901b60368fef008600440758103023e3f6434180f9257a03947ed84ef05d202249308fdf1022004476e84631fc24c8479089011fd5047e08f810b1fc5048e0bb816c823f004476e82e7008603ac4658f5a8217004468a410380223b7407c8f6d002209e476e40f980223b7422b8f5f1fc501b602180111dba03ac01282eb1fce03942768838802b215c40f40119dc20a547f680f91fde010c03680151fce0414075801109be03947eb88b71fda1bec1678f851faa197c111827523ca204415588231fb623341778fde81f33fb4021806d002a3f9c08280eb0022137c0728f8505f23f5417882f71fbe0f7c14a92aa802300547f381051fda010c7ea806d01d63f8c07c80111fde138c07282f505e20bdc7ec8fdb1fbe498440888230c823cca008cfe3002a3f9c7f682951fae3b1c8de828f002103e60828fed008601b407586610cba3f647f782f524f5005645b8fed001e03ac00a8fd125be11947f440159fda00542278fe2802b3f540f582d300d23fb437f8f8503d22c1c3e587a1119a3f7c66282951fde00547eb400581f20d8c1a28fdd1f0a003c07583571fbe0f7c081835b06ba0d4c7e88f0f000a4fea081cfdf1fb6023c7e98395121a0dcc4da40f982fe3bd2062d1c31fc102f635d82cc817307147e9402b83de4fc2012c10709e5005e00c801680374ad47ec401799aa03ac00b82eb25a1005e7ea8edd1fba004c26380eb01ca005c7ec80250056080c05c861f2712006c37a40b9898e03ac303402b9dba05fc7b78fec804b3f5476e80171fb2131c07580130f16181c76e80eb0c3e4e2498e801b8cf652a47f14017802605fc05e80c3018a003c07588bd12160d147ef886707b2005c30593891e7a4c74400865b2a61005e3c584c70c0d004e17a82f71fb2242c7ef400f81d6388c01580250066047c7e8800f1fc6005c7e98125024e004c26384d909ae13442658fef1fd63f947f385b9091a1a8c39c8787028a3f549f982f505d60bdc7ec8fdd1fbe08144858edc8027048c08181f31fb2003c7f1811f1fa20b640d9801b03963fbc33480131fbe0ba41778fdd1fb632cc9308fe7102e21349fa82451fca46ec7f0401b81c6040c0f98fd900363fac0078fe3023e3f4408580b901f23e147f38fdd0cf20bac172816b1fde3f6c3f0866902cd072e08181f31fb2047c7e882d902160bdc1788fdf1fb607dc1a492c68367040c0f98fd900363fac00b8fd3023e3f4416c810b0b723f9404581b303963fbc17b8fdf03ee4aba0e5c0171fa6006c7f585b91fca168c08181f31fb2003c7f18669257d06ce071810300363fac08f8fd1021602e407c8f851fce) (ReplayFast.packedGroup 6 0x170a486c3b724fd242e60f839f163d23f61cd8c7491f750243ab8cda91df1a744cf48e79b82379a23ec63d08f9238e3a790bc91c3113c47148d983d6275236ec6b50db920de41b8830904b037c41246798b9e19e2124c7270491140608385008c3b067c47244b58c3a12d246bc2a914610036083800c918f17549f648bf8c7a569a45ec3192ad507260e4954e91771ad4aa3407180e2554245bc6c120f9224e2e8945690c717249dd485f8d6e4d1a42bc6b52b2921560808a1a907b133c9ea48398e9e47f241bd49527cd20961e293689037175c560417d82fa3d4a40bc6b52a050ff61fe9454902747649a784c0824b16e4092480185a63b7a3fac19d11f11fc63ee88111dca4dba3f6c0cd019e53ec789811914a51f860ff92648fbf07ec3bf942284931cb439a82488fb710442be93da8fa3161c89b88991136229c46b8eeb2889169e30a85a709e211dc4d247c7946a1db23e2c51f1dcd1efe17c84f10e0d1ed642a91928f471e9c105479b8c5e4eac3458ee303651c362f0899c8e0b1b049ad41ab82c206aa379d285070d1b562fd93508d53177c4ce467d8652481233cc58f0a9116ce2d989f48ce74c6c3b346698b224eba320c5d30c5516a6290941b0b5204ac9cb449b88ee126a302c78323e61c12301d0150f791806365874d080917be2c091ee8bdb18bc2088fad0b673b8c32545b18ba24ee22bdc5d10a1618aa2aac58113bd154603087d104d5151e20f842500b64752281c08500ca03a44f8450189c64d92279c223056603b402292b889df07bc0f688e689ab4db42e044cd892203942fe8e26892317ec9a5447d8dd24df435986bb0ff910f601191b8886f36842c28ae288471ac435582f10de9101645f870082171b2c08543fd8aea51e21f7d33b26a62b4c2bb8d9a87d717542a3434f82c20d3a179c05f0a8647a40aa422785e60a0a05dc22701750f964f588a487830e6c5e343bd8d6e19621cac3b7178d0d9e2bd856f17c10646033806503210d962b8838686bf0d7c3c5820705ee0dc41eb4363881a102c6c2436199220e6c699435f85ee081c97e435d82fe25121acc12d02622d2a1a9c75d0bee1bcc3c6430386062c0c1cc8b0086070e8c96c430187560e945e9407380e653920e1c1bd038608042de42ed80be3d6421242e787fa10ea16ec2f326790b66018803521be428c21242d186824e92167c957059e04bc0998a98859f2b5c0968c5a85431b6c3cd429f89ae155c21b4289a5f61e4213cc4dd091909de0f0805703bd09d6360899084cf099ca42427380ae4002124c3fd087d091664e8cac846b37046f842258a06089434d86951be5089628182251bf108ce2fa89c2845b1ae47dc42258c8e140c6fe40b981721a6c88e4221806a0a9c1788112843b067c47c42118e9e42f4a0a88fd11de05e4993420b89f61c02102c6c104b63bca101c6db0f1d07f635a959521e24724a3d41f38d820c6438b41e98dbe4cc20e5d4d3068506ce208864a835b10640d641b1828e0d0a0d5c76d031a1f9c46e41758d8e0b320b6cce3073e2d3a0b4c169025e04c4593416996da04b462e41679a0a369a0b2c5dd1ba9049e6ed8dbf1bc9049610092f4824708040e2411f8d821b1c28b410b8d1618bcaad4103884603e602d81e481d70edc19481610af208e2065c56b1f590316392877881870e7461140bf8736348a05cc69b0c9d0276242934c811309940a6834280db1b1ca5e401b8d8a0974a574017899a07ec3e1401392aa27941da83b7155500460e795a4801f0d2443187df2751002626680ef092216940d787f50fe2217c3df847900120272006c2eb0e160c92003c6f509d21ac2002c6b926f9000e0018fd90516004476e8fdd000a3cda001c0030026032c4098124800b000c16a8fdf05a23f6c16b8fef05a63f641ab91a68007000c0088005002604240038fe5001a2c92003c0171fa2004426a84d3000d001600280030186005c7e8801301ce033c0088edd01d6041c1198fe71faa3fbc266800f02fe3fac7ec8365256a3f7a002c0030186005c7e8801301ce004476e8345000a06c47ec4005868a00347f180c3002e3f4400980e700223b741438fd7001e3f9c0838fd502fe042c928800524221e847f6801b135e3fba00dc013001e3f9c0838fdd1faa00347f186fb09b623347f581691fbd003e0068fe3099a133c7f58fef0cf64caa006c0171fa2004426584d909ae3f9c003c1271fdd000e00b8fd100223b747b980171fa2154400680031fb2001c00980e700223b7403292250072010401f81031fc1001e00780eb1c46022404580871fb63f947e9823523f2071435d85b30ef1000e00b8fd100223b747b980171fa2004c07380111dba006c7ee806d07b2000c3da87b710021e847ea82fd03d60eac4ea40038026039c0088edd00f602e4001800680db003400b8fd100da154400340b9802e15447e8400780363f7400b8fd10026039c06880111dba01943e39225299220440038275086a3dda036c0171fa2004c07380111dba022404380bf1fb63f4c4b5923a8037003400b8fd10026039c0088edd1faa07ac91d834507ca006c04480871ca5006e00b8fd100263f540f581071fce039c06880111dba019491280411fc211447be400d802e3f4400980e700223b747ef81f71faa05fc00d8f710026039c0088edd00ca005c7e88fdf03ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x40e08180af294d376e2e894588ddb3a149e246eb8dd61bb40724887883e10941f986b923a9153601f846e89cb1baca3884e526f908f636d86b5040608f477241a98352221a294c54d1bb614a4293826504a64fda7eac08105313f4e1e180d31ef53f46a7d81c51f9f17e43c841038bae15242a7852702053f2676f837507ce17dc2fc8fc5878a3db27dfc1430bae16440f2862b25862dea7dcc2d704123ebe10a922a8f7f1efc26246f3842e1bca7d6d11510c53ea633d82989f4753f40ef4f9da8ea0b9a7c0d44901ca3416080937a8583469416082988f530c747c04365a8fa1ea41b240b781fe02da00cc0191a091fae00c87ea99b7006466d452b803214aa127c019049d286e00c8a1a8fc300643f044cd803213327cbc01920f1099e00c8266839700640e542d980320b62136c01904d93e3600c920083d300640f44f8580324922012c0190049294600c8a50866300641984f8380324efa7c0c0192595389e00c8e269efb0064abf430780320c1a7bdc0192a113dde00c93b29eeb0064a7c4f738032530a7b8c01929a50cce00c83329edf00649f94f6d8032525a40dc01910353dae00c9264861300641844f678032475a7b0c01925a1039600c80e49ebf00648cd48378d8220da379c5dd0de53d762f993ac9eb70e242ce46d58032173436d86b5268616b439287270daa080c3c686ab2a1216e4191959329360784acc87129e8b00642e685f327fa51247a295289eab1b6c970878d0e5e1cb43af85bf144222ea7a9d39d1dd13d1600c93fd0be61ca43928233276d3d0636d85f31dd23bd4970872f0ebe22ec5108780916718bc3a988b29e7f12142e04f3dab02512276fc5c71dbd16d634b85b49e6f1c740d947db88221f6c38c871b220a192a799d0f9127d3c662c285b4894b00648db83190d7e1b6c79987130ef2143c28384a52a123c643554f3588ee215a799c01926861b6c35f87250e4e0c54101878d11761b74389820705de4aa2423c01910920c5442394350e4e1c9435f86db04061b74151871324ea1e323e9cd9b0db61afc79084a50e1d04d63f787d302693cc636380af05953cae13f88be847b0bbc11e83ff2b0d2176360885c9e4b03fc0f04ee5a68a3b9445d4f2180321ad436d870f1dc24d0c2a986ab266e3c6639682028a5f00c429745b5a1f2291a23ec903117e472423e43ff8e5e0ffc2da934a9cc318f4374827f1cc13c4e31e86e90d653c263ae8f089e1f45cc8b385a521813be62e584851f5e170201bc0190a56555c01b4ef58b8e17cc399872d0b7a1a8c7744ef39dda1ce2777c5c90b1e3b7a776c01925d13bae23b88b09dd317cc3c64ee78b964bca772c6432abd3b8635a9548919323241054edf8be6189276ec6e92899104e35f91d087d7104c1f54ec78032051ca6d416f9e6a05ba0d5c57903553a3635c85d127913a162ed83749ca71f8c10585db1eb9376e6ed83429c47052c9d887372b2d057e0af81fb0f4916a62ef85a89bfb1aec35645318a620d0a6f9c17f02f2380a2d9c40d0c5e16ca6f5c56d23d514c639b85309bcf052cacb4de58b924f626edc7370a99375612c93b09b8702bc0ba483f907e0f8a6d3c56b2ac936862e386269b371b049e44d93845a1ccc9d64d858c5e1a2c3254b0d961a42ec5d248e188161282256c4ad1f8e54fc8bd423b8d561ac4178823a895b12b44708fb6971313dc27f8cf896f7175c2a74b7596f62dd42f38b889b0731642048c4a9ae3189c2cb4d638e7e36ac76a40c7899e031a6a6c39b177534c63c683d6916b112445a4d15a2e245fc22291888b6b16d427383fe9a0b466c2a64ce38a46353266dc7390a5714b42954cd58ba6077a295c52b006d18263c78608946b18dc51a842299a712e48384cc5aa662c624c4cfcf07422622659c40b2715328e31b915698eb0e7c1cd8b2898b7144438947f1819a033c2f982190f250d261a4924b05aa1fc44114bfb8392547c5644be38d76191415286ac97b746643564b7d8c3e144a3f5c0910fd52dae0ff93729697033c07189fe9687360c2068d9294630334070851893bf28c44ef8b469667370c6f54367a9b216041b34b2580ce01a48454b0782c22c7a581c5f328992b96321848b0d652b8e3bb86b095af05a4534813315352b4e5fd8bff0d162fda568c1dd03ca1734a7d4ac9807a03c40c2807a86cf0d9c5f14ac581e203a47fe424f8e6e149c294824f27612b062088fff03652aa639887350d0101be260806f097921462b491ed10a211b2550c68f0c5e556254cc75f0be61e4211fc2a5047d22062b785230bba2202535c62f14cf1034a134a6389f61c1a47bc8f7249a496a52fc6e926f9295600e959094a713a4246485584ba0c5496487f710aa0b320c0c1811df1272e1f082c4886310c44e58b71025a3182520c69b1ac528d6376937c9463277c9664a1b849a096c01b49df93be286c5ac4a23a3d225ca50dc3b7165d269650d89a51515286e096812f1839285650a8ad1025e04b462f4a1595b629ac0998a9c93e30ed44f5c3b318052796a838c2c93bf0ecc1d88b3293ab40e4a9e9080936b142c38b49af842e083459f49a5934a2ce40988a5a934b04cc0968aae933f35c41cc8d2693130ea45a4421395d62b141098a68930337b44c08b9292d718dcad54957942a288a4aacce7074a2d024a2c98907360ea45a149138386) (ReplayFast.packedGroup 6 0x2cee2c0855a8ab3156459d917e96a30e8c1cc8a70939f435c1d189ce94bb161448fca5d074a0e6452d424f923e052c12793ee86030c045a84b2f8296167c0814aab992e0e7c5974a5d94ba0e7c555519b96a20e7c672517f8ab23382199c92b066543362c690cc969345fc66e839f1691464e1cc8d38a30716342ba8559156145fe1d28399166d45ce360935c92cf1b1c05389669f9b45cc8c1844b1f9945e68a78f9f089645320d6c737067e06b25b5c73716d61e028b3c05f084d456e206840b159544c6206840b19e143362ba8abc979743345e5493b927652c41da83991935231e2ba95c8835b231c0d64e8592563a120d6c32d027e06b47b84d4b876e19f2671cce31a9543be62e839b1a0d35366a69089973a0e7460e4d4d874e3532840d089207344c48774d2d9a5a1a34693495592aa0e648404e23819a40e2134c0950941095e0a58e232b2e09a412b4b9197221a44ad15127841e4f0c48b512387c24f4a5c8cb910d1a2e3288ac20f0c31441627084e31a61369e2088da69ec7319c1d08d5c96673d8c5994ff798f215f462c4ff1984e30ea674c39b074233a27f7c74b0e8e3332660c39b0742339a102c0a904092f0e18a86c1178628ca5ebc3e105312f0e8cc82591fe128ae7f78ff6941f283c51545c598660e6460f41bb8a5a17f40dd85c496172f0c5eb4b098e8e33020b3c1670d1a28f256acb0b161128f651e8ad49d0b052c74250db873a33924d4d4df1351426684c839d07362e527c6c28b0e292f765e08ba4975f033c06680d107ae3e325cccb9907460e645d74b99992e0e745d84b139356235ca2f8b9896170e945894b0996b20eac5ee4aff874a0e8c57f8b0b16120ed44754b1387462c4a86bd0d717991f7e26d87dea1af0e7466f50cd873a33725b3c58516cd343668685791565404e1d4901299831d243a58cc0a1830df41814b4388122d0a7d0cfa1299d095e12b8f5ea17b1b1c9af4b6b8be62daa580c0ff16012dae5b587909f6318d43284aeb8b1a161c5754fa182020b2247ad1a50531207640e88f51f42116c7d84fd1874e2ed25eccfd1036e17cc1444bc597b20e641d18bc497b32f641ce8ceaa177016c9bd50a3aaf6108284fc15300052c061eb83e695fb2c041ce839f07362bf2580d09f172e0ea4580509f87560e9c58b509998060e9c5d7507d8aea16046ce443d887a02026cac4091b29408e90a83a320f92f061cd83a717813fc67f882989b53552c9948bf98dde12325a6c0a70981016602c805d03c91b9e31a948307e2461a35ec1670d2221521abc35705310f261e486e728d5194620b865082b71a740ad879704c21af45fc8da916992fe634e8bf89f9f0e9c5f24bf982b618dcad586bd1b520e9c34a8bf89b53056c42f86370ec209fca4183f12a4130a629585bc969b1a546454827904e2a4e5d4839d185121565498da90b162b62413c3a720450cee3b588d510e2209c5a6833a84cf04fc13346bd82b601fc35e88551f9d3ffe22b844f1e153f3e0ad807f06da0dc4802450f92d64012283c50f0a0e03923fbc31f0fed2b363af83cb1f9d29fe5328acd013229fa7f6cfff1fd942261d090ee97af2f5c1ce8ce8a1030e7c5a94b4187522d0283ec39d19cd056e34a815a95ab2b9c2be8ad482b71a6c0ad837122b60db46414bc387320e8c5e1506f8b8e1de26fbc01f0169376634a8df696672ccc6ec50398b9a06dca1e4fe98d561ab42468035054d170e29285c9122604642e14da1819a4baa59dc3a516752ede39f85250e712aa62de87750e7129061e480e486070c0c1d283ab073e2eda50ec3a3177d18fe3b98716827f053409f46078c0e08042e1436981ca56749da42e78e8a177c885415b86e20da41b6908105ce15d40ad42e78d3630e20adcfe90c7e0dc41b4836d21020e1c469907d2112056c13f876114822aa4340868305ce287439991d90a121c3c3bb86c10b7a435a520c6c923460ecc34d8c2486d30dc41d0906f0aea3fa41b883a120de18fc81c815b04fe1d841bb921311a642241b486c915520b9c50e85091b4229021b4d21311a621ec8d0906f0e8a1d848d191ad075e29041b485c70b7a16fc8ec91412a6d422613f85db00c61b2434184eb05cf09fc3b08aa90d021a0c39382e695bb1604a404437886e15ac2bc8adc8c7f09fc3b086e1289e158e34086830c7e4c7a0adc27f0ac60ddc84c836d0c2642040ad9088a1330db483e50898d3631e2840c69b18cd41f634d8c88a0f30e9458f456384fe0ddc1d086132072158c0ad906f8d3635722b1c69b1ac9056e90988d310f646843a288eb11c617841d786c915521a0c21595bd02b6158a81cc69b1ae93fa634d8fe8a0670ea45c85021a0420e841cc8c28a0570e6c68f502199d60e6c61e50158eca089209fc13f27ed3fae7f58b2307362d02695c39b1a550da63b0851d0e661cdca8c83690856056c2b04fe98d3a0db47f450018be212242de4fe99fd232127ffc3a11ffb0e646124019827a00625d2cc25073a2e927f6cfed19cd3fde84f8b529fdf0e941d48c389fdb0e6c61c4feb873e0ea46124fe98736349a7f3cb83075231e27f2c3a7253d3f8e08c81509fc33d7c1f546ed8ba61d14376862b075e13c41f382f910153f7e1c485a09fbb1b24a7f4fdb8db24e824dac6bf13693f66495824e9faf1afc47f4ee582c2550a742c24f0a91)) (q (ReplayFast.packedGroup 6 0x36666cc8aff22d1453e2cf824e91c3278400989570b1a1aec3b682cd11aa0254430919d169213e44704a39a1fe28e28a3d3e11cba1c3a898c56916dd3e568bc8d159a2a3e4c22b91469a2b118c2248f9496872bfc68a869516852b9e573893b12ae103488e415182a2017a88eca0f13c2004c4ab94a524ce163488e50a580aa46f485280808a77277c49d914f0a7533762059131081a464a654cca9076e0ed466e4ca999320ecc654516d92ae02e44f04f7f9efe130a8aec5a1009245628a7c12f002513ce8ca84f2a25b16743155119a232079257bc6990d1e2bda576c32f03ca2bb40ef9119816a03340e250ff873a0e8c6764f65978a1a5c811422b9f3e43a484b822b209936561e7801315e245621b1c3631b2936360718f649a7b35ec1cc8d3299eb21c44ab893b21f2506c69e8cf50766363287ad42111aa408c4e790f90ca5239e13083bc8a0300d401983f705e2096403685011b85088611088e6a1e317643a092f2a15b348c6b683b1199541ae06780d10de93ed6a8881e4993b0bac192493584c21e5a122c935048a0edc64e8ce085b70b6c23491191f69345634a869b1b5d22d645a912d20d645b42269160916b345445a9169089e4572835c459088e45ea6cbcf9f22aa11448a7464b9a5e0e646bb40b381660b1a29dc95713c224ec835869b081a14ec43a8877115623743b387190c952bfe57f8d971b6541ae4f0858112750bc635c934d05e21aaa6cbc409081a365a57fc40b081a361a56ad06b17cd0c0656a8aff235e0c0284ac5ff1b8e08d48f1909495e32bc485650c799ae05846e9506b873a34227b8d14b1f36118c8ac4af98b6a2d22578c69d0d362bc2579cac707322ada576cf71044241aa573ca0f0d1e255a570d0f110ae1b64a864adb95e6161c5734acf81be0334192479b95c22bb456d8af315f22b3c3cd8afa835313cc0d445c38916170a835c73511ce3dc26f0d28d1bc1370667d839f16c5239e241934c846b370411a88e70bba375a0d4cb931ba62bec66b8d331bda06a46f14fa5a4ce1da26d2cfa508c936566ca8db09b1f36942048d8e9b03102c2068d8097ff2fdc34c8bfea0532abc1078b389f8f107c2564fc194aa01ca7d2d20f08493d0e3158625020e4d0477dc4e10a2d00267888fc71dee3d0c77d8fc1021e0022742d0ff08a243f24eac9d5030a40a2232ce8520d611ac22f84651f4923c686388f1297247f27d5c513083e41aa742d06b1d0a118422c8fc69d0b3eac233916c950b518c5f385831509280687a8a011f552b4656883e68f8348d4742841e8497011415988150f82092a47fc6c311fd41ae835923708b611747e552379f86118c8c452358bae176420f4dcbaa7a3cb2667cd271bf62bc466780eb1b9548568ec9214a46347649f08802a15b2bec34c8af2885f144c21750a1a3b212b23d8c6130f613fd635d89ee892b42b485084951fe948b61de8f752651489620f8f75269948569f086b29b3346546cc8db7291e37b2532ca651f95001e00386ac85e30bc4153506ba2e245a42348fa680bf017c2124a6594ca41aa908d1711f96431c22e8e5d2311483e1f8842e94cb05ec53241518066008c0a848ed91da145a900c0f305a60bf441187b3102254ba40ec03d0076000a256c81d095947f647893948f631ec42c4856f15c11ec657685771b8d13ce6f6858915f512c611184f30f610596863842f0a2612c49af412782ca049a8f9d32b27c241b28f7d3051e3a1e428f1caed02c233226f7c409284d2e3e5c7839f1a51371627b8d989b7f2e4c1cf8d32824f37146f785e7024d05966df8165024d4776071926aa37f13e48df51d78d2613e4428c40910a147560978ac18d1618bc56051bf881246c621a8850912b22543b44d4f8e921d146374d3f9a7e10446a751ad85ea1e3a555c411180d196632c8aaa993f326c64f8ca10fa232628d3c57d0c313cde79b920e8e0f13ec10589170fc61c1cab882d703de48f28bfc56b1e65436e2c08f3290b7024404682ca85931b04048808d10b60b225e9c9cf0afa28765e9839914393c9e1cd8cdc986b3c9c61a48e98d8a1cf4a44430991d20c24adc80e49f0716047c14c658b0e15d463250d78aea33fa7cbc10f01753e0e2ba8c549ef33efc5bdc14316f53ce67cb87129bcf050c0814d59819203541924ce39ab2338a6b2c27305992dee2e981e50152284c334859128962dea5e9d0db17a535766ae92dd1a81169e2ee85a697970e8c1d08a6e97732a442be8a94970b171c6cd4abb8e3a3ce2517c20d04cd0d66517835915752b660a4813d1f0501b62628f7500d91efe3df8dc28c632e143188c0495af0b5c7d7416995ae05a456c465397960e641d18bb8827350c436286530e6a04e25c2c3a1246d2d561d08c0694cb42c4973957720d63f2c0c2910282734c0c09c49a78e82522a47dca8d074e29ca32cc3a507322cb231cc403083b3f646f3425784c2095a133cb55042e2e1212ad4310d8a18e412a8659083a099a3edca651ef2269c6b247d18afa1f6a199c74911f50b6634d87d0805b00b416c42578666095a5b5c73116d5095e4958256838307fc0e044138a16104a279c2d309e5087e078821e9e3700fc9b842d980420b620fac0f71e3500260fa8008861b11a41864b8381e64a8a5a9c399151518c61d38bb0880f101c318864a94cb2d4c53282171705) (q (ReplayFast.packedGroup 6 0x18e4009858b01d6237444f89df22d60912075c69b0ed9031e1c2837d018e03ac69083991ad503ae06380050c060c5412c80bd012a0df41c180eb07320e9468d8d2302da2cfc9098dc311aa33dc4308191004e127c79a8d1c8323100c208841d1a0103ae6b68ce5195e2afc0758d5a82db0e0c68640c7870a0df41c180c715e605b41cc83a5042e329469b8b450ea2539c2d785650afe093c684416d95e632d46bf8ced06523b946af40c78b0e0df41c18603000a0c5412c80bd02da031c1cc8191157233f4653919f11ba227ca68419187320aa44fd91a311d6484c2f288dd11be1f9c44f88411562085c0c8861907c626ec41e40c786fa0e0c3018005062a096405e816d012a031c6ba8d4919de32dc1cf919f16b22354430815d004e127c79a8d7882bb0df42018411083a355a063c37d11d632b41be83830c06001418a8a3304b202f44fd88eb157a484c46e889f11a620ac46a88330bbe17942f185db0e8a468c1c2816d05360aa41e786f7018e071c670832904720e5c1a5815d05c206bc3f987a111220bfc368865f2271031e4aa80c7073e0ca45a78397034e09bc2a440c7966a26cc4d8820f21b2031c30c416d85520f3c057891f0cb2162c8cf88d311ba468444f816d07320e9410b8939168e24dc86c86170c324fa48d1416d8a5227ec8d18a110bb61b246c9816c8c7342b44a789da8c070e141be8a3921820df4338860321820014570837d20462c2c34680270c7243d2338c565049e2f4a301c0051fae430204cc09917a915262d0841f19ba452a29dd5891e21001649a80048a5333bc1cf8b5889eb100c3df44f38ed61af43b444ab9a520e646b94495852e272a07cc0f9091a2b8a1fbc23301c906fe0df8399073e2d5a1fac4ab233906fe5a283a519d901ce1cc83a5168901b631e92470ffa1a02028caf300a215b42ac4051837e2dba002c05100e60e14002838300da46949bd91a5028e1fd404080d1028e052c44384410b3a22d2036c05100e60e14002837d070601b41fa849504b20fda24ac2250e820d0c39a83f70d760f4c24a936714261f0224ac3cf0ba6365c00984399f4627521fbc3cf0806089488e94290872365a1fac073083a0fd2036c073000a0df41a0814b028e04ec24a805f005a107c1fb84830d72044c9a6842320d64664271829900da327224ac07302960fd61c28005044a0e0c1be83cf15ce3e7c8a684610b3a4562039c38306fa14ec8d28297052a01ca1e9c49926021aaa178c5cf0a51092635d927884574664124921484431ae49af41e389be5612002c05107060e1400281e30ba646940f285d30fea052c89641e3800a0a5414b838306fa4694039c0bd0605003624a95b3094d0016002853b00a2174c9e7400586fa0e0c1c2853b0442093c2b280511fb2174c00680050806071c30587410c7a0f3c0398241067a1ce43a181df22da53f41e9822a80e70df41c283830a76088412780510ba600340f18005068650e419680f902e242ec03980370c3e0bc41e9c60321fe2ffa178c3cf1b2e27540094221800a107c00680510a76174c31e822105e24f5c212400d87060e1429d814b0e82051c19f8341000a017c2ce83f52562107c1be81131b4a0f4c0064439a5864dea178c32d0e6a078c178848501f1001629d841d07060e141be8005079e16741fe85491b2a27843018a64800b0e1429d841d07061d041a0833f09e6167427a88f107f610e41fc86710cea0014ac2829889e70e1429d841d070613ca341c44b215113d62ce84f48a77014429d837d0b9e1d0452a46038d3a1a6c667453b8a76107c74680508a770df41c28383079e14ec2a4c59d07fa3dc2006c299001a1a0a27ad1b911e113ce2ce84648957156c57c8954894f431c57d4301a6ce187c25385bc837f0e946aa41658ba24bca028c383070a0df40df822502ca469414b8295051e014418085a10296529a180c1c7066e093c0249117203a45148998045102a0acc111860280a3167c25591a50e8201441a194390e6e1cc439a832d0a96152402a87771eea0b3411d4051879e12ac8d282250e8201443fa808122f2033483592f7164a0c044f0915909e64552180c3cf044a499c18084f50b1a1164009915489eb08943b488d5114e0c042c68aeb0b0e2b6c6c28ae88603445c8c8901d228a440c8c48085056629b4277883c837f0e0c1c2837d02ca0a5c14a828f037e0c049d8841d125613d402a807286030f3c8d280490b420c041a184f52382058c20f8d99133e457488b9145203a02f41598a088603168402481c7079e46943fa90f1083e36644cf915d222e440c8a295a5203906fe1be83850706059414b8295051e12ac0df834309ea167c39b85490a96175402a8fc0837f12ac1e780510fea020406681bf25ee167c3d88da104de253418089e10c1a4252180c3cf133e45648c788e1060125363a0917889570f3c02485a10a7643948ac87db133e26020dfc119019a06fc7f189910b3e36844a68fad0956218a4eac9d51b963c424cfc69d0d36267a07cc0f915d905961c283830b3e05924c0c699130129563bc86bb060505961be8383070a3e6c3a0917922d24c5c52a957d0f6236540b283f102e204fc81351798baa4bca8b4c51308c93e6e1c2837d07061d0402485a11f563e6c825c5d925e53e6e02485a11b2a0f3c29d8f711f3643940a881852095) (ReplayFast.packedGroup 6 0xe0c86080ad00a2005c1c285cf03a64b9c3a08225123e37045c7800d08160a5c7a18543140100361b681d3218202b41c282250706096402880170b9e1d0418d92e71b822e3c205800d092a50b45008543047d00362e79199057a0a6447c862b0a8600320e9d0c100a20cfc12c87410d8a56ac12a91c50e5a4d520d4c5130b3e1ec48ca9188814316741784051a18209641a1836d000a02b40288b6b07060cbc0b887352b560e1400b86bb0352028414b83e1017906a63a08de504ae074a056c36d178501ce1418227235901461c290c104b2005c1b6838306860cbc0b887352b5600141be87410d760eb48cc82ff052e01440d482a713aa2bca028c7352b560c6c6df80ad00a201cc56342ff97ae02f2028c29700a2409a178c225083e0ff457f9170818f3c8411e80c70e5a22ea0d6c1ad1af50a9e255868b0c9509ce6cd86c103b60b32124c3991a5e33ec5608d08847f09cc31541cb8bf20f320dfc59d1dbd06d600b837d037d02b62b28b8f00e602b204bc017012d037e15391f901be038c37886090f2902ce1be80b2835b35cc0da8d771a8e2b046aa415186fa0e14059c017147102b65ab8ac71aee351c8ea8d54814301243cd859b204d022635686af0c86123200bc01706da001404486e917c618f43ae86bb125e09643a080a1022622fc14582cd015a072c08d93f68143005c1b686bb000a022452f875d125e096445f890309ca11f41fc807180e20a2c05e40718dd22f8c31e875d0e8201c419f805719b501c637495bb0396028403885fd2899022605981ad02a202220d6c01706da1f4c00241518e82005c35d91a904b224bc07cc0af1e620a940b181471d8e044c241850126e902263a0801706da1aec05991a907061d9407c825905520cdc044859b0092092414b828b0eca08949089117220644cc7e58151007e233c0788a65100e26b2044c3830e82005c35d80b3235224bc12c8765287206b41a180891dda0924145823f0b3e0bfa124c01706da1aec1c18259059a092409fd19911e902ce00b836d000a1d041be86bb0166522c12c813f1b361b6c18a8a330e260b34151936b096a0f343c9413f8eca005c3a086bb0166522c1c1813f0b36012407c82f1052e3eaa178c01706da0e0c12c86bb01660b3412480a3015246647ea423b8bfa270a0d5c487029b1bbc355413f802e1d0435d948b01f21d9459740b3802e0db435d800504b208ec05986db062a359438940b387060df4059813f14ba156a09fc37d016603e41fa40b387060df48c1837d0e82005c1b686bb06360e0c11d892f04b2053405982a5027e170c584812b01f20bc43b588d310f6196448f855903560c0c8cd820f23fe2d3a181c399135d08ee1be801706da001412c83430e621cd4181823a875b1aec05986b10d5a008c5fc423b86fa03e411d8b3b07e90c0e36d8203117656dc3c642f197220e7c07542619e0240b47a3817b20e508ee1c180170d7624bc11d82f104b20d0c39b95450a9508ee00b825906861cd41b686bb000a08ec6cd86db062a1724a7b86aa8477005c12c83430d761cd41e9874104760a5c12b8531085d095e29f87788477005c1b686bb04b20b34891824881f3005c12c8796802f0db400b80f911fe430207cc01704c2239c00290c104ae437c8f480f9028e0c0a07cc8e704c2095c86f86b70c6e4a441a1873101f21ab48fc878e81f31d041a187310e6e08ec1f986a70dde522407c43978f0e557c3554303a45a3dd415386f110050bfe0a68fe1027d0b8601784252701097e2858596847335842b58d56835f1d74374863d289a4d5c0d785f90d120f348ec82ef1e2506be374875d1dba0b743c740eb8a8a34b2063c6b50db63b843879501006a09e200bc01707061d9406380170b9e0db400280eb06fa0c0c0a5841d12564c5cabe81df17b21cc49d8825f223217cc01b40eb802e0e0c3b28e8d018f453c860401786fa0db400283830eca06bc0ae80eb0472012435a87410606522411e87310e860d0c09580c719c6005c3b588d510e20e7429b8cde818f1dac46a887107320e8c50e80c716a21bcc5de429b8e963cca11ec6db047a1e3211cc37d035e3f5c18140eb86fa03ac0d7c37d070608e40d7424f86520ec43d242398e8208e2122c5f31eba3be485a4239978a408c4e781650ca622342da41af86fa3d9481189cf17a605b620687c682bb0a4477040c797d6506c5f04017976229cc5e8941f1799001649a800506fa005c35a89a706060df40638005002e0e144f086b5134e277c4ab838300262e148b98ddb1276160c097869b19ea291a063c005002e0df41e783830e82057418a86c122e6031c2ad8955123e10342c1866b083e1e648a5415d86fa0014075c303018f174c3a085ac802f0e141be80050706180c12c8315018e278400989570c72162c07588dd113e005c1ee8399074a185c4ef8dc302da534467e401786fa0e0c00283850c06096418a80bd018e27844ab86390026162c07588d510c2025400b8cef073e277c6e18d4902ba009c24f8f35141d005e1be8383000a0e143018259062a031c4f089570c720cdc00b83b70cb2370c65482d90c7205b62f08244802f278431c80130b16255c07588dd113e06441548c97136626c40b683b90776071c6e1879d075a32a43e48215002d0646ab885e300c5005e30c861709fa005a0b6c9e112ae)))) (q (q (ReplayFast.packedGroup 6 0xbf41f6847f10b22082181d44311ba227c46d885311aa2184453832e8577510c46991a101f2001409f831f0ab20c0c62486c105750cbe002832e8ab3510c46e889f11b6214c46a8861114e001409f85c312c90cbe2e1830885e31ad47ed42bb84ea192a07cc38901f105b634b833c82cf320463087d118a5052e35a94ce81f30dc43cb816702da03e419e86970cb103e60b687970cb21d9409f816702da0ea40a5876d11ba227c1cd866b027e2cdc3b2814b0b6a03e20b6c13f02ce00143cb892d0b0a05b463c8ff7190a2a5c6258b2328a6449c62c416d8d2e21540b48c5d0f46313a0b3c005027e1e5c346816d0d6a4e8436c926702ce1e741d483a7065e0aec4e38a2682db1a3409f83d907522c843b2814b000a1e5c3b688d510e205b4a298b6916be102450b416d8eca04fc1d4814b0eda23541ec8b2102da0bc42ac8b7082db0ea43b688dd113e236c42988d510c2229c0b685c316b51a36002813f0f2e24b42c286b527421b640b3879d065e2c3418184110d1a0b3c5134585800a24b4002813f0f2e1da446e889f0b0a31e47fb8a9718962c8c10794ca8b0b00142c244fd92161d247c18d2511aa50fc4a1429b881a13f209fc371000a1f0409f87970536196434e8c848f831a6c14d47a38822289a14dc29b06360ec214dc389053516163d189431e6617c214dc0050f2e3fac3e0839b07520cfc2c2894b05362cda3e0c0050be2180c78c89428f7f2a7c6308f1918a519ae1d48b6d14d23c645b0454b874e152a2c2c94b0b0a19aa3d1c6030b0a250a3cec31113de448c163479b820a145a3cac31d061620a4072413f827e0ec436c9538827f0c7c1d888bd116e0e2409f46e58dca1e2c9da8fd28e6f1c5428885090e1f3f4c1f346438d363762061d4f30185149e35b870e8357190c0d543eb8a4e0faa1b4c08f06d10b8e17187de8b671a642d940378a0200da398c73b1ac51c3e0718a348e1b1d3c38646f3838e2692378c7ed03811ba645386f1074e1ba2378cc531542323a374cbfd15422f7a184c30916411b460f081e5023253ea191c72f2945007e08091f707a6007ca7d430fa0121e32063cf211dc21b6c35a8319061e0c8c3878f85078e1e3c97087250bfa031a35ec8db0f4617c231cc639189d1a261d4839b168d0fdea0385d320020fda33ac39b19ed19ce94188d50ab219c61cd8d008ab3229c2ac466b875225fa32cc39b1681069e0e3899713320f640bb920b1a9e069c637876926ee15c446d88dd18ee1e9c44f82750e0e324a18dc73f06350ede94188db0f4e082c1e88c23076e3032325cc4705cf478480f82e684e7315c1398a948c7331f43e88c5c8c07295c1cf8a8a8be32c6c1cf8c1a86371aec18d45e39212241454d87071529170e550856b8b0e44dc27b840b0bbe178424b92bf08d9156e3e88f330e96332a2acc4111e6d152e5438bb517be2fa42c2829a8a93104432745458b0e44da17fc76505fd14fe6c08d8e87c70f8c1e94531a8ea4062294c1a30959140604780930b8113f62c094ba89cb160486b44b59eea30a2255c7652a2d129e2f8848910c5127e1cc8c2e892b28349c584878d925502217c3a9166d10763998ad92b2d0f2e32083cb06e90fe62c38dc887eb175c0a481e487c753ec1eecdf712390f4e2e9943c8797041c77d43b1800a2bf20cfc19f1f690eb6ac081bc875700145894385873a30821c1c5251c46565c9bd93f9019e2c021b6c73d0d6e522a1b3c39b17790d0e5cd839d18350a9e46d87a711aa218415340c381862e8a19fc3a907362cb219ec00512890cbe8098b1c865b160462e430386062c6a184c3ab07522e8a181c3ab2acd0bfe7f2836685e30ea45b242dd8b0e2592160c84f267d0af60028920826f088c09b42a79162082c23b86c910050a0e2c0809e84e71614799426d8812480a12cc7490ce508de2978236816702cc5fa42578796290212ac4e309c21e4a124c6f10dde039211fc8991182394a113c6c10611086e48a87071595072e7e5821b203906d635a93fe8297290c2c58b66828f347c67c8d270fa2341a09dccff0b6a33ca07cccf11a0e34048148916816729f42c5857114f1025e1e381bc80e3232448b4017904a4f7a002c3850009003637495bb1dba4d5c15181ca800b06d407c8005067a01c40594005847e06d4006836d000a0e0c00b837d0166096400d8dd50686051c09d809704da089c0a5423f86fa00341b681af000901c6006836d000a1d7435d86e9109656ec23e937d1f1612242458070844f1d74a2788310dc20b74340400d870a00320e9c4ff236100360da800d01f31d040b280b30bb2228c12c80f8835b1afc36d93430a0e3ce20d4d0a50531054643e85608297107c28980490b42366209ccd9f086a36d2056c6b10d561bc49ef40a19b520fcc994400d801a02b40a5834102560e0c1c2801706fa054409c80a103520c5413941a98956012469e8249035902860568341001a054409c814b07060e1400b874101ba0282056c36d000a054405683151dc102b600b836d070a0e0c0a88259001a04e41a1832f02e206a4006815104b20d0c196873106da00141c187410ba6522c03982c103c90146a4c949e801b005c1b6838507064304056805125ce00340d482590d8a0954a9691c4835308942cf87b10352129c858400da18202b41c18385002e074c050837d06da) (ReplayFast.packedGroup 6 0x298c1058a9f09b63ee2005c14b040a000413982a907b2059c0058103873633f2005c76d11ba227c46d87a7018e071c2ad8db9140a281c6d68cbf0fc6245c531820b0e0e0c9c26d815f06050006081858704e6002c06381c707b20aa494188d510c2236c3d388dd113e040c09d88d323421d1436680011056229c203813f09fe1c0440581b5064e0e6c3be89b7053d06d61cd8c988017031c0e383d904e60aa494188d510c2236c3d388dd113e040c09d88d323421d143668001180e306c4868c4480031f8c48b8a632732082c2ef85e501ee0b5c17e922b104200040058859122211fc9c7413b829604ec627839b19f104ee94188d50206237444f88db10a6218445385c2820704ec1398205036a319406386470aca040c2c681432b5d06d610281b50cea052c1028273036a40ac94188db0f4e235443088a70e8a0f6406381c70d76102ca2284f9141a02e4316880b0d921b3c92b849b0d5506d6102814b04e6312435d8c7d181a4a0c46a886118460edc88386c918f64df423b8cb2827706d4139814b040a0e2409d419191ba227c46d87a711aa21849cc8706827704ec11e858b0afa0e6c557413b87b20aa411e928311ba227c469882b11b61e9c46a88610e8a031c0e3864703220e6c0a38c9f064e1df410d8cf1155a1e7c09d421b8b6a298c9cc820b0fc6245c19f821a847b19cc33a41b584e60aa40a5820507b20e243a2823d036a162c5dc41b58c721d1411e928311aa06d494188d323421d1436688dd113e236c3d388d510c2031c0e385b514c6178c9cc83b70fc6245c4bc833f85ae17947d742739352081494188dd113e236c42988d510c2229c06185c304e60c2e1d3956284e74a0c46e889f11b6214c46a8861114e0cfc1ce8b9a847b09cc6244205847a0c6c11e831107ce0e240a583af018e08142ed93c5086e1efc3b688d5287e0e6c685423d818e501c0a58765047a0c7418583cb07a60f740728383094e3d6a1eec2011e790e0e1e983dd038908f6063940702960e241f383af040a176c10393c507ae08f406782ef05ee0f4c1f185b907062b940dc86b3029219149fb423d8a961efa102d1dd28923cf4476414b829608140638829254a1b0418f823d02ba18ea11ec3c7078a3dec528872d0db9052e0638205085e052a0dad43f1885052e18f86d50d6a1b6c0da936b08e60f140a5823d0e5a1b747f4414b8e4a052c8ef8d3088e709549b1442f818e0c7c10285d307ce1b9439b440f98362a3c33e8c44840b081439f80c70bae16b219fcc230b86306a102c2050c8e0cfc164842e840b191c19f841f018e0c641f3860b040a0e2432382c9038e2ebc04081f32a724bb406e8e5b1ce23ae470f840f08dd10be5d783190d82533a19fc0c707120c7c1789267085e0cfc4148baf02950cfe1f38fdd067d10be3748437127d0cfe35a948b0e4e0f9c3568c5b24fa0f4a15dc6b904924272063c00512421a6c00280c6837713fc88a40c788e62bf415d80c70e960cfa063c42f018e1da446a887103760ea41cd85f08377235445385cb090a13f477384030e521c9c3278913275a08b404e82410376259c3f5442f885e1a220f4c6c70b96121477387290e4e16f485c822d04021b7c0f4850716990aee15d8afc89fb1b1c2428ee711a250343928727014e1ac415184cc85770aec27e8944894b0ebc78442bb818e10bc25282ba8b0b1294285910d0dbe5554a9a85b088e70884063429f8d9e161c27f928311a646843a286cd11ba227c46d88530f5618642f2877f01ee1f0c3e687a50ff6213446c829f08e510be002842e890f47842439436885f031c35c935f0b0a0e2421745f1967a0a0c59c442fa5062354217839b12862b74a1f442f8e8a10bc1d486f31286180c9118c20885f1d1458b8b3d16723bfc52d433f867e10ba2c2cee70e521c9c1f6455998e60a0c62e43ed845a4eb436494c0818f00140634283881a0a0a063c559018e0fb22acc5f1018f031c1d08929018d14e61d28cc4818f1a6c06383a901f209049208558818f1a6c07c8241018e0cfc3a58558818f14e458c8b2b0b0a1a5c0638b268b0b2c543a580f90482156619e87688a731a6c07c824125060cf646a88a70816193a07cc00501f10cc63a4917e81f303e4490432f959a1d7c124878d28d617dc5204209882214e20b6c63d066104fe94188db0f4e22bc31780272356111433640f98f2e0b741c4813f0c2603e41b8833d000a2bf4197816d01f20dc419e800515fa0cbc154813f07b200144b2894504120e6c1d4833f166e1d2c27d910b09df176c76e4209800a08248cf842f98060e7c58a433d867a0ec2104c8dd113e236c3d388d510c2001430186bd0be255c49cc8a63122e0b5c1078209042a24c491543ed873610ba19ec6bb0f390cbe8db883685bb00147f540f981f200143cb8fea81f303e4002813f05b903e634d80f90d1203e400282bb96560e7c61640f9827e0f6415d839b07522c8407c8b3707520e9c1cd944311ba227c46991a111b61e9c46a88610e8a0f6419e93990d9a245c531820b126e13bc181c2d7246503e609f83d905760ea459083a72886234c8d080f9063e156458286c104ea0b9c5ae42bb800a17c415d944311ba227c46991a111b61e9c46a88610e8a001409f83d906060aa419e8ff512ca1af404a89170fc6298c27d86cd0d9e4e3c25080f70bbe)) (q (ReplayFast.packedGroup 6 0x50c9bd44378286567a217c3a9170d10a646a88d3110a468424341838a5e08c20c0cb331bc105f68138183030205f40c38f168303060c0c08efc88472bbc55383b5157d106687684571e95103e1748882880f477c8e643fba06a3d440bd907a87eb4cac9f0878c87cb138c83643e389c61bd21e8c15b07a10f7627f947e87a7177c70e43cb8bbe4834a0d42fd85fa289461543c189c6108a136c43504d90ede9958499087e0fec2de43858e9a16ba16dc2db23190dd62f0835f8c2a10a451f435d8d964b5a1a1cc39042e2a5a19fcf7509810cb62a0901a86172f9c0998b1086074314a5240a7814e042217fcf7f0a250bf61cc839b187d0b8634588c527c90aee169891085631034621429f87ca3612139c40b0f6a2a820a4c3eb1ee610640a4854e84b732443458c8c849b15a49bc423d98ea30ac1d48b44845f08bc5d5839d185508be1d383c0844313fc386421ba3b2204c2614205a32a37146f6409da75a08b404e95691b4208043f541cba21e37fa0e2c2a5006d06d629593ac82cf02a41fa4147881a102c69c413f803a0b82055c1470aca04fc063864702ce02ac0da40b3815e176450980b303c106d600281471f060e6c2724167844203dc00281470b0230c2055cb7b07d6001492f8a13015604f47b98a1b054a3cc20a3c00501ee1d941c880c702ce1a6c0a341a784d608bc986416781ee0eaa09fc0050d3604fc07b87650721052e6748ff08033093412d8019143504fe0638647027e15940a58de701ee12aa0a5c13f18ca15d42c38bec827f031c0a38221027d051e0a38295052e370a0a3c0af055205dc0e38103039504fe07b876d11aa50fc61841038342284a07bc005000100de2e69493006d000634d800081a71cbc80040ab829202aa05fc73f2095002e7af8ef28003002c1108000803f1764363940d23f646d40578a1303c2046405f801f07cd02fea7d822d0f164eb2059c1191bb9002e00083890d72031c000800b01ee034c8fd83c70166029415d8fd2816717640818162803f03143c8878f04020bac7b081c50b721302005c0c70002002c00ac0af0bb20052005c829001602cc00086b9018e176407b91dd23e2007c39987270e5a18f4ac3926726221da435788d5090a04fa00fc01f23ba031c05f86b9090a08b40af86eb084503de00080f7018d04fe17f8146817f0bfc06385d90eda23544388885017e1db446a888510e2031c2ec813f073a052a09fcc23027e30b20afc5d9090a06dc2e04147818e057c0a38bad17522e545cb9107174d057e4428871017f0e9c05f414b97462eb45ce85a91741051e4428871018e0e744d480c3027f30742d48c2082770e145d0410383c204646ee88d1038903de2ec83d9038e4bcc1f3921f052e0e247388e811d5a387c0f6803f25260d740c28e5b1c9e53f408b93828167000400580b3018d02fe1cd8bbd177e2f242d48bba816717642d6876507120bfc2d08ed48017000400580c70bb21ae497991b30e4a3d7405985f70bf21e541f38fd3014a2472059d4072892224c2828e268017031c00085d9001602bc00ac6c70712544c4f7400b8016031c00a85650b0202cc1d38be50dda2fa2059c565065a1bb46304015800200543b688d5074e21c406386b923f602cc06386b923664eb41cd8bbb05062ef200ac0c700021ae48fd892d0ece235446d88710f4e0054059c01f0bb24bcc059921f1d0102ce2ec92f307ce0a5c70f8e710712182c0e38f1d0a9a396a00fc20707ae0bbc17b9246802b031c00086b9236647ec00585d92892224c9d684f10a0a1564405870105f21b241f392470d561f8425481e0801700042d8850b0d7e0c7c43c835f07cd0006000800b003e031c05c80c70712159400a8a48803f007c06380010016159400a8765074e0e240594015802a01e61888078803f002c2b28001018e007c1888c6500f3501c7e4401f818e002c000856518ca00561ba86411dbe17dc2fc879507ce007c48e400b802a1db4469882b001601e4188838907ce0ebc1cd8aad19320c9c9028cf280f3005403c80c701731aec9ad40798296002c00a876d11aa236c3d388d3105643e403c83a711ba227c1ec80c7038e02e43a583270efa03dc1cd8d01137202fa07bc6470736051a05cc6470736327a03cc31107120f9c1d7839b0636326c5578327240a33fa00ac00b0616052c000800b071242643a5876d11aa0e9c469882b11b61e9c42988a70ef60f642058aa1017203dc27c8a0d11de202c23a84d905ae2e0c03c86d7002a0bf207bc32715062fbc9d184a5240902fe3f18a630416245c07b87068017031c005935b0d7602fc1a140f789b6057c56b40bf818e052c3b6800b152649049ad849d11a620ac46d87a710a6235445383d92132101c2059445154213e4506846d08ea02e438f863310161364079803f05f20f9c1d787a506960ac416b923f2401002e3b688d511a620ac005831107120f9c1d780bf081e301a05fd0f918123074548867d18a9002e1a1876d11aa43e48444001840a00041fc80010016040c629400b8296081413980010016031c09d813f0eda237444f88db0f4e235443082a907b202fc3f1891714c64e64105839b09b607bc16b80f713a248aa05fc14b040a09cc000800b018e02fc09d413f873634d209dc76d11ba227c46d87a705520f644cc89971902324c0d387e3122e) (q (ReplayFast.packedGroup 6 0x4761d08ce481cf001461183a10716339204cc3191f4207ca04bc88908fd00ee36586910e05008601085f31db9008601d80e71dbe171c2f9802129ba025c77793fd023a3bd44c381592a563dbc0728105037a04042ca873b0eb205bc8f98f81279a001404c9453138e07ec1d189d506b22a3204cc41f0006086420c81bf03f6057c10680991a81057e0af8b8a83f71a6434790330a0d06fe57b8a7e837b1adc98a415f8d1e1a4c5c6415983fe3cfcac040e7a9ba17cc073803b2b02057c12240e782b253749fe857127fa0564a6e80250b8e3b7c0de83b7012e50cc08e85f30ef6168c77a81bf0e5e1c943af87890b7a1e042548a29043a08940d1830102ee182c4ff841f01ce3e547e681fb043e417c89f90fd202e3edc0e786d2843f135c2f5888f0f66126c788837f1e590876124850d0d3e22220dfc0210be61e441c681bf0799086678890570896417a0dfc377037b001476f8021037a1d7c54c8ef50b3a0d445db41bd8042064e002839082b317cc3c980211dd21cbc3c081ff0432171c2f9872f0e4a537476f8301018a1ad45a5411d8be6171c26e84e31ea5025e2f994dd0b8e047404b80211eaa09140c985871dbe16540ac4193875a09ba0acc00502b2025ca6e82450b8e17cc0108f55023a3b7c2c88a230b2656041de80f909aa089457f869f123105662f980971dd21e4c397878103fe056204bcedf29ba17cc2e380970e5e1c942de8301018a537426e80210be6171c7aa869f0fe2145a04bcedf29ba08742e385f3023a4ff41c68ee909c6025c2de878104660da47b7849909161a7ca45931526ba1cf4112952502ab387c069cec508963ae204bc5f30f223b7c0108525012e07fc14481a106f2167204bc7291dd217cc2e385c10d3e522a01dc0211e8100c650a80c728a5008606980970be6171c76f8021007641b4774830f0f261cbc1e38fd30b7a06f40ac8893006247e4aa58389044e167201dc5f30042171c01d80cd09aa1a7c76f838926ba4c542ce403b8076034c387403b80425374069870b020e091428b4021a9ba17cc01083e70f221e4c175810707ed00867a281c729ba3b7c06985f307b24ff42e3860b078e3f4c1e28f811126041c082810106fa064c0d082f304aa00848368b031dd20edc06286b70d42089401d8f911dee20647c3403b8076055410f846f0d0628020aac53d21f900ee01d8041201d008612a8edf27fa0f1406985f3078e3e040d08789004206fc34f935a8043171ca6e80d31fa604040f082550b760df42f98ef5020e524ca23873b1dde055439c8021066909560698edf27fa0f142f983c71f020684431838b0b39034e04b85f3288e171c07180d101c2537426e850504aa138c1c184d4812f171c2f9867301a6025c2de93fd279a1c941c68ee9099a1a9c18b94dd02024b8a069c5f327fa512433981b70ce20f14a2380d31f02516c1be949313e61dcc39f82f481a7171c0699104812f1cbc29680970f2119ce2e387810e524f32338c3e704aa0c1a32cc39b0cb119be1d486408cb30014320c6590f2e0974320466b93ea3b8c55044ab8db212aa32cca970c7316dc54e838b0c71195e1b880f68b6f195c07b85b68caf0dc42db45a9871616da1aad30507cd014e38587090a2216a402982cc82e30d540b84651859e10d4530464b82f23c8a126c3270499178e12e8afc8ae314447bb456ba5664adc38942b581b2479c31b85cf2b56195a0cac6b5056a552a08bc195022d10760028c0a882f194420b89250839151650a909e825b04bc0968c088853078413b81010bc50e0e698838307ef1cbc1fb41d5a34a099a000c1d500010e1e2908428817f02fc64281d592d6209a05fcc6b017e313c20581d518fa15c41c388dd113e236c42988d510c202fc627802719161a6c2b5854509de324a0eac1d500033214000837120410006000902083ab0db44a240bf817e25120a7c50d20a1015e02b811903aa053a320ca6f073a2a2a31ccb53151918ce21a8b768c131d1c44a866e84d700d4011826a84b71b8c12d414d8d760532303c0050ce2315a301c17707dd17fe2e885d301f10e362f98ee905ee1e420aacad1071a05522f8c3a71509178e25b811f23ed124e24980c08b7323340fa881e8b63181c2ff45a987c20374a88447b908611ea1bfc10d0aae0dfc4ee458b85660b0208bc1170a5d161e00281528ab7123c07c45599c9e1de20e2c6bb059a49a405481c4844f00ccabe8de50919084e11382128a9f3dac3f58608894f129c786454d82ee0b022a5cd2f0736001464642f5871227bc7ac8a1a800f0bd48cc80068a870ea45bf45418bc2243c47141298e661cd4094452f8a863772293cc390d1630f2283c6990d1e322a12dc25b190d1296252850708ae113c7a84507a1ee11a47a644fd8b4617fa037c6b900dd0c2e1858baa865b0cb489544e5a3f20f9a26cc2071ed512ae31e885723b228ea253d42520b50d461a88390894b3a147ab4395872a2eca15ac2b50e21126e40e807a89070b4c4eb426783ca078408c9578844f099c1078a2f1ad1006631e89410db2215c2eb950515c20c5438a84dd044e120c6e184a30031089e39f80dd04fa4dac1438226830306045998dce8833106422484631e99121e34c840b141a230c327447fa652149c9ef42118ace178428f821088eb476472e9429097911ce7ce843a88db) (ReplayFast.packedGroup 6 0x1aec2e98021291603141b387270f1a37f42fb854e8563102c158420183fe08044c344bb8eb21dc4a2786e10c3e3e342b144b5800a3d3a24ec00509370e3c32042819a32001447e413b850204ea246cc710736345a242c00518690d9e06780d11ed90a96098833a85030e9c1b3425384a60a04152946c855b0ab415782b31d1d0ab673982ad1ce90fee1f392fe87db066c8c2803312360e7639f873b0b390d061688341261d04860cd92ff02410dfe0cd94fc806328540ad803086d31c843c241f9a26a422c86a9129208644bc0fc861106fd0b663c386aa85431d64002822e837f2bfc72341958cb207f20a0c0050705036e36d8194811742f40a980af2a25021e25d941303ca04642974085810e00142668084810f0e84042c49b0116021416c808701ee06fc1508554810f021c282408b86d20b6424d80870cae28da043c00506d2021c4c6896b0f71021e045849b05b21fdcab7896b0f2e021c0ad885f05e246ec8e192c30282036c246408789360dc4043436985b202144df82d909361d2c3a2874702820da41ce80052b5a26621cec00512dd0da616c87490e9626841cd849b05b21d1c0a087452b5a274a045c2d9093614a407b80050116260c24e873d12d6522457e408b85b2126c29480f70a0225ac3eb4087810a0b6424d831f05e23b847d2408589362354283839d06d2021c002808504ea12d416c80f707f61432042c4b51f1e0b6407b82a10d6a056c4308f8929121ca4393808501160e6c4e983ed136d022e16c899907da25da042c08b010a4f72043c8d5000a14b439f88d5110a0014043808b0d6a4d6c29e82a126ba12144de89d30b56039a29ec2d901ee260c1d489468a5b2214043808b0a5a15c41cd853c8ae322144dc839b0a590da616c876513920e6c1b4439d873a2352242c8d50736030c24e8885010e022c4cc85ab090a25f21cec0050ae20e740028959074e25c22b8c0051f121b140028885010e022c9ad88e90a5a0e6c4dc853da70e26f2296c087011614b2283c8d5110a218424d82d9010e022c29480f70a7a0aa43ea80050a0a3e24283935b11d20e6c2964555800a26641cd89d28a7b14f400289530736256229ec3a7000a1eb2296c97b270e25f2294c371093514364ac839b06d6254a283c73d13f2522c4db939901cd141600284b48a030e6c4e044d58bba465c2918753086a15bc8b242d985b200143ec8975099b0e644b844b593820e6c4c1449b93660e6c002897485b30e2c16c4485a9121212246c08b010a40448034485873e24ca1cec39b073a254a16cc00513260e6c4e640b9818e103c39f85d7279a03dc50e80b901ee103c5cc874b05b2176c06380f7090a175c34d840b09ee1da446a88db11ba229c4308853113e12842e18095251e434a242c0050816009c76e9080817303dc0558653018e02e4207c69b081e02ac07b83fb0eca4a9c242848d1a722f34655840b0d761d2c34d84f7004e1dac6a888d511b621840de84971e6a354a246c0ab01ee1a6c0a387c6890b03dc3b292a7015634fc303869b0f8d10de670839b000a30ca127c57902c2093a20cc0051885103e0028399074202ac0618c1b01ee1f444fe41c5800a27f202cc5cd038a016401b429b8d360a6a1fdc657000a235a1fbcb9f073a307a1e6c5cb239d03566428c6718b246fc62540938d7e4a02048c0910126035406b884480a301441fd43bda52a0b321dbc0f71fd50eb601a86bb0c8a0a941cbc6ad14a61ac21c8c0f714790ccea0483331bad0d765ba85e106b90e3678e862482434d640908738837716240dd420983661c741044175883e109402d8174870719041cd830080d301a4ac1412d94b204b45988131162905f60ee8a2902f908862b7822086eb15cc3864373800a1d94a7a929e82df05bc0614369800a08ca1aec5dd17010ba67bb80e50f1e0ba4389435185d6103a19ac68b0bd905ee83b8f4b02f640c218bc6c11f7509be2b7826e861f1d3427f835c860300142d481fd956e00140fe85b715690bd60ad876883fb001432083a712d629c2029c39b1569004e35a8013262a0cdc2e885d30b9e171c8ad8a75138e29dc53d951b10ea22ac5508a810eb607f2009c6c10026173c0628e2480271b0419b838b058a0de418a885d0e2e191c20f915b0e761b6c00983cf229a014c2718d151cba19dc23942c5862a26d20afc63502bd0a2624285b1275909ce21a917684df13fc1ba41498bae05220f4c68f04e505c68db81e881c703840714121824205c212ac1f12b1909162eb8436846700046484227a4ee489210fc5291169087639683968433140425a40e381c644120fdcee50e4221b20dfc15b250506560ca879682df0e6c07340c382de282c63f81bf01ee030c63c41bf86e2282a0dec7a710ca22acaac840b0c5a12520b7c38b1415057e3ad86e70ca90566071848c823b18ec16287770de2504a061c96b0185039e073800518461e5c12e94f281cf0014611811d000a346c0738d2106e2057a073c0e71a360de40ac40e782de039c690416f9a3600140af816f12ca33dc6118d1b0d36102c1d38027177e34740de8ab30c263c643b6860711aa1c144538d1f2ab213e438c88ef085639820dec373023905be0028d1b0d3633dc2058c231a464a0c2aa83a711aa181c5df88a70d76193c120935b01f1057e61180f70239056607380ab1a41))))) (q (q (q (ReplayFast.packedGroup 6 0x143a1807300f21dac46a88710152217c201809f23d6318c1d489f916e5023603c875f002e02a40398743000a1dac46a88711b76100c047800500f2005c396808c811f103c867408da2ae30da03cc08d00f21c941e682a080f31d643af872d00f232f465c80a3011e3342051c7590ebe330c3ae866b0a9501e63ac875d0a9601cc03c86071b8e36440568ded01460cd46f440ad815a023203cc08d00f202b63ac8725000a0a843609489047901e606280790eb21d742a580050146033428f839b06c202b469440cd8eb201e41cd8d08818b01e43ac89a2811b01e43ac875d0a9601cc3af87430e5a417404680c51b3e362420480e30a6a21d435b80db10ca1e9c6e986930929031604687590eba152c039875f0e86031465e8cc9198e32e42ee826c818b02343ac875d0a96034406680c503d2362a062c7590eba152c066862f01a2031403c40cd81a202343ac905d00e603346d18db31b0e17743ac875d0a96135490b847710fe54ec44d87e31b6d0336068808d0eb21d742a580cd1bbe362c27b843510a21a4c06d8de2819b01e43ac80cd073634a2066c0d10d6e1d643ae854b00e6165c91880cc81a301e4046875920ba1d742a580730e86181c6c880d10c5e37a406d85972462144c102827281a30c9c6f740c5864e2202046c7590eba152c03986b9011a03142cb923101b6374c6f18ded019b10d439685dd09aa11dc16c917c818b02343ac80790eba152c3af80cd1bda335c6e98df9018a378a066c0cd0d721d6482e80790eba152c039875f0e861cb436d88bb0b2e1aac8cc84770932038c21a80df224a460466480d11bd1038e6618dcd064e29aa06fc43509aa481c8928ddf198e0346332840d064e509a066c0790eb21d742a5875f0c0e367c65e8da31b66031619380cc811b1d6403c875d0a9601cc3af808d0c0e367c65e8da3064e03146d980cd8c5e2202062c6071b3e368c2ee86f70b2e04e491884ff22fa101c8bb408d8eb2417403c875d0a9601cc3af8743011a330c0628dcd13f227a2062c3270c5e1a2c853888b10de0ce429b408d8eb201e43ae854b0b66023487d875900e61d742a58079019a27e40628542819b27e43ac842f00f102363ac875d0a9601e42d9808d1bd227e4217408d8eb21d742a585b3019a377c6518693011903363ac875d0a9601cc062c5dd07b902b631783270e4622cc43b8339124502a6396872f045a1e1c9d640a38e5a023ead582a0811b100c0e94079800a1d641178759000a317c03987590eba152c002872d2b56321c3178c6d0a3e1d7c60a874318560ca453340738eb236aa02ec23700e5007e00290a2802f007c4b5801f000a005c4fc8afc802f005c00f873d019a00143cb83710d6e18dc05683ff0a6208c406f8da8802f0ec400f836d000a2bf400f89f90f2e1adc39680cd015a005c2008da8803f007c1e383e706220b7200fc37101ee120c09280cd000a017435d808d26b60f1400f87250e5a03143c488490d56503c13c8f8509ba0c1c01980a315a20e247ac401f824a007c1c48371024a1aec9ad80790722001402e808d01c60f1427880f7019a5034072863b08fa05747f7816f09e6442c04788db0bb61e9c3c6839b0d921b8c380800080bb01743e7408d824a033435d808d07ce007c18386ef03561e3c10e879280bb0494046811d00ba03449e682490e4a1c9c0a6405d824a017405480af011a04740688371019a1ddc0ec81db049205f41c48173083604a40a6c78d09ce05320bec3ad03ad023e6508c251a2e340c55a874b1dfd0176092808d023a0334368808f03ba05f41888777059a0ef402e81d783564fda0bec125011a047406880cd0da2175c2ec877725b627bc14a84ad049247242758552811f049406686d100f20dc407b876503ae0c442eb8777000a0b341c482950b3605f44cd408d811e0234a0781e0823b049406683071ef6028c0848295023901e609280cd280e0b7418e8079289217dc1838fc507cd01e6092837105ba0c7403c9407019a187c1b383230f22038c7134323824a0b742e9872527990c761e387ce85bb0dc42654175945a05d211dc0f705b9033606683d3024b00141b883b6819b03342fd81250bfa3f4c1f38f3b0f5104961e98005063a0f9c1e180f7024a1aec5ee4125819a001418e83e70f161734010935b29121c9c35586ad024a526c8fc838927790336002944701ee0f4c296832304762f7402cc0cd28561aec18380a3077a016211dc32328563dec71387930e5e08ec124432389120c8c248452da88e03dc1e982dc899703dc241c00517b90f4e39e83d30d6e52221e9c00512d62bf21e8c38b12d60eaa1aec35d16ea0f4c5bc4085800a161c634403b8d961dec345862f068a02143048df5007642cc1e888db090622bc3d388110cda46ac26580fb0a5916de147815e8b5701444ea84a508d2113c3258f068b53006c57e459393f2248224fc49f1835161e1cd8d1085eb021417a87470e92161c1cd83a119c256b4688458785ea021400287470e9231a4ad683f9800a1712042c15b0eda4a0c463800502b64a0c17a874918de0e9c5f9876d06360fe2034c08500d115e604285b885c7021417141f5810a07d22b8c0852539158e042883c8aab0214417453d810a1a1a296c085120114a604287c28a1b02143e54507810a48ba282c08524511406042922a899b) (ReplayFast.packedGroup 6 0x1cec39f83fd0b3a05ee75a815588c63b520a6c041007e39da09cc29701aa4b0c094c155022b03fc08a8e1481ff112422b8e1281ab38e471884571c0102de14b80ff005a035415480b71c32049675f84571d9d03fe01680d505520a5c4ad80b781fe1dd43b991d912ba12f405a80b700464c7c39d873f2892165c23240d58eea1cf439f87731c660354717841f0436130471883f308a2109402a8e0081ab116c71c402d824a025415487750e7a1cfc3b9814d027204a4016821b083e0a5c0b280d51c250596231845b1c3100b63ba873d0e7e1dcc75f845b08d23abc0168e1482531cf439387250e761cfc0b281291d5e118c22f8e151d820a342cb8685044a104c5a14139829a025409c8ec502cb0b9406487750ee6086c8ec88cb1cba215cac04139829a02543ba873d0e761cfc3b98ecf1d8a086c20f8eb908ba2bfc22c8e1f01f204e476a414d829a115c22581291d7105360a6815d852e387a0a6c0950eea1cf439f87730892113c0a68eb31c3200b620f9277005a015419f414d88a6112421580950eea1cf439387250e82041c0948e131cee3ad4146861d0d0a3a0c72381e51cce19840e78b0e82531cfc0169500824b02543ba873d0e4e1cfc3b98125083e086c094815d08ae00b40a68055044d053670682af1c11049604a87750ee604940a6821b025211240ae414d8e4e1dcc0a6812923b21ac20aece81055e3a5a0a6c44708960aa43ba873d0e761cfc57f80f9029a0abc73e81391c1105363ba873b0e7e3a547068139833e1672094ce79055e3a4a064c0c90e82241a092ce77055e3a42064c0d7005e10ec39f873d0ee61dd409f804301920c5442d851705262a9208bc7750ee61d0470f8e711daa06140bf8559022e396a08ec73d0e7608d405c818081a3047423180d0823b05ec70981851c8d040e251841e804b2b3c6ac87270e4a041c01294eb064903ae39e873b0449038e7678e1f154a4c0406fc45d1d71036e3218695234633341da8d6e81ab11a475940d19c0a37cc70340a984ca06c2051d1a511ca4dea047c53b1ffe27da006c00d011d01e61d080a8801b028c4b5800d00f2103c00b80cd800a3fb203cc00d00f2028c42380db002e00140564079802e001403c8593002e00144fe8079002e00140668b13001a001406182f5002e02bc3e283f8819b01e40068017000a0334120839b01ce15f417a88db0f4e056c7f68b13204213d43e340cd85ea2354453815b02de3fb4589864d015e2aea03cc017000a022403c8005001a05bc2be800105ea237444f88db0f4e056c00b80051ca64082062c005011102b60b78fed02b627f43e88089893e0e84793400d811e028ca0380ad011e028ca038001019a1bbc00b8001011e022405180c50ba64f3400693c70eca0fd4762819301a2107c75c821f08961e6c70f40d18156040c83e8ed4819b1e342fc84cc818b174c00b800d278e4052056cacd00420d9c197409fa44e0e9c5e74089811e000404480a307922b34000898f056a008400282c91ed902264c785d30042005c36d820326861ad404f878d011217e4510854f1e4a316a04fc6b90ba21b6c28580932a460c84174408f802e0af2039c5d1027d000600287250002027c00b807313e62482039c09f002e000439280730d6e0236002948b200901ce04f8073011e02343ae8005015a02146268da7190502b604f8017011e0014039808d0d2a42148618331244d02a61d18b9a813f01cc047808d0eba1d642a5809f000a3144636866b190d027e3ac808f000a1d74046800100e6152c6368c51056a08cc91091be811f027c047801700021d7c39280a913e6031c66040a9811e028e00b83aa813f000439286b72916023c00b80050a1d023e3ae809f011e00043ac86b7056a152c046872529160ea45bb8b9316c618cc8eb409f80020364047c0010e5a028c36d86b50d56023c2e8850b0902205ca9181ac811f1d6400080210eba028c35a872d0db61aac24c875f1176466404f905d0a96023457f841f086a446c8f691630cca21bc853808f0cd632e2051c09f0eb21d742a5808d0ebe089421a807315fe107c8f6916110ea4f8411588ab22ea4484a528665011d027e3ac8001004241743ae854b011a1d7c3a1872519863734193862f106a229404f81b302ca362204fc68f1b99023e668824d1b990236046875900f22b52046c0050eb2000403c8c5f0e4a27cc7fc4079802e0712039c0010e4a0592000c079002e07143af8079081e1d74002808d00021bdc04780730dc603546414073800a01e400b875f081e023c86780790ebe103c047839b1a1e01e43af840f011e0ea4000874300e61dac046809f07361bdc1b280a9193e234c41583270efa028a054c75d01d5028e1d08190813f005c1d08d40811f00143a1875d00e601e400b80010ed60234396808f0186028c04f849e81471a44ad59080813f1024153408f811a01e400287430eba01cc00b80010ed62354438808f0f2e090428f808506761a44299895107420a9c69d40018ebe01e4207809f002e001400080db1ffa30e204fc07300f21d7c207808d07421d7c00b916f002e21c46ae801701b60e6c675408f8a6a100c42f408d8ebe01e400b86b90152103c03980050e8602343b588d511ba21c4442889f011e36f429a8403013e3d8c2d38a2a813f1d7c03c840f002e00147828c70811f)) (q (ReplayFast.packedGroup 6 0x1dcc20f88f10cf601d2064c0110e7a1cec112800f004a0a6413d827f01821cfc3a092ff0192107c47884df0cf6145c07f80f90062054c0df40c9801e0094008873b0e7a0a64112827f25fe2bc4060873f0e82034c33d811505da03241fe83551e51034e008873d0e760894060800f004a1c9c39287730cfe040cae080d30b060b3470d895d02f5040e39387730b1a386c35584a302f5034e0608011001e009439e873b2b822ffc2c18e7d1c363a7c159817b096638d2060c011001e009414c80c101a6045207fc0250e4e1dcc31d84e50d59034e39e873b044a19ec06940df804a115c1608e9b056639e2060c73d0e7e107c259848f0022003c012873b0532089413e8043073a05dc0d0934f01aa165c3058f6f03ce03240608e0708ae39a2064ce4908ae380a05dce090c92384a045c025055a38b471482ab1c55004600780111c3e3a0476a804d01750046045801101920e741c483ce81170044007802506ae022a064c3770739022e04585db0e4a1e3470f8565001e138c012873d0e7e3a8c7408299019200b420f84b3022e123c2c58e38819319ec45080350885022e008800f0e761cfc3a080c901be022c0068ed909c22df430f85a10a320e244b3900a81bf004400780252b1d0326007802506ad022e76c873b0e7e081c30f8fdf07a9004670f80c9011600440078025053209fc0128ea31d5a00fc3ba87731ce20fec0f683df02ee068494981d10ab103460128e9b1d4e39a4ad28e308193003c74040b18e761cfc0cd859c8117022c00780b11daa003c012873d0e7e02ec7078e111c2a0b5403584471c26107c25184b3091e385c70084d1008a03b4159924503da381a05dc0250e7a1cec39f877308c211547578e9b083e12cc24782cd1c620acc1608177150902c67048e7908aa39f204ac73f06e63eca045ce1f1daa013626f931903010046756804d0eea1dcc23a8e1f001e0044740404d801e387c7408ead004a3a8c1f38e7107be0134008cec5002200b2026c73f038a1cf48e18eb90812051c6a0402b848630fa008ce1f007e009475182d50eea1cf439f87731ce207b401584d11d9626141f984a31c72459c00885588057387c0128ea301e602542b8400f804a1cf439387250ee61d0400780612b8601341438685034e0aa40758ec51d96387c7518e8b00d6134407982d300563ab473881ed07be1402015c00f050e1c9439380612b861a14015873b0a96022c3a0873d009a1dcc0d386b101d6387c15c8e391d16009475182d31d8a3b2c268931d1db239c40f78503012b115408b408b92c6262a015c00f050e1c9439380612b861a14026873f001a1c9c3b983c10d55003e094802b001e387c0c0817b09be1c9c392828701161a04220408b80821cec39f874107da396c02585a10c1639c40bf866f08dd012e0128ea31d160b4c079806502ee0ddc1c489e300f639c475687af03d6219c2948ed909a64764765400f8056137c39e873b0e7e118c112845f01620a1c32d8e1b1c160fb4702808b06ee06841c48e031c0e043400781eb1c220bdc0258a310a32144c1ea8101001a058cae0840d1431012e02581770e7a1d04305918523b20fa41358e170176124c70682b91c01022e3ba873d0e761cfc3a08af101a20b441a0815301160464a4d851680571cf439d8e131d7206040588eb500560fb41c480951ca102c639e87270e4a1cec11282870d0100ae39e873b1d72060475a828707da3944015809595e205fc733402b804a3a6474182d303023ad403280f302ee0ddc0d089e31c8e399c7528ac910ce1ebc75b91d900563ac2026c73d0e7e0fcc2518426804b1cec39f8025052e02c406f809509da4c64709845f1c3616743ba877302ca1c2c17580c91196560410d81070516382c8c283e927c2196c14881a107120fb47048e03193a381402682b7021a02ec70640df8516009439387250d0a037c14b8e1481bf025439e873b016208943858025089e0a5c70c40b1804a057204ac297004a1c9c3b986ab1c3e00948ec8e150e7a1cfc22780ff0206386203ad1d90d5500963ba87270e4a1dcc012807508ea02541458680812b02c423180250ee647643ba80750436257425e91b900661ca404a9375056e070c15f814d0e7e008c3a0815707d211d432d867b1d1615647318f971d2d02c6012877323b21dd403a821b12ba12f48dc80330e5202549ba82b703860afc0a6873f00461d040ab83e908ea196c06f8e911c8e397c33d810f01763a0a04ac0250ee647643ba80750436257425e91b9012a1cf43a0826b0161037e01280d38ee6476405bc7270d5501d639e873f083e009403a80d303c602dc23481651d65034e01291d90ee6215c8a340b781be3b3a012c075004a1cf439d873f005a107c24780b71d8a2a9422a84b31daa38e42a6859c816f1cf439f841f091e009439d846908d6115c7608ebf0b3a12cc0bb82c11c6100b603a811501a5009639e87270e4a1cfc3a082a9004a09ac1498a2d050a461c21f8128804b0aa401680b7052e04e48dc934f1cba008c0588e011c261cec39f8e1f08be386c2cb859d29e20e2401240b1827246e40118e5d269e041c39d873f029a05f40bb818102f6165c30f819108c638e476c80b11ce1064639f873b030205ec2cb861f02fa05dc0838e2f1cce3adc058c0b129e207bc0e3958b0049060623590e682fb) (q (ReplayFast.packedGroup 6 0x1d4031869d0d36190c36c8dfa80eb012c026802d0bb61cfc00686c9000e27b403a81a31da901d600387750e7e1d040ea8430809b15d403e404b800e1dd43b9804b0346067472685810ab21cf439f869d0d361a546d886d91b5d012e00380250eea1cfc3b98741234a0a540ea855b0086390c0018e3d051e156471f869d05a623da018c19d1c9900b6018802d0e7e003436480070eea1cf439387250e561d0439488f303aa57141c48ed3051e0ddc76a80b9023a036c554848b230d010e003873f0e8206740a94031805a1cfc00680070eea1cf43a08373006223cc7698ecd0086249c75a86070186015493b842512e600d4726821902660d72021c73f06e61cf43a08ecd124e181c2068fe680631cfc1b9800d000e1dd4394810509c61fd428a803103463b54769815b05120472018c73d0e761cfc3a085a11daa00c4726402d8e7e001c01287750ee61d043138625020a068c30e8295051e46940518029059a03e42ad84c30d4e022c4e38e431c8e156471e8e3f0006192409b400f8e7a1cfca704007809a012c016804308aa11842338007001e142c75f404d805a010c003804d0181012eae2802c808700b42b280431c2603fc70f4043819200b4003873d0e761cfc20f850b1b5500b601680751c3500b60168043009601d49908eb480eb00b4003802511e6187c31f404b8192001c025850b11e60552025c73f0e7a1cec57f800d005a010c02584eb0eea1ca48ec861f0b61010e01685db0e7a1cec39f8043083e04549f5800f08ba112c57f8ebf0c3e42bc29f400f8e7a1cfc20f800f27d5010e016873b0e7e010c9f5809308ba112c03a8ebe81274fac39f800f805a1cec00780758c3e165a021c48f005a009439e873b0e7e1d040218ec11d3601d430f84b30b4238c40bb82c105520acc2a88e7880eb1cfc39d8597000e00943b987130e7e1cf43ba813f005a39a403a8ebd07e6261402f8a2d021238c472480d31ece073c0684075805a39a43058ebf000e00943b987131d3603cc39e873f091e019437b84770992474c2a3886b10d20fa442c81f508f23a9c2d1878b040e15aa021c73d0e7e49dc3b98775027e01940168007004a1144021850b012639ac03a85471d920fa426880a71cf602c40bb817f252e3952053c0351cd6009474e802d000e1bdc39e87412ac2029c2bc8f671d5102c60128e9d091e56c423d87ae80eb39ac0128e9d005a1cf439f83f3130a017c5168e330212392c73d8f67030a073c78d8ea880871cfc22b87ff1da900b6003873d0e761cfc06480d5005a010c9f5841f0a1636ac76084570e61012e39e873f083e012a021c02d01aa010c025c18102f5010e9a780c88083571473e402d8e7e1cf4016873b0192001c12f841e805b032406f80d5000e00b423188f31ce21cfc39e873b0a162bfc006860b08c6112c02085650dee00943b980f100ea1c4476286c907da396c0bf807b08de1edc0e387a101f2233414391a30096456c57a402d8e761cfc2cb802d0086136c2698ebb1d621b6424c40439cce00b40588e5102fe142428880251d32019437b873b01d63aec75c80430af23a9417b80e503fe397c78a8eb10b4a2fec72381a1032903ae012877322bd037e06a80df1cb203ac0588ed281d703542358ed881bf3b640128ea10e7a1cfc22b84631d863adc4ae83f1083e39bc71b8a2d091e05fc06f40e38ad201f206fc58b1cfd03563ba873b0e7e0354064873b0e7e165c06f873f000e1cec2cb85090882476442b40df800e1cf439f850b083e045470f40d59c3618946d540c9800e0306012863e801f3abc75984511c25001e003802505321cf439f80c10192384c0078e19145a0fc470a844f1c3d032600780c11c32116c70f40c1801e03240608eb302ca3b3a060c00f0192049439e873f083e003c0038e8701821dd43b983f112ba28b497c8e331cf6196c25840c9861a001c012829880231cfc39e841f0eea1dcc00840c1801e009474e8e0f08d23a8a05dc73d0e761cfc50c8db28023257410d4007801e004439e873b000e089476740078022030400382a90ffa03ac0128ea31d020aac74b40078182009405d8011000e46641ab835b08d2009400780651d463ab472d81f70ac6038c76d40078182009400780bb01ea00443b982c7000e3a8c7408e9701c64e9c76d40078e7a1cec0038ad280571cf439d8741005635ca060c30d01770a1c0088e1f000e1cec39e80251c1e003c70c86ff1bf229343a0825b01f61dcc70480bb283a090c16682c7130a466470b835706b613247088e0505aa07dc28240118182004400780c901aa19ec7678edb01be0a1c74040df8dfa0b5c39e873f08ba3ae420f895d091e23dc71c40d5801e004455240d3951239ea064c0111c3d03060088075804a3a8a008c0250022383c00784691d390046007807500221bec37f8ed10cf6003c22b8ebe802301d4007873d0e7e059422b84691d7e3acc958867b083e25740308ed1091e38cc0088e7a80eb003c39e873f1c321bfc0b2844f1c26385420f895d256219ec2478e0100c23884704801185ae23da003c7270e7e1dcc006815b000e2f6a007c0c10022003c012873d0e4e1cec3b98225053203240bb8075091e03fc06984a309661aac33d80d501be43ca07fc45f08c6386a069ce1308d63ad203ac011001e009439d873d0532089406087270e7e) (ReplayFast.packedGroup 6 0x4a4431b803101b21d1406183870f5600942ed81b48063009c002802d0082005c026825d0eca08cc3b688dd113e19041ec800d006217642e88b2b03760c22018c02701b2001400b800d182e1d2c020802704a2098c3b2802d04661db446e889f11b61e9c32085a101861eac0dd84ff0bb62cac8d38701006e1b24012951303aa200c91184a9030a3f0a015d0050ba6099a00bc017008200142f18026802f009c00b8041000a09741c48b12802f009c35b804f0082001402a804d002e00c488984152522175c7be813d03be06e4015405592d6009a027c417004d01063cb80268063217c013402d804e25ac013807f0761009e00280270062010401680070172031c4f986310e9602ac03c8c310d36436a013c0410172031c7bc8027008202ac0168b55074218e4622824f1835009e020869b00aa013c94188d5114e234c41588db0f4e21843a28031005a031c05c85d30816009caac864f0c5a1c7c00383a10b5a02fc24a84f90d76202c250863107b612c41a54055800e01040558031005a02e434d80c7004227cc01283a30742027c3188bcb218651a429181610816009c12c84ef2101013e01889c4805b1d9402080c7005a02e4027950f0062064a027c041006207142c080b9005a0084027869b01563ccc14d8d3a809f1d143a58cb6805b010434d8031004a00b400681c50b020a0c43b88dd28864f4465b402d808200c401680c7028601363b28192805b010405c80c7009a0014016404d8ba61644334846d048a2dec96181df085a18a2016c0070062010401280b9018e27cc34d9209219a1d9c469887b005a23ec04f86311072434a016c00701724824063869b13e63efc86680ab0ece2354453939108165294016903880830334018c0f700822f040184043800e021ca45404186fa0edc018804d01ee0e247b480430736039c90988d32342010402784ff1a4d013e3a2910b0bc2343a026c00713e608ea025c00713e5010e00b80f71a5500c600380f706fa303c3a58031190a012c69288d510e2132c35d8043071227cc18d906f0c822c8c62c893d0049010e07b8c850186005c07b8c891f7a030c07b91db181d00c61be80f7174a0c7c1be801701ee3224360804b05e2320c90d88d511a621c48d080310086030c173802504ea05c462c8c4b0812285c1c49452809716341c486408087001c360906f004a03dc2c2831b189617bc62c4041800e0c6436082e729120092018c0070d6a16b49ad94890bb2316401285ef189500960128031090900961c5802480630e8425a402d9e5606ba012c005005a3d3c0128f2e805b00140128c34805718dc35b839700fe4f7c0ac847e804b0014012848d0cae0a02012c96b000a04ea008d3ab07022432007c0051911001e00780070e7a1cfc016801100aa107c08984248023003c003873d0e4e1c9439d8041000e0044015800f0e4e1c9475c84471d8a00c472e4011801e001c3938725004a00c40084025801e00943b9871300561cf439d90c9044a3b142268ece8057003c01287730e2200ac003873b0e7e010c0cc859c8087003c003873d0e4e1c9439d80428057003c003873d0e4e1c9439d802b005a010e76a8041844a00c61478680805b003c01295cc805700ac0078007004a1dcc01687110062003c86480250ee61c4439e873b0e7e089476d8e5b1d463b3c76282d7099e019c37e80fb088a3ae420f848f1ce207ac4b6853c806304144af402da3b21dcc00780b6805700ac1ce802b000e00b40828e571da610f476a800f1dae3b0486480308057003c01287730e2200b4003877502ee068c0ce802b1dae3a7c72b8ed31cda189408682d709b647042aa855712d100b601680408023004400780250ee61c4c3ba873d0e761cfc11284991db63a8c7678eb9097a1bf41b140418082003c01287730e261c943c687750e4e1cac3948ed71d3e188c7698ecd1d821bf409391d915510106007842b219200b476b8e571da63b54018c5570cba0212016c7750e761cfc6b8402b800e068c018400f800e1dd43b98043034606740078e4d0ab2114c22f8e490022391a007c04307121cfc0e28043000e00ac3b98025001e0e241bb828f058e0aa40ce8197034605dc016873b0e82038c7368e9f1cae3a241a48eab1442564c527402b852a001a007c007008606740d1802d004a1cf439d873f009a00ac5fb8be7081a01040718ed51d6a2ffc007863e80831dd471e8e4d1c8e0254007862a8057001c021819d0eea013492c81df07120ddc0168025008238f47218e3b00560aac1ef8e4114423912020c007008606743ba804d24b2077c1c48377009e03f405a81a3005a1cec39f8741008200ac02580e32439012e0128e9f00960aac5108e94808339f40208e8100fa15ec2b495c0809b001c021819d034600b43ba873b0e7e0794026808b00c601d47328e291cfa073c898807c80eb001c021819d0eea079401680bb0346013439d873f0e82090c1bb838918be2ca461f81cd1442038c0254063804a38f472182b30005013639d873f0e822f9c1858e4d0ad22fc2021c02d000e00943ba873d0e761cfc3b98741052a46940ea82cd142a010c2a28e3d1c860acc147804d0ab206a45ff404d8ee6009416687750e7a1cec2ac8e3d1c86391c001864905662fda025c0251d563a7c1ef8e6c805b012c01685db0e7e0034364873d009a)))) (q (q (ReplayFast.packedGroup 6 0xae1b891732aaa00ac17781f32a7242f436d936b07ad00ae36090bd013100761d4802a801b003400e40c9801a53a2063c00d066503160068360818300341ca40bf801a152a05dc00d039502e600682fc816f003411740b5801a0cb2058c00d047902b600682048157003457f40a9801a31d2052c00d142902860069142812b00344ca4093801a374a048c00d1985023e0068d12811b00346e34089801a31b2043c00d18a101f60068d8880e7003461f406f801a30aa031c00d182901860068c5e80bf0034600405d801a34da02dc00d1bad01560068df0809b003467d4047801a2f1a021c00d1a6500ee0068d088063003464a402b801a2d12013c00d16dd007ea49802480331b1c0578dc3098a259c18a82fe802f1494012400d801a25ac00b83aa801b005c00680cc802f0e241b88016801b009c1b8802b0062010c07c86bb05ea236c3d388d510c2229c0ad8005003e00342059445154218b40a5849500324082018c027003e09040ad833d05e9007e32b801e801b0034013c647004d00360ad82f511aa229c43880470062003410480cb0a923c6419c830106de307a006c00d003f010c062400d808e007c021803102b60bd446a800d009a33e467e803b04821d144ec403b85ea2354021802b01f20dac01d404d80561aec45387d10a92039c12085ff006d00c602382f511aa229c0ad8043005600c402687d10a9209041b580f9009605ba026c01f008e001417a88d5008600ac3b2839b073e2c6c119803b809651040b7403180620e64006801f008e010c6be8d49047216d2018c0470062369c1cc84368063003400f802b0d760244021839905ea234c8d088d5110a00ac6a2803b1a862d2404487610c7a0cac05480310a3a094c2958d3b004a179c2389218808f011c0218cf107361062023c2f511b61e9c0ad801f000a43bc015804d13fa012c303820b14c60b5c36484fb07b201540e388d510c20aa435d937d08ee4e3c023849680ab0014501801f000a0034877803b297d01360028960803f00141b881c5009a056c17a88d5114e007c1208371008600ac2a48079131101361b880430099007e1b882f511aa21c400f80250506071200fc02b0086007c07c404d8c8e02b2021c00500862484033802a80870dc405540418bb2024a01cc5bd004900ae32b83aa804304bc50f856d0fd10076694839b0039007e3608094803b001464340098d8e01f2003c0410012001c00e84ac800f41fc2ca91a50b1e001c002838b0055002683f80210b1e00243ac805b06f2007a004c039004241fc002859505e6163c8f4800903b9008683f80550c3601040038021019e010c037804d008641fc02080550c36001c35c91d1097a49648504043a0fe163c02080550c3617dc2ca80050086075405c4043a0fe015430d8595000a010a010d07f0b1e010425f80550c3617dc2fc859500421d6400280e500720294030808728060fcc02f81dd00ba292c21686370061017e02f852f0c6e018a030c6b9029d01561c58041000e0014a2490048083010483f858f0b2a187c8368759000a054c271861f0c42015408c8429009d015600281530f2200849bf86d0808341fc30f906d007201043848054808341fc30f8759000e41b401c84e3008202349bd84b701690106a038d051c4d00e6003800507164012004c021040256740d24007a0fe001c14a80090c424e7a004c009003b47cc1a980b68013001c2c7800900820ae42e88fc7004202842564009800e00843ac858f01620024256841f00c249dc2e886c7067d002612e8007800e0c4c83f80070b2a0a5c00e861b20da163c2e885d30c421d643c8807309da263c9278353098e03843ac8791000a174c0a985d10eee1dec1bc84a5095a0b6c0479307051641c420f91e903de05a4167812d0b5640dcace869303f2194401c800904e22b142b84073a0da00143bb885b0eb2095c053807305961a94ad5841f052e12b2039d1a519a612b200ec01d01ae17dc05d401d8b1e165405f801d005e0a7421d8073084212b430f85170e1641b2039c6c712d601ca05fc35101ca17e405dd52b006e1b1c9e380bb01ca047ca9140bba0da138c27682970b1e3f1a003c0bd20fe001c30d906d0c42174c2e883e10b9e02fc20f84ad1f5247ca003d07f0b2a163c8d280bb00421d6425d8379000d02ee83f80750b1e16548d280bf083e02d405d84ad06a647ca05fc0210eb20de400d8007800e0a6205dd1a5083e02e625680b78eb200141bc80a6816b187c08083e50a2d01760ee8123085a19e493b4007800e0172046c0070119007e003801e8017001c00540b1800e060a053c00708e5028e003816c813f001c9e64097800e41ba04ac0072911024e00392f28117001c3cc407f800e444203ec007235101e600380dc80eb001c8e74067800e2122031c00702350156003948a809f001c9b3404d800e4f8a020c007058500de00387788063001c39c402d8eae0d3a00bc017008200140138765005a2b7412e85f0805b005c0068041048200b400280270eca00c434e8037046500c600b804104820014013803104ba3534006804d0e8a1d2c7e8404d87361d9415281fc806f336412e8fcf054a0e9c54140318082009c12e8031004e1adc31b8041005a005c00680968063009c0028041002e09746a680270d8601041288263000a00b43b282330eda) (ReplayFast.packedGroup 6 0x19040178b19041e04bc81a402f802e00140304025875e001401180250c820dd400b85c4804b000400b877b06f60f3a00fc001002e00bc01180350b1200041bc8005006a05dc0a9812b004600e404a803122a200a4849801f00ae438c133817f1f31007e0028031006a05dc0a98023025600e404a91510052424c8aa870d038e42dc0f8811104aa1fbc3ee816b0ea226742ed801f004a14bc168873322921954884864918cd00e61e5801c806b127400040338316062481a4023800a008c0614031802e27c4a484023802e00040188379004627ac60240318002005c01183b506f25242011c031004500a60008379071e0dfc78e80d4804700041c78641003a160c1bc8153004645448319307007242aa011c001002e0e3c0a9801d0c820de43bd8033260e50ec6c68051052e469414a828f010200a4011843b006a00e483390530892416201cc641025e2c1c0964035a04a42347f99083210e426c0978223081a092a019c001071e054c320801d0b060de4824812f025a2c7c0b09093018a0dfc0b993590bce025a018c001071e19041bc85d30062512478e909321c605fc0ea8f988063000400b802f86f24c2a015c017079d009e27686f480134c84004401d838a005e1c58000802b0ac46c1400d98d630f464980a11825002e00594b515dd002e2f385df15bd000600080768013476401c4001802a001400080b9000a002c066800b000a00241cd80308013002c004805506e2031c00680050736030c03180db0ade2522005c00906e2031c006800b000a010c03780e7011e017427f856f01461aa48e386c908ee4df41d386bb00bd002600280b7002a005c006800b000a002402c80b1073644f401380e7011e01745c4804d0192100c2b7861511321aec00e88611dd5007600b80870039009e00a80870d8e49c405780a506220ef200ec0392b5216c2006c005004d000600085d50039002e00580bf087e00ac35b86b90d6a003402d80b90002144c056917b086a02ec03e80930816042a015c01500561754002801c8057002c21f802b0712000405f800507b200540ca80b90b3e1ec41b88513015a45dc03580bb086610d4044807d011a0244049835f0d961a4c03885db00aa17948c58601042a00e427491cb074e0ee428090dc805700549ad802b0169002e1c48023006600bc01a8005002a02e41b8859f07d600043b19475001500e600b8038802b001405b801501ba001400080750bb202c200ac33701620054000833700ce02da00ac099008e012c1cd80e700ba00ec00a89f9003602a405f86cb019e023a00ac077002a0e240ca4015801a011c1cd803b002a0134208809900960174073857f220221c444c80c90fc500560238077066e0052055c40923d502a607384fb0099012628f874f1069007603a80b6800300741cd80770712065406880a90182182c2cd804900020dc48f78083000a02ac03181610a2642aa068c005019a0072054c01d000a02a42eb8005013e02da060c0050182034c06880c281a70e6c00ec0c100ee034c35d801d009a01dc06f803b0002001403780830086039c1c4819525a615fc4388899047e1f8c2ed8edd0d2602fa06fc00526b602c200ec6bb000a01bc01b80950039025e039809700490376002800881b7030c27f823281b33c2c831846b20cd035e785906708ae4162055c0c3015608ca052d451014903569ac802481a700141c580d1809602c205cc005071602e41c58005016103361cd8088808f0e9c1cd8046819703bc0769046818b0da41a640c1800a02da05cc04b016d00e6043803880bf030402f40b5800a02d2051c56f0a8102862b985e1076a07ea04ec00518750266002805880b702fc347800c80ab028402a85dd00b500962df8024812f17d401240958b9a0092043c5c9004901ce2e3802480c30e8429c4059812e0312008c6cb05c10026004809704650026018809d001a00440128009010e02c402580c30bbe13ec8fa86bb075a02fc34c807325e206f43648061113a4df40b386150aca206a004c011004a1bdc04e800d0062002406185df013222b403040118022021c2e58074802302740068031012a123c066806f016202e42e6804b0186032c36495bb17c61aec151937d0916122402c80e5011206dc13b81df0a564fdc0518063027a004403040598912012c2e6949b028a0162067c5670a810336043809d001a00c405f86cb00e5032e04e8073001902760188097016208cc00d80bf0096030c13780888133030c04c85e10111026611980c3013a0c3c04c409d8466030c27f877b001a47d405f809d004a0224110856f0a360e4c037409d8c7a149404e40ab89f6021a052c59f029102667d880be80e71a6427c8031141a2304430840b090e090404c80a500e60c4413480bc814b0ecc03740998d3213e46e887190809020e0418005012f02e4013c027016d01de00280b8804f1b040138097004a012c015896b001a0c640f99539136a400c28485110156107c1f381c109b21a9c36c80bf0d1e3c3a013c02b063225ac1ec86c1071206542d08049004e071c03380370156107c03b81db03b2469485f4077863244ec1ec82a9116e403414a82871f4e447c03b82ba804f0df41c4802b0092168418c896b0d8202940a98037004e415420f84b902ea0fc425788b7052a129a013c37d001a103403083a9004d)) (q (ReplayFast.packedGroup 6 0x176c2f3806100e600a431381770056029c83a9097212206142248f1f237a423a007c093000e05dc0138003025631ac62a812f163e174c007801122823352008c08500b6004434c8c67005e006c012826105f62e7a008c09302ee07544ea400f81260d140bb869303aa10e2006c0930b0615dc62a40078186009c1a2800300ca001c0068217005643a2006c0930c06003406140078126180c061800300ca001c10b800d803a0134019805a800f000c003809302ee05a43498699059e16a4a2940078126180c061802700ca000c095800d09fe1a6430c88972342003c3498007191e0044778400f80ca030c27f8619112e468400f809d001d007e049805f018613fc1a28751003e1e0c28986c9142601b2006c3450019009e0018065004e01d40164033ab4205e4439402d8126030c09581771826305c021812d1812085c2bf83a3172a00b42d78617070a1c6c44c807b10e2006c29a8a131556303a016c0930186177c04a84ff015a007a013c0350126000c0bb804b00ea04b200bc0750061004637d86f90149000e049802d00ca001403a801712d600ac01880030022009c01b841f006500de0bb8295234a02f2019c5130145009e016800500ca01d401580310022010404980c302ee054c8178217041e015a008c017000a012c0404003812601d4002802d00ca00c401580170d760aa40bb8297060a0a2c14880110096054c81d8f03209a40fc4678805101a5314234904f0006013c03183e28023005c148828b052e0be403a8005005a0194018802b055205dc0618033056e004402f863d0d021b24013821700a20134021875109fe1812013c09321a240bc7a48ffb2196054c01f80e9119e071c40487bd01350046002802d006e05dc016801700ea00144b58065060a0a2c06182f9006200ac0138089042e0144008804c804f019487490d10cbe1984875802721c100de6138054806700b400280c305220a2c00b807500ca00c44b582a902ee00cc00b86bb05220b2c145804903b600da024c075000a00b403280310056005c4b582a9209a40bc81f9045042e023c45c403381260194015815300e240ec826902f207e4114324807700d20a7c45c401581260052016c3a1005a01d41cd8032806b01d484c402980520e32016c09300ca0c9c1d0801d009200d402d81610eae147c2b6879f0fca20b443e818d031e4814016855f0ac207bc07882df09ae143441d83be815b024c00c851280930124437809307420074a0c805a8093024c3a883a1003a0c9c415887b015a016c0248161240a00b428f879f0abe0eec1dc82290ac21f942f48667031a063c0788506815b024c2c1801c815304c400e40658046024c03280010b31027e4bf86408127001404985d7013e01f2053c00509be029a052c217107e4f02051c0a3014a116c22e8f9e814b3e642319154814745247c98469229900ee3208bcb074e00ea04ec01b135101fe1fb83a500fe025458f4099812a01fa03dccbb02623042022c3a1008900261cd800880e3054c015807128a601ec8174019815e02cca898018812f176c2f380730c4900c601889e50099005e002807c801b005c0064007802e0272000c0070001024e00b82bc81230f44000401380260002047c0170a4d023625580008113005c1a14087802e0d62040c017124101f600b8b1280f7005c3ed4077802e084a03ac379000101c600b895680df005c4d5406b802e2712034c01714d9019e00b948680cb41fc0004063a5de0002030c76f0001017e3ad800080bb005c6b3405b802e10da02cc017185d015e00b8b1880ab005c61d4051802e30f2026c0171881011e00b8ac2808b005c5514043802e301201ec017196100ee00b8a728073005c6bc4035802e279a019c017192d002e00b8c188013005c6734003a0ce000c000803520b200cc1bc838f1e160364231859920a600241f8932126324614832906d01c200e400540358856000c06b4033806a000e000828f20820a5481e82230066411c1699067071e469400180cb05664794834803b0f76200432d93e120b100ee02282b3101e20444038823048e1a6492d40358002005c0038033208e0de4785806501e6419c06b846320a650a41f893212632196c8c290651b1a41a482486fb05c500ce000801705164104148903d20ce00ec3d7880d298a41a401a82971e160de41c7803d02e63c7498381e720ca41244c380690066134c3b781210d46418201ec29700a20004002838f070500ee0008035052e3c2c148903d007e419c1bc838f08c601ec06b90532632038401cc17300a100d614b8f0b01e240d2019c01720c63c7498390350066419431490490c1e108a017c001052a16da012c00105160a440af4023871e000200fc0170002008c002801f003a00949cd802f180a10dc2f085410a3e18543648899113621c443f85350aba157c21583471152198c61d8a45081a30e2017c001000a4e6c011801f003a00941da8c0b0bc2150428f86150d92226444d887110fe14d42ae842b086a10346088a45181d0096000857f0935007e000802f004a007c00290492126126c0bc90e2805f00bc0e38025003e0014011860b006a00c43bd904921c6454c01c9151030e19040cb8f99007a28a485b84fd021e04d40e4403983363c7201ac5db0bbe025401880290c1900be000838f002e001400e801f0046) (q (ReplayFast.packedGroup 4 0x2c046805c801700240328093003a10340468093003a001c01c87f9010900260048000800f024c00e800b0d1e000420680070b060c0a003c00b0002001c20683a70c5e1d5400180230026003c006803a801f024c1f7400d80020c9c1d494270a42026404f400b81260244006800b0b0615dc6ce400d8002024401180528017024c00e8001000e0e8402d87550a3e058421a879f02a1001e03a80910016001c01e400b8126007400580030046000401a82a9001a160c009400d8126008c1f7400b8002002c03a80230089002e206868f0605001e1d080018006020c0358001000e000a000c07d000601e404980230c8201d40018083000200740058c1718de2cac10680208017000483c809300ea4e6c00182c5003a024400a885d0d92008c32080831bd621bc8d080310f05001e049800100461904061821700ea4e6c003841d18aa0ed42bf85af0bbe01fa003c0930002008c32080c300ea0284604821107461b2442e8b94800301f40018093003a008c3208001018615fc003808310ba0134364854100b5000604980750086008c320801d0002013400182c500b6019c02c80ab10de20ac6a5800a800f13c418b8003804605040028093000e02a40014007800e019400b400780ca01ac013800f02c2001c0068177068a019400180c5012e) (ReplayFast.packedGroup 2 0x5012200041d080810006001c03e8093004617641628018800f002c0018093083e002400e840d000e003457e80930d8200040118315010e054c0459054801b000403c806e800f024c00e80070aca160c0318023008d002e001800b09e20c5c03e400b800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34463 : (runProg 6 (evenMask 217) (s34463,get4 s34463 0) p34463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h92 h93 h100 h107 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R (R Z6944 u80 80) u116 116),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4582,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5312,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2449 u107 107),Z5954,(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R Z189 u100 100),Z3722,(R (R Z7200 u80 80) u116 116),(R Z189 u100 100)⟩,⟨Z958,Z4779,Z958,Z958⟩,⟨(R u117 Z1900 117),Z5402,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2661 u116 116),(R Z6394 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3974,(R Z7483 u80 80),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z4923 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2048 36),(R Z5544 u93 93),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6737,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z553,Z4287,Z7829,Z553⟩,⟨(R u92 Z1433 92),Z5035,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u36 Z2256 36),Z5710,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6822,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3546,(R Z7038 u80 80),(R u65 Z22 65)⟩,⟨Z811,Z4631,Z811,Z811⟩,⟨(R Z1760 u100 100),(R Z5332 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2491,Z6026,Z2491,Z2491⟩⟩,⟨⟨Z285,Z3763,(R Z7270 u116 116),Z285⟩,⟨(R Z1049 u53 53),(R Z4799 u93 93),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5425 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u117 Z2755 117),Z6522,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4030,(R Z7610 u116 116),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z4945,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2089 57),(R Z5570 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6756,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u92 Z588 92),(R Z4335 u107 107),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5200,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2294 u100 100),(R Z5760 u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3326,Z6856,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,Z7102,(R u1 Z39 1)⟩,⟨Z864,Z4699,Z864,Z864⟩,⟨(R (R Z1816 u100 100) u107 107),Z5351,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u121 Z2548 121),Z6122,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3827,(R Z7375 u116 116),(R u7 Z314 7)⟩,⟨Z1118,Z4832,Z1118,Z1118⟩,⟨Z1974,(R Z5476 u107 107),Z1974,Z1974⟩,⟨(R u126 Z2813 126),Z6638,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z478,Z4090,Z7723,Z478⟩,⟨(R u92 Z1328 92),(R Z4973 u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2175,Z5602,Z2175,Z2175⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6776,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z649 u93 93),(R Z4399 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1578,(R Z5229 u93 93),Z1578,Z1578⟩,⟨(R Z2345 u125 125),(R Z5794 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3378,(R Z6872 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,Z7158,(R u65 Z71 65)⟩,⟨(R u84 Z905 84),(R Z4742 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1833 36),Z5381,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2623,Z6266,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R Z7454 u80 80),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),(R Z4874 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2012 71),(R (R Z5512 u93 93) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2856,Z6715,Z2856,Z2856⟩⟩,⟨⟨Z503,Z4231,(R Z7801 u116 116),Z503⟩,⟨Z1378,Z5009,Z1378,Z1378⟩,⟨Z2213,(R Z5624 u107 107),Z2213,Z2213⟩,⟨(R u121 Z3059 121),Z6800,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4452,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u30 Z1620 30),(R Z5268 u107 107),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2407,Z5827,Z2407,Z2407⟩,⟨Z3428,Z6893,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3491,Z6983,(R u1 Z7 1)⟩,⟨Z765,(R Z4592 u107 107),Z765,Z765⟩,⟨(R u36 Z1723 36),Z5317,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2453 u107 107),Z5974,(R Z2453 u107 107),(R Z2453 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3738,Z7224,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z999 84),Z4784,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1911 117),Z5407,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2665,Z6434,Z2665,Z2665⟩⟩,⟨⟨(R Z386 u80 80),Z3987,Z7534,(R Z386 u80 80)⟩,⟨Z1212,(R Z4928 u107 107),Z1212,Z1212⟩,⟨Z2064,(R Z5549 u93 93),Z2064,Z2064⟩,⟨Z2907,Z6742,Z2907,Z2907⟩⟩,⟨⟨Z561,Z4295,(R Z7844 u116 116),Z561⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5041,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u36 Z2260 36),(R Z5723 u107 107),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3255,Z6831,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3570,(R Z7051 u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z825 1),Z4655,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1764 u100 100),(R Z5337 u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6046,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z290,Z3778,(R Z7276 u116 116),Z290⟩,⟨Z1076,Z4812,Z1076,Z1076⟩,⟨Z1954,Z5432,Z1954,Z1954⟩,⟨(R u117 Z2764 117),Z6582,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z436,Z4042,(R Z7616 u116 116),Z436⟩,⟨(R u57 Z1248 57),Z4950,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R Z5575 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z609,Z4351,Z609,Z609⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5205,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5771,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3337,Z6860,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3647,Z7140,(R u1 Z43 1)⟩,⟨(R Z888 u20 20),Z4704,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u36 Z1821 36),Z5366,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2576,Z6142,Z2576,Z2576⟩⟩,⟨⟨(R u71 Z318 71),Z3831,(R Z7381 u116 116),(R u71 Z318 71)⟩,⟨(R Z1126 u94 94),Z4837,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1981 7),Z5492,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2825,Z6654,Z2825,Z2825⟩⟩,⟨⟨Z484,Z4100,Z7771,Z484⟩,⟨Z1358,Z4980,Z1358,Z1358⟩,⟨Z2185,Z5607,Z2185,Z2185⟩,⟨(R u57 Z3021 57),(R Z6784 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z653,(R Z4411 u93 93),Z653,Z653⟩,⟨Z1597,(R Z5234 u93 93),Z1597,Z1597⟩,⟨(R u126 Z2380 126),(R Z5801 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,Z6878,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,Z7166,(R u7 (R u1 Z100 1) 7)⟩,⟨Z910,Z4748,Z910,Z910⟩,⟨(R u36 Z1837 36),(R Z5385 u107 107),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2632,(R Z6322 u80 80),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R (R Z7459 u80 80) u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),Z4884,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2019 71),(R Z5516 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2862 117),Z6722,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨Z518,Z4244,Z7808,Z518⟩,⟨Z1393,Z5015,Z1393,Z1393⟩,⟨(R u36 Z2244 36),Z5635,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6807,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4514,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,Z5276,Z1659,Z1659⟩,⟨Z2418,Z5841,Z2418,Z2418⟩,⟨Z3439,Z6897,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7016,(R u1 Z14 1)⟩,⟨Z773,(R Z4602 u107 107),Z773,Z773⟩,⟨Z1729,Z5322,Z1729,Z1729⟩,⟨Z2463,Z5994,Z2463,Z2463⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3754,Z7258,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4789,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1928,Z5415,Z1928,Z1928⟩,⟨Z2671,Z6462,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),Z4006,Z7549,(R u1 Z398 1)⟩,⟨(R u84 Z1219 84),Z4935,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2076,(R (R Z5554 u93 93) u107 107),Z2076,Z2076⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6746 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R Z571 u28 28),Z4306,(R Z7851 u116 116),(R Z571 u28 28)⟩,⟨(R u92 Z1443 92),Z5048,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2281,Z5736,Z2281,Z2281⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6837 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3579,(R Z7074 u80 80),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),Z4675,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1770 36),Z5342,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u57 Z2515 57),Z6074,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z294,Z3789,(R Z7288 u116 116),Z294⟩,⟨(R u30 Z1087 30),(R (R Z4817 u93 93) u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1962,Z5437,Z1962,Z1962⟩,⟨(R (R u117 Z2770 117) u125 125),Z6606,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨Z456,Z4057,Z7627,Z456⟩,⟨(R u121 Z1276 121),Z4956,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,(R Z5580 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2957 121),Z6766,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,(R Z4369 u93 93),Z623,Z623⟩,⟨Z1554,Z5209,Z1554,Z1554⟩,⟨Z2325,Z5776,Z2325,Z2325⟩,⟨Z3352,Z6864,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,Z7145,(R u65 Z63 65)⟩,⟨(R u84 Z894 84),Z4724,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1825 36),Z5371,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2607 u116 116),Z6202,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R Z7414 u80 80),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R Z4859 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),Z5497,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2848 u53 53),Z6686,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z488,Z4116,Z7787,Z488⟩,⟨(R u92 Z1368 92),Z4984,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2194,Z5612,Z2194,Z2194⟩,⟨(R u57 Z3031 57),(R Z6788 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4417 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1602 u93 93),Z5239,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 Z2388 126),(R Z5809 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z6884,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,Z7185,(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,(R Z4770 u93 93),Z935,Z935⟩,⟨(R u36 Z1842 36),Z5391,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2651,(R (R Z6342 u80 80) u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),Z3895,(R Z7464 u80 80),(R u7 Z339 7)⟩,⟨(R u71 Z1171 71),Z4891,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R Z5532 u93 93),Z2030,Z2030⟩,⟨(R u117 Z2866 117),Z6726,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4259 u93 93),(R Z7813 u116 116),(R Z543 u107 107)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5020,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2248,Z5640,Z2248,Z2248⟩,⟨(R (R Z3118 u116 116) u128 128),Z6812,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4534,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R Z5283 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,Z5852,Z2429,Z2429⟩,⟨Z3446,Z6910,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R Z7025 u116 116),(R u1 Z18 1)⟩,⟨Z779,(R Z4614 u107 107),Z779,Z779⟩,⟨Z1756,(R Z5327 u93 93),Z1756,Z1756⟩,⟨(R (R Z2480 u46 46) u64 64),Z6010,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨Z267,Z3759,Z7265,Z267⟩,⟨(R (R u84 Z1019 84) u116 116),Z4794,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1946 u46 46),(R Z5420 u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u36 Z2678 36),Z6502,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨(R u65 Z418 65),Z4018,Z7602,(R u65 Z418 65)⟩,⟨Z1223,Z4939,Z1223,Z1223⟩,⟨(R Z2081 u100 100),(R Z5564 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2939 57),Z6751,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z581,Z4311,Z581,Z581⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5195,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2290 u100 100) u107 107),Z5750,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3319,Z6851,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3609,(R (R Z7080 u80 80) u116 116),Z35⟩,⟨(R u65 Z853 65),Z4684,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,Z5346,Z1803,Z1803⟩,⟨(R u121 Z2541 121),(R Z6094 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3823,Z7367,(R u7 Z304 7)⟩,⟨Z1108,(R Z4825 u93 93),Z1108,Z1108⟩,⟨Z1968,Z5462,Z1968,Z1968⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z6622 u116 116),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z467,(R Z4067 u93 93),(R Z7703 u116 116),Z467⟩,⟨(R u30 Z1305 30),(R Z4969 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5598,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6771,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z632,(R Z4383 u93 93),Z632,Z632⟩,⟨Z1571,(R Z5224 u93 93),Z1571,Z1571⟩,⟨Z2336,Z5787,Z2336,Z2336⟩,⟨Z3372,Z6868,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,Z7153,(R u65 Z67 65)⟩,⟨(R u84 Z901 84),Z4736,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1829 36),Z5376,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R Z2612 u116 116),Z6222,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R Z7435 u80 80),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z4865,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1996 7),Z5507,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2852 117),(R Z6702 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z492,(R Z4199 u93 93),(R Z7792 u116 116),Z492⟩,⟨(R u92 Z1373 92),Z4990,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2208,(R Z5617 u107 107),Z2208,Z2208⟩,⟨(R u121 Z3045 121),(R Z6792 u80 80),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z687,Z4446,Z687,Z687⟩,⟨Z1606,Z5244,Z1606,Z1606⟩,⟨(R u126 Z2394 126),Z5817,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3715,(R Z7195 u80 80),(R u36 Z159 36)⟩,⟨Z943,(R Z4775 u107 107),Z943,Z943⟩,⟨Z1893,Z5397,Z1893,Z1893⟩,⟨Z2657,Z6374,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z343 7),(R Z3939 u107 107),(R Z7470 u80 80),(R u7 Z343 7)⟩,⟨Z1182,Z4896,Z1182,Z1182⟩,⟨(R u36 Z2042 36),(R Z5539 u93 93),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2884,Z6731,Z2884,Z2884⟩⟩,⟨⟨Z547,Z4273,Z7824,Z547⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5028 u107 107),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2252,Z5646,Z2252,Z2252⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z6816 u116 116),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4562,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2437,Z5860,Z2437,Z2437⟩,⟨Z3458,(R Z6935 u80 80),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,Z6950,(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4584,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5313 u93 93),Z1712,Z1712⟩,⟨(R Z2450 u107 107),Z5958,(R Z2450 u107 107),(R Z2450 u107 107)⟩⟩,⟨⟨Z194,Z3733,Z7210,Z194⟩,⟨Z969,Z4781,Z969,Z969⟩,⟨(R u117 Z1903 117),Z5403,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2662 u116 116),Z6418,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3984,(R (R Z7484 u80 80) u116 116),(R u71 Z366 71)⟩,⟨(R Z1207 u20 20),Z4924,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,(R Z5545 u93 93),Z2054,Z2054⟩,⟨(R (R Z2900 u54 54) u64 64),Z6739,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z555,Z4291,(R Z7830 u116 116),Z555⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5036,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u36 Z2257 36),Z5712,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6823,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3547,Z7042,(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1761 u100 100),(R Z5333 u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2501 u128 128),Z6030,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z287,Z3764,Z7273,Z287⟩,⟨(R u117 Z1053 117),Z4800,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1951,(R Z5426 u93 93),Z1951,Z1951⟩,⟨(R u117 Z2757 117),(R Z6526 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4031,Z7613,(R u65 Z428 65)⟩,⟨Z1228,Z4946,Z1228,Z1228⟩,⟨(R u57 Z2095 57),(R Z5571 u93 93),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6757,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u92 Z592 92),Z4342,(R u92 Z592 92),(R u92 Z592 92)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5201,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2295,Z5766,Z2295,Z2295⟩,⟨Z3328,Z6857,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7105 u116 116),(R u1 Z40 1)⟩,⟨Z882,Z4700,Z882,Z882⟩,⟨(R Z1817 u107 107),Z5363,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3828,Z7378,(R u7 Z315 7)⟩,⟨Z1121,Z4833,Z1121,Z1121⟩,⟨Z1975,(R Z5479 u107 107),Z1975,Z1975⟩,⟨(R u126 Z2815 126),Z6642,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z479,Z4094,(R Z7725 u116 116),Z479⟩,⟨(R Z1339 u94 94),(R Z4976 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2177,Z5603,Z2177,Z2177⟩,⟨Z3018,(R Z6777 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z650 u93 93),(R Z4400 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1586,(R Z5230 u93 93),Z1586,Z1586⟩,⟨(R Z2346 u125 125),(R Z5796 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,Z6874,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z7163,Z88⟩,⟨(R u84 Z906 84),Z4744,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u36 Z1834 36),(R Z5382 u107 107),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2625,(R Z6286 u116 116),Z2625,Z2625⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R Z7456 u80 80),(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),(R Z4875 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2013 71),(R Z5513 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2858,(R Z6716 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z509,Z4232,Z7802,Z509⟩,⟨Z1384,Z5010,Z1384,Z1384⟩,⟨Z2214,Z5626,Z2214,Z2214⟩,⟨(R Z3069 u107 107),Z6801,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z703 u94 94),Z4458,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5270,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2409,Z5835,Z2409,Z2409⟩,⟨Z3430,Z6894,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,Z7009,(R u1 Z11 1)⟩,⟨Z769,(R Z4594 u107 107),Z769,Z769⟩,⟨(R u36 Z1724 36),(R Z5318 u107 107),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2454,Z5978,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3739,(R Z7225 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4785 u93 93),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u117 Z1914 117),Z5409,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,(R Z6442 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z387,Z3990,Z7539,Z387⟩,⟨(R u84 Z1213 84),Z4930,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2070,(R Z5550 u93 93),Z2070,Z2070⟩,⟨Z2914,Z6743,Z2914,Z2914⟩⟩,⟨⟨Z564,Z4296,Z7845,Z564⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5042,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2261,Z5730,Z2261,Z2261⟩,⟨Z3257,Z6832,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,Z7061,(R u65 Z28 65)⟩,⟨(R u1 Z827 1),Z4662,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1765,(R Z5338 u93 93),Z1765,Z1765⟩,⟨(R (R Z2506 u80 80) u128 128),Z6054,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z291,Z3780,Z7283,Z291⟩,⟨Z1077,(R Z4813 u93 93),Z1077,Z1077⟩,⟨Z1956,Z5433,Z1956,Z1956⟩,⟨(R (R u117 Z2766 117) u125 125),Z6586,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨Z440,Z4044,Z7618,Z440⟩,⟨(R u121 Z1265 121),Z4951,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),(R Z5576 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2953 121),Z6761,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z615,Z4352,Z615,Z615⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5206,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5772,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3339,(R Z6861 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3649,Z7141,(R u1 Z44 1)⟩,⟨Z889,Z4707,Z889,Z889⟩,⟨(R u36 Z1822 36),Z5367,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6150,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z319 71),Z3833,(R Z7402 u80 80),(R u71 Z319 71)⟩,⟨(R Z1127 u94 94),Z4849,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1984 7),Z5493,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2830,(R Z6666 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z485,Z4102,Z7772,Z485⟩,⟨(R Z1363 u28 28),Z4981,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2186,(R Z5608 u107 107),Z2186,Z2186⟩,⟨(R u57 Z3022 57),(R Z6785 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z654,(R Z4412 u93 93),Z654,Z654⟩,⟨Z1598,Z5236,Z1598,Z1598⟩,⟨(R u126 Z2382 126),(R Z5804 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,(R Z6879 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3690,(R Z7168 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z915,Z4749,Z915,Z915⟩,⟨(R u36 Z1838 36),(R Z5387 u107 107),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2633,(R Z6330 u80 80),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z336 7),Z3883,(R Z7460 u80 80),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),Z4886,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2021 71),(R Z5518 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2863 117),Z6723,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z519,Z4246,Z7809,Z519⟩,⟨(R u92 Z1421 92),Z5016,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2245,Z5636,Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6809,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4518 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5277 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2425,Z5842,Z2425,Z2425⟩,⟨Z3441,Z6898,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,Z7018,(R u1 Z15 1)⟩,⟨Z774,(R Z4603 u107 107),Z774,Z774⟩,⟨Z1743,Z5324,Z1743,Z1743⟩,⟨Z2472,Z5998,Z2472,Z2472⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3756,Z7260,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4790 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1931,Z5416,Z1931,Z1931⟩,⟨(R u36 Z2672 36),Z6466,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u1 Z401 1),Z4010,(R Z7550 u116 116),(R u1 Z401 1)⟩,⟨(R u84 Z1220 84),Z4936,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2077 u100 100),(R (R Z5557 u93 93) u107 107),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2928 u128 128),Z6747,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u92 Z575 92),Z4307,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u30 Z1450 30),Z5054,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2284,Z5738,Z2284,Z2284⟩,⟨(R (R Z3261 u125 125) u128 128),Z6848,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7075 u80 80),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),Z4676,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1771 36),(R Z5343 u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u57 Z2516 57),Z6082,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z295,Z3818,(R Z7290 u116 116),Z295⟩,⟨Z1088,(R Z4819 u93 93),Z1088,Z1088⟩,⟨Z1963,Z5438,Z1963,Z1963⟩,⟨(R (R u117 Z2771 117) u125 125),Z6610,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z459,Z4059,(R Z7628 u116 116),Z459⟩,⟨(R u121 Z1277 121),Z4965,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2145,(R Z5584 u93 93),Z2145,Z2145⟩,⟨(R u121 Z2961 121),Z6767,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z625,(R Z4371 u93 93),Z625,Z625⟩,⟨Z1557,Z5220,Z1557,Z1557⟩,⟨Z2330,Z5777,Z2330,Z2330⟩,⟨Z3353,Z6865,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3656,Z7147,(R u65 Z64 65)⟩,⟨Z895,Z4732,Z895,Z895⟩,⟨(R u36 Z1826 36),Z5372,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R Z2608 u116 116),Z6206,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R Z7416 u80 80),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z4861,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),Z5498,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2849 u53 53),Z6690,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z489,Z4191,Z7788,Z489⟩,⟨(R u92 Z1369 92),Z4985,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2196,Z5614,Z2196,Z2196⟩,⟨(R u57 Z3032 57),(R Z6789 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4419 u93 93),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1603 u93 93),Z5240,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2390 126),(R Z5814 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z6885,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R Z7191 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z938 u20 20),Z4771,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1843 36),Z5394,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2652,Z6354,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),Z3923,(R Z7465 u80 80),(R u7 Z340 7)⟩,⟨(R u71 Z1172 71),Z4892,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2035 36),(R (R Z5533 u93 93) u107 107),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2868,Z6727,Z2868,Z2868⟩⟩,⟨⟨(R Z544 u107 107),(R Z4260 u93 93),(R Z7815 u116 116),(R Z544 u107 107)⟩,⟨(R u92 Z1426 92),(R Z5021 u107 107),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2249,Z5641,Z2249,Z2249⟩,⟨(R u126 Z3204 126),Z6813,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4535,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5284 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2430,Z5854,Z2430,Z2430⟩,⟨Z3447,Z6912,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R Z7029 u116 116),(R u65 Z19 65)⟩,⟨Z780,(R Z4616 u107 107),Z780,Z780⟩,⟨Z1757,(R Z5329 u93 93),Z1757,Z1757⟩,⟨Z2481,Z6014,Z2481,Z2481⟩⟩,⟨⟨Z268,Z3760,Z7267,Z268⟩,⟨Z1023,Z4796,Z1023,Z1023⟩,⟨(R Z1947 u54 54),(R Z5421 u93 93),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u36 Z2680 36),Z6506,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u65 Z421 65),Z4022,Z7605,(R u65 Z421 65)⟩,⟨Z1224,Z4941,Z1224,Z1224⟩,⟨(R Z2082 u100 100),(R Z5566 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2940 57),Z6752,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u92 Z582 92),(R Z4316 u93 93),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5197,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2291 u107 107),(R Z5754 u107 107),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3321,Z6852,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z7086,(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z4686,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5347,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2542 121),(R Z6110 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z305 7),Z3824,Z7370,(R u7 Z305 7)⟩,⟨Z1109,Z4828,Z1109,Z1109⟩,⟨Z1969,Z5468,Z1969,Z1969⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6626,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z472,(R Z4068 u93 93),Z7708,Z472⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4970 u93 93) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5599 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6772,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z638,(R (R Z4387 u93 93) u107 107),Z638,Z638⟩,⟨Z1572,(R Z5225 u93 93),Z1572,Z1572⟩,⟨Z2339,(R Z5789 u107 107),Z2339,Z2339⟩,⟨Z3373,Z6869,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3666,Z7154,(R u65 Z68 65)⟩,⟨(R u84 Z902 84),(R Z4737 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1830 36),Z5377,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2613,(R Z6226 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R Z7437 u80 80),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z4866,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1997 7),Z5508,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2853 117),(R Z6710 u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z493,(R Z4200 u93 93),Z7798,Z493⟩,⟨(R u92 Z1375 92),Z5002,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2209,(R Z5618 u107 107),Z2209,Z2209⟩,⟨(R u121 Z3046 121),Z6797,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z696,Z4448,Z696,Z696⟩,⟨(R u30 Z1608 30),Z5245,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2401,Z5820,Z2401,Z2401⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3716,(R Z7197 u80 80),(R Z162 u20 20)⟩,⟨(R u84 Z947 84),Z4776,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1894 u53 53),Z5398,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2658,Z6382,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z344 7),Z3947,(R Z7471 u80 80),(R u7 Z344 7)⟩,⟨Z1197,Z4901,Z1197,Z1197⟩,⟨Z2044,(R Z5540 u93 93),Z2044,Z2044⟩,⟨Z2885,Z6732,Z2885,Z2885⟩⟩,⟨⟨Z548,Z4275,(R Z7825 u116 116),Z548⟩,⟨(R u92 Z1430 92),Z5029,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u36 Z2253 36),Z5650,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3211,Z6817,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z725 7),Z4566,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5305,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,Z5861,Z2441,Z2441⟩,⟨Z3469,(R Z6937 u80 80),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,Z6964,(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4585,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1713 36),Z5314,(R u36 Z1713 36),(R u36 Z1713 36)⟩,⟨Z2451,Z5962,Z2451,Z2451⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3735,Z7220,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z997 84),Z4782,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1905 117),Z5405,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2663 u116 116),Z6422,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z3985,(R (R Z7486 u80 80) u116 116),(R u71 Z367 71)⟩,⟨(R u84 Z1209 84),Z4926,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2058,(R Z5546 u93 93),Z2058,Z2058⟩,⟨(R (R Z2902 u54 54) u64 64),Z6740,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z557,Z4292,(R Z7835 u116 116),Z557⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5039,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2258,Z5714,Z2258,Z2258⟩,⟨(R (R Z3234 u61 61) u64 64),Z6826,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,Z7048,(R u65 Z25 65)⟩,⟨(R u1 Z817 1),Z4650,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u100 100),(R Z5334 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6038,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨Z288,Z3775,Z7274,Z288⟩,⟨(R u117 Z1056 117),Z4803,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,(R Z5429 u93 93),Z1952,Z1952⟩,⟨(R u117 Z2758 117),Z6570,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4032,Z7614,(R u65 Z430 65)⟩,⟨Z1232,Z4947,Z1232,Z1232⟩,⟨(R u121 Z2115 121),(R Z5572 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2949 121),Z6758,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z594 u80 80),Z4348,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5202,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2310,Z5768,Z2310,Z2310⟩,⟨Z3333,Z6858,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,Z7109,(R u1 Z41 1)⟩,⟨(R Z885 u20 20),Z4702,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1819 36),(R Z5364 u107 107),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3829,Z7379,(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z4835,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1976,(R Z5480 u107 107),Z1976,Z1976⟩,⟨(R u126 Z2816 126),(R Z6646 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z482,Z4098,(R Z7728 u116 116),Z482⟩,⟨Z1341,(R Z4977 u93 93),Z1341,Z1341⟩,⟨Z2180,Z5605,Z2180,Z2180⟩,⟨(R u57 Z3019 57),(R Z6780 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4403 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1588,(R Z5232 u93 93),Z1588,Z1588⟩,⟨(R Z2347 u125 125),(R Z5799 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,Z6875,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3675,Z7164,(R u7 (R u1 Z89 1) 7)⟩,⟨Z907,Z4745,Z907,Z907⟩,⟨(R u36 Z1835 36),(R Z5383 u107 107),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2626,(R Z6294 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z333 71),Z3875,(R Z7457 u80 80),(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),Z4878,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2016 71),(R Z5514 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2859,Z6718,Z2859,Z2859⟩⟩,⟨⟨Z514,Z4235,Z7803,Z514⟩,⟨Z1385,Z5011,Z1385,Z1385⟩,⟨Z2242,Z5632,Z2242,Z2242⟩,⟨Z3071,(R Z6804 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4464,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u92 Z1637 92),Z5274,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2411,Z5836,Z2411,Z2411⟩,⟨Z3433,Z6895,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3498,Z7012,(R u1 Z12 1)⟩,⟨Z770,(R Z4596 u107 107),Z770,Z770⟩,⟨(R u36 Z1726 36),Z5320,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2459,Z5982,Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3752,Z7243,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1002 84),Z4786,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1919,Z5410,Z1919,Z1919⟩,⟨Z2668,Z6446,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z389 1),(R Z3996 u93 93),Z7541,(R u1 Z389 1)⟩,⟨(R u84 Z1215 84),Z4931,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2071,(R (R Z5552 u93 93) u107 107),Z2071,Z2071⟩,⟨Z2920,Z6744,Z2920,Z2920⟩⟩,⟨⟨(R Z569 u28 28),Z4303,(R Z7846 u116 116),(R Z569 u28 28)⟩,⟨(R u92 Z1439 92),Z5044,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R u36 Z2262 36),Z5731,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6833,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7071 u80 80),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1767 36),(R Z5339 u93 93),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2507,Z6058,Z2507,Z2507⟩⟩,⟨⟨Z292,Z3782,(R Z7285 u116 116),Z292⟩,⟨Z1079,(R Z4815 u93 93),Z1079,Z1079⟩,⟨Z1957,(R Z5434 u107 107),Z1957,Z1957⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6594 u116 116),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z452,Z4046,Z7624,Z452⟩,⟨(R u121 Z1270 121),(R Z4952 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2128 121),(R Z5578 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2955 121),(R Z6762 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4358,Z620,Z620⟩,⟨(R u30 Z1521 30),Z5207,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5773,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,Z6862,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3651,(R Z7143 u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z891 84),Z4721,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1823 36),Z5368,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6154,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z320 71),Z3837,(R Z7404 u80 80),(R u71 Z320 71)⟩,⟨(R Z1128 u94 94),Z4853,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1986 7),Z5494,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2833,Z6674,Z2833,Z2833⟩⟩,⟨⟨Z486,Z4103,(R Z7774 u116 116),Z486⟩,⟨(R Z1364 u28 28),(R Z4982 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2187,Z5609,Z2187,Z2187⟩,⟨(R u57 Z3029 57),(R Z6786 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z657,(R Z4415 u93 93),Z657,Z657⟩,⟨(R Z1600 u93 93),Z5237,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2384 126),(R Z5805 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,(R Z6881 u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R Z7170 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4750,Z928,Z928⟩,⟨(R u36 Z1839 36),(R Z5388 u107 107),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2634,(R Z6334 u80 80),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z337 7),Z3884,(R Z7461 u80 80),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),Z4887,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2022 71),(R Z5519 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u117 Z2864 117),Z6724,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z540,Z4248,(R Z7810 u116 116),Z540⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5018,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2246,Z5637,Z2246,Z2246⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6810,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4526,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5278 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2426,Z5850,Z2426,Z2426⟩,⟨Z3443,(R Z6899 u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,Z7019,(R u1 Z16 1)⟩,⟨Z776,(R Z4604 u107 107),Z776,Z776⟩,⟨Z1746,Z5325,Z1746,Z1746⟩,⟨(R (R Z2475 u46 46) u64 64),Z6002,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z247,Z3757,Z7262,Z247⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4792,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1937,Z5417,Z1937,Z1937⟩,⟨(R u36 Z2674 36),Z6478,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u1 Z402 1),Z4011,(R Z7559 u116 116),(R u1 Z402 1)⟩,⟨(R u84 Z1221 84),Z4937,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2078 u100 100),(R (R Z5558 u93 93) u107 107),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6748,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z576,Z4308,Z576,Z576⟩,⟨Z1461,Z5193,Z1461,Z1461⟩,⟨Z2287,Z5740,Z2287,Z2287⟩,⟨(R Z3263 u125 125),Z6849,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3598,(R Z7077 u80 80),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),Z4682,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1773 36),Z5344,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2535 121),Z6086,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z296,Z3820,(R Z7300 u80 80),Z296⟩,⟨Z1103,(R Z4820 u93 93),Z1103,Z1103⟩,⟨Z1965,Z5441,Z1965,Z1965⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6614,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨Z461,Z4060,(R Z7630 u116 116),Z461⟩,⟨(R Z1282 u93 93),(R Z4966 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5585 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z6768,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z626,(R Z4372 u93 93),Z626,Z626⟩,⟨Z1560,Z5221,Z1560,Z1560⟩,⟨Z2332,Z5781,Z2332,Z2332⟩,⟨Z3355,Z6866,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3658,Z7148,(R u65 Z65 65)⟩,⟨Z897,Z4734,Z897,Z897⟩,⟨(R u36 Z1827 36),(R Z5373 u107 107),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2610 u116 116),Z6214,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3859,(R (R Z7421 u80 80) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z4862,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1993 7),Z5502,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,(R Z6694 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z490,Z4192,(R Z7789 u116 116),Z490⟩,⟨(R u92 Z1370 92),Z4988,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2198,Z5615,Z2198,Z2198⟩,⟨(R u57 Z3033 57),(R Z6790 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z683,(R Z4420 u93 93),Z683,Z683⟩,⟨Z1604,Z5241,Z1604,Z1604⟩,⟨(R u126 Z2391 126),(R Z5815 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3417,(R Z6886 u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3712,(R Z7193 u80 80),Z141⟩,⟨(R Z940 u20 20),Z4773,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1844 36),Z5395,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2655,Z6358,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),Z3931,(R (R Z7466 u80 80) u116 116),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),Z4893,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2036 36),(R Z5534 u93 93),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2876,Z6728,Z2876,Z2876⟩⟩,⟨⟨(R Z545 u107 107),Z4263,(R Z7817 u116 116),(R Z545 u107 107)⟩,⟨(R u92 Z1427 92),(R Z5022 u107 107),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u36 Z2250 36),Z5642,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u126 Z3205 126),Z6814,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4542,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5296,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2431,Z5855,Z2431,Z2431⟩,⟨Z3449,(R Z6915 u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z7032 u116 116),(R u65 Z20 65)⟩,⟨Z783,(R Z4618 u107 107),Z783,Z783⟩,⟨Z1758,(R Z5330 u93 93),Z1758,Z1758⟩,⟨Z2482,Z6018,Z2482,Z2482⟩⟩,⟨⟨Z269,Z3761,Z7268,Z269⟩,⟨Z1044,Z4797,Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5422 u93 93) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u36 Z2683 36),Z6514,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u65 Z422 65),Z4026,Z7607,(R u65 Z422 65)⟩,⟨(R u84 Z1225 84),Z4942,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,(R Z5567 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6753,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u92 Z586 92),Z4318,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5198,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5755 u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3323,Z6853,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7090,(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z4688,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u100 100),Z5349,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6114,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3825,Z7372,(R u7 Z306 7)⟩,⟨Z1112,(R Z4829 u107 107),Z1112,Z1112⟩,⟨Z1971,Z5471,Z1971,Z1971⟩,⟨(R u126 Z2809 126),Z6630,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z473,Z4072,Z7715,Z473⟩,⟨(R u92 Z1316 92),(R Z4971 u93 93),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2164,Z5600,Z2164,Z2164⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6773,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4391 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1574,(R Z5227 u93 93),Z1574,Z1574⟩,⟨(R Z2342 u125 125),(R Z5790 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z6870,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3668,Z7155,(R u65 Z69 65)⟩,⟨(R u84 Z903 84),Z4738,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1831 36),Z5379,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2619,(R Z6234 u80 80),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z3863,(R Z7440 u80 80),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z4867,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2007 71),(R Z5510 u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2854 117),Z6713,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z496,Z4204,Z7799,Z496⟩,⟨(R u92 Z1376 92),Z5004,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2210,(R Z5619 u107 107),Z2210,Z2210⟩,⟨(R u121 Z3055 121),Z6798,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4450,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u30 Z1609 30),Z5246,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2402,Z5821,Z2402,Z2402⟩,⟨Z3425,Z6890,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3718,(R Z7198 u80 80),(R u84 Z181 84)⟩,⟨(R u84 Z950 84),Z4777,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1895 u53 53),Z5400,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2659,Z6386,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z361 71),Z3955,(R (R Z7472 u80 80) u116 116),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z4921,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2045,(R Z5541 u93 93),Z2045,Z2045⟩,⟨Z2888,(R Z6733 u80 80),Z2888,Z2888⟩⟩,⟨⟨Z550,Z4283,Z7827,Z550⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5031,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2254,Z5651,Z2254,Z2254⟩,⟨Z3230,Z6820,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z742 71),Z4570,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5306,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,Z5866,Z2443,Z2443⟩,⟨Z3470,(R Z6939 u80 80),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3489,Z6965,(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4587,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1715 36),Z5316,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2452 u107 107),(R Z5970 u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3737,Z7222,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4783,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u117 Z1909 117),Z5406,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2664 u116 116),Z6430,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3986,Z7513,(R u71 Z370 71)⟩,⟨Z1210,Z4927,Z1210,Z1210⟩,⟨Z2059,(R Z5548 u93 93),Z2059,Z2059⟩,⟨(R (R Z2904 u54 54) u64 64),Z6741,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z559,Z4294,(R Z7838 u116 116),Z559⟩,⟨(R u92 Z1436 92),Z5040,(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u36 Z2259 36),Z5715,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3254,(R Z6827 u116 116),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3564,Z7049,(R u65 Z26 65)⟩,⟨(R u1 Z823 1),Z4654,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R Z5335 u93 93),Z1763,Z1763⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6042 u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z289,Z3776,Z7275,Z289⟩,⟨(R Z1070 u93 93),Z4806,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1953,(R Z5430 u93 93),Z1953,Z1953⟩,⟨(R u117 Z2761 117),Z6574,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4038,Z7615,(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z4949,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R Z5574 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),Z6759,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z599,Z4350,Z599,Z599⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5203,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5769,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3335,Z6859,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,Z7123,(R u1 Z42 1)⟩,⟨(R Z887 u20 20),Z4703,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1820 36),Z5365,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2560,Z6138,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z317 7),Z3830,Z7380,(R u7 Z317 7)⟩,⟨(R Z1124 u94 94),Z4836,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1977,Z5486,Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z6650,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z483,Z4099,Z7769,Z483⟩,⟨Z1353,(R Z4978 u93 93),Z1353,Z1353⟩,⟨Z2183,Z5606,Z2183,Z2183⟩,⟨(R u57 Z3020 57),(R Z6782 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z652,(R Z4404 u93 93),Z652,Z652⟩,⟨Z1589,(R Z5233 u93 93),Z1589,Z1589⟩,⟨(R u126 Z2377 126),(R Z5800 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z6876 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3677,(R Z7165 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z908,Z4746,Z908,Z908⟩,⟨(R u36 Z1836 36),(R Z5384 u107 107),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2629,(R Z6318 u80 80),Z2629,Z2629⟩⟩,⟨⟨Z334,Z3880,(R Z7458 u80 80),Z334⟩,⟨(R u71 Z1161 71),Z4883,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2018 71),(R Z5515 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2860,Z6720,Z2860,Z2860⟩⟩,⟨⟨Z515,Z4243,(R Z7806 u116 116),Z515⟩,⟨Z1386,Z5014,Z1386,Z1386⟩,⟨Z2243,Z5633,Z2243,Z2243⟩,⟨(R (R Z3092 u58 58) u64 64),Z6806,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z705,Z4465,Z705,Z705⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z5275,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2413,Z5837,Z2413,Z2413⟩,⟨Z3437,Z6896,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3500,(R Z7014 u116 116),(R u1 Z13 1)⟩,⟨Z771,(R Z4600 u107 107),Z771,Z771⟩,⟨(R u36 Z1728 36),Z5321,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2461,Z5986,Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3753,Z7257,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4788,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1924,Z5411,Z1924,Z1924⟩,⟨(R u36 Z2669 36),Z6450,(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u1 Z392 1),Z3998,Z7547,(R u1 Z392 1)⟩,⟨Z1217,Z4932,Z1217,Z1217⟩,⟨Z2072,(R (R Z5553 u93 93) u107 107),Z2072,Z2072⟩,⟨(R (R Z2925 u116 116) u128 128),Z6745,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R Z570 u28 28),Z4304,(R Z7849 u116 116),(R Z570 u28 28)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5045,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2280,Z5732,Z2280,Z2280⟩,⟨(R (R Z3259 u125 125) u128 128),Z6834,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R Z7073 u80 80),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),Z4674,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1768 36),Z5341,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨(R u57 Z2509 57),Z6070,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,Z3784,Z7287,Z293⟩,⟨Z1082,(R Z4816 u93 93),Z1082,Z1082⟩,⟨Z1961,Z5436,Z1961,Z1961⟩,⟨(R (R u117 Z2769 117) u125 125),Z6602,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z453,Z4056,(R Z7625 u116 116),Z453⟩,⟨(R u121 Z1271 121),Z4953,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2131 u107 107),(R Z5579 u93 93),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2956 121),(R Z6764 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,Z4364,Z621,Z621⟩,⟨Z1553,(R Z5208 u93 93),Z1553,Z1553⟩,⟨(R Z2321 u61 61),Z5774,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3351,Z6863,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3652,Z7144,(R u65 Z62 65)⟩,⟨(R u84 Z892 84),Z4722,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1824 36),Z5370,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6162 u116 116),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z321 71),Z3840,(R (R Z7409 u80 80) u116 116),(R u71 Z321 71)⟩,⟨Z1129,Z4857,Z1129,Z1129⟩,⟨(R u7 Z1987 7),Z5496,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2834,(R Z6682 u116 116),Z2834,Z2834⟩⟩,⟨⟨Z487,Z4112,(R Z7780 u116 116),Z487⟩,⟨(R Z1365 u28 28),Z4983,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2188,Z5610,Z2188,Z2188⟩,⟨(R u57 Z3030 57),(R Z6787 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z663,(R Z4416 u93 93),Z663,Z663⟩,⟨(R Z1601 u93 93),(R Z5238 u107 107),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2386 126),(R Z5806 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,(R Z6883 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,Z7179,(R u71 (R u65 Z125 65) 71)⟩,⟨Z932,Z4768,Z932,Z932⟩,⟨(R u36 Z1840 36),(R Z5389 u107 107),(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2635,(R Z6338 u80 80),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z338 7),Z3885,(R Z7463 u80 80),(R u7 Z338 7)⟩,⟨(R u71 Z1169 71),Z4888,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2023 71),(R Z5520 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u117 Z2865 117),Z6725,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z541 u107 107),Z4255,Z7812,(R Z541 u107 107)⟩,⟨(R u92 Z1423 92),Z5019,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R u36 Z2247 36),Z5638,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u92 Z3107 92),Z6811,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u7 Z714 7),Z4530,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5282 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2427,Z5851,Z2427,Z2427⟩,⟨Z3445,Z6900,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R Z7020 u116 116),(R u1 Z17 1)⟩,⟨Z777,(R Z4610 u107 107),Z777,Z777⟩,⟨Z1755,Z5326,Z1755,Z1755⟩,⟨(R (R Z2477 u46 46) u64 64),Z6006,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z261,Z3758,(R Z7263 u116 116),Z261⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4793,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5418 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2677,(R Z6486 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),(R Z4014 u107 107),(R Z7562 u116 116),(R u65 Z415 65)⟩,⟨Z1222,(R Z4938 u93 93),Z1222,Z1222⟩,⟨(R Z2079 u100 100),(R Z5560 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6749 u80 80),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u92 Z580 92),Z4309,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R Z1473 u61 61),(R Z5194 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5741,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3317,Z6850,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R Z7078 u80 80),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),Z4683,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1791,Z5345,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6090,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z297,Z3822,Z7365,Z297⟩,⟨Z1105,(R Z4824 u93 93),Z1105,Z1105⟩,⟨Z1966,Z5442,Z1966,Z1966⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6618,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨Z462,(R Z4065 u93 93),(R Z7671 u116 116),Z462⟩,⟨Z1288,(R Z4968 u93 93),Z1288,Z1288⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5586 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z6770,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z629,(R Z4379 u93 93),Z629,Z629⟩,⟨Z1566,(R Z5222 u93 93),Z1566,Z1566⟩,⟨Z2334,Z5786,Z2334,Z2334⟩,⟨Z3357,(R Z6867 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R Z7150 u116 116),(R u65 Z66 65)⟩,⟨Z899,Z4735,Z899,Z899⟩,⟨(R u36 Z1828 36),Z5375,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2611,Z6218,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z326 71),Z3860,(R (R Z7432 u80 80) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),Z4863,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1995 7),Z5506,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2851 u53 53),Z6698,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z491,Z4196,Z7791,Z491⟩,⟨(R u92 Z1372 92),Z4989,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2207,Z5616,Z2207,Z2207⟩,⟨(R u57 Z3034 57),(R (R Z6791 u80 80) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z685,(R Z4434 u107 107),Z685,Z685⟩,⟨(R Z1605 u93 93),Z5242,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 Z2393 126),(R Z5816 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3418,Z6887,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3713,(R Z7194 u80 80),(R u36 Z156 36)⟩,⟨(R Z942 u20 20),Z4774,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1871,Z5396,Z1871,Z1871⟩,⟨Z2656,Z6370,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z342 7),Z3935,(R Z7469 u80 80),(R u7 Z342 7)⟩,⟨(R u71 Z1175 71),Z4895,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u36 Z2041 36),(R Z5535 u93 93),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2878,(R Z6729 u116 116),Z2878,Z2878⟩⟩,⟨⟨Z546,Z4271,Z7823,Z546⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5027 u107 107),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u36 Z2251 36),Z5645,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u126 Z3207 126),Z6815,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4554 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5301,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2435,Z5856,Z2435,Z2435⟩,⟨Z3452,Z6925,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R Z7034 u116 116),(R u65 Z21 65)⟩,⟨Z784,(R Z4620 u107 107),Z784,Z784⟩,⟨(R Z1759 u100 100),(R (R Z5331 u93 93) u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2485,(R Z6022 u116 116),Z2485,Z2485⟩⟩,⟨⟨Z270,Z3762,Z7269,Z270⟩,⟨(R Z1046 u53 53),Z4798,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5424 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u117 Z2748 117),Z6518,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4028,Z7608,(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R Z4943 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2086 57),(R Z5569 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6755,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z587,(R Z4334 u107 107),Z587,Z587⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5199 u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5759 u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3325,(R Z6854 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,Z7098,(R u1 Z38 1)⟩,⟨Z859,Z4698,Z859,Z859⟩,⟨(R (R Z1815 u100 100) u107 107),Z5350,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2547 121),Z6118,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z308 7),Z3826,Z7373,(R u7 Z308 7)⟩,⟨Z1114,Z4831,Z1114,Z1114⟩,⟨Z1972,Z5472,Z1972,Z1972⟩,⟨(R u126 Z2812 126),Z6634,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z476,(R Z4086 u107 107),(R Z7716 u116 116),Z476⟩,⟨(R u92 Z1317 92),(R Z4972 u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2173,Z5601,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6774,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,(R Z4396 u93 93),Z647,Z647⟩,⟨Z1577,(R Z5228 u93 93),Z1577,Z1577⟩,⟨(R Z2344 u125 125),(R Z5793 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z6871,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R Z7156 u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z904 84),Z4741,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1832 36),Z5380,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2620,Z6262,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R (R Z7442 u80 80) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),(R Z4869 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2010 71),(R Z5511 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2855 117),Z6714,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z499,(R Z4220 u107 107),Z7800,Z499⟩,⟨(R u92 Z1377 92),Z5006,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2212,(R Z5623 u107 107),Z2212,Z2212⟩,⟨(R u121 Z3057 121),Z6799,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4451,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1614,Z5267,Z1614,Z1614⟩,⟨Z2404,Z5826,Z2404,Z2404⟩,⟨Z3427,Z6892,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3719,(R Z7199 u80 80),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),Z4778,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1897 u53 53),Z5401,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2660 u116 116),Z6390,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3963,(R (R Z7481 u80 80) u116 116),(R u71 Z363 71)⟩,⟨(R Z1204 u20 20),Z4922,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u36 Z2047 36),(R (R Z5542 u93 93) u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2897,Z6735,Z2897,Z2897⟩⟩,⟨⟨Z551,Z4286,(R Z7828 u116 116),Z551⟩,⟨(R u92 Z1432 92),Z5034,(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨Z2255,Z5652,Z2255,Z2255⟩,⟨Z3231,Z6821,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z745 71),Z4571,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5310,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2448 u107 107),Z5868,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3471,(R Z6943 u80 80),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34463 ok34463)
