import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38690 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 1117021358502264856) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244535) (lf 117654187327552) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177982670) (lf 738667311682322444) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 352267) (lf 3457387) (lf 352267) (lf 352267)) (node (lf 101166882275492) (lf 810742495222071340) (lf 101166882275492) (lf 101166882275492)) (node (lf 47834058006599) (lf 9150639019429028773972) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630361895557480490) (lf 6125039690877872898070) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 3422724115) (lf 981883683873701940) (lf 3422724115) (lf 3422724115)) (node (lf 12819226795) (lf 954862082686713908) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301325) (lf 5682227753418909384712) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712130791) (lf 747685506053357600) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590831888008332066826) (lf 954848888546885656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091763) (lf 9150548930943806783542) (lf 105015777091763) (lf 105015777091763)) (node (lf 117112149942421) (lf 7010591485112017682440) (lf 117112149942421) (lf 117112149942421)) (node (lf 3293463) (lf 828755796904312874) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335431) (lf 3375437) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 7822239228152575868956) (lf 12013854883) (lf 12013854883)) (node (lf 4362592289) (lf 1117018059967332416) (lf 4362592289) (lf 4362592289)) (node (lf 15772475619) (lf 7674728317161321299980) (lf 15772475619) (lf 15772475619))) (node (node (lf 774704907479523460) (lf 3375481) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 129205167038635) (lf 900814488306450476) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 9150621008329054142554) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 7231871356900223533078) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46732801155093) (lf 102258876825611) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450129) (lf 9150503893848021368884) (lf 1450129) (lf 1450129)) (node (lf 7449731143) (lf 7453151213295266594824) (lf 7449731143) (lf 7449731143)) (node (lf 16376365244) (lf 882793494874718240) (lf 16376365244) (lf 16376365244))) (node (node (lf 10477894764999764770828) (lf 98960341893144) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 9076653869361651925142) (lf 981886979388473402) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577650839) (lf 909801896486158344) (lf 16577650839) (lf 16577650839)) (node (lf 3211553) (lf 96764003139632) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1026906483658850332) (lf 11611185285) (lf 11611185285)) (node (lf 42336097181763) (lf 1053952271081799752) (lf 42336097181763) (lf 42336097181763)) (node (lf 134155788124324) (lf 7231817312605183361044) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1187975) (lf 102263641554968) (lf 1187975) (lf 1187975)) (node (lf 1351104630041640972) (lf 8412670155297269645356) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 113813212455107) (lf 134699570216972) (lf 113813212455107) (lf 113813212455107)) (node (lf 15973613744) (lf 999881586957139990) (lf 15973613744) (lf 15973613744))) (node (node (lf 954862087519248516) (lf 136347495432199) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1387139475112869924) (lf 9150620987438333214772) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14027448525) (lf 5903651732698609958920) (lf 14027448525) (lf 14027448525)) (node (lf 3227907) (lf 882795691616272420) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 102261024309272) (lf 121506840682637) (lf 121506840682637)) (node (lf 11511308769138242404376) (lf 9150566947541339553850) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1558297154224275530) (lf 666609715362562060) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440941) (lf 936853181466984510) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182403) (lf 9150611993433217990732) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255434215590) (lf 765693307493105684) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 5436088337) (lf 85770967187484) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 9150620983040286703660) (lf 1433647) (lf 1433647)) (node (lf 44535388921925) (lf 1103492971728814136) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 6494019610548032061466) (lf 1859795) (lf 1859795))) (node (node (lf 13745439023113) (lf 119853210615819) (lf 13745439023113) (lf 13745439023113)) (node (lf 9002839869819446395028) (lf 1116992771199598646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 738665110377365512) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 7674674288259443916838) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 112156629106712) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 1117002666804314176) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832853205) (lf 6272586616372495335436) (lf 14832853205) (lf 14832853205)) (node (lf 3227961) (lf 999913473465630800) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 155659) (lf 155659)) (node (lf 1319068) (lf 774704904257503260) (lf 1319068) (lf 1319068)) (node (lf 11732417495893935505438) (lf 1117010363385823296) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510223393) (lf 6789167508031340363788) (lf 6510223393) (lf 6510223393))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 819749694476828716) (lf 101166882259080) (lf 101166882259080)) (node (lf 98530627489893313900199942) (lf 1035945568885276758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207851638955) (lf 7010483406417541988374) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10403094675) (lf 1116991672695062580) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 1026919677798383668) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 6493884492663606050824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023639) (lf 8191147090228696973344) (lf 2023639) (lf 2023639))) (node (node (lf 120409073885339) (lf 1026906483658555416) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 9150566945342316298294) (lf 105015777091735) (lf 105015777091735)) (node (lf 9003002017000365523092) (lf 7674674271766769500168) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522841) (lf 999892582073417770) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4765294659) (lf 918844281589432392) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 999876089399001100) (lf 15772442787) (lf 15772442787))) (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 129205167022243) (lf 981879282807078956) (lf 129205167022243) (lf 129205167022243)) (node (lf 12101532530700077023300) (lf 1117019159478976608) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040943791) (lf 765694404723032086) (lf 16040943791) (lf 16040943791))) (node (node (lf 99516339626131) (lf 116557292929088) (lf 99516339626131) (lf 99516339626131)) (node (lf 3959873587) (lf 963869282746941492) (lf 3959873587) (lf 3959873587)) (node (lf 16040730831) (lf 5682272789415183171592) (lf 16040730831) (lf 16040730831)) (node (lf 16040845503) (lf 87967910117408) (lf 16040845503) (lf 16040845503))) (node (node (lf 88521223397525) (lf 1026919677798285336) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515577) (lf 7822320309438543102010) (lf 1515577) (lf 1515577)) (node (lf 16711868629) (lf 999873891047030792) (lf 16711868629) (lf 16711868629)) (node (lf 3309861) (lf 882806689014251576) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 7822320292945868685340) (lf 15369281669) (lf 15369281669)) (node (lf 55530505183301) (lf 954875277631717452) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616103) (lf 6789122476433113088020) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 112155286503435) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 8043744281021662281772) (lf 97318390292621) (lf 97318390292621)) (node (lf 129206375243971) (lf 134700241305622) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 936831192845123606) (lf 974899) (lf 974899))) (node (node (lf 47832447000599) (lf 963880280480464968) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447603) (lf 8043618185729653817398) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027399313) (lf 693629116385280008) (lf 14027399313) (lf 14027399313)) (node (lf 3318163) (lf 90166933372964) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 116553870213144) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16711622837) (lf 1116994970223116346) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350219) (lf 666609717644263436) (lf 122610379350219) (lf 122610379350219)) (node (lf 3244337) (lf 936856480001867844) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (node (lf 8486322024707295297670) (lf 8486484144393913319452) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 8412679184486756958292) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731273498697) (lf 7674674278363839266836) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 85770967449628) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 7527091336166825705524) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920104516) (lf 134702925660222) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2040053) (lf 765696606027989018) (lf 2040053) (lf 2040053))) (node (node (lf 31337759301641) (lf 128651921014880) (lf 31337759301641) (lf 31337759301641)) (node (lf 34638441930791) (lf 8412616117599299239990) (lf 34638441930791) (lf 34638441930791)) (node (lf 14698569923) (lf 747672309632122888) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 882796791127900198) (lf 3162383) (lf 3162383))) (node (node (lf 18144022470681) (lf 1117009263874179096) (lf 18144022470681) (lf 18144022470681)) (node (lf 855787295844221082) (lf 112156629106752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832803997) (lf 7453178237092054122508) (lf 14832803997) (lf 14832803997)) (lf 3391803)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 7379508363183486566428) (lf 2617548835) (lf 2617548835)) (node (lf 12819325111) (lf 1053962166686400576) (lf 12819325111) (lf 12819325111)) (node (lf 7181475939) (lf 765688909446594572) (lf 7181475939) (lf 7181475939))) (node (node (lf 95117487743109) (lf 3482023) (lf 95117487743109) (lf 95117487743109)) (node (lf 58826892337187) (lf 8043600165833586163756) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768159698950) (lf 9150621006130030886998) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 129207784521898) (lf 720658410730946582) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 12013723795) (lf 954863185621057590) (lf 12013723795) (lf 12013723795)) (node (lf 11215908654132681342992) (lf 7822320306140008218676) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 630578721601978376) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 7453313356075991760928) (lf 16577650871) (lf 16577650871))) (node (node (lf 119859250954395) (lf 94562295316504) (lf 119859250954395) (lf 119859250954395)) (node (lf 105015642841239) (lf 1116992771199860790) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104422856248672326) (lf 7231979435594699227144) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3277083) (lf 828759093157494832) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 8633913981795782049820) (lf 55528894275589) (lf 55528894275589)) (node (lf 6644392003) (lf 8412670170690432434248) (lf 6644392003) (lf 6644392003)) (node (lf 1603338648727339076) (lf 936825695286984716) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 253963) (lf 3416479) (lf 253963) (lf 253963)) (node (lf 1053944578930204834) (lf 1053936877918748716) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 13490495625) (lf 9150639029324633423974) (lf 13490495625) (lf 13490495625)) (node (lf 16040943847) (lf 828744799506333718) (lf 16040943847) (lf 16040943847))) (node (node (lf 117108525670533) (lf 119852807749643) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 8486484157588052852788) (lf 12148170899) (lf 12148170899)) (node (lf 1712209) (lf 6789077433839769534472) (lf 1712209) (lf 1712209)) (node (lf 15973728446) (lf 6789149506826970382372) (lf 15973728446) (lf 15973728446))) (node (node (lf 86322065875085) (lf 900819985864507416) (lf 86322065875085) (lf 86322065875085)) (node (lf 35737953558553) (lf 918836585008037946) (lf 35737953558553) (lf 35737953558553)) (node (lf 14363033800) (lf 5903624713299868942348) (lf 14363033800) (lf 14363033800)) (node (lf 3260711) (lf 1071957873766481976) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 9150485866255372320796) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926090784102505085681668) (lf 9150548943038434689100) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029808136231) (lf 7453205263087864905748) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 119852807421963) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 8634058105779951190060) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314800843) (lf 134701181108260) (lf 129207314800843) (lf 129207314800843)) (node (lf 1666396739890462770) (lf 7231844337501482516506) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 84023517546408279848181766) (lf 981901276059746388) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 918834384642506806) (lf 103915996995733) (lf 103915996995733)) (node (lf 6107603027) (lf 7231844327605877866504) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 6789194543922755797030) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615890572) (lf 125351036977176) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 32439015923739) (lf 918844280247222336) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 6272568601973985820684) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375413) (lf 999906876395864132) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205143286557491204) (lf 3424615) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416589991) (lf 1053928081825988636) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 1026937269984690260) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757368004680) (lf 936830091722801172) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 14026940553) (lf 94567060471852) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 9150404814656219037748) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 134705073340486) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 882790196339834906) (lf 2023543) (lf 2023543))) (node (node (lf 31338296188937) (lf 1035953267681312868) (lf 31338296188937) (lf 31338296188937)) (node (lf 30239992635415) (lf 8412634131997808754742) (lf 30239992635415) (lf 30239992635415)) (node (lf 46734814781461) (lf 6789167505832317108232) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293455) (lf 91266445000742) (lf 3293455) (lf 3293455))) (node (node (lf 53328528777241) (lf 1035947767908483096) (lf 53328528777241) (lf 53328528777241)) (node (lf 12685107381) (lf 963886874261880896) (lf 12685107381) (lf 12685107381)) (node (lf 53332690034775) (lf 6125039685380314759180) (lf 53332690034775) (lf 53332690034775)) (lf 3522875)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 8633886960198017777692) (lf 11476967587) (lf 11476967587)) (node (lf 35738356228145) (lf 128649974775872) (lf 35738356228145) (lf 35738356228145)) (node (lf 15504023779) (lf 828739301948194828) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 3473779) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267569981440010) (lf 9150404810258172526636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 1053962166686449754) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627318350) (lf 6789140491931134230550) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 7748434236364146507923) (lf 100062001020939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450159) (lf 8633977045384704884788) (lf 1450159) (lf 1450159)) (node (lf 5302214727) (lf 6124985639985762959368) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437688) (lf 855771897110446112) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 18143888236565) (lf 1035922479140667416) (lf 18143888236565) (lf 18143888236565)) (node (lf 135802505322647) (lf 9150639002936354357302) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967038163) (lf 7674728314962298044424) (lf 14967038163) (lf 14967038163)) (node (lf 3473693) (lf 882802290967740464) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 954848888547180572) (lf 15369281699) (lf 15369281699)) (node (lf 14161633475) (lf 981894676372734024) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 675621312663830548) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385055) (lf 126452897726475) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 7822338316140471222316) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1103483072902791176) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040730801) (lf 7674728322658879438870) (lf 16040730801) (lf 16040730801))) (node (node (lf 954848892909928580) (lf 125353386082368) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12550824099) (lf 1053941275965521972) (lf 12550824099) (lf 12550824099)) (node (lf 12396576851988690042896) (lf 7453160220494521352200) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 794689) (lf 792723701350400036) (lf 794689) (lf 794689))) (node (node (lf 121506572230797) (lf 1053942375476805656) (lf 121506572230797) (lf 121506572230797)) (node (lf 66524816023605) (lf 963872581281824826) (lf 66524816023605) (lf 66524816023605)) (node (lf 16644735176) (lf 6493920523659648335884) (lf 16644735176) (lf 16644735176)) (node (lf 3195179) (lf 882809985267433534) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3342687) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 954848889352650780) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853827) (lf 1026932871938179148) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 6493992585651732906004) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 2214731785) (lf 126452897726488) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 1053936877919010860) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053962173398221003) (lf 1103496269055787046) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2007219) (lf 738675005982015514) (lf 2007219) (lf 2007219))) (node (node (lf 117657878806662) (lf 117656804655190) (lf 117657878806662) (lf 117657878806662)) (node (lf 101716973625493) (lf 100062001102902) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 720650714149552136) (lf 6107586579) (lf 6107586579)) (node (lf 3260681) (lf 7010591501604692099110) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 918844280247222296) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559987) (lf 109957605818432) (lf 105016045559987) (lf 105016045559987)) (node (lf 999920078253867162) (lf 675616916899020812) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3506485) (lf 114356189265990) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13490069641) (lf 3342697) (lf 13490069641) (lf 13490069641)) (node (lf 11879620745) (lf 9150611967044938924060) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 8486529211176512684116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 999880488116797460) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7674638256168252833928) (lf 98960341893131) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702695) (lf 837768493180338228) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 134705073422430) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986798679) (lf 738678304516898848) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 819740897712504856) (lf 1269787) (lf 1269787)) (node (lf 93694038668630720082395158) (lf 8634031089679745056822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1531270608053633044) (lf 6789194527430081380360) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162391) (lf 936839988938145830) (lf 3162391) (lf 3162391))) (node (node (lf 53328528744465) (lf 128649974775832) (lf 53328528744465) (lf 53328528744465)) (node (lf 12685058205) (lf 1035944469373550656) (lf 12685058205) (lf 12685058205)) (node (lf 12913148743045081579550) (lf 720652910891106316) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3277119))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 87046201075363972919787536) (lf 774704902110019612) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 34638576148527) (lf 1026938369496236096) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338129) (lf 6789149493632830849036) (lf 6510338129) (lf 6510338129))) (node (node (lf 614411) (lf 3506539) (lf 614411) (lf 614411)) (node (lf 96768164659336) (lf 810742497369554988) (lf 96768164659336) (lf 96768164659336)) (node (lf 56630151028807) (lf 981902372954128470) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 6272613643467817746454) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5570207763) (lf 98965106982964) (lf 5570207763) (lf 5570207763)) (node (lf 16040452267) (lf 963869282075672628) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 5903588682303826657288) (lf 121509793800333) (lf 121509793800333)) (node (lf 16712130775) (lf 765699902281170976) (lf 16712130775) (lf 16712130775))) (node (node (lf 85232590957989897410068490) (lf 963856087935844376) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 101717107957927) (lf 981884780768084022) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832804037) (lf 7231952413996934955016) (lf 14832804037) (lf 14832804037)) (node (lf 3326231) (lf 882798990151155754) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597575) (lf 3440973) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 819740900531290140) (lf 15235080355) (lf 15235080355)) (node (lf 35737953509409) (lf 1053968763756265536) (lf 35737953509409) (lf 35737953509409)) (node (lf 15504007363) (lf 882782499758440460) (lf 15504007363) (lf 15504007363))) (node (node (lf 918820095555379332) (lf 3408249) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 102816082649251) (lf 918828887084367916) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535120437257) (lf 1053967664244621408) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943847) (lf 747680006213517334) (lf 16040943847) (lf 16040943847))) (node (node (lf 46732801187861) (lf 954865384644313146) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 954862083492184116) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 7674512142180183867400) (lf 7449862223) (lf 7449862223)) (node (lf 16577847519) (lf 909815090625691680) (lf 16577847519) (lf 16577847519))) (node (node (lf 1279039888305635348) (lf 900818886352863256) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9076626847213796245654) (lf 102261024358458) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631447) (lf 936823494653034504) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244321) (lf 936845486496284720) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9463472261) (lf 3424599) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1035913683047809052) (lf 15369347237) (lf 15369347237)) (node (lf 55530236715075) (lf 1117002666804510792) (lf 55530236715075) (lf 55530236715075)) (node (lf 1892455) (lf 693635711173345300) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 9060220952) (lf 1433745) (lf 1433745)) (node (lf 1351106279510409228) (lf 8486457131592242069548) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410416455883) (lf 1103483073708097556) (lf 120410416455883) (lf 120410416455883)) (node (lf 1704112) (lf 82470351978518) (lf 1704112) (lf 1704112))) (node (node (lf 1237015) (lf 136348502523968) (lf 1237015) (lf 1237015)) (node (lf 1387139475112869908) (lf 9150639001836842729524) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14027448521) (lf 6272586614173472079880) (lf 14027448521) (lf 14027448521)) (node (lf 3252619) (lf 7674728330355460833316) (lf 3252619) (lf 3252619))) (node (node (lf 103914386137229) (lf 1116994970222805016) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416639157) (lf 1026922976333529146) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224275482) (lf 7453151215494289850380) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3457325) (lf 104460584534078) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 8043744272225569259548) (lf 12282290339) (lf 12282290339)) (node (lf 117111747322053) (lf 9150621000632472748108) (lf 117111747322053) (lf 117111747322053)) (node (lf 135255904018598) (lf 792714905257377812) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 5436219409) (lf 85766202163211) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 9150638997438796218412) (lf 3288719403) (lf 3288719403)) (node (lf 44535388921869) (lf 1103496270263746616) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859763) (lf 6789167515727921758234) (lf 1859763) (lf 1859763))) (node (node (lf 31337759301653) (lf 125353386082400) (lf 31337759301653) (lf 31337759301653)) (node (lf 9002857884217955877012) (lf 7822320307239519846454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14698602707) (lf 6494001586253917896712) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 8191183122324250886182) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1117004865827602456) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 954875276826345536) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853197) (lf 6789095450437302304780) (lf 14832853197) (lf 14832853197)) (lf 3277113)))) (node (node (node (node (lf 286731) (lf 3211591) (lf 286731) (lf 286731)) (node (lf 10805805200) (lf 8633850931400998748188) (lf 10805805200) (lf 10805805200)) (node (lf 11732417495893667069982) (lf 119853210615872) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457250336) (lf 7231889365801174908940) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 81000833945388945089052676) (lf 3260783) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 7527091331768779194412) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1053959967663194198) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139978) (lf 720658408449245206) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 12013707411) (lf 100064618348598) (lf 12013707411) (lf 12013707411)) (node (lf 1450033) (lf 1035926877187342388) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 6789032397843495747592) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023607) (lf 7010591498306157215776) (lf 2023607) (lf 2023607))) (node (node (lf 120409073868947) (lf 1035913683047514136) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107859607) (lf 1026920777310273590) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 8191183105831576469512) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 93465468256298) (lf 3162395) (lf 3162395)))) (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 837755296893321244) (lf 1351717) (lf 1351717)) (node (lf 5033730115) (lf 9150503904843137646664) (lf 5033730115) (lf 5033730115)) (node (lf 8634112179769926238370) (lf 76972793839628) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 94564442964012) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12101532530700077006856) (lf 1117021358502264928) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1958119) (lf 792716002487304214) (lf 1958119) (lf 1958119))) (node (node (lf 117108525670547) (lf 116553870213131) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 8634040095779488186420) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 5903633718300100444168) (lf 14966972619) (lf 14966972619)) (node (lf 16510730462) (lf 936836690403262496) (lf 16510730462) (lf 16510730462))) (node (node (lf 88521223397517) (lf 1035926877187244056) (lf 88521223397517) (lf 88521223397517)) (node (lf 35737953558581) (lf 7896107285733515526202) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711868617) (lf 1071931485487693832) (lf 16711868617) (lf 16711868617)) (node (lf 3162407) (lf 909828284765225016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 900805693824106524) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 8634031101774372962380) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 7010483405318030360596) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695919) (lf 116557292929048) (lf 1695919) (lf 1695919)) (node (lf 103915460059301) (lf 9150548925446248644652) (lf 103915460059301) (lf 103915460059301)) (node (lf 129207314784459) (lf 1103473179177041956) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 6051252716781923729434) (lf 811091) (lf 811091))) (node (node (lf 47832446984211) (lf 109960223260744) (lf 47832446984211) (lf 47832446984211)) (node (lf 101716973740197) (lf 837769592691966006) (lf 101716973740197) (lf 101716973740197)) (node (lf 941365585509941392) (lf 6125039683181291503624) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326211) (lf 936838889426518052) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 117653516058648) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136351858475188) (lf 9150611983537613340730) (lf 136351858475188) (lf 136351858475188)) (node (lf 122610379350171) (lf 8781316788803793485836) (lf 122610379350171) (lf 122610379350171)) (node (lf 3260721) (lf 107759119417412) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9739988966106397196292) (lf 3506533) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 9150566931048665137180) (lf 11879637157) (lf 11879637157)) (node (lf 125907571875973) (lf 9150548947436481200212) (lf 125907571875973) (lf 125907571875973)) (node (lf 66527500755017) (lf 828743702276407316) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940557) (lf 85768349646859) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 7896026217641687826484) (lf 3154468903) (lf 3154468903)) (node (lf 1495239061920104460) (lf 134702925938750) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2007269) (lf 8781415875692177211418) (lf 2007269) (lf 2007269))) (node (node (lf 18143619751945) (lf 136347495694343) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638441930775) (lf 7822338321638029361206) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698569875) (lf 7674593206973476683784) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 882796793409601574) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749213) (lf 117654187327512) (lf 35736342749213) (lf 35736342749213)) (node (lf 855787295844155546) (lf 1026932871938015296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832738461) (lf 693631315408535564) (lf 14832738461) (lf 14832738461)) (lf 3440955)))) (node (node (node (node (lf 548899) (lf 3342663) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 7822230220953321111580) (lf 2885984291) (lf 2885984291)) (node (lf 12819325103) (lf 1117012562409111616) (lf 12819325103) (lf 12819325103)) (node (lf 6778806339) (lf 8781415867995595816972) (lf 6778806339) (lf 6778806339))) (node (node (lf 112709673787525) (lf 3359091) (lf 112709673787525) (lf 112709673787525)) (node (lf 58827831877675) (lf 819749696624312364) (lf 58827831877675) (lf 58827831877675)) (node (lf 1646665) (lf 9150639020528540401750) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 8781370837496880168982) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 963870384875814966) (lf 14161207443) (lf 14161207443)) (node (lf 1369129474381430800) (lf 900818887963639860) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5436465223) (lf 5534689829625983565832) (lf 5436465223) (lf 5436465223)) (node (lf 2039929) (lf 7674674284960909033504) (lf 2039929) (lf 2039929))) (node (node (lf 981886983818403986) (lf 981879282806915096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 100617327796375) (lf 8486529194683838267446) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104422856248672278) (lf 855758700689211400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326235) (lf 855780690921766960) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9150422815860589019164) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713411) (lf 8634031099575349706824) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 5903633724897170210836) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 385035) (lf 3383707) (lf 385035) (lf 385035)) (node (lf 1053944579064422562) (lf 1116987273641459756) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14027399305) (lf 1103463281693196296) (lf 14027399305) (lf 14027399305)) (node (lf 16040943823) (lf 828744801788035094) (lf 16040943823) (lf 16040943823))) (node (node (lf 117110136348821) (lf 6442975239) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550856883) (lf 9150566944242804670516) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 7010438362724686807048) (lf 53331750412361) (lf 53331750412361)) (node (lf 135255903944894) (lf 747687702794911780) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 103914386186389) (lf 918834384642424856) (lf 103914386186389) (lf 103914386186389)) (node (lf 66524816023607) (lf 9150503897146556252218) (lf 66524816023607) (lf 66524816023607)) (node (lf 16644751572) (lf 6051198665889813790732) (lf 16644751572) (lf 16644751572)) (node (lf 3309863) (lf 909828286778523704) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3162463) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 8043699236229295472668) (lf 1368103) (lf 1368103)) (node (lf 97926681079912863791333380) (lf 981896875395989580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798918) (lf 8191075026037589147668) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 2214731789) (lf 9060483096) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511117) (lf 9150566939844758159404) (lf 103915728511117) (lf 103915728511117)) (node (lf 129207314768067) (lf 1103483074916057126) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 720660607472500762) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546408279781031942) (lf 116557293027412) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 954863182198341686) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 720650711867850760) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 7231916401692590342182) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 126450682822680) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629418) (lf 954873077803057216) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 6493929530858903093260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391797) (lf 1071964470836527172) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9740205143287027277830) (lf 3457383) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879637129) (lf 1116978477548699676) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182341) (lf 1035944469373648980) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361843598311496) (lf 81370840350740) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 11879587985) (lf 819754097288069172) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 837768491032854580) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301387) (lf 16442523718) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 909811792090808346) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428900450345598996) (lf 1117019160485757030) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 34638307581975) (lf 9150503894947532996662) (lf 34638307581975) (lf 34638307581975)) (node (lf 186922681647172) (lf 7231889363602151653384) (lf 186922681647172) (lf 186922681647172)) (node (lf 3326223) (lf 1071947978161831974) (lf 3326223) (lf 3326223))) (node (node (lf 53328528777233) (lf 1117012562409111576) (lf 53328528777233) (lf 53328528777233)) (node (lf 12685107373) (lf 981901273039798336) (lf 12685107373) (lf 12685107373)) (node (lf 52232909938767) (lf 6272613637970259607564) (lf 52232909938767) (lf 52232909938767)) (lf 3162431)))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 9150395794262824747036) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228129) (lf 136347495694400) (lf 35738356228129) (lf 35738356228129)) (node (lf 15772459235) (lf 7453313345080875483148) (lf 15772459235) (lf 15772459235))) (node (node (lf 95118293049477) (lf 3506547) (lf 95118293049477) (lf 95118293049477)) (node (lf 102816082665643) (lf 837764092986343468) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729796874311) (lf 1117012562409160794) (lf 57729796874311) (lf 57729796874311)) (node (lf 13503516619794991923246) (lf 738672806958759958) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 1035927978913873974) (lf 1220629) (lf 1220629)) (node (lf 11879686289) (lf 9150485879449511854132) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 6789068426640514777096) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 882793492593016864) (lf 2007261) (lf 2007261))) (node (node (lf 18143888236557) (lf 1116987273641295896) (lf 18143888236557) (lf 18143888236557)) (node (lf 135801968320663) (lf 900822184887844922) (lf 135801968320663) (lf 135801968320663)) (node (lf 14430134423) (lf 8191237149027105013768) (lf 14430134423) (lf 14430134423)) (node (lf 3490077) (lf 909823886718713904) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3490133) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 963856087936139292) (lf 125905692565667) (lf 125905692565667)) (node (lf 15235375299) (lf 9150566955237920948296) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370116) (lf 675621314945531924) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 647199) (lf 85770966892568) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 918828888426643500) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 134699301781512) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1949904) (lf 882787997316579350) (lf 1949904) (lf 1949904))) (node (node (lf 954862087519248530) (lf 126452897726528) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824083) (lf 1116991671688233012) (lf 12550824083) (lf 12550824083)) (node (lf 12396644407632502292496) (lf 7674521149379438624776) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3162371) (lf 828752496087728164) (lf 3162371) (lf 3162371))) (node (node (lf 88521223348365) (lf 1116992771199516696) (lf 88521223348365) (lf 88521223348365)) (node (lf 66524279119897) (lf 9150548933142830039098) (lf 66524279119897) (lf 66524279119897)) (node (lf 1794139) (lf 6789068428839538032652) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 7674728344649111994430) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 8412670146501176623132) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571876035) (lf 1053954470105055308) (lf 125907571876035) (lf 125907571876035)) (node (lf 135255904018658) (lf 6789149498030877360148) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 3288473609) (lf 128649974185995) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580123788) (lf 1116987273641721900) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1053962173263995074) (lf 134701315325990) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2023651) (lf 6272640667264605274138) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 1026938371845161046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103915996881045) (lf 1026920777310011446) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 6272631650169745866760) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 7231952430489609371686) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 954873077803057176) (lf 2080595991) (lf 2080595991)) (node (lf 105016045559979) (lf 1026930672914726976) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253801626) (lf 5903651734897633214476) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3522869) (lf 122052770775110) (lf 3522869) (lf 3522869)))) (node (node (node (lf 900799099506311300) (lf 3359083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12416491657) (lf 8634112140179386712092) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 8634103163766457532500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1630363545429098570) (lf 1071938082557460500) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1204243) (lf 900818890580885556) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9150422829054728552500) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 134706147213416) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 6789149504627947126816) (lf 7986798647) (lf 7986798647))) (node (node (lf 50031738724379) (lf 85766202163224) (lf 50031738724379) (lf 50031738724379)) (node (lf 93696104730989123407855638) (lf 9150539923744552026166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 186922681532436) (lf 7231916385199915925512) (lf 186922681532436) (lf 186922681532436)) (node (lf 3211543) (lf 999890383721447462) (lf 3211543) (lf 3211543))) (node (node (lf 53330676293657) (lf 136347495694360) (lf 53330676293657) (lf 53330676293657)) (node (lf 12684992669) (lf 1053958868151468096) (lf 12684992669) (lf 12684992669)) (node (lf 14967070935) (lf 7453205258689818394636) (lf 14967070935) (lf 14967070935)) (lf 3309887))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (node (lf 10805805200) (lf 7527046286976412385308) (lf 10805805200) (lf 10805805200)) (node (lf 96111964126363120197550110) (lf 1035945568885194816) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332689952801) (lf 747674508655378444) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 3539307) (lf 1155085) (lf 1155085)) (node (lf 101166211170440) (lf 8633886968994110799916) (lf 101166211170440) (lf 101166211170440)) (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 6493974572352735019030) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 12819226791) (lf 981883680853590068) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 6051162634893771505672) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130743) (lf 8191120068630932701216) (lf 16712130743) (lf 16712130743))) (node (node (lf 102814874558611) (lf 981870486713761816) (lf 102814874558611) (lf 102814874558611)) (node (lf 101717107957911) (lf 8486484158687564480566) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803989) (lf 828737102924939272) (lf 14832803989) (lf 14832803989)) (node (lf 3408153) (lf 7453367404769078444074) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 8412535038512355262492) (lf 12013887651) (lf 12013887651)) (node (lf 4362543137) (lf 1117019159478976576) (lf 4362543137) (lf 4362543137)) (node (lf 15504007331) (lf 909804095509413900) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129204361715875) (lf 954857684640202796) (lf 129204361715875) (lf 129204361715875)) (node (lf 57729259970569) (lf 1117018059967332448) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 747680008495218710) (lf 1958123) (lf 1958123))) (node (node (lf 83417800140907063963435012) (lf 109960223064128) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691421747) (lf 8412670159695316156468) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 8191020976244990836744) (lf 14027448523) (lf 14027448523)) (node (lf 16577847487) (lf 936836688792567840) (lf 16577847487) (lf 16577847487))) (node (node (lf 1279038238836817932) (lf 918833285130780696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9076653869361651826838) (lf 1053944574500143162) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553951382) (lf 74773770584072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277089) (lf 882806686732550200) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 10000343173) (lf 10000343173)) (node (lf 12148056197) (lf 1053928081825726492) (lf 12148056197) (lf 12148056197)) (node (lf 55530505150531) (lf 9150611991234194735176) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273482311) (lf 6051252713483388846100) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695889) (lf 4295163915) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 8634031084182186917932) (lf 97318390292645) (lf 97318390292645)) (node (lf 129206509478091) (lf 1103483073842315286) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 1071939182068809750) (lf 974947) (lf 974947))) (node (node (lf 30238650343447) (lf 136347495432203) (lf 30238650343447) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 837769590544482358) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14027432137) (lf 6789095448238279049224) (lf 14027432137) (lf 14027432137)) (node (lf 3260675) (lf 882795693897973796) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 109955995140120) (lf 121506572181645) (lf 121506572181645)) (node (lf 136901614297269) (lf 1035930175722487866) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224209946) (lf 7674512144379207122956) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 936853183077679166) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 9150548916650155622428) (lf 12282355879) (lf 12282355879)) (node (lf 125907840344261) (lf 9150639015030982262860) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720846502) (lf 7231952420594004721684) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731940489) (lf 954848891969896476) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 819754092523339828) (lf 3288719399) (lf 3288719399)) (node (lf 42336231399437) (lf 134702523285560) (lf 42336231399437) (lf 42336231399437)) (node (lf 1728691) (lf 765696603746287642) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768329) (lf 126452897726560) (lf 18143619768329) (lf 18143619768329)) (node (lf 9002857885867424645268) (lf 8043681236124437119030) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134467) (lf 6789149491433807593480) (lf 14430134467) (lf 14430134467)) (node (lf 3260685) (lf 828753597881057318) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 116554675683352) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 963882476215304256) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853149) (lf 7231817308207136849932) (lf 14832853149) (lf 14832853149)) (lf 3309881)))) (node (node (node (node (lf 548875) (lf 3227975) (lf 548875) (lf 548875)) (node (lf 1319056) (lf 9150359765465805717532) (lf 1319056) (lf 1319056)) (node (lf 11732412989545260630046) (lf 1026940568519524416) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1859683) (lf 765688907164893196) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3285391) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827026571307) (lf 7822239236948668891180) (lf 58827026571307) (lf 58827026571307)) (node (lf 98531217821732469624815622) (lf 1117010363385905238) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857656139946) (lf 7674566193072293806102) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 14161191059) (lf 100059853537291) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1053941275965259828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989720716) (lf 7231754255613330292744) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781975) (lf 7231952427191074488352) (lf 16577781975) (lf 16577781975))) (node (node (lf 102265051635858) (lf 1053928081825431576) (lf 102265051635858) (lf 102265051635858)) (node (lf 135802102669479) (lf 1035927976699232310) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470535) (lf 828737105206640648) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195163) (lf 1071950177185087530) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (node (lf 55528357404707) (lf 7379535384781250838556) (lf 55528357404707) (lf 55528357404707)) (node (lf 5570601027) (lf 8043735289215570313288) (lf 5570601027) (lf 5570601027)) (node (lf 1876069) (lf 909804097522712588) (lf 1876069) (lf 1876069))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 1026915279751872556) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14027399365) (lf 9150621013826612281444) (lf 14027399365) (lf 14027399365)) (node (lf 1958095) (lf 7453277321781414592534) (lf 1958095) (lf 1958095))) (node (node (lf 117110136283283) (lf 117656804573248) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550840499) (lf 9150548929844295155764) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 6124994647185017716744) (lf 16040714443) (lf 16040714443)) (node (lf 16510730430) (lf 999887085186564128) (lf 16510730430) (lf 16510730430))) (node (node (lf 103914654638235) (lf 1116991671687872536) (lf 103914654638235) (lf 103914654638235)) (node (lf 31339772813337) (lf 900822186498523194) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711852233) (lf 5534689831825006821388) (lf 16711852233) (lf 16711852233)) (node (lf 3211559) (lf 936849882932101176) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 8412616103305648078876) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 9150539935839179931724) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 7231844334202947633172) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 113261375783046) (lf 117656804573208) (lf 113261375783046) (lf 113261375783046)) (node (lf 95119232770189) (lf 981879283209945132) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 1103483074781839396) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 6272613645666841002010) (lf 811059) (lf 811059))) (node (node (lf 84022336846697872777953286) (lf 1035937874518523976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973740181) (lf 9150422830154240180278) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 6789122469836043321352) (lf 1728595) (lf 1728595)) (node (lf 3416479) (lf 6789167522324991524902) (lf 3416479) (lf 3416479))) (node (node (lf 8117414157133615939724) (lf 119852807749656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1531963) (lf 9150620990736868098106) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 5903633720499123699724) (lf 121510733439179) (lf 121510733439179)) (node (lf 3309873) (lf 1071964470836248644) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3539301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416508069) (lf 1026906483659112476) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 981901273442500692) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500738633) (lf 882786895523250196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10805715081) (lf 1026906486007955484) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 8043600170231632674868) (lf 4228243499) (lf 4228243499)) (node (lf 1495237412451287052) (lf 134703328313412) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007253) (lf 828746998529589274) (lf 2007253) (lf 2007253))) (node (node (lf 31338296188949) (lf 136348502524000) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772698647) (lf 8043699250522946633782) (lf 31339772698647) (lf 31339772698647)) (node (lf 8043744303020015894674) (lf 747672311913824264) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244303) (lf 909818389160575014) (lf 3244303) (lf 3244303))) (node (node (lf 18143888220177) (lf 1117010363385823256) (lf 18143888220177) (lf 18143888220177)) (node (lf 846779546229620890) (lf 1053954470104891456) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 995415378645057692) (lf 8781343810401557757964) (lf 995415378645057692) (lf 995415378645057692)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 810733701276532764) (lf 2886000675) (lf 2886000675)) (node (lf 12819292335) (lf 125351037239360) (lf 12819292335) (lf 12819292335)) (node (lf 7181492323) (lf 792710507210866700) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 8412535047308448284716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120453701) (lf 1026940568519573594) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 6272631657866327261206) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12013756563) (lf 981884780365135879) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 8412616116499787612212) (lf 11879702701) (lf 11879702701)) (node (lf 6376005711) (lf 5682263782215928414216) (lf 6376005711) (lf 6376005711)) (node (lf 1693419988264484920) (lf 828750299346173984) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 119859250946194) (lf 94564442800152) (lf 119859250946194) (lf 119859250946194)) (node (lf 105015642742935) (lf 9150611981338590085174) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 855758702970912776) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3375389) (lf 882802288686039088) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 900805692213428252) (lf 11611185315) (lf 11611185315)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 6124994653782087483412) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647179) (lf 9059893259) (lf 647179) (lf 647179)) (node (lf 1417261) (lf 7822320301741961707564) (lf 1417261) (lf 1417261)) (node (lf 114362699776136) (lf 1103464381204840456) (lf 114362699776136) (lf 114362699776136)) (node (lf 16040943791) (lf 855766397270605846) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283269) (lf 9060483136) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388643) (lf 1026919677798645812) (lf 12282388643) (lf 12282388643)) (node (lf 53331750395977) (lf 7231799291609604079624) (lf 53331750395977) (lf 53331750395977)) (node (lf 991329) (lf 747687705076613156) (lf 991329) (lf 991329))) (node (node (lf 121506572230805) (lf 981884780365135896) (lf 121506572230805) (lf 121506572230805)) (node (lf 66524279136281) (lf 954865382027067450) (lf 66524279136281) (lf 66524279136281)) (node (lf 136353804878024) (lf 6124985642184786214924) (lf 136353804878024) (lf 136353804878024)) (node (lf 3326247) (lf 936849884542795832) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3277151) (lf 13221798021) (lf 13221798021)) (node (lf 30239724199971) (lf 8633995046589074866204) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926681115941660810297348) (lf 8486484170782192386124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798886) (lf 720657311219318804) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288473613) (lf 6442647563) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 1026915279752134700) (lf 103915460010125) (lf 103915460010125)) (node (lf 981897982156300482) (lf 134701315047462) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007267) (lf 7453205266386399789082) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 1035944471588290644) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916265447589) (lf 963870381587300406) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151171) (lf 7674566185375712411656) (lf 5839151171) (lf 5839151171)) (node (lf 3211529) (lf 792724798580326438) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 128649974513688) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814629402) (lf 963880277192015936) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 675616914617319436) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424565) (lf 111057654333510) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9731907717) (lf 3228009) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 8486529180390187106332) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 1053958868151566420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843598295112) (lf 909808495569223700) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 14027071633) (lf 837768495797583924) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 7379535397975390371892) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 134706147213382) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 936833390257684506) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428896601853558792) (lf 774704900767711256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 65425170161703) (lf 954863183003811894) (lf 65425170161703) (lf 65425170161703)) (node (lf 186922681647124) (lf 765686708141637640) (lf 186922681647124) (lf 186922681647124)) (node (lf 3195157) (lf 909818391173873702) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293661) (lf 125351037239320) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685107357) (lf 116554675683392) (lf 12685107357) (lf 12685107357)) (node (lf 12913153249393756454942) (lf 6789122472035066576908) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3211583)))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 819740898383806492) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 1035953265466703936) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 828739304229896204) (lf 15369789635) (lf 15369789635))) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 129204361732267) (lf 837764095133827116) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535120453641) (lf 9150612001129799385178) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493627121710) (lf 738672809240461334) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 29139004497941) (lf 1116992772206690358) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450157) (lf 918833286473154612) (lf 1450157) (lf 1450157)) (node (lf 7449731147) (lf 7010429355525432049672) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 7453367399271520305184) (lf 2007229) (lf 2007229))) (node (node (lf 15944730714125) (lf 819754091852234776) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 954865381221597242) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716439) (lf 882780300735184904) (lf 16577716439) (lf 16577716439)) (node (lf 3522845) (lf 936845484885590064) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 981870486714056732) (lf 125906229436579) (lf 125906229436579)) (node (lf 1017928978064244931) (lf 1026930672914923592) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 134155788370084) (lf 6051225691885624573972) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647215) (lf 98965106622488) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 9150503889449974857772) (lf 26941055082509) (lf 26941055082509)) (node (lf 99740291179273090748661770) (lf 134699302060040) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1949872) (lf 909809593067552790) (lf 1949872) (lf 1949872))) (node (node (lf 954862087049461892) (lf 126450682822667) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 8634103146174271488052) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12396644407632502259728) (lf 8191029983444245594120) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3187075) (lf 7453313358275015016484) (lf 3187075) (lf 3187075))) (node (node (lf 103914654638229) (lf 102258876825624) (lf 103914654638229) (lf 103914654638229)) (node (lf 66524816023577) (lf 981886979791339578) (lf 66524816023577) (lf 66524816023577)) (node (lf 52232909840411) (lf 7010429357724455305228) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 882809987549134910) (lf 3309867) (lf 3309867)))) (node (node (node (lf 319495) (lf 3440993) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 8486457122796149047324) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111747289283) (lf 1117004865827766348) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 747678908983590932) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957257) (lf 136348502523928) (lf 5435957257) (lf 5435957257)) (node (lf 846771849111306380) (lf 8486529189186280128556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1053962173398212802) (lf 1103512761730449446) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 2023635) (lf 6789149501329412243482) (lf 2023635) (lf 2023635))) (node (node (lf 117659959222406) (lf 1035945571099918422) (lf 117659959222406) (lf 117659959222406)) (node (lf 9002857885867424759972) (lf 1035927976698970166) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698586323) (lf 6493992579054663139336) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 828753595599355942) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 109957605818392) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559963) (lf 1035937872303685696) (lf 105016045559963) (lf 105016045559963)) (node (lf 990912328639266970) (lf 6051225687487578062860) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3359031) (lf 130849266532422) (lf 3359031) (lf 3359031)))) (node (node (node (lf 106507) (lf 3391851) (lf 106507) (lf 106507)) (node (lf 12416589961) (lf 9150620974244193681436) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172895966150788) (lf 9150611997831264501844) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545429098538) (lf 6272586621870053474326) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1543675923) (lf 954862086109429812) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 900818886352961588) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301381) (lf 5460866824533992112136) (lf 121510062301381) (lf 121510062301381)) (node (lf 7986667575) (lf 747685503771656224) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738740763) (lf 900805692213133336) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104703966975552176150) (lf 963870382258569270) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14295916741) (lf 792708305905909768) (lf 14295916741) (lf 14295916741)) (node (lf 3227927) (lf 792726997603581994) (lf 3227927) (lf 3227927))) (node (node (lf 87045020344130017658339344) (lf 1117018059967332376) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 851282596235411612) (lf 1117009263874179136) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 14967070927) (lf 8191075021639542636556) (lf 14967070927) (lf 14967070927)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 548869) (lf 548869)) (node (lf 10805805200) (lf 7822194192156302082076) (lf 10805805200) (lf 10805805200)) (node (lf 11732417495893935570974) (lf 1053959967663112256) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 6510338081) (lf 747674510937079820) (lf 6510338081) (lf 6510338081))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882275464) (lf 9150395803058917769260) (lf 101166882275464) (lf 101166882275464)) (node (lf 56630687948871) (lf 1026938369496318038) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407411765419) (lf 6789122477532624715798) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 10134659219) (lf 1053941277911760948) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 98962489475124) (lf 16040452263) (lf 16040452263)) (node (lf 936861435992506508) (lf 6272523563778688778248) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023655) (lf 792721500045443104) (lf 2023655) (lf 2023655))) (node (node (lf 120407060603027) (lf 85768349646872) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 8634058111277509328950) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295802005) (lf 7453313342881852227592) (lf 14295802005) (lf 14295802005)) (node (lf 3490073) (lf 936842186350706730) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3490125) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 8633895967397272535068) (lf 15235113123) (lf 15235113123)) (node (lf 1597507) (lf 1117021358502264896) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 936825693676290060) (lf 15772442819) (lf 15772442819))) (node (node (lf 918828892453732493) (lf 3473785) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 129205167055019) (lf 963864884029161516) (lf 129205167055019) (lf 129205167055019)) (node (lf 57729796874249) (lf 1053968763756265568) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943823) (lf 6494019608349008805910) (lf 16040943823) (lf 16040943823))) (node (node (lf 83418980732527781374738436) (lf 112159246352448) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 9150539922645040398388) (lf 3959857203) (lf 3959857203)) (node (lf 14966989007) (lf 666607518621007880) (lf 14966989007) (lf 14966989007)) (node (lf 16577716415) (lf 999887084515278880) (lf 16577716415) (lf 16577716415))) (node (node (lf 1279039888305586188) (lf 98962489376792) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9076653868811560468630) (lf 1116994970222854202) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14430150857) (lf 936823496263729160) (lf 14430150857) (lf 14430150857)) (node (lf 3326241) (lf 7674728341350577111096) (lf 3326241) (lf 3326241)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 15369412773) (lf 1116978477548437532) (lf 15369412773) (lf 15369412773)) (node (lf 46734412161093) (lf 9150639012831959007304) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029942616135) (lf 6125039689778361270292) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 109960223064088) (lf 1433735) (lf 1433735)) (node (lf 103915728511147) (lf 9150539918246993887276) (lf 103915728511147) (lf 103915728511147)) (node (lf 120410282221763) (lf 1103489670912180246) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 8191264178321450680342) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 954873081225707592) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387139475112755220) (lf 7379535399074901999670) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14027432081) (lf 693629114103578632) (lf 14027432081) (lf 14027432081)) (node (lf 3293443) (lf 936838887815823396) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 112155286831128) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 16711622839) (lf 1053944574500405306) (lf 16711622839) (lf 16711622839)) (node (lf 1558295504352788506) (lf 8191020978444014092300) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 909834881834991684) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 981870487116922908) (lf 15503646887) (lf 15503646887)) (node (lf 125908377215173) (lf 963886874932985940) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 828743699994705940) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10805715085) (lf 981870489734168604) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 7379517383576880857140) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 1103512762938409016) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108019663920054450) (lf 7453250302382673575962) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 31338296188951) (lf 126450683084811) (lf 31338296188951) (lf 31338296188951)) (node (lf 1499191) (lf 900819987475267638) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 7231871349203642138632) (lf 14430134419) (lf 14430134419)) (node (lf 3326221) (lf 8781478932684030279718) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 1026937269984591896) (lf 1318945) (lf 1318945)) (node (lf 855787295844221098) (lf 981896874993221696) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832804045) (lf 693631313126834188) (lf 14832804045) (lf 14832804045)) (lf 3359035)))) (node (node (node (node (lf 286739) (lf 3260743) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 810733699129049116) (lf 1335331) (lf 1335331)) (node (lf 105015911309487) (lf 1035947767908483136) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 7453250294686092181516) (lf 6913040483) (lf 6913040483))) (node (node (lf 81000834017453136398098442) (lf 3309935) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32438613270563) (lf 7896026213243641315372) (lf 32438613270563) (lf 32438613270563)) (node (lf 98531217821735768226848774) (lf 9150611998930776129622) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130857655943338) (lf 8191075027137100775446) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10403111059) (lf 900819990092513334) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227842879504) (lf 1116991671687970868) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1695823) (lf 630578719320277000) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 828750297064472608) (lf 16577781943) (lf 16577781943))) (node (node (lf 119857237680274) (lf 1116978477548142616) (lf 119857237680274) (lf 119857237680274)) (node (lf 105015642841255) (lf 1053942375477149750) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 8781478916191355863048) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 7231952435987167510576) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3260753) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 837755299040804892) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 954873078608461896) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 8781559983183671934988) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 1053944579064430763) (lf 1035922479140831276) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 114912455598217) (lf 9150639028225121796196) (lf 114912455598217) (lf 114912455598217)) (node (lf 1958063) (lf 792716004769005590) (lf 1958063) (lf 1958063))) (node (node (lf 99516339626117) (lf 119855827861568) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170915) (lf 981883681256456244) (lf 12148170915) (lf 12148170915)) (node (lf 16040845519) (lf 6272568599774962565128) (lf 16040845519) (lf 16040845519)) (node (lf 16510599358) (lf 1071944679627227168) (lf 16510599358) (lf 16510599358))) (node (node (lf 121506840682651) (lf 100059853537304) (lf 121506840682651) (lf 121506840682651)) (node (lf 66524279136309) (lf 9150485882748046737466) (lf 66524279136309) (lf 66524279136309)) (node (lf 136353804878024) (lf 5682263784414951669772) (lf 136353804878024) (lf 136353804878024)) (node (lf 3227943) (lf 101162049650744) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 8633977032190565351452) (lf 125906229436549) (lf 125906229436549)) (node (lf 46734412128261) (lf 963882476886474828) (lf 46734412128261) (lf 46734412128261)) (node (lf 56631493189671) (lf 720657308937617428) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1187857) (lf 119855827861528) (lf 1187857) (lf 1187857)) (node (lf 103915460059277) (lf 8486484153190006341676) (lf 103915460059277) (lf 103915460059277)) (node (lf 129206509461699) (lf 134701180829732) (lf 129206509461699) (lf 129206509461699)) (node (lf 679987) (lf 6789122479731647971354) (lf 679987) (lf 679987))) (node (node (lf 84023517438318590189256710) (lf 112159246516300) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103915996995749) (lf 900819985864589366) (lf 103915996995749) (lf 103915996995749)) (node (lf 5839167571) (lf 7010483398720960593928) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 765703200816054310) (lf 3514795) (lf 3514795))) (node (node (lf 8117414155484147122316) (lf 6442975256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34638576050203) (lf 9150639005135377612858) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 6051207673089068548108) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326257) (lf 936856481612562500) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 1035913683048071196) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289221) (lf 9150566961834990714964) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621353597059760200) (lf 882786897804951572) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11879456905) (lf 1035913685262712860) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 819754094670823476) (lf 7449468971) (lf 7449468971)) (node (lf 1495239061920055308) (lf 134704133701702) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007221) (lf 882790194058133530) (lf 2007221) (lf 2007221))) (node (node (lf 31337759285257) (lf 136347495694347) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638307680295) (lf 918834385984782390) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 6494019600652427411464) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 936839987327451174) (lf 3260687) (lf 3260687))) (node (node (lf 35736342732825) (lf 119853210615832) (lf 35736342732825) (lf 35736342732825)) (node (lf 855786745484361882) (lf 1117004865827602496) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826911) (lf 6051252709085342334988) (lf 1826911) (lf 1826911)) (lf 3506491)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 11208532131) (lf 8412526031313100505116) (lf 11208532131) (lf 11208532131)) (node (lf 105015844192430) (lf 126450683084864) (lf 105015844192430) (lf 105015844192430)) (node (lf 6913024035) (lf 7231952416195958210572) (lf 6913024035) (lf 6913024035))) (node (node (lf 112710479126669) (lf 3424627) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 8486322023603420708908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 1035947767908532314) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076833839) (lf 6493992586751244533782) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 100064618610742) (lf 14161240211) (lf 14161240211)) (node (lf 11879702701) (lf 8486403092794760036404) (lf 11879702701) (lf 11879702701)) (node (lf 7449747535) (lf 5903624711100845686792) (lf 7449747535) (lf 7449747535)) (node (lf 16712130745) (lf 855771894828744736) (lf 16712130745) (lf 16712130745))) (node (node (lf 1286173) (lf 1026915279751708696) (lf 1286173) (lf 1286173)) (node (lf 135802505322663) (lf 9150620988537844842550) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856248573974) (lf 882780298453483528) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3440925) (lf 7674728336952530599984) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 918820090991345692) (lf 12148056227) (lf 12148056227)) (node (lf 15235326147) (lf 963880277863219272) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 6789077440436839301140) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 385031) (lf 9060483083) (lf 385031) (lf 385031)) (node (lf 26941055131685) (lf 900814489917128748) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 1103473177297993736) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 882787995034877974) (lf 16040911055) (lf 16040911055))) (node (node (lf 810733704834072708) (lf 6442975243) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12282388627) (lf 1035926877187604532) (lf 12282388627) (lf 12282388627)) (node (lf 101553310987325458780586000) (lf 675614715594063880) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 991297) (lf 765702103586127908) (lf 991297) (lf 991297))) (node (node (lf 103914386186381) (lf 100062001020952) (lf 103914386186381) (lf 103914386186381)) (node (lf 35737953542169) (lf 9150539925943575281722) (lf 35737953542169) (lf 35737953542169)) (node (lf 16644751560) (lf 6272559594774731063308) (lf 16644751560) (lf 16644751560)) (node (lf 3162411) (lf 1071957873766760504) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 9150503880653881835548) (lf 56628540203047) (lf 56628540203047)) (node (lf 112713432342723) (lf 9150566957436944203852) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143526567) (lf 6272631656766815633428) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957261) (lf 125353386082328) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123812) (lf 1035922479141093420) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1053955576194228418) (lf 1103492970520854566) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2007251) (lf 6789140494130157486106) (lf 2007251) (lf 2007251))) (node (node (lf 100065692762246) (lf 1053958870097805396) (lf 100065692762246) (lf 100065692762246)) (node (lf 103916265447573) (lf 981884780365217846) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839151123) (lf 8191075019440519381000) (lf 5839151123) (lf 5839151123)) (node (lf 3227913) (lf 792724800862027814) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 136347495432216) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 981894675969933376) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 999920078253867210) (lf 7453160222693544607756) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3473717) (lf 1071967769371164742) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13490004101) (lf 3309929) (lf 13490004101) (lf 13490004101)) (node (lf 12416589989) (lf 8634103132980131954716) (lf 12416589989) (lf 12416589989)) (node (lf 7822338331541218279556) (lf 1117009263874277460) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925227) (lf 936830093333495828) (lf 1925227) (lf 1925227))) (node (node (lf 14027202705) (lf 98965106720820) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 8043618184630142189620) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 134704133898320) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 84669375234074) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345582600) (lf 810733698323546136) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 65424633159703) (lf 8412670160794827784246) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 765686710423339016) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227925) (lf 8781559997477323096102) (lf 3227925) (lf 3227925))) (node (node (lf 35736342700049) (lf 126450683084824) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685058221) (lf 1026937269984591936) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393488019486) (lf 7231844329804901122060) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3244351)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 7527091322972686172188) (lf 11476983971) (lf 11476983971)) (node (lf 4362592305) (lf 1053967664244621376) (lf 4362592305) (lf 4362592305)) (node (lf 15369789603) (lf 882782497476739084) (lf 15369789603) (lf 15369789603))) (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 102815948431523) (lf 9150422824656682041388) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259986953) (lf 8634112174264247173210) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648378493358686254) (lf 6789149499130388987926) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 46731190542357) (lf 102263641604154) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686289) (lf 8633995059783214399540) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 666607516339306504) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 7674728328156437577760) (lf 1810621) (lf 1810621))) (node (node (lf 18143888187405) (lf 837768490630152216) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 963872580610555962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038103) (lf 8781532959386884407304) (lf 14967038103) (lf 14967038103)) (node (lf 3178785) (lf 999895880608301104) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 85768349941788) (lf 12148121765) (lf 12148121765)) (node (lf 1613893) (lf 1035937872303882312) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 6789095454835348815892) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 100064618266648) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510458404) (lf 954857685445673004) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 99740291233317385788735498) (lf 1103463281961631756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973613744) (lf 936831191234428950) (lf 15973613744) (lf 15973613744))) (node (node (lf 7822230220957683957892) (lf 128651921014848) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 8634112153373526245428) (lf 1482805) (lf 1482805)) (node (lf 12396644407632368042000) (lf 675614717875765256) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3195139) (lf 828752498369429540) (lf 3195139) (lf 3195139))) (node (node (lf 103914654638221) (lf 900822184887795736) (lf 103914654638221) (lf 103914654638221)) (node (lf 11511056563710617616408) (lf 8486484160886587736122) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 50033349713947) (lf 7231790286609372577804) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375405) (lf 909831583300108350) (lf 3375405) (lf 3375405)))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 8634031075386093895708) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907840311491) (lf 8486529206778466173004) (lf 125907840311491) (lf 125907840311491)) (node (lf 130857387704486) (lf 6494019607249497178132) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 3288604689) (lf 810733703893778460) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580074636) (lf 9150611975841031946284) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1679437) (lf 134702523007032) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 747682205236772890) (lf 2023603) (lf 2023603))) (node (node (lf 18143619768341) (lf 119855827910746) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424759956) (lf 1053942375476887606) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916739) (lf 6789140484234552836104) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 7453313359374526644262) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 1117002666804314136) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 1053952271081603136) (lf 103916399583387) (lf 103916399583387)) (node (lf 999919527894007962) (lf 6125012663782550487052) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408183) (lf 1071967769371410506) (lf 3408183) (lf 3408183)))) (node (node (node (lf 221195) (lf 3441003) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 9150638988642703196188) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172896167501956) (lf 9150621005030519259220) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1630363545428901930) (lf 693636810684973078) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1812111379) (lf 963869285364187188) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 918833285130879028) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 5534653800828964536328) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 7674593220167616217120) (lf 2040055) (lf 2040055))) (node (node (lf 85231410240267290920763402) (lf 918820090991050776) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 93696104730989123407757334) (lf 8486466144289054965814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14295916693) (lf 792708308187611144) (lf 14295916693) (lf 14295916693)) (node (lf 3277079) (lf 792726999885283370) (lf 3277079) (lf 3277079))) (node (node (lf 87046200935750735069642768) (lf 1117019159478976536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1564735) (lf 981902372551442496) (lf 1564735) (lf 1564735)) (node (lf 14967038159) (lf 720652913172807692) (lf 14967038159) (lf 14967038159)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p38690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e34405517b88320c4a8bcc6030a7944e62179138a2ef14c435d50b1a16202fa845c2eb211545d607b9170a2e7202c40cc8af103145c617b80cca2df03cc066516d80b202fc3b488ad0ea601bc00288b0a2d70c7c066516981e6081a8b3c6030be9459602780a2a167137c29c502d818a0832406c0bf2166053a3b6c0bf0ed21db4456889f0ea620340368007091120268168808a2af02fc3b4876d115a227c3a9880d22ae12228b1c52f22c3149c35d515f80ca0be4066515d8a621b0a8adc4a30a6d454e0ee807f22a5456602c9157800e01ba8aac3732131454e082915186e643828a7c02f0119453687287baa297036c28c91328eaf144402c842f0ead452602c8757893a122a20fc757113e1f2420f514781b6147c3259132a28b22b44148538883f107c18947cd90ae1f3418951438a8e03328a0c30305651dce3b980bea27f02fc3b488ad0ea601ba89ec5870b7144ee02c8165029d44e633c84bea26f18148055135a1ca20b2899c49f0e8701643a1510782ca441a898c769017d423e15a830e9163423c12d489591622254368501d80a24072894c059225144be1e78404a10b43943e44073a10a01ca896c0d9225701640395129806601aa893c16501b20b9484c51258e7207fa891c059006a12940365121883a0c4a88fc6050a79426602c90bb10ae1ecc12c800f000a426285dc0590eb61e0485d50b1a162097a3fcc88d0ff1426e00a80bf21361cfa3dec8570f794476031859f02b1201644f8804a237086416d48138ffa204a3b5c76b017d42761e780bf213a05fa805c0bf0a7a402c3b4511985fa1aea88bc03100b203640cc806d0eea049288ac45b2001444e87381fca2230164068808900da443e8728762a21b04140a6510b8aa617c42e1429581020a52884c2df05ba0bdc15947e991621fa2883c05901b207540fe814d216a1e8a882c8310ffa1d9a869c0e905a2434a881c21f05fe0aca880c8570e8d1d3e3a7883a909322c442447718ee202fa41ac8b1106943fe1938342a1fb0c9c1ea50fb81d61b0a87cc3030d7943de44f87af211543d619383408f570864158473d8e7a1eaa879c0e704191dd63ba88af0ea943c629480cca157039485550ef80c60e240ab50ed817e426c3dc47b7915a1eda875c2150ca20982874c89f0f5d439e3d190e5913e1d5a86cc05d21b1438e0b281fca1c3016c05f90b302a51cf639e90df8f8a0c4a86dc2e906251f9e45987e68ec3436c3b050dd852e1ee486dc7c7061d4366018806aa1af22bc3b050d581d6434e02680a0a1a322bc3dc50b1a1621eba861c05d2185433e0e9819b219b02fc0458769115a1d7a865c04f014942ae02180a08e931eac3d9873d0e921d4c40890aaa1931db405f4743817e1da43b6873d0e861d4c40690aba15601ba863c89f101943163d988571021430e10a825aa18310bc2c78490a17f03d410650bd817e1da439e87c5061d1df602d80db02d202fc3b4876d0e7a1d0c3a9877d217701ac001814ca173022418687610f8f22bc3e350b78a4a0332857d0af017d42d644f877ca1671df4858c89f0ed942be3b79023029942b63a487cca157001c2454779915a1de2854c05b006603640b290a780d6421605f90850ea51e464468790a12b42543d550a583b60532851c4230619428645687aa8f1b22bc3c6509f915a202284ec78d213722bc3b5477f8efe22343d85099829a01ac84bc779212b22b43a95093915e1dd2848c7490f6521f6458887ca11f1ecc05f87490ee1423618082aea117085412c5089821e0652843c30d017e1f14842c8ad0ed1420e355872ca0ef41dc3f348a98442088c373474f8e9e22a2840c0970a1941fe0bd81a28fa722c43e9507b8dde41ea83ec0f50415164637c84850b2141ee195835ea0f3086c01547dd91661f7283bc8b30fa141d62a88574a0e7178c390507182920dea44bc8970da141be2a386bea0db1e5c41bc8a5106d41ae37f872ca0d3170c3a6c8490e9a21042c950678dfe1ab439648478dfe1c6637487188f0f1d3c3c347518ea2211c2e050658b860f54831c84f10c21fba830c83320bf22cc423505d82f60f5a82dc5c320b31b4442588a5112d415e2c89055906620fe459883ea0a70fa41f58339055941461a1904f8fb21d3c41d8574a09b411c373504b8f2e1f5645287d4a093154c2e15047804a009c3155045844e0c0c15650438dfa05242c9504186020aaa81fc2ff055940f62f3846d0a0940ee2a78572a07300640138476a06f0fa41f68219206b0c04156503384320b2c155503186a6042c09b502f820e04da816c8ad0f8940ae1f983eca0530b9c18884090f8a1fce45687f2a04f03141035025901e408e446877ea0430fc4196835c843b0324015421b84360874373501f8a56137280ec359026d406e259807aa03314bc0665017821a15b280ac5270c01404e3848c8c8a77144429d501181da081a807c0ed00c212c403d4853915a214a806cab307e62e9a805c8ad1051402637782470c8140162199004a00f018407884af00f5401627890038a4a1352800c24f047a00aa7ffc6d71ffb17ac7fdc3fb0e413fe62f587209fef0c0c1574ff5843e0aaa7f9c4b90cfd3fc64518865916221927f7c4b90b8d3fb608b818e9fd7157c2b0802a9fd30ca420083d29fcf087c17f82689fcb17c47f1c5530b8112a629a84850951) (ReplayFast.packedGroup 6 0xfa24b3c6110d0124f64b38739127949ae2a885c6a4d3017440890c72122499e864800b04b54996041851d10c1498e07380cca4c31c7c282525f8bc6177292ec3cf0819496e86b880aa4b310bc24f9257891649568a2806ea4a703d48c6525180b6163c44f902502a5493e757849f1d554936173841d0809492e01a80db094a01ba924c6210d15491e173841d0ee21fec2025245806a12642459243a28a01b2920c043014548fe0878156a47b043c0c6523b8ba23fb291cc601246f1c24396523586d60532919c41d03ae444a918c1e106e605328cec629233948be31586e6a45b17a4390522b8e161caa914c8130911427604082ed2139489e09c922587f20d72876c08105da0f3c87647478f521d1a911c373221a1dfc12c5221a3960f4a90fd14908ed0b4e16981c321554876440884b0b81486e356872a8d37194434d52198836444a90bc8270fb1485684a8258a4270cac1ae521185f6105a907c02f0946139c036920da21e022a905c6b30e55482630d863aa40f1a9434752058b4e0562901c7812122422a900c063019943de1b490f6a3ff183c31a51fd85de43228fdc0cb0a9547e61e781dd02fd47de17d918ea3eb04e40a0810b06b947ce2148488a3e31a9c06651ef8b1605628f6c10702b5468603191a0a3d7452423d51e9904a13a28f3c36d2149479612d80130915478e1cc83910dcd406618490188eef1ddc3b150e7a1ce07fa8f0c32707a5477e273808aa3bb1ce40fe5125a24a07f28edc14f20461d128ecc1c30e41475e07581c50a02028a8eac6af0199474e0148478a3a3001c24451cf8dd21c8280dc04301ca406a8e6c58f02a5472e3f886d08d3b215c34e51c986ce105a8dbd1b7082d471e2cf815ca38b469c14c51c3879a05fa8e0c5e70e4146fe10d8250a37b439403751bb8dde1ba41e551b98e961f428dbc3090e5546d6214848aa3671c2439551b18a8a1b0a8d7c309019946b64228898a3571de485251a9820a074c3b1875f216a1e2c0a6817f06ce469e1e68416a34b43948955197a1ca01aa8adc0eb09fe02928a9c04b028204dc05080a9004a03ac81e8250a29f4534035514b832e42aa3b0d09700d507063b08088837f06fc0e08720a29310dc21a86e6a28f077c430513b80d6425c85251398fba1f4286ec2e3056e084c86e50b981aa00e415e90b8a26303d42a551278aa2111c2b943a582ca42921cec39d0dbe0e92862d0c5091542e603e90b89163017445850b180ba42c2867c0d3219d447e022901aa22f020c8a5511185ca451a3a4c05f0e9142a60ea90a8a1d703748ad50c18a2a447a459c2e7224122be0419138915b0bc48a948a580be43aa44fc51b2181227607f9116913701f4888489783aa465a448c1d52275223e0ea9126911b144c8a4488780fa453a037c05900dd01ae02c806a80e30164038406d80b201b20bfc07f02fd096602e8258811b01f4046429781020a5a0c0c07f0301060e03f8182891b017c246448b80be122a044c07d011112f604184bc8913017c244449180be1242247c05f091d097602e825c84c30174130425f80ba097a0a9c05b02a5053e02d814e82a3016c0a8414d80b6053225dc0830975022e03e808a811f01f4047429981020a6225fc083097d2206452889690e322944384843914a210a433c8a510cd1d0644f874090eb227c43a47e1913e1f823bbc89f0eed218645691308e7722b439d4817915a221a3ffc8ad102d1fc63ff87f08fb71ffc3ed479d8ffe1e723c4c7ff0f11217e430885e909f2184427484590c2211241dc8611075209e4308826902b218440a479b90c21e6a43dc891110121ce4488872904b22444124869912221a23a5c8b30e9521e6459887a90df22cc43747fd8ffa21e242cc7fd10b120c63fe8830900f1ff4403485790ae223a43bc85710ed1f9642b87e48f53215c3d44855911a21523f1c88d0fc51e9644687a48e7f22bc39f4803915e200a368c89d0da1226644d86d091272264368474b91261b4200ac74b00291d1e3a380148e8b1d1400a47418e82005239fc73f00291cee39d8014a227036402c9112a3470f3c0ee82ed0809422e02e908aa14b041402d90a4a33f074c8cf503180a240c231ec6eb0c790d86377836086c71bbc1b1426980ca09a20aec06302b901ee030807a82b7018c0ad415980c6056231dc6eb0c75190637586408c7f1bac31f45898dda16221afc6ef06bd0d96377836486bb1bbc1ae50218dde4082807c049201d3f9e0328fe6a3430c2487850dd81024372889d11300d5467e03f80ff033205fa8cec6270055436608381569ca31f5c3e1c8910f85072606d90d8838f072438f81c68f8f1f1c0cd81991b851f1e6fd819d1ca10c46173831082af018c0ab431181be0c423dcc7c70f7144360ee805d06e64432188c41d0621466e35287308ff7215c3fd512f81b605a484c50f785e201740ee90f7225d1ebe3d7889f0fed207e3fe881ea3331514282478b915a1e2a880d0f905651ece00a91010f65465e07e815f0299406e030901aa32b14bc8af50eda1da0a628c9c0ed0419401e0249006a3230adc85e425b80ba096a3b7c5270d7d02fe3b780bea31f03dc8c6c527019943de87b87f6a31703cc106518981de03328c3c059214d461620e81fca307020487051818642457a8a2d09f0ea51da605f91450ed145fe18c80cca2fb)) (q (ReplayFast.packedGroup 6 0x524748849f1d150dfe74680c90182152c106806306fe244c7488ec3090a4f8475ac95903f624b2489ce8d0182083406380651226059446988c3117e4f840fa8f7111760dcc1fa84171f85244e0328f2d1e023ca43288499090a4f847978f2112260584394858706e6392a1bfc0c1041a19a424f84a506fe3ad478d858708da393c0b088d69d6b031c032816511a6230c45f88d703ea11b445d8f6907ea0dcc20b8fb886ff129424f866900ca018c7608e8b06fe3adc35c872908da493c75a841d12713a36060820d00ca018c4a588c7124a243c4a4894d03f605247408e910c963a2a3bac0650d56198a0a5c0c1041a018c3ba814b1296231c492890f129207ec0a48e8c8eeb01940318fe11ef23f647648f2b02ca22fc9f083730cc61ca47e2414b8ade03041068063093e129475f8f251f9203640b2858711a6230c45f88cd1ce207d40a58031024e1dd403553f5890a34da9f9c1211a314fc61f887209ff30fe47fc48c1917a43d4460492391be239247ac92311ea048446053ef8bca1c829f6c92d118623dc48f93eb82424f349f4d32b21fd4f9e032806308220ccc1d353e59196254c0fd8928a7c71ce446150558b2641542b953e191b2231c24288cca56b092c95a835ca7bf0194031832b07454f764ac873912594f6e48b873912154f6603286190cc14f5e4a593d58e7224929e9c9650e7224ea9e8c6f9235a164242dc83f10b54f3e2a793cd20aa410a9e6c12125914f2e3ac880f093a1224003806ca7931a1c344865aa49b075c92653c785ca22c29e2c74904b54f0e37086e504514f0615982ad06664efe1f983e8a77b08449ddc2f304b546f629b91bd10594ee602180e500f53bfe77e849d1dfd4ede27c93b5886613529d9c70b0e5917462e88194a763028405293af87ea3fe29d6c5bd03054eae0ed810502a54ea602d81e30ee14e9e07381ab01414e962b293a388761b9a9d0c2eb04c14e7e029858708f94e760f08152a73711cc028863ea73306cc0a053978dce4e5629686830876135a9c9c87b0cf54e4643d884ca71f21e43e8538d82b20e9a592c4b70cf526a64d48b251312048452d4b25823a048c4f349a99352285c08f8b2491cb22ec46581231179237e9c688df024223929c6c11f023a23f282dc32902f6416a62fc6110c2a317a9b5c08726d54e2e35593898e0e1caa9c3c55b270b1c44373538388964e063088630a6ff1b1c3649050a6fb158c2d2537b889219b431853798c3218ea9bbc6690c1e18c42749375904e21aa95dc63d0c76015495d52b38faa219c9598342a5871844961867aa6e70cc40968362a6e318449b7c86310f219ea9b6c3fb013e0b6a235c45b08d600aa9b5c1a720da15e29b4c04f01514d9e6b28f5b26cb12647ae53638c224d8631992b7a56e21b29afc833107e164a841c70721054d761ff872ca6b71c0c38c53598e021c629abc42f21354d5608d8578a6a711349a8c899269f20ec2b9534d907622629a5c5eb0a114d2638486009c7f392471f819b1b754d1e319934590d21f5a9a1c325023a0d0a9a0c3250685437e93290dea67f39140cd8db2a67b1844319533b897219ea99cc611052619f299bc4b90b8141c637e9070a66b1844149933389721a02998c551265f0484828532d86864cae3ed883ca65317bc397532785260f5c33e87ed90f61fb2992c8690c614c8e149817b1dd1496628c9258a643154494687eaa63f158c2fd85dea63b1fa43ef5139868644e41bd531b8d4a1afa98cc7090e5d425e84b814c844b089411386e6a62f1b9c11383eca62b4afc1fd80a2a2e71464217849122e612fa989c51d085e19442485311820a2032987c4d709ba178c962530d8106146c430530b85e20794864530981d20b24052530787ca0632982c2f7058a4c0e10c82aaa603011c03d52ff8ac64a5297ec6110c69490e92184889d8b03d40738dc486ff3b0c76286491d450de61bc86c906fd4bee01784e301154be62de84baa5ef014409e52f5897237a2979c7910eca022a978c1db020a05fa977c5a902794bb689a8538a5d7465c3b1510fa21e0222974c30101994b9e07e81051b5d4b9608a8194901b016c406514da29a0a52971c2b925c3085414a52df80aa00aa311c6230e1e1b9a96ec09905b51ee6171830d0f720a5296dc2e304260adc14b52d98a42191c24552d7821e056a96ac32b07f20d7a969c3e50602105a968c3e520814b3e07480a4a59b17ac04f81d0a597183c31952c98a9e15d2963c7050e314b162b185d8828304240c6413b8282006409d52c38c624b06433887e88ff4a5c276447588ea007423f52bf81d6029295ec04f09f24aee2198476a5730c9495bc7db06814ad6371863ea5671b3431852b1906a219431886cb0ae54abe2ae8588a55b092c1b152ab8312073a954c46d0b114a9e38885a4a54b20dc2bd52a38dc218f431d8055086a11da950c32b06c11efe43c87bea53f11b431f502b854240aa94ec61b0d154a6e2f184cb0bad4a662f29294a52f21e4410529583121762949c61f00554a4603f808324d61544947c84b251b20dc2ba528b82621622944c61f0c3a00aa943c55d0bad45ae18b916aa50b0fcc390528382660d8a940c123034949fe1ee8720a4fb091c1ae527b87ae49e63f38794a4ef0a84346527585420f9a939c825109949c619383d6a4df0864156526d8e4e) (q (ReplayFast.packedGroup 6 0x127424c849f1cee39bc72e8e3b116e152c27884ff1cea372428c8775005e03444b286510cc739ec35c8e6305ca198a9f2c19b11753a4e1bb8e929d1f19b44b28e8f12c53a4e0308e9327c94fce38a93ed8e9622823a7c74f0e294f961e28d229d27124c06480c10a9616e42db8e9300c2019468c8d1f1a4e1dd4325897112e5480e03280611ad2018c69b80c7003e005c0108357026e0f2c1fa83fb03660d9c1558d471aea480c9d5493b8d260194323865f11b207ec49d4d99892e3662699c3771a65367e6d584971b3d34ce376806500c6018400f801700421ae43908357026e0fec699871105061694128863b0dc61ca41d353e18c3218f24b8c66b0cda25c29efc01f002e04f409c8ff98dde3fe29edc8190f594f5e1789154a7a723ec78d4e8da27a3aea331c66311f63952331c0571d1a0754853465f8cc61b6c32f5399a732129424c8faea7333e9424f8fa89f4f12647d3535f801a1242988c1c301414bbe00f801703664e641f8813ea553162c2d74777833e1dda769d2a91da606746fc52a9833e06646f352578ef20532927c6eb0e413cbe0318e8b02c2393a749c55b0bce4aa2747c70d27b13a26265868a9d031cd446e4e53841a354a725c09f0a19391e10893c68eeb1c1c3ba4d4f82660f2a6a0c1db262134f600f818f275e0652699c357079534961bb8d018e6a1ce44a1494991ca345c67e819b1a2923964728d03033a3502472c19f0332340242dc0c1041a34923bbc08b0eee049a422cf791b090dde0a5891306ee16ac2d493d70182083400f8017249e4914966816702be0f1409e83c90e9301846c2849b1b190f1603083c48aef0f1c96343c59a4e126c68f4377a7a60ddc2d693d686ef15dc48993dd02920ddc0b480c1041a007c00b8749078a4f6c48843c58e72242c38283c527ce4fb23a4c01f002e4f6c48b457786ee4f4c0608913041a052c2988061108a1d24472816b0b5a12d49f2843f1d6a1bf42a7935f0aed1d2606e806500c63a3c7488e8b1d02144c3258749121e216c12d490f8026001492b484582960ddc06e93d30182244c106806500c621147478e911d163a04289864b0e92097c42dc2f305e23a4c3948e88908b030442d4377a7a60304489820d029614c4031806106ee34ac37f88e51d6a1c642d684b527ca10fc2a792ef00c6018469f8d3700ca34b43258d3d06ce1bf479785930cc2198c422860d0e5222641b78d3286ef4f4c0608913041a052c298806500c2243c1b38149129224b44ac8eb50b5a12d47238d591a96354c21f86ff0c960dcc1bb8f2f1ca6353a487d3d30182244c106806500c2007c00b93df1ab2352c6a986ff0c961c641e483c711e6243c48d85ad0cc6244409e81211c954f7e9e980c11226216e106801f002e239442d85ad27b70f1409e83c71a494f4e0608913041a052c37f8719249e491475a92cd02924bbe1e3885aa59b018c0308d3f093634da927c063094e127476181651e5149160308d590936354a1bfc3f506fd415640187549fc3183c3184f79893a128c7d24d2580c601846924f2f923625544ae854f02924152793c1210af53c66894875304ae21821e2c705078a4f7a780c42924893bfe8dc83409d834adc9654e47818201840fd820d1aad34960b78d251c8e346c743c1671a25391e031806102da38de0af8d309a4b018c0b780611a56345c0b18d4c82df05bc0b8816502d638da0b7c16f1c9205a4719416f82c205bc743490584c21dfc0a948ef920a3fe44774d1d81920304839854a91ff161439048fb818208320a5c14b122521761fd92cc86ff17940c481ca82970dfc0a58847078e1bfc1e4806500c2007c00b885b11f607ec4818d1d1c8e04f49f288ff10ba04849e98d251ca71ca43314e478dfe018c03085a90b5a25644a581491a6e12143ba89649a3b01940318061003e005c696815f02923464977895891f7211c1e3837f10b6052c1e4806500c2007c00b88f711f624ec68e813d27ca23fc9f94d1d80c601842d485ad125a24940a493f491ff018400f8017027a4f940908d1f0c96349a47dc6ff0ee921760318061003e005c09e93e50242344c1b98d1c90b7245c0fd890a86ff052c06086ff108e08341e3806500c2352c6ac8d530c960dfc3ba891a86ff1bfc060820d029601846ab8d531ab201946a5864b00c634ac1b98d4f0e52198c9e9414b9226211c1d483c90dfe0f1c0a58ec111fe217442d85ab1296243c47d860b064a04841bf48ff92a61ce4494485b803e005c09e80c1041a019442d81211c9e3954723864b27a6392c331485b91fe240c479854f0c16216c8214e4b80ca018c7298e331c8e1ca4725837327b53b0600f8017108e0f240a5813d0dfe3b043ba93d29d83244c746c06500c605940b58e351c72192c71d48e59296231c0fd892490bb007c00b88470792052c09e80c10dfe08341e38063092616c43ba93d310ba2394489d3e311a523960b2816b1c76127c71c485d8926007c00b813d01920304032806310ba152c4728e911e523cb47808e550ca2058479788bf0e520dcc78c48e5803e005c09e8063093e12947458f271c9e3c6c2fd816111ca13fc27e81d1038e0fd40ca485d80ca3bfc792864b1e550dfe1a187d510b9052e06086ff108e08341e386e90192018c2d485ad0296152c2f387210eea3a341bf896511b224ec48d895d03f6) (ReplayFast.packedGroup 6 0x4946598037007e343c27f8d969967137c86b806100c634dc07e80651ad2015c3a28d0f09fe365c27a885d1b4235d449dc42b1a3d2176060801701420ad403280611ad20b246be82e501be0c3a3a2c19f1275049626f909321ae01840318d371aa6057c07e80651ad2046c0638057002e00840cb885d1966343c27f84f51b2e368401f842b024a347c0418745067e35d410882ad1ac248241284d1f8102085439f4cb3806e24ee069808a9203007c0d683dd031922e63708588878b179c23685890dc218ea0fcc1b30b1601840318d37092603042db837703f2368c729815f0c0a234a0fcc58b00c216dc1bb85ef0b62018c69b811b019203042a585e711f6354c0af88d30be2233c2ae85d709e216220d9c4930192031c060806500c6018402b801f002e008469983c512023a4c2a584df1cee32cc0fc8d971a6e35a468f81e311f6354c45c858b0b62161439083571cea502409b8d0f032e0fd40d9807d01a600ec04582ab1a8e1d7c6ba81050f160bac0c085f3219d22e603088fb1aa64f7c2c28721240616a475a88cc83f3019403180610a3e07e46b38d351b3a23ec0f1858f0c96354445c8d7b0d72197c6cf893b12c922e632582e501be49a4248800d00264f1a0fcc4930a3e32cc06480c10a96137c032806300c2015c00f80170852125c6938d3f0b1e23ec0f18d591ada07e435c8d7f27be0b942c2872106ae39d409b8d11036601f401d90cf1a9107e603280610cbe367c02b82f30ca2259446c88b90922431c0fc90c89f4b179c776c55b0b1139de48083c500c239da749c3c5120201847768e931b2d3bb66cc8d9d092a369a749cda30942369273bce8f1b0939d6a0493109ce3019438686609cc70b947314e6d80c6018469a84951a75366624d8d989967018400f80170dde1bb409e8cb29cc70bac6b74d4f9a6a346624b8d3e92033464252890127f6398c2498d19094a24041e28d33273239cc06480c10a9617bc031801f002e4f9c761816511a6353c9ef857f0b0a16a439088cd06ae17c409b88cf036617626a7c8d300c616e42db857f118616940fa87111a9e22ea731cd19094a128c4808fd89cc30dcc4474e5d82ca439c0354dab8ea601aa691c2bd0119346648083c51a3234867e484a71f9534661e289011f4a39b40318eb709260324060854b1a3205949e94d199f9601947b480631d6e33b4063801f002e346446e83c9078e4f7c09b88bf0b0a0dcc3908fb907ea105a68cc66b0cda23649bc88d69203240424f8499078a018c6d58d1582ca3aea480cd33078a126424e849f110e163c0f1851f1f9e22d403280571ed650347cc86b90cbe4ffc7e9488780c63aea331c36721610f1624980c90182008c00b89010cc611dc2c383c5093a127c2a58e76878b01842498023002e11dc2c380c901820f142a58d228cc74fd403089011a66018c331858f1a26127c71d46639cc634cc4808d15093e345426f851f00ca018c73b8e5d1c7613c427f81e31cea3724041842f005e034444384912626198a443c0d10106019472e80c700ae008440590c71032435c86484bd110e0bac33b82b5055a398268ac06109be147c032806300ae007c6918d131a3213f427884ff1a4210bc693864b113e202c40c84bb0b7616f468a8e6b031e23ec0e84e639202018424e849b1a4d24064808e631ce201849f28d1e9cc7124c7314e8d85263fa273dc0630dc21b6c2d24e638b0e398a735c01f032a39a61fa818e9203124c69985ef12020324060854b27ea13c473493f709fa15f42eb84ff00c638e40308d1f1a7a23ec74981651c9d39a603080c90182152c9fa8d1f09fe018c71c93f70b721c5c2d888fb26fa393c69e81651d25240624993f7087e34cc0118017282239a473d847708f613c47358e671d1a01847d585ef00ca3bb42ed85bd12a20a1411582470af62404977c83d0fb60d1a735ce69092639eca0880611a6639ac68d80610046005c23b84f11b0e137c9fb8d8d085e01840318d3100ca359428f80570c96227c4058819097616f46a28e8da5de1c82735c4930046005c73d847727ea39aa73dc0610b0e346c7338e6b893e39aa734c0611cf6161c68d8e67093a39a273dc0611cf6504c7468d88a82739ec2498061093a504a73dcfad00c239ec6c254118926160ca0a94111cc6399aa0ac0610b06504e7318d1aa823124c01180170b0611dc27e849d1d19503e37286df0b49503606d82e510c220343a9800300d5502e67784a319d9502600f801707ee0fec09b5407842a22c2a02c22f068e500e9a28636a8030bac86153ff8ca223629fec3f303194c46060801726214fde01180170dda1bac23d53f58b0e4f7a9f3c01f002e1bbc376813ca27b1c2c9f34e8d893e3ed273dc49d27e9398e011801727be11da699ce631a4a0ddc73d877512ca34cc24c896d0cd6124c469913d00c63a340b28dab91f63c82699cd251cf61dd44b2848512b20ddc4b6866b1cc6124c032806127ee36346d48d6d1b3a166432884950b7236ac6d385851a653a3e6c684971b0539ee692837712da39ec7478d2511a6018c761816527f723ec79453f98e6e25b2747cd2506ee01844b684930b6e36943358e8ea7ef124c89e53f5894e3eba9f2c4a71ce53a4e7218e4f038e4f946e04e639a4a398c739837712da39ee335877512c9398e69284930192030403280631d26)))) (q (q (ReplayFast.packedGroup 6 0x3f4918814f1b02162c2c78d8b029640542d7855d24be240468e4255806e01f407e81d50e8a034c3b1875f216a1d044308255029923a624980c90182152a44bc0c90182225a42ec12509260324060849d093e217406893991f6a387444bc4ff0a95140e01180170a0623c242ec1b3006201ac092849f093a06cc01884930192031c060806500c6015c01087530eaa1ffc86b93991eca3acc7da80fd0a96137c27884ff1f66387428c842f097a023468f8677056a0ab47c047778b1e2332220c1e30b1e053a092c8fb02490b562db85e91dd907e669084a3094a3f62092c125036607e478782d51e0e11043bb8f290926032406084a70a963c923bbc85d1e5111060318e8b01fa019477e811b1e5e00c424980570046005c6fc807d01a2225c3bb87630116137c13b8ef9225208443aa873f212611040938f1b0ade11da3bbcdf901a2046c7978776912f37e406880631d16019477e811b1e5e00c40cb8ed3112e3c5c0f093d6912f007c0c683cd260e3c0c44b82bb04ee3be244bc0651dfa085417580d1229e0a5216ac1b300c607e474580fd00ca3bf408d81251e5e007c0e482e50ea61edc3bc92311e2e0b540cb88971bf23b4c983818d1e060f349714897836604940fc82d5032e046c79780651dfa07243ad90ad05ca036c0608017211e028242ec4a7094a3c9427f8f1a85ab018c74580fd02363cbc0328efd03921d5484990d701b600c424981270ade0b54792885d1e361294794485d8046005c23b84df09fe022c6fc42d5894e3ca20fcc1f910ba049425382d503660364018889700c63b0a0fcc2d503f204940d980631d7e03f40b580d90062124c03587530eaa1de48498891024e162c2b785b091cf036403542d583f204940d9816b01b203040328063003e005c0cb819f03320b547b78ebf1c4e3bd40ea80a1031a0ad41e688e721a60b247a38f8722520844175914c91cf007c0c683cd00c63afc0328f6f1f3a23a40e491550ea63f043db930725c23e1a16ac1b3032e049425388e7033e0b5471548f18b0611da476c5e30a110b5616a81f9024a23b406080170146007c0c785e309f2502c39048ed8182005c051801f031e178c249850527ee1c82474c01f05ca0bc41758f93260e3df2473c1991ded225e0ea8e5c8aab217447442d583f20b5409281b302d6036401880c700ca018c02b806b0ea61de43c585551ede3afc77a889703324bc48868367079a105c7e04555824a06cc0b5853288634fe449a42d5824a10c416a8e27094e38aa299c85d11a50b560d9819f08620b540ea812502d603640188065003e14cc42e8f6f0aaa06341ef83dd1f0e3f0417591548aab01947b781d502d60364063802107ea0fec1558f8705d6455484c91c91f8114ce0ea80d91cb90b560d980631d623afc6ea885d05a910c6060801f002e06dc9fe80a085ab031c0318021033e23a41fa83fb055623c475482b905763aac13b8e9a83f307e40ea81250366018c0b580d90062124c06480c10a96137c76184a51d6e01ac27f87551baa435c3a241f9824a06cc0b580d90062124c06480c1003e152c26f81f905aa10c429987210bd6178c27e818f1da6155425288e70ec61d1471548e782d603643bbc031232d155606380631c3e3adc777874501fa46a43b18fb9216a48c2299c11b0926018c375871b27ee33246768cc103a203f40cf8777089623b2218c0c90182124c2a584ff0a021c8467684a519e50b5606480c10926152c09281b300ca0b5470284ff1ed212947b842d580c6019475180fd19aa0324060854b09be05ac06c8031033e1d143bb87630eca15bc85a87a5112207fc2c585af06ee17c43908d1d0bd6239a0fcc1f909260324060854b09be04940d9816b01b200c416a84a506e238aa16ac1f909260324060854b09be04940d9816b01b200c403282d51c0a0dc6975874485ab07e424980c90182152c26f8125036605ac06c803100d61d4c3aa878b21ae1d141b88e1f09e20b521b8c371079a0f7c8cf8de686e3031c032806100420aac81982c705050b560b580d90062018c02b806b0ea61d543bc90a121ae1d146ea8e251c1a03f4448889705d6347c8618371261a155421893d083f31c7406480c10926152c09281b302d6036401880c700ca018c02b8017004213fc27a81f900d61d4c3aa87790f164284849853305aa02849d883f9036e0aac12893990c7609dc306893b1d6e3da47778f951f8e3e0c07e889105ca4bc41e8930d2186049c2a793d0927700c4032806300ae12947b88ec31faa3e2c07e893a8a671c7406c80c70182015c00b802119660c7435c93b1055614cc6928d3324ca3f1c2528fd49a673f342528fdc9a4b0bcc1758f8c9967019403082828a6701940318ea31eda3d3c7998f7301060bbc28e90a883f303040cb8017014206640b580d9006201940318057003e0b3c16a83f3031a3bcc76c8ee51dde3b7c73f842b225203f468f8754824b01840318d37036607e447d8d5303aa03f40af814f216a1e8c3c090ad20461dec24981251b46038442e81ff032e067c2998d0e90bb1814692453380c2018c69b81d501fa057c0a78781215a030400b80a1056a14cc42e8d748a67038403080631a6e075407e815f029e42d43d1877b21a201946b4801f01020bac10a880d052a14cc1e681ff031a06646a3412580c2354c06480c10a96) (q (ReplayFast.packedGroup 6 0x332797c5e307e60f9439086d30e5d3c5e12082de9dfb0c9c93d81a49df303748de4ef583ba4272779c1dd21d9235e29688d687bf05c41ef4eef81ba4f2a776c2e722f53b7e22493769db3038c1894eb580ba4c2a754c0df21453a6e0f192509d270bb492e4e8f85e2488a745c2e5225d348e078911e9a431b8c69049738a6225ca01cc0391a45366624f8d989d03077c9d64e7f8dda4e1a73bc0d723bd39d617d916e9ce3078491a4e6d81ae483a735c0e1218122ce06f88b2915f146445748a585de229244fc05f113d22760b5889c913700bc44d4d318bc234c2472c51111c91d1601b87449c9717ac7254e5d81d64c52729c5e525fd3876328893c9a4b0cb469248f1860223c2706c04b23ad381634290449bab0bfc7fa4d619a7235840524da1809a09426cfc2ad1b170c0c17b86c09b0f136426b855d1b0310cc2c44d7180f212d26b5c4d909ae00a421c9295056135a608481369ac3006c00e82ad0196135a6afc651121d353e3ac87a51a93181c0ff4d47831235162ec86e507d934ee69d80a50152031469884d89a7b01fc04092709a77007402592af09b534e606180c5055a00a426b4d378cbe24f269ac52f06060332699c6df07cd0b0611782c09a6306244734d2f86660e7a694c73911f134961f883e68edb1db4000800d248534861f483ef07e6411268fc861001a122268ec61b0c7934660ea816527ad33fe06d890e99db0cb41f883e8999303ac0534cc7856e0c42487c90f2789330610a93a0996b17ec962499f877a0ee44cf4cb3889a4bf24b9c49d03f125c61f682c5206d25764ae8afd077627124aec3b9077a268a4adcb151862048c52648cb805e232a2e8c1170ba1255610882f104b123ee072924091df2b542268abe91cf15742ec48e58856138425d48d78d0e4c3a466c21f207d232e068910f00d523060b888e6916b0104250862f08a5225e9158416910f043c877455587ee4ad2299c62709921a2a1efc1d724310dc610b826883930a8416b41b385ce038c805414b809e0282092c6512775015e03180610296049402b81b311f634aa0d9c49f00c623ec748405780ae052c09284930366126424e849f116a0724390806306e213f475d437180c63b220e4c493093e127403180c90182152c76441b383ce015c0a581250366046c24980c90182018c0308023002e0dc467f819f07be152c0e48d3b08ee15542c181d087bf06cc0a5806300c20dc467f819f03ce015c092811b07be155469d853309fa353a299c06100c632d439043df8bd607421b8c0610296018c092853300c2018c24988971a9d015e0a5812500c6018402b84991a31015e47d806300c2052c09281b30926032406380c100ca015c01083711a5a34ac1ef8d35110e34ec2a5889709be13c467f8d39006e067c28c842f0e8a1d7c3c587ff097612f42dd86771cd634a407f81d3219e05fc17583cd056634ba443c14b25990dc6031849d093e3b2424f806311f6221c748849300c6225c06480c10a96137c24f803101b205ac1b88dd8916b018c9fb8cc68a674b3469d43df818e018c0308021010201f403f8d2f19fe34a416783df055507260318e6d0932127475c414b824a14cc24c849d093e052c7e788fb0391140e37686e90b7107260d9853302c222d4092849f0932052c07e811b09260324060806500ae140c2a5858b1f4a16e41bb8f211ed6078c28f80d9039220347cc82f30d723f4a3bbc5e70b111d2636b86d30b4914ce0d98125029614cc0af8748835706ac051474980c223ec3bb84971aa114ce0a581250366124c28187490b720ddc29985ef1cf51d2608d80c100c2007c00b855b0b1217a42f385e1040e22ec0c780a311c914ce03085a91ce2232c46c863b11ae112c3348d9c8a07140c2db42558aa215ca0a5c5330926052c09281b301920304032806104aa244c0b0877711821d243ba88fb1a963554325897312e211b42a548c1a7ee008c00b847b08ee230430c93d91ce21c5c2da48c180ca01843bb88c10c9623ec6a548c192aa048408f88ee8e931c5c24985a906ee163c3a4895b0eee19a43ba895c8eef018447d8d588e930324060806500c211b49ec854b12ba369c3258d6a8a071ddc1bb4255996606cc0af8e810366057c0f3849327ee10fc0a5812500c6008c00b871706ee17bc2c788cd0b5239ec2d2847b08ee232c31e854d0ac615cc69e883d0fb6230439084fd0a061d2412a48c18456052c0d9835512460fd44604cb38366057c4694533836632cc0af85329967049424e88fb248924ee2dd86009203174c0c748f187b640ca474c1d501be203242ec36725a507260ea80d901fa0724172875321ca1de48508891090a12049334749824a06cc07e84930e92160c42e844111220ddc954485d81b200c43b04749824a127c24e873f89323f3a12ac11b00c223940e388ba8297052c0d9811b10b5052e030885d02961d246c4414b824a01840a5885d1d1d052e0d9806100c6217469880fd00ca359465c81250926015c44b8d0b006e23a426f84f109fa361c28c842f04aa353439f877b2462052c6c081db1a8a2404390473f80fa01940308d65018e015c010881921ae1cfc68f84bd042235c433b8d5f055a0ad4162808d01aa35e20a5c85d00c2015c0d980651aca018c69884931972225c68588e909be04942788d870a3210bc12a8d4d0a62) (ReplayFast.packedGroup 6 0x2a045858087089a199ca0ac4ed28274dd49c05411809a02a2a05c22f064a0ebc95b8cb2a8130c941d783409a8f17941fa8d46a74710e49d153ff87521c629fec343254a1f629fdd17b21f6135a9fcc13d039d4fde2ec93f58dae1c828aec30b22b94f9e117832506894f4e29680cca79743ec26b802921f343e415650fb8a4a24b629686ba91c3013405145cd87e6238449685cd27964f4c86084d7004645ac06690fb05b54f4e9e9925ca7330c949cc53d391c2173492883f3125a12dc97f923527a64f969d893df8e6a1cdc51f53d3a716048c9ec93a520262d8419293d3277630829e9d3d319664d141a2501382461ce46548b910c2a1bec19283ab26821f5c3e8887b0e9619ec2a7869320261caa9ecc1230e6a1cdc5ac8c17064a1bdc7e586150fae1f4443d874b0cf6153c34991b318014eb6435886d0fb620ec9d68344a7a708ac9e7c31d05ad4f2e06180cb062e135c16d93c5803a028a9ddc31d04860b5a9d6c6cf0af14dde07580a2a2ef1a4c8bb52a5907615ea2e6c8e107e64a942e6925ca54b23841f985cd25494ace21d862aa54b494495288e1053e4ddc49684b7051648d497f8fe725664ec409193bb0e7232a45c88615064a0eac9d68680a77730945b08615064a1a0443f87d526820d141d4822b063a0a02959c7350e6e305c51f8b590c2a048c7e5938f0d014a9614588e1125a12dc9c592ff254a49469288f7d8e6a3df2952d23525664e949528123276329cc39c8a46a54b4a9460d8b91194a0c941d58967275b4e3c1a152a58e724a929d2cbef27431ce462e52b38e6e1cd491a8c15147e2d6460b8be912ce113409183af0cce4acc43f52a59842259c22692a510fd4e661158340a72f0a249c3c8fb05bd4dde9bb93e1004e0b1416584d6a6ef186431e863b049a10cc10e84d68597149416553158ad6062c2ec53118a6a3b7a985c52509ad173637486ff1e66473c39583e10b9a4e5a97fc41125d71c2c39752e3863a1b0a970c44d20754b76386865a9f9f0f84373492d8bca06247e748e187e6178c1638d470bab0b1c2ea80c9125a23826a2ca41089628d2496c3f308264b749718541252923861f983e70db24a1427d92e08bab0b1c2f192850dd60fcc36c83e70da635142ea8179239e130c209841125ba018c68092e10b4a021497593f91272250c470893f121624a4496861125020c9437b854f0f362262975c8f70e6e2422971c52d06124b72699cd330e5d4b8618e82daa5bb45ac96e80cca59b1c2437346658e02199295ac1f503de27d2954c70d0cc94a5618e86bea51b04ac015528b89ba14942864d81805604dc6c04f699ed229024c6c1f5131949ee0c780c524cf009c26e52658bce11bc945524590fe219c9c04f179ad21622163c2c71e2d455683183d69e2f45549228f1724bb362c7c95245a48a0a2c25b8f172716497437887090e16499439a873716b2300460c8c17064a153c30a903ea4cb49448a68739193632a45c885510c2a0c9481f514d9826309460d8c0916c215448a6525d8536032490d872f09ba0f8421c843b08661b9c066871b0132151c2865251984e1ce465552459e2e48d691a92418e6a1cdc583523596761ce4587523196861cdc586522b804e488e00e813ca443046c1a140c98046032290cc5650055032606484dca41f10ec26e51df8822477a901c0f50399477e3858732a2ab46f435e86bb05ee14948aa51d7907621aa8dec52d060645528d4d3910b8d465e3838664a2f710ec219863aa1f30bdc87c5155856600a426e514f821e063a8a6cfe5064a185482c512f91461f4c41a83430d9e15d288fd3a509b9443e1218640a21b4a3443f510184860b7a876c5f1279d439e380865a9e2f1ba437f872b0a5a137421c843b1e2d434e80b86e6a19f00ac19d90c38ace1b9a860c6ff243541862a8926b20c215ca851c67f243542762b38155254d3f4e091812112f53c5e37f86e707c21cba5d2d1cf09e61b0a33fc6d30e410b2e29686be858f0b1c33f85e3059519fe26384c30cfe027c1fd81871fa60acc5d282f71e2d3ffe938907721e93f4e010821922d60b7a33fc5e303120b2e7ff85d8858f178c16385d90dba3f4c16584b705161cbc39583ff0d260b3c33f9044a11f1ce4639467f8cfe22143f891e1176a1ce45ce504596021ce459142cf98ea1ce45fd42cb858e0b3c165503f910221fc3405033843218fa167c4b70986178c2ec854d0dae1b747e982cea017112c81d42cf8e421cbc39582cf0d260c041598021051619fc43f88370ae610fc2868ca78a8e4ba2165c2c71fa6178c2ec92c505952e9615980c700550b2e7ee86e10dba1b5c2a685e305161c84397872b05960ffc355863d174a1ce46458bc7194e3fd46514ba5974a301c60f8c231feb0c9c37c860f24413f76586873916713f4e2f18fcf8bb21b5c9424fcd87564d027e5c3af26813f262a2846509693f1e440887e9f570c748d84f9398ee1cdc5fa4f8d88964e0c81d866919113e1e621873717b13df639b8c189edf048409189869ed307c44e84f4fa5de15ea797c1f50345362e39c873517f90b1e79791031e9e362c2f185451ed21b4c39082c705963dbc7b9c7090b5d3dbe38b82809ed348f42ea8f6926fa16ba4bbc1fb12ed3da63748721044a0b1c8804f4f81860acc012818c9e671bfc3974d8b89863cbc6c582b30042))) (q (ReplayFast.packedGroup 6 0x4c5463d86930d5e0b0c47e83dd158a0b3c48389291ad5241e9c592ff120e423c1d58947096e185433d887f0faa2cac1158c4a920f24446b543dd827e178c47e82c318f61abc34984c30b9a12dc1ee8bf717f62a944948a7487bb04fc2f188fd058631ec35784c30b9a0f744ab8d6a87bb178c5308c7b0d5e1a4c97f938b262a130c25b8a191e66473c1ee89070bb2056c2a68a7b064a0eac54a89e7128e03342a38a7718f2185454649e78a8a46c453b8a5b18e231a48b4813b13ce26a40fa81491c652a565608ac30c222a3637d915c94f712dc5468b77122229d68a18a76943312dc50c83ab14ea29ec2a28547128e033253dca770e6e31f253bc611045e19ec96087be94eb1cdc5634a198e6e2dea47ec2c3027e178c63d86af098623f46b542c3827e17341618ac51431293e19281230c2a1bec33d887f0faa22047e5854f1811289e5ae8b550c2a153c8864a258c2a3e3250cc5e30dd61c8448385b51e66211c1ee85d90dc218f431d84f1141709dc36149078e1232d41ee872e858704fc2f18a6125fe4e2c2e68907144a28645058a77148a29ec513822f0c1e2cac3eb88690f8618cc31a8669087e0b0c5274a258bc631ec3498a6125fe12dc5f68a250c2219ec43f87d510ce29d4501822f0f7e4bf42a28d4494eb1ce45588a08944b31ec3498a6125fe4e2c53a8a251482185437d83250e6e19ec53c887f1e66473c54a8880956308bc5958a22920f04fc97f938b0b9a12dc4838123163244648278ab118462d7c117860f0df60c941a287d70fa221a43a592cb0a9e19a43338c0717be16ac613504f82464bfc2f1873924a23ccc8e783dd0bb215348278b8ea233307c39c8ca297271bec19291b91f992c6609185e318f61a4c97f938b16323ccc8e783dd0bb215345c99119183a2d6c30a86fb064a45767e3867a9727048c97f8b93223318448864b9382464e2c5c9904fa09e3f325c9cb930c2a4436886867aa08b0c947c6c6fb0e952c66091938b1f1a4114308867b10fe1f5458c8ab327ce2d82822cc21183a2d6c30a8fc9a7263f2a7c6d38b0e6e404a63dc7310e561b74369927f0bb1241e2618c7b120e48c479984131ad531ee2f1938b098648d437f8f33239e1cac20983dd0d2632d463d88f71ad703342a38d4786421b0a63dc739096e240c59a80cd0c2219ec43f8867106e3e3458983212361312e320863d08e24a4a4a3c057128d2de6192834096e34d141a34b6ba2321b0a562c5e308ca2b1431d864107ea062459fc6e3206d2b1623285450a1a42ac7e442c38a8a46c4286830b010a0b0a55ccb9114aa2b6a4bec12112f92a1619080cc94c30fd40c493f68f7f184497e843f0a1a1aec36180850d260c2c33d87bf0585297e04b93f894bb4cb49e64a37864245fa510c66d2705287e15d8966942707d4503c1ef134d13ae2a286ba827f173425b938b25fe2a149fd813f09d6281c52f8a5d144228e452d8a13045e185459587d710d221ec319867b0cce1a4c5308a058dfe1caa275c5cd27f604fc97f84b7140a287c5628c4b16f231ec5fd822f010e2cac3eb87c3104a0b0c8ae84ea943f4bfc25b8a1f17ee2a945f18b53045e021c1928ab90fae0d041d483af108e2ff250fd2ff096e1cdc50f8a370e722afc117808715721f5c5ba8b2b864a0eac1a04ab98c22209443d8b7109d5295619283ab045e0d0251bc61115722dac59f8c4c943f1ce46384a05a7f6411409fc5cd150a4bfc9c5813f1a8e281452a8a0b14f6289c53b8a45089a08bc307832507564adc31a4a05950a4bfc25b8d6b140a29045238a03146e184437f822f0e5632cc349936e940b12dc97f8a851ad61ce450f8611140a2cac226812118be25d41178cb310c621e433d86930e561bc437f870914522994192854f1125287e5428a6c940b18445028a1f14ae2cfe117832507561bfc59f83409ad71cdc5208a03146e502c50e4d47950a2fb6507873914292a162f283f51a8e428c6b5413fa716173425b8a85027e45dc5f68ab1183e308c226822f010e183c9e5c4ed26ea18d28bbc4b725fe048c39c8ca318b6113456c808709da208c5c787d51f992a562a68a94827f1734542812325fe12dc58c813f165645dc3088bef16a22a8c37f8325045e1cac1a2869327274e4c3eb4b2b896e2cac8bbc44d18be20e42bd4c5f8c22209443d84e916e345dc33d4b2b8e72184425b8abb045e4e9437490fb0dfe135c395843908761a4c373867b064621fc58fc7d506892a561ee85d8827f12dc2e692ff150a2c649c5813f1842307437f86150e561a4c33d887f110a1f543ce8b2a827f12dc9c592ff0b9a2a140918b19163e2a54043819720264f2c87d8f3309ae104c0148023004e00740668251015204fc6d98db7056e2b761908db8952b2b7c56e8a950dfe185459f4b1f98be318458f86ff167f506c3eb4b2b82462c7c54a8087034e2cac6108b5b26822cf61d48846965707d47e68b8a952b2a547e68aac963f2dc47e68bea96334e2c9ec4a85a71612dca0b8b1f150a2cf459f844d010e183c276882310ce20dc31886670cd22d0c58c85ab20762caaa0bd38b096e505ca0e8611283e1134a10808709da208443c867b0d261cc439586bb0d7a104c37f852501ee2424066542195021ce4541541f95fe1ce458e541d96121ce459a541b90f6506639586930cf5505e39b8aff1612) (q (ReplayFast.packedGroup 6 0x8a415180cca5634a9495b92b0a817121475f53ff89b24fe6295852d14094fde1238362a7e70fd487953e7a6c20fa29ecc52f0c014f2e2ad92cca75b0fd49b0802b27270614561538d87ea32b40c283f502b249ea9b7c0c50c014d8619c833b00554d3e1fa905307d6030c6b09315841a073295bc3b907560edc4dd52b1a5622d82879c1cb21e6073a958c3ad13ad4a961d783bb077226ba945d28b0a154a4e94989b7076e2d6294acb910756306a949c3ab075a273a93fc6f50dee2df293dc33308221c2c63d83a6a4631804297872ca443032c30051df8666477c208870b07ce3814373517f88da45de21984d6a2bb1bac19c861f0dcd43ee2f490a387ea493a32ec70f04ce186432e50358a9a1b3c9108588967f18ec59f8640a0670ebc1dc8b589f931bac9d74d8182f2171a382c70506660fd41f383e9119a06149c64cad866610441f44ac585162ae6199841107cd2a5685584b494f710ec31d48439096210c8214a758866136a09fc843109503260648a75027e4942212c31904fd04fe21280c9827e2a5406486ed0bce4ebc87d84dd0052009c00e84391b0110962128a75827e1bb42ae85e10bb21bfc53d47bf82923732212c4250f7e136490d86df027e1bb453a85e907ea1c8253bcab9183529d626d84d9004e14b429280c9031e4a5421c801d004e00a453a8ac2944f185465647bfa46a109409f87bf0dba157c90d84dc8f7f1094513813f0dda179c3909285158a3fc425b92ff184618441e68fc90f7e1ce45b0900d064a08bc53b88850d26212c3958fe50e1230223dfcc1b15b62e4411787be9fe3326c39c8c129f93109409f86ed275e179c292900509ba1624797c027003a04da513ca27246931ee46683e695870fb481a83e8944f109409f8ac3144e13649ef85e907ea428a62fc3331cfd2b0e2128a2709b22b0c2128a2709b6009c0cb84d9031e10e400e8029027e032c06482ad24361b7c1f68a758e3e3602513c13f0bce289c30886ed27164bfc94287370e6a305c5558b590cce08bc19283af26c1289e2128a2694b71b8c1f34a27958a3512442c7d510ce0d1452d86348f333fc438a4425944e4fec53a8a27027e15742f085d902f234c425b846d0b124de408d8425161e286c5a0861516763cbc3cc887b18bd109609f8a75144e34c425b8885084a2c7e39c8a72910b1784236855d0b12046c9bc85d90dda309430a8c7b14f64bfc34986db16c219ec94f832510fe08ac58f44258bc211b42ae8589023617640bc84b70e724de469d8fc910fe22143ea879d068e10940d14fc99952185462fcc5f0cf534ee115864098bf1a4c63d4ba58c3e08e431e4a75944e04fc2f0855d096e29d4236858902364de439b92350e6a4bfc60b8c7b16b218543498fc894f749fc3974a75a7f6289e09f8a2714f648d45d28c5f0bc234ec4a18a75156534ee2f0873912da2b6c53ac4c3096e31ec34986af14e9317e09f8d3114f64ec409f855d0bc234c498a8ba50c22289c53d9235096e40cc5f78c1b1566021c11793cb087e34ec2c4820913ae04dc0f88c5ea06704fc2ae85e11a624c545d28611144e29ec91a84b70e722b6c62e822f010e4f2c21f8d3b0b1208244fd813703de317e1ec8dee974b29ec611470d8e1a1b9a5b8cb7125f929ee51392350e6e351439a938b25fe2aac60b8a7b16b12a3639a8b0694b710fc08d8588881f0ccc20783e6944f04fc2f085d58dda4a121ecc5e10aba0b3e02a82c780a2162209fca27059e175452d82c7027e1ba487d84dd087210ec0648a8d0dfe3ccc35786e707b22e940664a8da1f640ca2eaca5b058e1ba42ea928494b704fc26c90c1058d286662f82ac858f289c09f8a5b14322ff45628a2725fe2d4c192938b17f218541d7813f17ee199c8ae82c71519457637b8bf309b2486c3848bf10aa64fca50cca2722991efe50c87bea29b1cdc88cc73918ed443619983ee9ad70c7416f4a5b94b6289e09f80c9144e1ba437f8f332182104c26e8d6b09b13bfe1928efe944f289c928508f8aa24202827d04f270142062259383209f4d3c4355013889a241a7c6c5511563153c6424a27827e2b1409f80c91562289c37486ff1e66430420984dd1ad7033421c843b0dce0f645d2c3211749289e09f92ff144e1c2490d84dd004e10e44ab4c23994a293e39c8c20944f48d409f8ab1058e4bfc9c580c9096e308c26e903308661a4c3578f8d1ad6184433d8883109e413c5138a6514e63f945354a278246404c5138a4f1849413e9ec93de9ad735146b58cad0df62e527c6c0cd0a8e3e32819c4dd086600a406487310e56104c36f86d3055a03349d7854724f61afc1f680e90e3e14327c6c5eb21010b1e09f80c907e6175416390a322d535ae6a28ca50e7245326a2c7350e6e305263cc44d20c1287e412887b1966287c2764c69824215d262fc61f2065312e2a8844b0ae5308e2a0892c8bab17ac2ea4bed80aa11ea5bbc44d25612d762268c5f107215ca163c5d5058e4db258cc5451c952b168bd90fb09b92b0e18e82ca95831c0c3734ab1827e2a5687d84d8951b1cdc5528bf717f22d4c53dc22f0cce0c941d78ec094b72c9c39b8b0094334d1459549e78e6e1cd4555495782ae16924a3c28b12cd244643b8810920f048c9d692fc91fb048416145cd8e064ffa1eec63105874a94435413f8b9a04fc26384c30bc6) (ReplayFast.packedGroup 6 0x4cf2951c22f26c549f6181906aa44719f4308861518391e163e987848bb717f426185da8e9b154c2f8874d2215485e29693a309b947a69359127a72219ea2b6c0290ad9445619283ad266143ee33492caa14712e42745061845e2de2828cbeb17b650f460f4b3f82420eb459f4f4f97ee3d3c606499783f6265a7e4cbeb0a6a2f6a255c86b102a12aa7a7c5e1026635860c493f2928f0f2442349278972113412a9061107205e443d894707d91c161fa81890bca1c1449392990bba2b0c2fe833b09ae488c8794b3f845e3d3a421c5531085253e56183ed004a253a010c3f5065a20940c485e519da2b0c1f68413003600840148d6108fa17f439481cd25d21b0407784b4908717c4421910a950b417c4314a258d8609e425a494f805215b4112492780360094a1b482587ea249c412832d249e50a40da93f6927f4e9439b8be8924f249c49f90fb17ea3f2437f86eb0b462dd41fa924f0bca28949518c75189231b425c8953289a2c8c1d58325108e16c44a78179030a055c542853123d1289649390fb1f92254ca268b23064a31b46248c7507ea16aca208c67222a06142a986fd08d6289249fc84707522cfc85186eb0b46249c7e4893f13c22c74629946316dd282e192895f8aa2414249fc93f167e211c37585a3129e05e487d85b10752428c493895f28722ce44fc8b8f224e0c94090932c92bf2e0c59789ef18720c94090844727f9253e7e490fb07ea5084a14863d06764bdc12482770d861af495f85290a9603d40e3493fa146249c7e483f50b56211ca238a0b284205e43008f33127e005c4a7895f286a25a288ac029256d3b1e1fa93ee967f0fd4196927c925f04847a74927924e1bac49788250b461bfc39c8fc921f60fd45808be312522fec5a990a3064a2fcc42384b907523b1c5e992a30a6a44545f88b3f02f206140ab91e9a42e18f48f4863aa42f4eb4a1385a5087e17bc27492730b892cfea108b3f0c7a47a621f822b09d2485c1a051158972154c37e8fe5144a213421f91e89d8f249c39c90fb17f63f245f1892f21462fcc25c93fb104a1bac2d18b5312520fd42d5944728822fc44e492d70be205243008ec6924f24bc41288470752428c37585a30e723f244939115161a2d7c60883252662275288ac3a90e72518488a9465287a2d3ca3189c4a8cb271c5a89463864a4cc2a1cd435097250e4a13546196ae2c144e6942b064a4c5609093fca22b2bf4a1e8afea1db1be42a79350924f24bc412884721461bac2d187390b56282c3718927161a27545af8c0721da3042505c63b0c7a12b45054927925e20941fa94470b56428c39c8fc9285205e43008f33127e005c493493f88262a142a480cc925f1ce439a8fc921f624bc5fe86ff12525132497c92f262a1ce439a8fc91a0249447f893a5287a44545f0492f87ea43ec7e4832d262a50a40bc944f0e721bfca26893f124f24bca1a8926a62b0fd419681892851073695f9253039935862f285db1ac234e498a544d87ea0cb4a148185222a5132a1ad435109a21ec25c9061087e18ec30693ad0cf60ddca2fc6930bde2812a2ec11302b5516e2b292cc827f04fc7f254598aca10f288ac3f5065a513c9d694410c76445431e54578a56136293ec3c924f944560c29114a8ab159437354538a4a1362a28d05f0b85513e097824f06c5513637591cf036a4a8c1b186e70c3a4002a25c7190e0616c2a1bc13d286d1c160c485e507ea1c12a24c5ef07fe3cca821d437009e073a5b5c5530be2410a542c6bb0d862dac3568a84a88b17948e74a5d82422972a0fc22b087e1902382c6e50ad62b0c00d941e8b470fd4199841124f62ae497f906b0e0a38142d192cca24f16ac8938c40904b2094851c5e5214550c629584d6904b209491a54198bde50629bcc6930e55209641290339fe234ee39a8737181520967e48825206650c469d873921f60fd46c593a524a234045b08551288212e4192817926f250e621f9060a6f34de451286fb184934eea188b91064a25b487d83f5252a51040bc81852872212c3ea8341045634ec31e861f08d55106a148b3f06720cec2355033a4a250c47e494450aa21cdc39a83f516b240cc5f483250dee12e4a2054478d5a150c35d54458e6e1cd487d8bf4a883289421f9444944b2cfc31d81790c1a41647f74825a46a3f24a208a250e6a3fc4a2385510e721cd492884b9104a2f82a23c73527492896a208fc9286243eca238b9118ba310ca0d8c9b19560c94223825518ba12e4419905f0b8217bc9c58a251951511e39b8c0b0e6e2fa45ac8325075e1cdc92884b9288a111c5ec544587ea0954830883d02f21f6ca108341288708ac31e5441a1f6362c87d8f92a87f228c38a543d8aa250f2412c4470a6a2092a1ec4470a6a12e4412c57309d2209441c543b8aa2170aa1ccc5d2836326c7f78caaa86f072c0e780e7014950d62a88feea867006c0148476a8630fd4375942fa4f62ae4385841106664bfc9d986ad1c0a18042d186e6a85b0124141542b97ae111c5f35429a84240dc31e5427849219029d6c61f0c3a4eb2729c5fb1ca5509658383b315dd508e232863a8f5f1ebc20254218dc6187c561541f827a4fcaa0dcc9b0aa231da4d6c57918ed25764ae8b1b13be0edc5f0499da56226744d083b31359505e8199294a56f00942b6915c85474d841f342298042))))) (q (q (q (ReplayFast.packedGroup 6 0x32ca114c229104a3514114874d904a00846114229927223bc50f88ef0e9a25b449c82291ca600841fa92510e6e48d43088c0b045e1544562927b0b3e4bfa562cb59282e1bdc77f4a1f8e6e2aaa4d6d1050a6d25b647780211f2524e61148e5311de1c240108c771936506c49c8021195618441fa896d16761cb439786930d5e17bc82981790b86212c42687d510f629dc562867c92db1bbc67681790e5a4ebc34991e9127d24e64778021195618441148e53283625b42088b9112722cec53b83250fa21d2c37d8b0d195124e647780211956184463b82291ca6326c56d83f50dde4ebc49f84b9089a24e40bc926b109621344338a1e92730cb4a0d8cab07da40dc14583630d02046c43f8837135923be39a88ef045224e439c8b390aa200847298709104a0fd4613872d0e5e420c35786930bde414c0bc85c315b2213436c887b07ce0a2c9114b398042394c7f848ef804208a4729893911de3fc439c8411161e2d8488a89d6961b1aac9c586bd23ee1aea477c73511dd2b663088c13275e1cb45f7869323d12b3639c8ab291df0cb43778e5300420fd44774abba48a4c5a52fc6930cf908a6010874d045249447c992350c22297ca0b8abb0e6e49fc5558c0116b208bc2a78efe957732342a789f494bf0fd46568189124d27d65c8944d14ed08a63a680211272340492887350e7248d43088c090a9e08a4609892716c20c949fd93ad109612e488593a502f227d2114c54f07ea06241148cad17de2d8422683250dfa4d424fad3af0db24e4c2f583f507da0fa4561801b14be4ba435685410d75274635584ea929f0c842a486c0927300846c5492788221c2c2edd23125fd08a69d786d9031217942ed83f5272640dc1f68ac3119a006c1138a5f04511d3601083f50dde0cb43a6893924a24ebc49f8f93129e1cdc4938c9a929f50e460c49398e9a0cb4377802107ea362c39a88ef8e724ebc6098c27124e2fba3a6c3f50bca1bbc3904705a8a21f422d1c6fd064a22621a1c4b92759073619283ad14b900860e685a911de00844128c15039a394c64a86e90b462e2c6388551128e2cd41d58325265e27d20e6c8ef004220941fa933118b21ba42d18b8b190e07342f48947166a1c1464a906707fe154c1928825182a0eac37e8ca313ea05241bd87df0fa621241a194671fdd1c1647786e9104a168c0108b8b128e2cd41928c15075607342f48c870dfa0fd499881890aba17749a789f522724fca0e6c8ef004220946438c150dd2168c5c58c71128e2cd41d5832514ba27d2010c82511de0fd439c93310e9a209447786e90b461ce45ad802116120c941fa933117d6307c37f8c03039a303425c93ad0c1a185460e86ab0cb5073639c88ef104a1bfc60187050b5a2f6c1fa93311f9217a437485a316b624e40c4855d1a62177496585fd269e135c4e893f70dc6104c39490e7003a052460e81cd28151c16412873911de008458486e90b462d6c5fb8705181a44544e847058e0a00861fa88ef104a1ce499880210e9b394c2d485ab181a41445fb402191de209439c89d10dd2168c5ad8c030dfa0524010856f286e3d3c0bc874c8043209447786e90b461ce45ad89d11806052437e83f5065a4cc437f8bf70a9e16c40108c0d129e17c40bc906891df2cfc729894728de2c3437488250b4616a44778ad918322ce463a48ef8b5218446418abb16ba2a0c56688ef157e2a4c2a883ab064a2654090937f26a12d762d48abb19062d7411785ab28c2518c43687db189e50d2a31ccb328d55186a308b8296bb16a455d8b2f16ba2c8a55dcabb28d2312458e85ab045e1f5ca3a886925f9320e5558be9160e2fd4605822f189f11346598c8310d52cfe59f8c4ea8c32cbca31822f1656316e9a292fc989f251ca378b0d0dd2168c6278ad9183231d4a368b3998b62ce45c78c99089a08bc59587d9190720ec12a4c4fa8de2c34a388c4f159a51cc55d4c4f961a251c37485a30c2251c4a30946f189e51cc6418b82a8e751c44a38b0d0dd2168c308946116bb15445ae4c83990651cc5974c4f989e2dbca398b1ca8eb1134a3a5473845e51caa3ac44b185151ce19286110a9e1bf436887db28e951968eb92fca4e749cc27453ad8dfa2f9e2a993ac961b2c3459fc5e907ea473a3a8c75110c52c364a3947128e61ce437485a3167e2d7c4ea8b0d222a304259fd47328de51c44a386e90b462cfc2a88739108e0ea45f38b5d89722d725f3d46515fd2cfe39c8be716ae2aa44e68b05089a2cfaa39d46f0e721ba45fd8be3154a168c5a98947160208bc192947117e651cca3acb3d068151ce25c87d70fa221a482f92fd1fca11245f885ab17a551c64a387058e0a51be1fa9330a2730ffc08d8149227151b660c8ad9167208bc37485a3171e2cac3ec883b18b6394c64592e118e947a625c91e8a8d74bf42248c2ea8d32c745f48a5516dd50d6a1a8b2298f70ccc63d8d2ea7270fd40129392a8cf046c0bc93f2a8c7314c2248c38a37308bc19285530dfa46e459550679e66419c300546198da2c8c6338b75286a154ca26c6fd28830c948dc54399816249c5f454378bd204cc9f95435957e2fd452a8b74a85309a4141542182420d0a9fdc3250dfa220240ac81510d54fde96b815b004a0cec56153ada0b23f92998c5eb239d4cb621f8634a62f184433e52cba62e2b0a95bcb2b268a) (ReplayFast.packedGroup 6 0x3b62749c1dd1d253a2e1b68e8a9de7057ca554d01813e3bca60ec5e5183910c6680843097d7179c5f5544f87f2513a8dec687237907261f981c88073035401c4c878bca321aa06c3f1281952b608381589e33017478c50af80b642ba923c1d7248d3bb61738771215a3bb2862c651218a0492a55c1d527ed52a6251803500d9490e0b28eef093a408c44880110006490aa53c053207204e2a52c1ef20d9528e37f872b06123ccaa50c04500f5527e1fb823f06b9527614582d8a9372c3484154998c762e942355497824643faa4ac3f70e41524e07a90f0a92341fca47d04b21fd475635691d4a91b130c2eb506d8aa2047c2ba906d20fd522e17e916ea9130e8413683a6a90f44e48615485a90a2c141d78b56a90b0ee41d98aeca9071b7436f8118a90311c4a13547f81ca0292a3ec61d08c218eaa12d417284951ee320863d0c3a11da53bca7725634ac44ce547988e6509aa3bc6e30db60e82a39c6590dcd518e065830728c551c638786609f0f11cc7c3534f8bd24d3c015546d8c3e08ec31e546b87f617ac927546980a604f2a33c21d0055519698282b30186032c18194638a961b02a30c61f0c795156015818527cd51463889454a89b2c8c12a8b2ea003093c80042bf85260afa71bc16f1a9a38dc68d538fa71e19f2455c7db11561c52a20c4610abe1622a1cd1392709321e0c38c86a70b158c9c25437a2f6135aa1ac2f705fa1a32a17c2f70555506614983d29cef00ec73b540d865a0d7aa05c4330055500e26d861d086618fa9fbc0fd029d4fce18082b296872d0c54353ad887213529c9c063022648640ad539182b20e8a9c6c55126a140061fc90009a83163c6a0537b8c364a74348821925e14de61959384843b17942b58187043a362ea1885dc843b17946c585d909ae061c10e4ab186862ac46375373859613629a7c12b030a4fca800d001248a04a41af534b806201b2998c3a302261b9a5a1cafb05262d0a997c49b094e36122cec5990b3a086a861c71121854cb631e86e306b94bc634886a905554a5631e86e30c3a187c1b1927f825200aa93dc1b70e414916197833100553e1e1fc84611f0d44e619a9138a2b7013c8ad5223870a1b9a8f4c5a10b361b9a8efc5631b154666294854aa2730cdc015510b8a4e152a828d0510d8541a669f858f1b49414e757858f1f4141462a585290d793f2602e940c9f0f04cc7c34f93830e17727c3d37306c60cbc0154f4f82660d9279ec7110ace0cdc3734f3b813e4d2a3b6c05f0ed9042e085810d0dcd3bfe38086609de717ac2854ed7832a071a6c5c5e50bad34c619383251695328e10a8ef2990f15ac2ec4c83812a0b6a62dd40306813166308937a933b1c4c4ce83bd076a2b925ffc28b17fd30760c485dc97ff12dc3404b8b8c1e1c9a53bd2b114ed2ce6308867a95e30a1c980828094ef267458783b115e1287e19292a293eb24e41ae496d8aa2153c5ff4825889a209249fd46504a9249e2a8928f0b85249611588ee904b112c615474d88261abc39647278dfa510452a43438aa2154c635422980ae2492010c229104a0d0c0108d45194910b69c88fee86871cd43a68229804208a4928433998b60d02114c3390e6e25b421682290c220d0c39383330db20c8c010941715564ebc117893f0682249c3eb886926f6169c7c3442d867208a41a187270666394c93f896d085a287a19cc34300422ce464d8727065a2cec56d822f045217a4199833b06721b7c36c86e5104a4a5453b89f50fae4ebc4348c5d15b20f2c97e84b91e7a10fc1638250967300841a18727065a2cec56d8333172208a47298c8d0dfa10b21a1c3430042494256cd45712ad0d0e39a83428b8b19ec9c885c4868708a41a1872706661b64191802112da4ac460e83410fae21a497e85a70e722f849d78ac588924e921a1c2290c221c9c19986d9064600844b6873918122acc5b093af0dfa4e9421683431fe110b639386e50bd20c8c308822f110a21fc199832d06760ce40108825079a06242ee84b702b619ec95885e90c22065c1a087d70fa221a43a5933d25fa10b421f8589026216dc1e5825109263b5c74c92f10f1e431c96c8f3a92db1c9c1968b8a8e4f008492882290e4e25b459c85e90dda00841fa861119061cdc5558c0b275e08bc49f84b9124e156c3848ad92596505c62c49278e6e302c4938c010aa62b12641c61104521c9c4b68b390bd21bb401083f515b608bc64d93af18ba12e44fa855b0e122b64965929518b305e462c49f59936184464689270aa627d25f5c463233125b61148021246a17a459c939300420fd40998363086225b259fc45d0b112ce639a8b388f4f20c43d34ad98dda2b6259cc229167e16ec37683f5285e08a45f5855b167e17a4376802116720fd491a92b124a21ce43088709275e2acc96593a5045e05e425c8c59983e212c43f94190b89313e2f79378983f219c3ea83470682046c366932d0b112fae59f85bb124e008459c8b3f17d6494260ec22f15992fae5c582290dda00843088739275e30245b093a5064a0d0a5c5c02124692d7660983ab17112cfe11480211fe21c9e0c483f507d21bb42ae8d310e4e4b2a59cc22900420fd409983630bd24e4c680896c95b30fd493d938d0ab6167c8ef496d848a08dc37789391fd616248a484590e1216da49cc237048a00aa477c44d0586)) (q (ReplayFast.packedGroup 6 0x5366383862129b154ae2b185deaa5300a4013833caa4f154c25c93fb10fe19ea45cc5e708da22e494f5525804e15a40c6925ea7cf00ac0c593e683930a841f981c92a470b74a90c0e90145547e30f823b253d54761fb823f05ad46ce2fd91b2aa371cd460055198e6a2d62a8bc44d2701544665e951119ed545616490aaaa2727ec39c89d6aa1b54345935511893a33caa87c3af07722d52a86c44d1641542ea828c8caa13174c300550784220972a82c73918114dd627793750c6d540e3668340aa031cdc4e554ffa9a627daa7ed14511b953ee6178123149553e68a28070a9ef13fc8b254a981ba52a2a7ac219123953ce2718ef8a9e303242eb54ef8bfe486aa76c12314e553ae39c8ca8a9d32e44a73c73916c1539635786bca353522c35d4ff38a921b0a3d7c2f106e61ebc12f46cb8b8a12e47f986cb2351171625c85c487af0a4c1eb54e38d4a538635d94c90d79537e9fc9436a9bb025416f54db8dda0fec91644398872173c26e43a38dda0e8c9988e7f02b14d76349935ca9b31ac432d51d38036474aa6bc04b0151535639b89cea9a71634a4d54d1848618f2a43d4870055522e297948aa99f0f2c14052498a5e14ac92454cd8ac64eb285cc41d05ce42e2186c30d2251532e37685e10e41532650291f720d5531e38f82daa8ff010ca3f54c5809a4afa3a8c5510c22113431884b90ea1415e81d854f20ad53062a9933687d70a841f583e70dc6045448086909faf3f5ca60819d1d9d530e2f48588a4270f0c9094fdf8606524a7ebc19f29813f5637786e69eef192c89f4ee9810201fc7744d5f8a42357a7bac0d100dd3db622486308b2b1b3c2ca4ed19da23dd47ea86511fbd3b467688f6d0c8e3dda768c64b0c923f5a6f2cde5033a06646fb4de59bca067c7684e439b82393c0cd8e42a98337d40cc8de2a97f00cc0364089805e02220a7c105029d52ee30d94baa97b042c09b54bba86a463aa5cc225055552de29585d3276952ce2dd8e798a564ed2739ce790b1e39ca842c22520810c36842830ca95f192c48753eb885e146424553e3805e01b28bbc52522ed4f5600c93d49d0f0ca41ea416d82da079c0b78e871c6d4f76040807f1bc11ee610982b70f714f560138478a58f00a4013833d22914a660af81671b75421e04082e3056e421a936c8070ecd262e537898b03f6290a8e6c10f02b145b6022813ca27f49a4245913d801a431600988b0930743140fd81f5130543164e581f114753c2621994309e0f148c3504effa77209fa751c4cb24bd2ba67518b5107722ba2751c3b3075e2bfa742c123268139ee2f08cb49c730c1c1b84aa395462af271ac5110a7138ce02a82509ac30fc41b14d1382664b52551c737154533fe37085d90bba10eca1849658e121cac2fd89518a561352353c5e70a190b2e16586a70d15248e308886910f652cc319491d80aa502a485c5fb23bd242632886491f5d23de1728cfe854f0a9c14d802091eb016489f48f381c60c3c29c88310f9d239e07880612319237e17f80cc91bb14642178488919f03fc0e98180918f0abc15582270d15230e0f191cc917f12cc078910a917b03ac29284f50146007426a48bb9e123c1c2c78e848863186c346437f8d4a1af21bdc6a50d19031e2f088e6802f005c06388bd06f623cc4b2857712110dee00b80c7117a0ea41da88471211031e1d480c7117e0dec1d6884711b90dee423891c818f16349f183bb076e15dc4a14017a7ba242c218801711ee163200bc8bb0292344c1bb85ef0e5e0ffc2c685f10dfa015c192837b0fbe1f4c41a93cd27aa0d9c00b85ad12a24d0468983770bde1cbc06088df018e23d4106837e818f031c8d348bb9a260ddc2f7872f06ce015c46380170b5a16342f888cf018e0304031820d1186105c1bf88bb124607d4727858f1c65247e1ff93289227036c037490b8b1a244c47b8d4b0452242c89e891f086216b49f589289a971ce42c648f78e7223da00bc01f002e16b409e4d2da096068a689c58d12061ce42c949698dbe1b740c4929907ea49b22c9c6ff1285155e07e85570b25095e12b865492cb0eec1de88f692c717946b0495983120fd41f449538a42084486248bf875e0eec45f494b8d0e135a49ad2850041245e233863a92071cd42c648d38ac617ec2d248b782c2057c6ac485b864e1d2a2c6c43100ca018c00f80170b1a24d442d85ad11a6254c45b83c9120604f40908e34916f216c03280630b1a234c2bb8917116e3a7a42dc9350aee216c48b49358b1a030403280611296015c49a88d302d2059c1068d4a926b1634032806300c234b4751849f1d4916362c68577122d16362c6836d00ae252c42dc5ab12b20524469458d91a615dc48b858d12060f2442d88b7876224d242dc0631d663ac4325935912c9163619f885b0b1a015c2d6894a8b1b240c00f801712a604f4090858c90b70ea41d692c7122d16361bb85ef116e0304032806300c238ec6898e39093e192c28f89650e023bfc33094af12c618343108e7b0d2624d4106885b12d2256471983c70b1a07640fb891722da4fec175887f262d52d62c79242a9674c5c115828b05ad52c6352929ca8e3028c16f470f80ca018c38794710dc60e9a93ac3f324e93bfe30c80651dfd52be032865ea95749dc1508a5a92ab0c0c11293c08f6708443d989549ddf144c7774ed985d2) (q (ReplayFast.packedGroup 6 0x10bc05e848b10261d740568cbf05c649648958db7005a00cc10f8fe71b66196432b826d1b7605a46d6953327263f3a843c0ad01ee457c29485251b82372c6e1864704e633f477ec26b2aca36ca5adc2e705ea36e46e580f70a52457a572c26b1b6519be2898033094e55843ae88310eb621dc3a98817213e03745728dcb0c8e4b6429c866f0eae10a4276882110f21a6434f82ef12cd2b962898033094e55843ae883101ba14bc8bc8dc6951336fc21495528fc309cc76c8db882a30c446de81511b96059e3238dc882a3144c0a88db52b3a144c0b391931b62018421187e1105e40646e38dc90c0a094e24d955c82cf464c6d880ef1b72108c3f0882f1b92126c304955c82a355a410891931b6203840b381d500c209743d890230fc2054412984230b1e0bcc6dc8dc71b9603bc80c431186223714241c05f232636c40ea81670a2603842418db506d6106c3f08a890f0242d43fd87e50f4655ec1df81fd080e01fc05f82e72b39101e0d287950fce49c42034a89a32636c40ea805f02a205342c780091b8e02fc17382f51b72372c07791948fc3464c6d880e102ce07543d286090405120e1b5821105e209643d890e920464324004814c86230dac8c98db10836075425983111b6a084417882590f621fe4205431186d6464c6d8841b07fe08ac0a183a904e636e418884830dc6088ca3b836115122b9415b822f1b6e2d6c17f8d1d05590c4606f82e706d6106c115816703aa0ad416c831105161f243e287cb216a1f843f987a5214a0efc2028efd03f9120e6e4836b0836059ca21848316b62d3c33688b307821f8c3e5448381be0dac20d81d504ce120c6db8dd5079a49343fc87cb1165120e02f82b7210e2a842418aaeab3b09cc6dc4911922219caacdc64b1b8109861e78182801f078402d8373120a432487090e9001e0982482c00900162412accc2e105f20bec6da8dbd042a0dcc9d5c2610efe4eaaacbc1d503ae56566d683951b7955661719558a12b425403754bf81ee3714ac98dc101e636c40778cfd02ca0754040805901ee3714067849d2486163ca5f8dc70ea64394430957b05de56446de55938a263702ac8c7291b95563e0b2958d82ae36b214ac2e3056e469c14a55638b16163cab1553983c6077ca9c558b9b62464c67e5589a13e1de4ac48367072a0e1c6d68dbb02d20542ac4cfe71b82190ca9f848ea26f145489b55879b7609b46d955858cee0aca8c4c0612311560e1b383cd082236f420d8406ab030f34abfc197031955f60eb82e710c1451624f848b228a44aaabdc08105da4322abcd08b1b6d45d617282eb1b7245d46db55778a4255d6aa483091b954b7e8a492deaae7019465f912900d636cc0168217006a00ac8a48dbeaae336ec1c58dacaadf43240ec81d503a6371c6d68daf2adb043c88e556b89363722a9cd5391b5955a63258dc8aacf03b47628cfd2ab600ccab0556580664962ab1c15b1b59552628f95491b8d558606e806eaabf0b9c6de48c19182122aaaec0e30a79556e24e849519fa403c6df5559856e0c3aaa9c6471b7e54b424b92d911832444337481b885e22bc40d90c725b2125c24f8dbf200e33f2129c8c119fa108c6dc82531b5e01fc458821104f236ca129c0ef05f6501c6db806104a603349698367216224f435b865ea80f0204a0348c180ba05c44609553010201fc1b395579b6e4b4c6d748c190c222c43a980051181555604080831b6e370c29292e8aaa7097c85890a1000236aaaa3c04701e2551caa8c49300f5551e17985210ca2551c3288521218e43a4245954f80260492aa6c0e305e612746af554b9b7e45de2789176aa93144c4738dc4aa8b13c46df4ed99b9221d6aa28ed905d2191c28988752a8f222434f48758c8e126c43a87370ce5551632382e90a26550e3e288170d3d55066dc82e90a26038c24e8dc92a824566408875b22b24b62aa0c64710ae1a7aa9fc49f1b9154f60ab810f02ba36bc0ef953b8b3e371aa9cd23f1b5d54de0928dc0aa6b19442148521092154ce1ca8fe729b2440aa98c3fb012a07423b7c0cd23aa1dbc90d551d86421b0c078828898f71c2c20883f10e5a1a9463d54e386ba41ec0288138934b2694a7183bb076e2fbaa71caff077a2c82a6ac73529a950d618e951ca1c735146114acd959a2b6a7ebc73915b538fe7eb8e3e9d2f0dc41444dd381b2438a6e7cdcf05760adc6e94dcf9b9e0ae474b54298aa63912477c22f11dd26964f189a50772271a9abc029044618f423e533f88524b6271ac4e11c69337666e86490c9633d266eccdd0c8e335299dcbdb0e6e3112882d1050a714a3e0088488a0cb03ac280910a9c6f154494785c09a5704540c64d1781e252820b7d4350d521af20b6c17b20c9058e0b78e3702da345c0b18d2aa24f127424a8d9c89ef13dc2e48e7886ef1a94a718a050bde0dda769c61526753b2e0fa907e8e1b156c3864e5987520a1a728d3e12851391625c91270b81390e15d82b91cb11ff636f86e30cb519d601786751eea1ff43ae4e3d810e13ba0fcc49f03f1357699f8e3c9a1337bc765819d1c89341e28c93569a0b394415f47019da6390a330cd070cc2341415b8d088cc30ae415d8d5c8c331864380866127c209b438c552f87e60b6aa96cdb30c5e36fa8bec19b03fd35be2c3847a9ab7227c8be8e809a0f341c6ad82bd1add) (ReplayFast.packedGroup 6 0x372c0398dc50a261dc43fd84050832106c6dc8db104d609ccaad8db319fa00cc47a440583ba054401291a3080a36dc1e68685228101ce0878daf05de0d9c1ca8dbd071636ec6e087411b96017c0ee815500fe054400f94930a5236c4066841b01e233f40b889d31396121c24280728e83017c0ee807f02a2007c01285210ee202fc3fd90ad10aa1adc6e28741019a3b1407b8db11b723aa420d924d056a468c1e682ab1b6d1d066e2852103ba054429285271b86371c2de840b0e7217d235bc5210fc233f424e81670e850bbe6e08cbf0226044401282690cae372c321810f1b5e054417788cd19fa206c3a081df1b8e14ac2938dc31b8a1adcaa0481b8a4203ec01295531b8a14942938dc31b8e372421785bd093e122c40d880b1b6e1e3440c8e8115bb12fc4aac3cd2b091d0665f8657119a33f46e585210c8601fc3a048cd9b96148402f807f2326569413a8db11b7236ec0e9842301be1dc485690da85df32fc0898111004a09a432b8dcb003e03341778cfd0fc203c46e242ef803e03340678cbf0226044401282690cae372c2908643021e36bc03f815105de1d06a9f874285df007c06681d31b623b14162d16f2a81054617082c505de372c012874102a21a8c13447e3a53209d467e47619b8a3b140788db119fa059424f912a82a30cdc1b382ef1b9637041628741017202b407d8cbf0ec236e417182e71b6e36f43428395072e0e1c86186e71b5a36ec08b8daf0fc633f48c9826f1b62372494c81508fc705a40a690230eb254fc895476184d609cc6d98cfd1b9246048438dc485df37043a080bd015a0b84012869305ea0ba46de8db905de370c21786b7072a0e1c6d68dbb04e633f46e481690c8e451235bcdc104d209ac32195a51b6633f4ab28dc885df0b143a082e1004a0bbca6c826885df0b141778db70d120ba46dc82f51b7a1d040568cbf06ce0cdc1ca8397070e1b9c6d68dbb022e36bc13582731b6633f4019816922750f7e019876102990b163a082e1003e1adc6e582ef05d236dc6dc88cd058a36cc18d82731b92033467e908707be37123c9c95502a51ade3a082e101f600943c985290a5e14b46e28dc11b8e370c35b826906ce55ac3f18dad0b1e230c4aad02511b91f8e012874105c21adc1348cbf021e044c1cd83951b7a25543f146b78d6e1e4e170801f004a03343c982b31b6e0b8c56e479385c2007c0668741004e00640128cbf26c21e4c32b826906421044aaf8db88caf195ca394793804e007c00c9361079a1d0417080fb004a044c2b581171b5a13746d78dc30f26190c6e0910d1ab651da886d3bf119a0fba3c9c26908224f04886474185c2007c0128db505ca0bac6dc8db70e821e4c8b582ac8f2736d41788dbd05e6372c3c994778e52371a3c9cdb505d636dc1798dcb0d0e370c33b82f11b7a51dc1f28daf079a02f407d85bd1d021e4c40f94b5897e10bc6e054779b6a0b946dc82e10e82462467e82f11b7a007c73a8db122ea37141758db705e6372c05e80ad004a32fc1598417066e1ca49d58dc7022636b4a5a8dc08e8336d41798dcb0a5a370c6e0842f0a5e371c00f91751b8a0bac6db82e51b720bc46de80bd017202dc05982e101f6009435982ad05660b141e683e51b6636bc10885bd1d021e3c3c9874110b200cc2fa8cfd0c0a54b28bac2f31b9614a48ba53ab8e4a1a1437351378e561b6c34548d78a2a17bc65f8887071243bc6d7815d0222159c2c585a11b821b9c24e88d71b8616f446e880f10aa17e246bd0ef004e0e240ae888711ae36e48898dcb05e609c46da51138a5a1a0c98748d785d20b8c6e588d71b6d42ee0f2953d071236f25adc1d9226d1fde179858f0ca24eaa3f2cdb103aa0d9c0678db900ce059407c87e51b760e1c6de8b5b083a102c3fb90e504da51da3f2c16503aa0d9c21190bb0ff6560c889814d20461d6489587e51b91444e0b281d501f6000c973957f222546066e483df23011f8e1768db6880f36c46dd81d51ce205346de8367082e50344238a76877f0784872805b2aa655ec6db8753213e00240088003020a218417882e71b6a36e41398cfd2b5a09ac7f382711b6637246dd83df06ce457c1df80f31b610f7e3378dc0877f1d643f187530fe607840b2841b07be101c1df55ad8c8622346e055ab80662b920fec3cd1b5e55fc0fe55a985fa4622ad3c2fd21e15696139865eab4737243378db2ab4336dc8c8c0812321567e29380f100c20334acf83191b71567eacf830b0d79567e03080f123a956768488cc0ab17129c6e4555381ba0384ac5552da32636c2852c49523e5230611282b28fcb127c6e0469f81be036cac543c185d21a7a0a8d1931b62108c6d990a50f021f941e087130b6e12cc24984b11b8237146df952d0852054428988c0aa67129c06e851511e952fe2908dc0a32b163c24747cd8a4609cc13a8db91b760ba406f84230f9a4ea2186ccfd1b7a107417380d9232a36cc019830d056a0adc6db821f1fce0ab46e086430d0e49646e15477a25236caa21c36b272709c46dd5121a24236e28cacdbd04d609b46dc8dbb083a0dac4d7517981ba23d221cc68d08713f3e17194bf1b713bf624f80bd015a0b84032842f1dfa190c7f3826906e236dc0128db305c600cc6dc806f0ea6427c244858b02b636b42c794bf2032371a77ec0ad1f9e3bf46dc4fcf893e)))) (q (q (ReplayFast.packedGroup 6 0x36f40bc8dc100e636b400f865b060e1014206850f0a2603346e28ec50ec203dc0788db10ea636e467e8779074a05941b3830c881b01cc0bc865b060e10143218dad03b601fc6e0805b02a203ec00f87710ee6218405f87fb10261d4c811877f1186371c29780cd0ec2126c245842f1b863a4c2068db7079a1a1c881477f80e636b40ed807f1b8205441b58dbb04ea44cc67e465ba9061ff432d86e102311d0e17d83011b7236dc34f94068e830dcc399c7291b791a860398dad003e47dc07b8dbd22be0dcc6da469b82a23f9c6db808111e9148e489800504b10dd63bf8cc086df01cca218dac85df1e3c874821505330dcc12c40739b8201cc1b78dcb060e36d414c83031b6e08540a8956904b50a66039836f1b960c1c6da805d021e36bc1848dbd060636dc1e7821505fa36e434f82ef019601fc0a880fb004e1eb487490d10f1a432414c81830a3219dc1ba436f8a461eb4039836f1b720be46da82f71b6e0854a9b4523821e36bc039836f1b720bec6de82f71b6e0f3c17c8db5042a0bbc065815101f6009c868878d0532060c33b867906eb16ec26e8dc286df37041b78db506ea33f402c810f1b5e01cc1828dbd05fe36dc34f82ef018601fc0a880fb0a421dc477a90ad032e148c20e82051b61148e34f90da86eb043c6d7807306de36d41828dbd05fe36dc1e78dbd232636c420e869f0f7209bc6d9436f8d3e0dbc6e3852306e91a1634f86511c8e36cc76c95471b890dd6177805d021e36bc03f81512192431c3b890911b82194409290b100260d9c248858b02b90dbea5f869f05de043c6d7807f02a23704328836e85df01cc06580c3021e36bc00f81df03a607746e38db11b7a40648c98e75060a372c67e8db91b6a3704aa681f3a17e3712039cdc10d36370c0f98dcb003e0bbc06680cf00e636d402e810f1b5e01fc0898151004e194429086851b62074c3b8837510ae1f2c33b86a08d3707cc6e5801f05de033406780731b6a01740878daf00fe054407d80250a3a370432886851b62074c05f877106ea501c3c888571b8e36dc74089550d411a1606791931d8a198eaad8d5f19f90dd603f836fa1620d9c8e341f3803e0bbc06680cf03e636f40398db500ba043c6d7807f022604440a880fb004e009465f87250e521b9c6e381df06de370c28d85bd017e1dc43b987912122207c74083cd103a0acc6db91c921150dbe34187ca85df37043318dc500e636d41ba82ef1b6e143c02e810f1b5e01fc0a8836f1b9614bc2968dc71b86077c2de80bf10aa459a1b7c2150a1e043c6d781510032049432887b5280e204c0ef836f1b8e10bc2958dc28cc70dd41778db70a1e03140f98dbd00e636d40878daf02a246842938dc11b96371c32881df280d0dd6039810f0226554c2028dc50a4e14942ef837519fa03642fad0bf1b610dd66d795531b8a14946e185271b8e16f46e59193038e197c8c98db11b6a37043288a6903da27c2177c50f00e636d40878daf02a20bbc0ef81d31b8e36c429785272326372c6e08dc519fa1944aad890e85df143c0398db500ba043c6d7807f02a2006405f877121921dcc3c89091218e207c1308dcb05de14946e08dc50ca2553c1b7c50f018a122c446836e85df043c6d7807f02a2143c0398db500ba02fc3c88773103e09846e590c9218e031407d8019004a370c17782b3079a3a046e385271b823714328842f0eae122c1b7d55119f90bbe6e5850f00fe054402e877110ae19dc34d8dc084c3143c07d80250a5e14b46e08dc71b8616f4740842f15b907ce0398db500ba043c6d7807f0222054407d802507fe07740f984050e661e44130850f0a5e14b43b98dc11b8e370c40f85bd1d0210bc1e785f5097d098600f80cd0e661e440f98405021e36bc0ee83ff00e636d408880fb004e0094331881b06de370c3a182ef203e36dc2dd826086df009c0f9881b080a043c6d7815103ba01cc6da805d0222044c00f80cd0cc61ccc3fc879107fe03ec0128cbf0d0a0bbc6db8723079e3bd474986e7030610241ba836f0c1a16fc44087970842069a342c05d197e19dc39186e70d0a1d0240dc1f3080a043c6d7807f02a207740398db500ba009c0888113003e03343318773103e1ccc3c883ff01f600946e3881b1b8616f474083cf1b6e0bbc40ec6772969206e6d787430f97137426b85e30bb11d0e02e86770d0e1d066518db68cc71d043318dc68e8337042898dc50e8214646e147418a8e1a94a18473383e610140878daf03ba01cc6da805d00fe054405f959303e6043c6d781dd00fe05440398db500ba101405f801f0a1e03343318dc70f963714762918f224236c2331c51f1b81101600f80cf2aa603342948dc483e7043c6d781dd07fe01cc6da811102a203ec00f80251b9610140679553019a371429385251b82371c6e186510b7a07cc445881d1e0e22bc2fac67705de36da0f9d5531b8a149c6e385251b8616f4057879110aa06042fa819703e6409c6d844059b96043c6d781dd00e636d402e807f02a252fc86490c7080a162c6e08651218a1242202d4bf1b8205740398db50ca2043c6d7807f02a20774331439ba97e501a177c2b3277e0ab2039c2ef04ce0bbc1ca839b003e01cc0679553019a371429485270e6501ce6e0805f021e36bc17783951b7a07741c58dbb0222044c65f839b0dce0d9c03f81510e82) (q (ReplayFast.packedGroup 6 0x8160b38dc7030a02fc6d78dc100e636b402d8151003e371492985271b6203340ea80f119fa0594102858b0c02174c6e1808310c21d4c3b08dc8840b059c6e380bf1b5e37040398dad02a203ec406876d010612646e18dbf0ba640120c2c01f019e554c06685271b89059e05f8daf0bde08140b38367004a06146da830504d232fc08b81150cae4e220b3c1851b6a081418280731b5a078c6e0858f017e36bc08b811502a203ec0128cbf11861e0c409816721c20204041800d1b6e370c24883e50c86440c1348689072e1b9a0b3cdc1080a059a102c1851b6a370400f8dbd06de081406795530d3e37146dc95a705f2059e6e58167081908166de82051b8203ec0398dad06de230c3c18813216a06146da81e30b1e02fc6d7811500b6054401290e12af600346db849105fe190c134870b074108161b78dc101f601cc6d688c30f06204c0c28db503c6163c0a88271040a36e4244869f001a43821b7c1851b6a01cc6d681e31b82163c0a8836706de0dac6dc8dbb0d3e09d4136820519fa36cc019806f0eba1a6c47a88130c864d7a102c2751b92127c67e4185830a196c6dc8dc1040a372c328837500e636b40f1858f02a203ec206890521c106160c28db10cb636e46e082051b9619440398dad02a20db46dd85f901b21d022fcc1e30b1e060a0c2c65b1b7237041028dcb0ca20dd40398dad030a17e4206836706e6105c6de43759b8201cc6d680fb05ee0bec6db8dbd06e60dd44614185817e36bc0c2865b22d236e2102c65b1b7201cc6d681e31b82163c05f8daf02a203ec17e840504c243843a1836706e636c46de80f3082e06141024261817e36bc01380250102020c6db82611b851d0e32d8db905fa10140398dad03c637042c7815101f620340b292990e8309f467e46b58d0e4502342c6510305196e34f85f980e636b40f18dc10b1e05441e7d5690305098629686870566062c26e4183a4d244f424840bf8306196c6e580bf1b6a01cc6d681db00fe37040a880fb003e0bf42028261019a462407980f719fa36c46e281650a26350485787411b8d098632d8dcb00e636b40ed807f1b82016c0a8850f0a5a14bc29487731b86371c6e2881304c1060e32d8dcb00e636b40ed807f1b82016c0a88db90d3e0f3c3b98813030614b429785291b86371c6e28261885e163cab58488830736e434f80731b5a076c0a8807f00b60f3c3b988590ed6434405f8db504c20dcc6de83670306196c6e587291b8e1a146db80bf1b6a08546e080731b5a163c0ed8151004e17e42dd85bd1b86137433b91c48d0b37040398dad0cb6372c6dc8261017e36d41b98dbd0e52371c2c7869f03b6054403f805b079e1dcc42c80270bf216ec2de8dc30d0e13721e7c0731b5a02fc6da826106e636f432d8dcb10363702130cdb9030602fc6da8dc100e636b400f82610a1e144caa480cd1d8a33f44478db084c336e41308dbd0d3e196c6e580731b5a076c03f8dc102a203ec87082ef8b1e51da130c1830d3e196c6e580bf1b6a01cc6d681db00fe370402d8151004a0bbc3b588ad0efe1e3c3c688190b16163c6db83cd1b8e098415986770d0e370c217893b097d0bbe6e080731b5a007c2878513019a37140788ec519fa39846d841838d3e196c6e580bf1b6a01cc6d681db1b82054407d802701960c241818dbd1b6e0dcc1e782ef0efe060c28c85bb1b861ad426e465b817e36d40398dad03b637040a886510a42196c3428db90d3e1e441b987431b791a1632d80cb1b8202fc6da865100e636b40ed80fb05ee0bec6db8dbd042a56641e783730fee162c4528dc70f5a1e3449d81828cb7370405f8db50ca201cc6d680fb003e196c34280cf2aa610340668dc506e6149c2928dbd1b8e370c8d38d5a8d0b370429080bf1b6a19440398dad03b601fc02d81510ee21dcc84888130f221ff46dc8685024a33f400980050922052485347fd80e636b405f8db50f220db46dd8dc10a42076c0a8807f00b61dc4848865104ee4ef46d947919b8214840398dad03b6054403f80bf1b6a1944858465b9b82148405f8db50ca201cc6d681db00fe05441b390b1081b37040398dad01f6007c0679553019a371429385251b8e3a6c6e140bf9b8201cc6d680fb003e009420680bf019e554c34f8dc51b720be48af95a7231e09a42928dcb1b8e0d9c6e18dc90c8e3a6a05fc40d0cb601cc6d681db00fe37040a887911b9602fc17f830505f236dc6de8db90efe0dac6dd82751b9233f43239132817f1e446e5807f00e636b40ed815100b605e4206865b017e408c6e080fb004a09a41b383370d6e438446181191b8a162c6e3856b20291e4603f80731b5a076c0a8805b02f2103432d80bf2046370407d8025060e09a41b3833721c2230c08c858b1b8e15ac9ec465b9b8201cc6d6801f004a143c290851f0a26372c6e38dc5060e524c8c78269019a03c43f28cfc881b05e4039865b0ffa37140bc840d060a1e440398dad03b601fc6e0805b02a2007c2948dc9019a1d843a988611037147ca3b47fd82f2103418287910c8601cc6d681db00fe370402d81510a261adc3b98dcb1026372424d87b9a32a51da3c8c073080a196a206c40d1b911e3e0398dad00fe076c07d815100b61dac3c6924702fe36c40cb82088eff01cc6d6807f03b603ec0a8805b0ed61e348fc83cf032e491c1048db0881b) (ReplayFast.packedGroup 6 0x36d46db873d28010c460788dc900c2192c3238db51b960c1c87841fd9b8207f46d682531b8a03c4030831306220204041893d1b6e370c292839d819a237c181865e8627147cacf8dc68623464c6d883111b7a0b9c02f869f2afa1f14189431181e237248d08dcb0c8e0ba42909543062507f61298dc501e21a7c6e491931b6201840ea831104f609d46d98db5042245d4325825b0f621e940fe8dbd2aaa55dc9e341fd83aa1a7c007841d1d1e07f43d74311a32636c46dd8423080a36f41ce826f062236ca1cecdbb1b7a0dac0a1839d135d10166dd91931b6207541298dc501e21a7c1858dc900c255542028db5050245d4325836d2a8e55d4858440580c203c4aaa91931b620c1447380cd1b8e14a43e68dca84a7370420c8db504ea464c6d882531b5a4a640ea8dbb084609bc6d9869f1b92018424d88750906372c6de84050c0a371c80c80791389101624d851304061e9caae4253a32636c420c8db51b92003c2028157072a36f445987cf1b8220c428982528833372420c8dad080a16846e043138d3e464c6d8800f062622cc2118dbd21de36ea2d0c2e50a26126c325955d105a431c87491e488330b9434f8dc9232636c40ea8dc10a26126c7bb440d8a5a56a2202d1931b62003c302911d1b8d0e5e289849523690dbe0ec8db0861b372c2978dc700be554c2878217043e36cc6db82e3232254e4162c1e303ca5652130c12522bd097e1e6924c841705940b89570824b03dc6e2826b230236ca009d0a1213e049400992d8840b186c31f418582b2055c2cd85a12445060e67e816781b236c4aa981f282a7106486d4151893e4b6205fc1d9261902be07b95a6803f36c467e8165003e1ccc05780bb00ca01ce9eb8db4803f007c17e918e803f36c467e8db9003e143c06680731b6a1ca43f28cfd003e05941868dc880e73984399401f860e0c246da8e611b79003e65f80271b8202fc6d78115022e003c28785210a3e14646e58dc71b86174c26e86830e461b9a007c0731b5a054407d801f02ce371c105800f02a6372c130852f019a060c6e28ec5231e03c46d88db919fa05944744183801e059c6e38185041608146da8dc100e636b40a881831b6207541e741839b8208146da955b003e054c6e581671b8e522c6dc919319fa55a447b4153801e059c6e3801f02a636e48c78dc51b8208146da8651030a082c0398dad02a2060c0ea8db12326198a0a9cdc1040a36d432881671b8e003c0c2820b00e636b40a8801f030607546d8919324a633f4aa68dc4801f082c1028db51b8201cc6d6815104be054c1628dcb0ca2003c6de82fb060236e46db8ed9280237143da8813262654d46e190051b7d054e065820b040a36d40b38dc71b8201cc6d680fb0156554c34f8dc51b721a8417e82f702a6372c6db87810ca25672162c20b040a36d40398dad02a203ec18483031b7a36dc0f083732305097e10582051b6a059c6e380bf1b5e01cc6d6815101f6174c6e1808304be0b146e583091b7a07848a842c584be02fc6d781671b8e174c6e185bb041608146da8dc100e636b40a88651001e45cc6de8679060236da12fc0cb0416059c6e380731b5a03ec05595530d3e37146dc86a105fa0bdc0a98dcb1b6e1dec40c836e841708146da81671b8e37042c5820b2aa61a7c0c28dc51b72032c35082fd05ee18046e58db70ca233049ed836e841737040398dad0b1608146da81671b8e02fc6d78151003e097c0ea81e11b6236f48c9872919fa372c10592531b8a556c6af420b8186032c30081870415097e1028db504be0d9c1628dbd1b82059c6e38397040a36d405f8daf02a2501c9698db6872f1944ac8425f9b82081412f8db4858b37040398dad040a36d41b9825f84be0b146e582612ad2054410290b11b690b161028db51b82054432890b11b8208146da86510d26059c6e380bf1b5e009c0408083127a36dc6e1852b0ba61374344919684bf08146da81671b8e02fc6d78dc1004e032c12f8081010636dc6e183030ba613746e586890ca2465c49e425f840a36d40398dad00b6054486490e904be372c181957884bf37040a8865104bd08160b38dc7040a0bfc6db83071b9602040a882f91b721a7c0398dad00b60c146de81e10ee6207c1b790c9216a032c07d82c51b620e5c40688910fc50e5e2c5860086df02fc6d78dc10b76174c4578dc2858b081418283070196030c0b38dc7017e36bc1038187247108160b38dc7017e36bc08b811500e636b40a880fb004a32fc0c282c5040a372c32b826104d20d9c87081e10e650816162820502ce371c0c28dc100e636b41b78cfd248636c41b78cfd1b82007caa0826b2b4645ba162c20502ce371c0c280bf1b5e37040398dad02a2162c1628147072e372c1ba8dc301061ada1cbc0731b5a0b140a382050a62059c6e38185017e36bc08b81151b82016c0a8801f004a32fc32b82610a5e09a443080cd0ea61ca43859489074236cc13882752ace03e2162c20502ce371c0c280bf1b5e045c08a80731b5a054407d8025197e0b1467e91931b6207541b78dcb0cae09841348367215d0dbe3f08dc0858b37040398dad0b1608140b38dc7030a054407d8025072e0dbc0ea81e11b6236f48168dc10e52372c00f82c4872f059c6e380bf1b5e020c6e183758a5654221b7c05b215e1dcc8c383671026001c13486431119))) (q (ReplayFast.packedGroup 6 0x123a0a9c01300c233f40928006801b004c00380f31b6203dc6e280cf00c233f400787531b821274006958f22550036009800701ee37140798db1028e167c6e38605001a36d43cf80cf00c233f41ca838b0416565c6de8dbb0836080a006c7530026001c0798db101ee37140a3858b019e018467e859f1b82371c24e851303b244ac0f9817105e236ec46b8dbc800f370400387531b72054c6da82e5028e162cab4859f001a371a003c00f02ae36e40a98db5028e162c1b3953b05ca018467e80130a3e07cc0ec8db11d8a556c12f8523000e48a43da41f38026033c1e741539b72051c2c58013019e018467e8059001e055c3888395072636f41738dc102a61d4cab9911d0416371c6d8851f058a3b14aad91570002097a0a9cdc100c233f46dc800f02ae0e546de82e7028e162c00980cf00b2427c6e4849f223a371c28f82c51a3d003628f909f0026033c0308cfd00b2123c248849d001a3b141b788608027004c6e04147801e056202bc03509465582011c1d51b61004e00780130176008c8f78056828b0d9c00781452b19018e007858b028e0972009c1531b6a55a40308cfd00260b9434f83131b91015e011806303e6146428f8dc300ae371a0f9c01302a636d4172869f079d015e1868dc50a4e018467e90b700ae124c24c95450a95015e00981531b6a0b940308cfd0d3e357c6e58dc90606192c6db94010f6a42844098753091a001c4894023861a371400981531b6a0b940308cfd0d3e36b4011864300ae372c6e483130a3e371c00f830d03e5015e011864300c233f400981531b6a36b4745830d1b8a0b9434f8d5f0a421a1402b94070b1e36dc6e385270739008e6d6801302a636d4172806119fa1a7c02c80231b9619442908685127a22c48588861000a05246d540239b5a0c346e2801302a636d4172806119fa0c2c6e485290c96127c49e88f7222e44446e18dc7003e008c6db940121421d4c9258dbf095a13c42a540239fbe1a1c011894d236250c2186c01302a636d4172806119fa1a7c24e85132ad2243a130c05910c2432447a91570ea643a4002912b029209620a9c0130616018467e8261060e372c0a98dc505ff55046e0415384c20bfc6db83071b96004c34f806119fa37240a98db321ba556433b86790f92370c8729177249636fa0a9c01304c237240308cfd060a36f41838dcb0d3e09b46dd8dc102a6127c856915884c301941868dc5216e370c6e0830d1b8a0194130918d1b8d09860308cfd2a7e0c346e280651b9210bc009869f00c233f406685291b96191c174915902a2445c85688771026098486d86730eba36ec1de912a861b0194009869f00c233f402c8dc9094e033428783691b8221d46e5830d0a5e14b41348dc71b860d9c162808306da36b41c583951b763bb46de436d8b1e1e4c46e800310261d7412f43699b923704321806119fa129c00988751b9614bc2968dc71b861d5c863882d1cd608346d84261a176078c6d64013802636e212fc49d2ac1004e0098dc88307563c6d84167842200ccab082330f521d6a009c06119fa004c0b38db500ca09841358db31b82191c6e580af04bd059eacd801380c233f40c1806300ca36b40b38db51b82127c1b4839b12360dcc1b68dbd1b7609dc6d98211006601bc3a9909f2142004c12d8dcb017a1ee21cdc18300c233f46e0849f06d201946da806302ce36b41b3839b1b6609dc6dd816911b10e6ea83803321290da60c1836900ca197c394938a86d3018467e80651b6a370403181671b5a003c6de870f05e2078418993d70a26563c2fa8dc486231c4c2db418380c233f40c18db504c209ac6d983111b82018467e803324b2370c292825f8cde37120c1c25f1b96018467e82f3030637042908313893e243a188c0610305097e0308cfd015e0bf46e280cd2aa6143c296852f1b82370c6e3875701062044863909124b200cc6d9826b1b6a3ad4a008dbd1b6e1acc98288f107ca0f844b84253894238d20fec2e9219101860fe8db904f236cc1398db51b92018412995531b8a02bc6e58649277a1ec43fc80ab015a09f46dd91931b62097c8c482fb1b7a0da420d840a84bf37040fe8db904f236cc1398db51b92018412995531b8a02bc6e58649277a1ed4409800f0a4a149c6e18dc72626227c2c5825d82b236b2129c1fd1b7209e46d982731b6a08446e491931b62018400782532312143c12f80b922ea0bcc6e28dcb081a14bcacd8dc11b86371c24d842f0c0a122c407881110aa424412e83672ac617da12fcdc903fa36e412991890a1e09cc6da91931b62018412f8dcb015e14bc6e28dc11b8e126c32581d9227d097e6e481fd1b72094c8c4850f04e636d402e82791b66464c6d88649277a43a4ab78dc91b6a19243498d3684a707f46dc82731b6a37248c98db105c20bf417d82f71b9636f46db864903ae0e6a100c25f031907f61298dc501e21a7c8c98db100c2003c6e0831103fa0c4c6e58529019a0c1c18183091b6a36dc6de8081042a500420e81d7278e1ec487485190a3e1e943e48dc31b8e080466381971b66240413d8daf21ee36ea189cdc104a637146e48313200e2a22189c2531b8a09bcaa38db483fb094c6e28dc106221a7c6e491931b6207f40fd90071b7e125c21483131b96436c40492d88627464c6d881fb062203c434f80610a52033417083070606) (q (ReplayFast.packedGroup 6 0x33c007821f001236bcad5913a801b004c07b8dc5000a36d40038dad00c233f40018db102ca000405e80b9019e56ac0358753077e495a004c3e5260e4b440ca85e52a61001600180010026030c00782f305e20bac6e58dbd1b6e00146d783e5260e06542f295310d4a0aba002c0071b5a00146dd8001002603048ba8dc500c233f40018db102ca033c8f390230eb201a2002c00105e236f41798dcb002603048ba8dc5000e36b40308cfd000636c40b280cf000a36cc894875d1062372425387291cd6371a002c00105ca09dc6dc40038002004c0798db905ce36f41718db705d2372c1728db5017a02e40038dad00c233f46e080030ea60bbcac4400380263b140308cfd01e636e46e0849d00020b946da80071b5a033c895956702d2561a000c0011b82001c6d6801300c2144c290851f1b8a3b146e5801f1b8d00060028db5001a001c6d68013019e018467e8059000205a40b28dbb1b6209b40798db31b7200240018dc71b82559c2c787532b125682005c32d1ac1000e00680010026001c6d6806119fa05946d880f300063b12004c06119fa001c6d6801302ca36c40798ec503c6371c001c72905fe372a000c0071b5a000c0118003000e36b40f18dc7001a00040398dc100263b140308cfd2a825642001c00d000a36d400080731b72001c6d68013019e018467e8059214e00b40018035006642bc6df8db306ce082a000c0071b5a004c06780c300c233f4040807f016200040048db71b5e01ac1f287530ef247240a6400580c233f40028db30422004c06780c3001a015c3a990a104b20d9c00587b7028e36e414a8db704b6001c6d6815325a63c640ed8dae801700146d9821100ae1d4c8508259001a004c067806119fa01640a2800b10c1015e0028db300c233f401980071b5a004c067806b00de05946d8958b1d8900160038dad002603040308cfd001e060c0b28db11d8a07843a980571b7e00143da90e91026018c04080831b6e53d46e1406380c233f400980071b5a05946d88ec5019e016486480631b8212748e8825e800b004c0038dad00c233f40c181651b623b140f08753000a09640a2814903e63702002c06119fa001410141e1801a018467e80071b5a060c0b28db10026033c02c800f197e42840058861028a076c8458daf1b6e4c1c47881af0e41002e040807f001636dc6d7885d04b1060e0a38db9001a001c6d6801300c233f40a9818303c607546e38db11d8a3704aa695908307051c6dc80071b5a004c067806119fa016443090c9214e3f243a990e9000a44ac12d84851b81054e0038dad0026033c0308cfd010201fc0588db71b5e217484c4147801a001c6d68013019e018467e80f31b62075484c836700e6020403f955680e7001c6d6801301e636c40ea80f71b8a033c0308cfd00b221843a98069ab1644aa006c0071b5a004c067806119fa36f40f0800d1b7203cc6d8816500e6001c6d6806119fa004c0068db901e636c40b28dbd019e09ac6d98033215201ac00487530ef239c49c9400d8026033c0308cfd00b2001c6d68dbd03c2051c86490e9216a21843cf8753001a36d41b993d70a46054c0348202801b00340038dad1b7a07840308cfd00b2004c067814710c21d4c0c18dbf040200b40198db30417085c00980c30182018467e800f04d2190ca058dc31b82445c6e44201801a001c6d68dbd03c2018467e80590026033c0a388610ea6003c853958f1b62082c762418380c233f401a8182828f00346de80071b5a004c060806119fa003c0408083000200240058db71b86051c6d98219123a36fc0c187530ef2428414c8db504da36ec0b48e708307004c067806119fa003c02b806b1d8a060a0a3c0131b7a051c6d88ec500c233f400080cf1b92129c20f806e828f018467e807f1b5e00040038dad03c2004c067800f02ca10749199129032e1d4c0c687f3079a1022006c0071b5a36f40f08013019e03040308cfd001e0d9c0a38db5001a020404180091b6e370c10f82011b7e24746d9825d1d8a36c40b283de84bb020c6e1807f1b5e00240008367000e36b410587530ef24e742c58dc111860dd46e3420b80c233f4101c013019e562c0374201801a00240008367000e36b40f08013019e018467e82011b7203dc0798dc51b62128c0b2909700d90806006807f1b5e020c6e180811b6e00241b380071b5a0784009806119fa003c1018ec51b62059420e814d220e1e040cb87fb0401080e1858367000e36b400980cf018a018467e8cbf0a62128c07c82030ef205340b48dbb07060e34105875b0eba42b44188539061e137c15a82091a7237544b18689275a1b9a105c06100ae33f2101c06119fa1d4c02b400d86ce001c6d681e10026033c0308cfd00b2218486487530f3e42d40a9800d00ae36fa0a9c0071b5a078400980cf00c233f402c800f1b8a3b1407b8db11b720e9420e92471b5e56046e9400d800e36b40f0806119fa004c06783670182003c65f800d1b721df46dd8383071a054c6d980332b1623d20a9c21725bd00360068012828f001c6d68dbd03c2004c067806119fa4f5c1b380071b5a36f40f08013019e018467e81651b623b140798db91b82127413080010016485448941258c0a17da006c061024a33f2003c00702a636d2003cdc1001a427c009800701ee37140a3858b00c233f424e85132ad2) (ReplayFast.packedGroup 6 0x2ba639c89a095cb2c8c83689a695bb02640a6c71f0299246e1fd8243221e1b0ca36891a95133f3483b88c294c31ce45e44a178e7227ea4f8cb130e722bf24d7c7391871267639c8c9492c71ce44f7494d8b5228e248fc3fb27be1cd439b89af133a258c4a688cf181605ec48f866b0cda305c0078c14923f302c384891f07770eec4e7491f864e43fc45587d10d8e417c3f385c3123e0f52455c8ab21fd26be39a858d0e6e2f64971831d0a92475435e499f8e6e305a4cec3f3131b1cd44b8c7371745258e389895587ee48d24a6c3fb0e6e0fdc3898735246a4f7c08e89ce927714b426a493584860c7432086bd28da3474361891b8fda198a47bc8f70c75244e37186e1121f055408c48e7933e239c1db89c2920b05eca4b904b0d3d23de944824d0c8123d611a8241005523c658289a120da2c02474c3a911bd239e4cf8afa91bf4fa483a48d9864e05ec1ea85c307fe17bc98c48d7a1fe07bc69648cf87e60fec44848cd81a60232461c4011d0d22462fd870911220e92458ce55116e3a42457cd2b209a0632456c32726c5223e7708ecd1db639f44478d42914b112c058489f966a285c0fa8b089123158c38f85fb196a48f4953488d87563a12445cae916422fbc1d58b728f271e4c60c8a7103de27e2443ca3503f6292a43acfe704d20c1c218485da6560d1242cd37d0b3e48f496248578d4a46ca42ac6df0db21b9446048458222056a40fc18d0bb902f62f8853501791ebe0e987ae903b10ec889481b8936449a386c6ed0e192056263952487d70fcc1f5421d804a08723bac7752105203e28990a4901b179c59f480981a24f8a3fec02f1ee91fee0cc88ce8ff31784943431383760c4a3fbc70929dd1fce03e93dc8fdb03aca7b47e587f24a523f1c21928c91f861fa94548f9f147c6a047cd866e4cc210ec01904391dd63ba8b0c8f931bbc9bc47b9a54a26723dbc5e514c11ed6a428b5d166506ae07381aa8f63014483c47af81a645f20a7c1db029d022615c8088838303540e047ad892e4cfa3d4c8451f591b4630786670da11e9e1e990828f271e4c0f881fb14891e4e4c689d4895320542544791a3ae07ca3c7c5e512691e161d884010e811dfe38185fb196a3ccc443937c8efb11b4a3e863b0dc2187ca61926525191dce1ff90708ee314d4255476d843245023b0c5fd243512ae7b6844909551b46368903a8eaf05e42ee474387f6473a3a0c32920e11cf69dc81628e673ccca518577082d1c3e22692e10da34c9441c46b78c1e19a432946a98a663f9c1f346a1824615ea34fc1230345168631993450b411a6e06685fd0d6644da342c70b272119e61fa94448ce71ba438194cd0dcd18963108625056519be18e8ba504861af468e91d501d6198e16f82d907e6450232dd1a90d8506f60de8208880f161c203465980a635ba202c4051b9e374232ac6930ca9195e0f885f982920c322fac0530b0e40e409e45a1864e0d122c8cefb1d3e05946b24533860a09a2291c17b03de100483f92791d0d14865508739156d141e25c842d0cf513be2898538892300ec228926d0115123611788650fa6540c3194483a33a1a42237c5132485108e797862b208e006c09b441f8aee0f4c32f441b8c1e1be43684419864e316a206c4650c8110263338ec0828f14ac0a3440780a648ac23d4405810a373c74a82bd1d4d0f7e00d802502710f4e1828416879f013c8f543bf8a1a178c26e8506874b46dc39740718c5e01c482a8454873b12641c6439b8a364be21c6d25511b90e2e0418d0686df016417290a6821b043490c436d8cfa1fb41e9436b8c76482430e928a86d31124334941309dd0c66084818e8627039c187c04b01450c3608e83ad02e61e149a042ff8be2154c09f859085df1af4138865e85d71a9491b42bba84a0aea162c52d276d0aeea0b8b3a856f00a415582b1060614ca14cc4cb240d0a5601d80d303364bcc0c0426187ca174212ec2a107e60b7212dc5e7239d096668e80552411087e1208d6a842304bc005420b8d4a1cb2101c31929c90806a4c8ba5251211aca1341fd8d5247c20f9c44d0c610786237877683070c6c141416987f6072a0a9c3f7047e484a0a6c50d0a12051e21984dc828b39a41f340f9823e048450a406580ca0c1c9e940c18a560332003c0071c2a380415b8e10817b12e493994c081730baca0340b182464fa42bd407387ee0cc409492ac80df178c034c6ef2929018e1fc928280c305e4938405784564bf2016c2a10d21008e282850b003f03ac050401387ea1bb4916400f84864f82006c51503ca2182004c0df03f9001e0038f7f05763ce2003c2bd05723cda002c4f5257e00749854003809e502a000c0071b5a00040028db5001a000c6de82e706d64e4c6dc4003800a36d40038dad00c233f40018db102ca000400980cf0186003c00f826b1b6600cc7e7806b1b6e1d4c10f8779001209c49738406803f00341b380051b6a001c6d6806119fa000c6d88165000202f400980cf1b7203e417482e31b9636dc6e08dc91fce3bf432186591b863c049e4954a801b00146da80071b5a018467e80031b6205940008013019e003c0068db905c60b9c6db8dbd1b82372410f849f225600243a991ab1b5d00360028db50002001c6d68013001a36dc7e78ae4801b00346de80051b6a001c6d6806119fa000c6d881650026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c841ea944920b50f762a8895b1b6e05ec1ee88c30fd61f54526888d162d29363078db487bb0f74573495b949a2c544ad8b6902f62a226dbc739149536d619486fb2396230a6d9c94717c127c65f086e911ae3fe47fe8b9b1ade36b44f88521045e0c9c42e8c69938a1ce44ee441b8fb6106a5cdcb9b0e722eb242ec551024221746344ca78dbe1b8c197820b20820dea165c0170d4a1b4c36a831d04160dec1658ca70d7d36ae7fe86d3063a16349b682191b5636c6159914106021cb26d5c0171ffa0c749b686d50d4a0b2c14e91430d7d36061fd809f1a02073c25b8d8097c336c46d58be09b631cdc39a8bd89b5f1a946d284f30d750b7604f82dc91af235c5e887391851358618088c71ac2421246bc8d71b4d107e355841f2105369e6d38bd296c715dc5b14da78e7230ba46bc8d71ade0ddc6d38dad935e2f5a6d3c5c117be1ce46204d6f97b61ce461e4d1fa40e347c1bd48d791ae2f4439b8c2a986b0dfc6b786ba91af235c61d873717ad235e99d8da7186a1dd42a8844d1b5a2f845ef88d717b936b639b8dab8e72310a61acc350e6e2f4a6d3c6a506fe1aec6d29003005210ec1bd816f063a0aaa6d2c0170d4a1aec1bf91370d1647dc36d820a9adf005c38593b323ee1caa2e0c4b9089a154412a8839106621ec82f8b3928be17022b6c0250ad9358636e93ad0a2e482a6aecb9b15fa2f747fa8bd49ab71be430791ca988b1b8c394868c8907005c751818b2536132c1f284830d1e40642a3809311d9296e1508a5b0059209661a88251889352e1fa92aa9a871b9c6a0c017233927d600b89f49a7311345e94d3789a21a6a696c3750d15347e31389509a131bfc1d246b18d624e22683c017025e49fa67ec017013e0b742c68317063e17ac0e780cd0a823cec262852b098633f4884800b019133f6012829f0329331e214845080c704cc03186e52985330608f81f2997f04cca614ca38bc24aba64ac5130911250e11f800a92071b942c440179a96005a0e5c1cb1cba071a2c9c3fb05ad16361fd809f05bd08a609983f929861b941af40179206250c00b85930e31005e2c683a904521cd400b894298f3119c90440178b560f2400b481b8892021c29a937482db154c0b6473f9036369c39f8fd886071a2c34883032971316e180885492e712dc7f2481b92e6206c6d24c1986520c9c5774ba183de39522cbd4490b2d2d76384874d0d761af48c7872a968b10441054ae995d2357259fd10305ad2c367908ef1033239ba574cd09033e06646ee4ae5838e00840ca4add80fa020c6f445178b9e14ac9d643c18a2e0f0251ec3f307cd26f625c8c7892ff3fac2c4495fa8a2521a3e7c07f0f9d2536405880308a9252e2a98bf292531b9c2b4c56b0ad200aa48fc5170a79246e016852d24ed2426131827e87df0fcc15082da828b05141f749059baa42341cf48f78a5a252a478c18b11d315ac08c425381c6094a46fc07f228d23661f18d2a91af199c82748cf8dda4702466c0c90ff122967db89091ec921c672180008f6740940a7406b806203640b5806a8f3b0fdc11f83648f2b020417190c88ebf1b0c363c50901d2052a235c8f728da11aa337c2a1086119561e192d48c631b942af85611272018a0f9c44d058607ca0a5c50902961412303cf2f1b0d17de2a9817b0a0d173692486008b8719a43078f6c8b43154c2f893d084630fec9d840b187f6247c11880b1163e247c46780b1046223c41f985a11792170c1db89fa8b87170c08e89fa8b87326c0bd90ff0fa21f643f3879b21fa108483f45a18e7208c2058c2310e7202c22acc11d076e523c76541eba87a25fa058c8cf07f60fcc1fb85a90e0608c447882b503d6299c6368bbd0b5630e44f783b7114a02c464a41eb8b5207ac5178bb50246082409d89c1076e07bc72483c71a62257a0f5c1eb14b23dbc4c383b711bd07ae0bd81eb0ab204744f2455993ca0edc46b41eb82f6162c2a881230ab22414a4b81eb0fa21f6482f879b107649ac2e192810af2146c272803b119a17dc429875e8ab315dc949423191e2247c46783fb07e608c45d18c0b147e306c38185a917ea0f7609188e90e3108c646783fb11e21dd448f8231182628f460785a917e6156460683dd0b562f5a1eec60f024619a422583dc8ab308c446783f307f6247c60985a917e61c0c5d08a3d11e202c6887843f0e320ea405842318462110e18e82431a3a246c35e42318cde247c610866f123e17345fe82310b4e2f82118c775123e19bc612860f0e3e0fec2e68607056a40340bd8bfd1286233c47886690e121fdc118843f0c62218c3f390fd07fe1cb417593290d26309c8ea85c5274a151c56e42318e1219a4307855b02f625044a285890236275c2d081f10462068c3cb87950faa219c438905f0fce43fc31888d921fa0eb422186c70ab20ffc3d986550e5919be2e683f707f61dd42d485ab17a623c45fc8929123e181c3ce831d0d86082409d89c90cde07c45fb86691ca91e7608e89c88c0f253452345cd91e2247c1fd83f3056a181c5238a2b0b9a3f4c46f4607824641d4419883d20be1e74303900d137a44542bb8b448c0f05ec83f86072875281e0f8906c92ab1bec9a848f187f60fdc4788955160e281c50a495595d207c40fd8a0e91e3255446783f707f60fcc2d488f10e722be450a8ae5165d23c650788f115e5) (ReplayFast.packedGroup 6 0x231c3474bd78aba17845e8c81f021217725d5d1df247a54aa5cdc415168d2d96376855d0dcd2d1e2a1854901992bd620a80cc95cf0a7c16b43938dca0e4c2d24aa1a39a33b2525cb150d7526fe09a89be8a430ccc697852122190f3e28283cf0a1128d602a942c945b099c4eec6ab0cbd26c62ae89b093b704240c947058e0a43fa4dfc12d005523a60c388e893631bb41ec91be830701e40c147cd8f9a4e424d7c3f32955259e084813892b70fec9e746078bd636022b5c6072861107e19482931cf90f5611282b0862b2f842bb8db307aa0c545f080130b52107c39c8c3716ce2774525856b162521660f7830c883f2d3c4d88a3488371a946b0820a862b0c541ea8be10dfe15dc4a38377108e0ea46b78b9b083615743b08a37118217844ad841f10b1256e57e8bd117be2a84193822f05260ce460f87c110fe0b04272896690b30ddc5cd88590d2641ac36084170186152a42cc73910b1230e20089da90b32adc61f8b671832310430785598802256a20dc577128e16a45cd88470752156442c8bd517ae2bf45ee8b4f1542154c193841b20c121662d48739156e30fc61c8c370c1e154c42c4559a7163984841431597c215dc1ea8be10ab21bfc3b08b69062a230637f82031cea1b0a18ac3d517c215642f080690aba1dd4a6d86ff0dda0c7410183770d86414446080eb074a22bc16c831519fe0f64a5e45598aee251ca6d85a9137e36dc2ac89b1118626ba4d8cbd515fa2f6432b89c4918705ec39c88c28ab32d3c5b38ae716ca15644d849bf945a2bd45d68b471756195c4df4e8b8c020e926dbcdb714690fa635282eb0416466c36f86db1a5a0fa23abc4b70ead3a1e43c93349d0b0a4c81f442d82f6154c2164e81864a102273ec4b90aa605ec8aa85c69ceb151c3b745cd8b9a4e2a216c42d266939ce38485fb0e5d35866b08d1e9ce305ec421470582f61c12737c86310f24c5a734c29312cd0c5637f86ed0aba17f42c491d327aa4b1c015833d103e23d402786e71b0e1a2434182d920d60c5420b4e61a442105a44bc8970e61391e2ff80cc9b4f0b8c7a64c3da4621cba614c1330ca92f6e099940c972708bc20c4b5da58e11e2461cbad13ba2d9c61b83b10802230c98e874085bb0fec16e497d850a25f4140497f850a0a04024897d81de01ea350d23f21e51a7e1409189050917e640e897c87ab0f546d345c181d2029a2b5c1ef0bf10f561ea856b17b62f846d98afd0b822f443ba8bdd0c1e1dd45ee86e9275e28d45ec85770b6225fc5a7837716ba27143eb87d10fb22f7c34981f1222a21ec822879b0cf61a7c5eb854d096e05e492f45c1889a170451a86a1107a1f6c4bfc577169e211c1d48e848b8316c41bb85c08ad72f8437483d51b6615ac9d78739187a1dd461f85b112fe183c58994fb187215445c9857716cd25fe2fd85e310ae158ca78456b9b662f841ea8739187a2c4ca3a85b10ad6394c2fd8a4b29f64bfc3508b67107a1f6c7e6456b987a0ddc2b58c28802f005c4bf4d35802e34d2494c017125115a600b856896bb005c5ae495f802e257a3d8c0170f6118c600b863091eb005c47a446b802e11aa32dc0170cb51df600b877c946f005c51b40c1802e0302086c017021907f600b81fc9c87005c85b4003802e000a70ac01725bd247600b891c815f005c0574de9802e46ba3b7c0170edd377600b93e69ba7005c9444dcf802e433a6e5c0172991372600b94e09b8f005ca5d42a3802e0a8a6e2c0172925370e00b91d49b83005ca454201802e08026dfc01728cd1f8600b87e08fcb005c3f24dbd802e4d3a6ddc017281536e600b94389b6b005c8004d5d802e491269bc0171f0d342600b91389273005c49c4c33802e4d82618c01722e130b600b916e9753005c9744b77802e39d25b4c01722d52d8e00b9262962f005c80c4b15802e47da588c017231d033600b80cc8057005c0154a5f802e3faa4d1c6a50542268a52ac6a50d75268e68f872a8b83394c5ef85c117ad242e9e683b725dd2076091811f134519ce313945a8ad731042e08c388a4347341d043d58a420f545f086ff0ec21ba448585e30b62158c2fd885723663ccc9c5856b0bbe207426b86730b4a009c1c88156921714841ea87338d3616c22b5c18d0ad622ba290cda717c20f542f28743173635bc52a8b1112163fe429085fb0e65148600b85210e722f545ef8afd2936153c3088293064e2f746ae86f907fe224c835887b14bd242e37f86e90b62158c2fd91b312163ccc684939523c64df2588c01707aa2e6c5f085e51ade29543a1885713e22ad4a4d873917a22bf45ea8bdd089a0c9c2a786f90c1e4d4252ac5e50e862f6455b837718820a4c2bb894716ce2c4c7f48a4da0ee295242cc577128e2d9c3938b128d3717ec42c4299802e1a942658299149a2ad414e916b20de1a6a55ac6a509960a6474488c70db62a26180820a949b005c06580c51a6d2926352919b0e561b7436d870b0bb24b4c1bd48598e1221624f8c6ef07f21c824edc61112b70a4c1b648d79ce638ea446c38902b90f765bb943e87ab2f8446b83d5185a2ea46188bd307ba29244a38b1116c605ec544811d13b50f763748ff91ffa2c4455a8b6314aa1f443f38fe905260ddc61943d597c215dc5f089f11b662e6c3ba8dad0dfe15441ee8bdb15fa2f745a78a3502460c9c30786fb02f6)) (q (ReplayFast.packedGroup 6 0x3a445558be9010e374c4df8e011bfe38447168e2b01f6000401e81ed03d20a34148836e80e701cc7f444458e6e1dd476c822d001e056c5d2871307961ee437b871511461f4c10182690fca1bdc38a88a30fa61c4c39a844524b91f96a3c85a712fa08241158f1516f23f42007c737045a0ac476c86f70f721c5445187d30e26003c39a8445a46a11144e7400f8e6e08b400782b1848e3faa007c71302b608b40078ba500420ac437b8ed90f720f2c38a8f8111461f4c3f294790b4e080c32f826912fa08ac5bc92348fcb2e741498aa4801f090c0078feb01622072116cd450fca056c76c87370dee08b438a83dd1146219451083150e6a1fdc5f48933946e46c2453c7370e6a2fa240ec31d20fd1f967fa87e50e6e08b440e815b0b4e229c6a28ed90dee1c5445187e910ca1cd418a93df155631645f485e7119e24cc1f88c0b1b322e8a499c70911a648fc65a48a79db21bdc38a88a310ca18c421f93811a8920760ad87750b4e3fa23f2c6f71db21ee438a88a30fa61f9440e873717ee2a948308b00903b1f943dc815b0e6e351476c86f70e2a228c3e988650e264e0421f881d151a41849a08991023a280a40ec55b0fa6530c08d934124691f967fa87370f723b6437b871511461f4c43287e504564cf45bc8b088fcb056c38985a701620c747e782de8bf320742fc8a108ca7091c206448785f209a20adc15b1ee91116192942084af513c3f24073926a01cc235415b8e26494439a873702b62d64116c3b529a9056e39a873716b23b643ba815b16fe1c5445187d306221cd439b8467205240241159409160d056e39a873716b23b643ba831116fe1c544538873114621f43e988650e6a1cdc5bf87131a8a273c60089371266305c99e861127020524243825700822c9421f8be9088a25dc9ef82091a9648d43298aab045a021c5098dff1bb207a40f6815b01f6426a509ccc91b0125de2f486311cfa2c1a318c631197d250e09989428d2b284c4bb4653964a3dfa243c6150d2a121c32942578c2a1a5c12b4063848e018a77fceff05bd3ad623686409cfb228c3e988a1206a41126afd29f1d6a22e24c4c989256a3da460a43938dbe0e4a67ec3fb19f9247e071891e8113034404441258a2a049269bc2171abd10e6295843888df036423740639a6e018a6a5c3ad2685316e2f28d4a94b70fcc52d421d804e087256ec61d1cf9211603f8adc901b0f8462d455f872221121c5c55f101901c6019807086df017c1c540db81b60dba80cc32b29c53f6e24f94ae873b00d41ce4db581be55f2092c1d90249357e00d935685e70bcc6af4d019b6a40625ffc2dd17fe34024c4ca41131207ec5364fd1941e26840f88b0692ef25dc50a4da980a647d26cacfd11fb612646d44c1f9f86365424c8fbc92971b941a6894a82832f5c26b8141183d41c68a4805308f93d3e37285610abe24e41b04d5d87f23d3a4abc6e51297203419789bf03c235722cac1490b2a41c2477c41301990f5e4a58bf0849f10fc303423d86520f5a031c13300c6530c127823c900f17ec4ab42d185a24b3a22ac12311dd005600a880708a942460758e92a1172c54395502988ce190220ec41d2051070617281c0a10f0c7435e4d259a4a0a9c066507fa99e41e67f382d681370fec04d821e9eff0c741fb94351fce08fc7bf4b3f967e0a0a11ac01b046a51c2151c3f3004e0064151829b019941de10180cc9d2f3a5c14345438a861ab4360506f8c2a4c9a836c08702f64bd276cced9288e080c776505d8c761b842d24e858c2a12e474250558bf60e92827d447146d199e39b87351a8a199c60b4b7f8de62dfa825c551266d23c619d88f0a07f23640a0835ea05b04cc1fc822906be409e23484591ab91e9e80c8245046e1e9a4abc563190e255a80cc3f9244a0d940978d5c8f4f0fe46838d5d06bd197e35587a70cbd40362a7934ca0031cdca8c4ff58e26497254ac5450bce118c54a4e8586523a127f5c7e50c7a1b8ca274fe987ee50d411f831d1fce365e6cb82de96ff1bd437b8b7e9e0f021c7834fd387f63f4a749ce9305ad3f7e09193fc9fb31fb416f4fd38b1a0b7c04d947a9b47080c134423d847a297a6ccc329052641726cbd3b9050507e60fc8d991b2e12846d14fada65e362424f8fac9f9f0f2c9dc828891c303ac4704fcd89720a4c0438e0e9e0f047c000499f933e3c1c76c84671d9619045a38a249d371bac31c8e9a9f93407c3954f8787f6493a0e8d19328fe07427bfd38705053dde37a86f30e6e3012221c44327753c1e7838f758e2616ca79dd51d01993ce635984d49e6f1ab435d4f1985120e1c1414f079db23bf63fb8ecb1ddb0334770c3211fe53b663ba87130e6e1cd45f0866b182d3b3638985b89d97105435793b29d8b11b431d4ec1848e484a11cc249047200aa75ac61d0c3e26fa754c6eb0c363cf2753cb470d853a8e4c581ef03ea27da74dc57d0dcd3a56a1880c89d27238416d4e91855a0bdc06190509d1f11cc6e94e7d88be18ea73ac6c31b6f151c2a080cc9b671854722410ba08e042a6c0d36928fe12d24cfc99f1a8935be2a285e708c63eac54aca950a192c962758beb0d262c926b0c67b0d264eca61ac6a51869267e3338a2d0e6a267a676d0471e79310651b8282987f2da43614c398ab6169260fc0c70a562f5a5efc42329792f762568588918f) (q (ReplayFast.packedGroup 6 0x199c00786a50e26225c2758e4e912f1bbc20d889686bf1a94377835f06b61c842aa837b240e1b6c2e4872a8aab080c981435f994e0d7c38f903c884b003c35286670dde40846538361244a0d7438f8425026a04b46ec8d411baa1a2c13f909509d625f213fc6a5026a04b46a0868b1bb2408459c84d1137e0a9451b80cd0d7e03c413f4425801e1a94857923708360f4c20b84eb084a155468b50af801e1c4c44b494f8d4a253c4c686bf0db650bc1bd50a98d4a15046cc837b0db618043954d99a08218048cd494f931a400c6cc48978d4a1aec2d7894f1b4a080c721439f92a2225a132c70b082a09941cf4e419a8200ac9d18e409fab3f542c490a7886e18aa852d001005528260fd8a08a0ff3d3c00b8fd5208e364a5e8c5e10aba2d9483f92b317a141fe5b28ca3208e3852800c45d2746384400f926093e31c2c34d8b6517ae1a1413192b287471c2c6a086e70746098c52f494b803e1412333c667129617a44f8494b8786003c35286670e261bbc683907f21421c2491b855b08364004395908503c2252c0c891c702323762850d07f0d4a1bbc84c84eb0b6d4266352898d0db6425e1bd868b212b1a941bf86bb285e00a4801507f8bc240f652485fd207940062ad86ef069a04b409a9000830f061c81385b720eb1c2446950278c6204cc1fc8459204e24e41b1469b8bc21a6a800cd412599199e1e1800f07521c4c3778d070eea199c800841b8d4a1c2442b841a931b1a9420dc41b0e55199e1e1800f0e26341c871898d001e2ad43ba83a90e261cdc83a8b7f07ae1cd43338b59182e1c54194860f27d941d63fb8a3720ab46c42dc4d0787e21bbc3908d07281a16141f4c3f107d2104c35286bb168e393a683c3f11b5e002c37787210b0a341a6d7c27706fd341e6d786a5025204bc6a08dd90d160aa468384cf207b28dc1bf4daf87e21bbc3908daf0eea17b442b83a920031cdc5bf90e324ba1cd433383dd17d136f61228237065a1bbc3188dbd08b219cc2db4a0983de28227f5c1fb03de29ca7e8c6a30c424b727d8cfb11f8a07ec5394fcf9f9e089c561c31915853f3e18c83ec9f8b275c7d88a468d4f151423186a69f23311c61584b918752f2e5e589fd172a1d04647466196d20a0a202c40502c21982693c9fd18fa32745e58a79294a308245bcf91131d05960b288b71a4d36466db8508983f364460f4fc3848e18f437183609f730d8419784869b271bbc70a83609b23364c6c8849f1f71364e25284971b253f065d2951d00f6121a7dec04900f5351e02490071a8e01ea7ddc4b1090d3e3e91f91c7018d240e48183609a2f42ac68b850c9e1f3eec5d94d4d819a28dc03c8288958335347878f0c85a30b44052947f1f1d15962b28ac09f772fbc5b98abd1d1a31927c7c0c31d2d10f6372843c9f033e3c7c08fb909423f027c7cfc31f1e3f12264c24704090ade15b84c89f6b189c720492daa460b5a3e5c7cb125a31f2243c289090e0a126ccc6db1c8124b6223844b18c11f2e224844b189913361c585e109a6207c2668d868bbf17642ef8d99125a1f2a7d8c1f103de306a7d6c7190b653e9e18e93969f2327ec0fa89d69f1f12547de4f818936125c7dd4f799ed2295a7b8c00f1c753c3e24c8f0e9ed32ecc5b98c570a462fba7aac0ef05bd393e2d8935b0b713906978868a89a7009c2f084d3103d274e75189d29c7728044c789ed13e6270c4fe89e3085a266a59cc4d317ad289e59c8a270cf5132626486909bcb3aec24a8ec295b315443a549e193c21cd44f148b195b2009c26d449d9e5612747944165916205ac0b28e3a92931b0c35e85470a8237a2380c701129212646f280011c9e066c7204e4f9c9a1264727470d8c421c327a9c02708f5367604383689a2b3c8468a8d9c9d2317a42f584749cfb374c31e48b7916e34fa738c8cf08f138067008d649ca7266c5698a99153e2b6c5658e71141938462f3850a8f9f1f3c324864b1f611f3e7ae86471ecd0b9617287ce9c033d7424e8f60954322345504dd99a821a326d4c4991ee13666279930a9af33e447c784991af1365e7a984991ea93626013801d0271360e9b8933c8e7f00c4017800083f307e439f47a99f5a360a32cc7a90cb23e9c6c44d839b1a3ed424e8fae887b1b8c21e4d8182922e52161c44b05864e0a69cc9fb197f05245c846599ef212546c1455580a619640138138849715541258da906c932d651b86c298b3374c6848e7e89bb22e423685e728824a2c02680172a3e028406280eb09ba40f2592c55d063e10cc2ee4b09863a099c6cb4ae797d211345fa4a8d9ca625b20f4c1e901464422508c3070e5925de09183468bab179c2ea424fa0ea095408d824e92db1c2482a481d889234e2406c0b129951f9637593ee8e9f2da4a6e80cc8e8f1b7c8a0880d0e5908ce3a382328137026ca3d46c9946e1afa222c52d146d0f5e4b683d6876b11b4651436f80520c7447a83f315cd0c7e2ae8d8b018d0a461a086c90e290a360f88aaa845b407c06441ed826204ac6e941e981860c7c42a82d6801f003c8004073a08e4b32007c00f1ef900f60858138801f1cdc0078445045a091c320843f007a3b64039415b97c612e45f940738dee1c4c92e93df29aa047c1da874f0af500f63ba8073048e18f45d2864102b651e439a8d5f015240a430e8ed90fee45fc10493df29aa) (ReplayFast.packedGroup 6 0x4464226857b10661ce43ee8a9483ef0fe49274175879211640e881330272046c1e183a90dde07dc84c817483ef11640e8834d06b2095a0baca7906863e342ba8839106620f4434887b0fba1f9c41f87891e1e2a6449f8421179605d41948d030e82324c6429335159505d64e18bcd17762f045e781f70b861bec0a484b90b2a05d41bc82f3144d2a665a68b9515322e2499a8b98927f24fc4fe8ac793860ca4681493f82e636040a48c93190a2b2c99a8bba86872dec6378c6b18fe31f45db893f06860ca46ad4a7995662d846128bef174e0f5c6098c270df63a1249fcb7b19022b1c7468bb691d330249648bfc83a311641fc83c903a208fc6ed4855863a50d41bf820310a9074622c893f0bca0fe41e186a1079207441a588e91b31074622c893f0bca0fe41e183630dbe0cbc0e887610a86310249fc459079237bc49f80211b7a16ca49fcdef02720f24123827704561bbc6118a79213224fc75ed3a5089a497249fcff124ba24fc9284a7982720f0c1e48c2308b21bbc3188a79087e4f5425690990d821a4c6fb88630fce21e47878ff124a212e45134df78c6a4bf43078cb09bdf0f2422c83f91bb70d8c1988d9994f216ca681c9bb13c627fc4f689e917a31bec307854f26a529e61e490270b6d284625c8ebc88b311644fac3c31efd150e1348533142111661e485b308b204e41e48f750786029ca89813907860f248f687bf06b2150a3dfc2091566291c5b087bf17dd150e1048b1f274a3fac8f689f51fae021c53c854295bf400c35d4a799bde18bc6ff49f594f22b7c6c089f48f7f30247e280870f7d15e67c6844d0af220cc3ee8f3903de4daa550cf71083e266c478cf7904122c7c7f580871bb63fc439c817b1791150e0f780870b0e37da22cc3c3014e0f242a1800b1b5e16cc1f8832d001640dc13d8aa1079204e422c8bd12a25116655083c9194623c422c85b697a305e41e483c30272063c01384db1b3208247f58bd11ed2340c0438a2914ca29cc4218a6a9ed331745b98c511086315a5e8ca9915962b4c4218ada8a870f242a185b295d31b6c1bd4723823e00044cd80871ed1150e09c83c92a260f0c0ae813907860f247ba8c232142029c3778ae9046e091413d82770696297c7da85e117a216dc2a18bdd1b0e1b0439187f89f6b082420f8feb27423ed458f4ae987922ba4729cca30b6e12b482786c295d304e41e183c92142107c58f93a11fd608247fb81911ca62ba40438dff0c5e37da7fbc13907860f24850841f163e4e847f582090b6e12c47dace53010e340e0008d0302c2373220fcab3148e2d845f78c09174e304c20f8c269eeb091c1e485b31e7740a42db4f079566291c5f78f0717f936066c08c8e9e7328a45328785146523c600588f11271395ea758c24814f50442e090ab014e02a414180c3003609a26f5cab3148e2fbc6098ba702f6021c6f54dd980d2071416f4d999566291c5b08c2717de30246098087029212e46eb4d1396c205246044c7ba3a645243154be99fee423439644018802275a503ca4713ae2e9c6098bfd140e306a586c6a50d7e22f43454a9597922e443c28c8c93372acc54f899b153228342918ad288d311a4651468f8d1a1a3c31384d493eb021c0f78dcc8803270c20089ba827304e40a9800f13e31a9484349098392012c12e4897925a1a44346801d1e71160620b872c827304e42c08247112e0f0c6af86531c9d1416945804b003e028428280c5241d241612383c30656099468b82471abe16d632985b48b0304e48048897065604e4377870b2292091c1e192a100a6160423b84b1209e0a222c0c6ef00a604b42c08dd30dcd097e019825e912f04e412386679a3a003a22bc8711cad0d7e2c3836086231c8c4a8868a82731dd4333835f18f6225c1af866702720c4422b85098bce344c388832b0dde3b2c3fb869b19da233c88f80cd146e36dc28492612156024c22e802b1272242222bc35f02720cac33389050caa0fe4094922513ea393c2a28457144924161888139112e0d7c33383cf8e220cac3778ecb0fee33b480c871f1122447c3638db7079d1b1e2a286c723610c4609c835f0cce3dd46898a95062110b63778135025a429209cc66706be04e421688971a261a6c3778ced031a1fdc26c871313e2504448249f18cce0d7c09c842d0dde225c6768d13031a1a6c3fb84d90e264a84a6b89058e6a1cdc9ef925117d22e8c555906d181510b61af86ef0cce0cac44b87cd04c61c2c48281391a26267c216824517a2297c373904703261cdc39a871327be49445d18aab2646302a216c66706be0cac09c88972542344c09689f10e261cd49ef873724a2438c5f48ba318022aac2168c0a8273225c1af899f0272195408d87130e6a1cdc928925d21c62fa430881f28273225c1af899f1b321bbc3688ced031a1c2c1228237065604e438982090e6a4f7c39b90e31c2a2b9c58646d18e261cd439b925d21c6300457386d1182d1f363858685208e1f326ccc35f0cce3b2c7ba8d178fee3cea161d25124ba0b0c8714d078c56434a59cca950b6d2c5613586bc856f350415b802a912f30d41af44258d4a082c39586bb162a0dfa1afc713001e341c00786a5084a1aec12282370cce1bbc1af889714be2ce446790a906b61c2491b8777210a40149034b39883626344a786db1f6a133c6cc837a912f)))) (q (q (ReplayFast.packedGroup 6 0x1f2c41240778aee16da034c06900ee054c4b6800b00ee527c197810d0e8e50d2086c00b00ee527c37183f7047e054c034870903d2225a03bc0690e12002c37787f7083601dc2fd856311221cbc81f952b261e10ec3e483a480ef01a43fb800b00ee0cac1328a371d4e002c08c8e4e80ef01dc08c80690dde106c108870900161bbc01e83df048a0114243407780d2251c08c87f7001601dc1958265146e3a9c2dc4077823217b403481390dde106c4a382110fee1364005810d062a01dc377824b069e1c82125c2370e121bbc0398d93144a080c5a3407786c23ee4371832f066201dc0158fbb28b1043687187cb049604343348cb118fe3284631943d19510466034821104de04e44a386ef00d2106c10890e304961fdc08c82092a2613642c38feb274a3fc4928844909723c72137c5a706290466034855b0dde106c10887090016046419592a120f608dc38f8fd4823301a409c86ef0836251c10885a7062a438c08c822b04dd046608c8ab3148e30945f78c1b0cd2206a137c0690016169c2ad870906c20d94197871f0a8625fc2c4424ba74a3fc49288c25183614d425c8ede84231fdc00582472a3a41da0fbc31521c60b0c3348e5683d30a740e8c4170415047e75e8df710d6497441d903b2a150466562810d1bee19a44318bcd196232846318e8715c104369d28ff124a21ce425c941515b6021c5394069928e047c377810d023201a4195870b0b6605049d18bd68253211c2d94069928e16cc08f8119041204e48f6800b0bc216dc0348a132a261efc7eb8b1f27423fac0438df51b9a0ec439c8d391701047e4a381191ca616ca08cc947023e0464385810d00160cac13286ef02520f7c6c490170dce18ac12386412a3a529ca2380cc8253046408f870b00160cac377812d0d0a098c4df9149025216dc5cd84b500f209cc0c1cdc30d7904a638581590741047e005811906561c2c0a98209021a04e437792a1048e1f3413788471c76058c1ca93b327b21cba08cc10d023e04a44a3811b02720464611835904ae0bca08cc9db0236002c09c811929ae107c4cd88f1142d04a608f810d128e04d400581390252060c11f83f7293e0cbc0f4418393b6046ca6b8aa0825304d409682471cf9047e0868183128e002c3ce8139083e3f0c71d81290686047c58f4183821a251c005879d041204e420f8fd7030638ec58f8feb2742021c0e894110f5637d46f983b117320a4c5a641d186c20d94197871f12063eec2db418380163f0a094cd271c76107c4cd8f790af20d0a08cc3f704950436086800b02320d4c1a88fa7194e043208cc10d00161e74653410d928e16cc086800b0dde15742698119025a04d449c83a31a820dec7f3827e82330464086855d09a6178400583611946091423c8bdd14a90466005824706be1322086c00b293e1bbc086811907be36244a74119821a04b409a8d410016527c3529096821b002c1b0949f0dde018a053c361048a08dca4f86ef1e9e04647204063931a1554574400b87860f24094870900c608fc1fb81d1065a002c86c80a70422250c0fb86a9021a16e42d281830bfe391c2098d2483ef1c2414f83ed07ce06c420982d904e20c6c9e18e470b4907460318855014e018c11f83f703ee0d8a053c9f500c70f0c09487090dde018c1f8832d014e17ec2b181d1259648fc2d241d18252215c053c063065a0fc409486ef014e07440108fcf27960f7c56141d180c60cb409486ef0ce61fdc26a8da4814f018c19683f102521bbc0058247014e018c6d7800a814f008481b8073031d018e1e181290e12029c40386ef078604a438482b1069a018c0e89071079204e43fb841b17d213641a5835998422d846128bef17fa2e9c609844d0c1e1bec194938c86970d2c39c941a86974e947f8925d24a2438c39c8ebd097226f43088ca917222f247c283d112a90ac605383c302522a340e88063014e0f0c094870907921bbc20d82b1046e09ec1a580731c2a065410085b9298a12d2039c56700e50ac61e186ef0252106c0e880a7079204e403183f906c60c8c1588c2116c230945f78bfd1826113437d860f27190ac67f8925d24a2438c39c8ebd0aa218446548955172108060e383a5217e196a0e8c2b1014d018e05383f902520f0c1e481330bd218c403181878b4e410c35093d5030e0652053c3c302521c241e481390dde029c0e882010fee106c4b6837906b20f7c01e8543008a31021bcc3d5142e0de41eacf0713ad0de692e87390e4629ca100c1d10786029c1e4813902521c24377855b0d3642641ea820102360d644cd85a721c60c5434d87f72a2628dc0038669179a309453e8ca10a462e5a100c3c303a204a4377869b21320f2409c85a70d36438c0c887f7014e0c541008c250cd237aa100d5130d3613640c882091fd64e947f892510e7212e453987c71da9074609481d1048e080c32083c90fee0de410085b886f33bb481c41d1848e18f437186410b0e091c1b182470c8211cc1e1869b0ab61c241a4863d0322374c0bac119025f471c1d2412988b20fe40e8835903ee11640e88175025204bc0108d4106fe3694352816f0642390c35d417588b207441ac83f902ea07de18e8dd882eb11640e8813302360f0c1e4813902ea17940fb8c2305e6095c5b08c2518122ff45d388e906521bec307900c85e72b1c4dd4257a742) (q (ReplayFast.packedGroup 6 0x279c3ba831d182e1bcc1ef879927010f7e39a8ba327be18441a6843f08920c5435e86930282169c60585f718010f7608e86f511550de639b9241065e0f544cf871307ba494439a871327be2b9c92e837927010f76515834917390de69a29496865f1cdc4f883d507fa0cbc38586ed29962632197c32f173a2c045528327045e1024a6c8bf8865f0f544cf844d06f20f7419789a1133e048ca02899087bb283c5c98a0286f32bcc54d83791455092e125837a87ab1c4c00592b1001e0f4439b873516b21dd41928c17081208bc4f889e687a3002c92043b3aa1e2c0c1d98aea86c3228c1b043cf8242242a1e4c6e90ac90f0e2f08b24863f178418f43bf8dda4f2a1dec6e108710ee637e8594876b14ac2b543b18016533a1d1c00b237d0e860708b5a873f0f846224071894a01c214ac1d305290e5615083eb1a6509760e4825d1212006400e8ca3072a1b8c0c7902a872b00b448d84d486f3048ca024365aa524e8a1acd3850ac60d621aac3f515710d369f0809a855f0ee41de89a68137199c04d82059d96511c776409b86aa0814a6d809a84df4dbc69a420586aa3b3410281ed0c7d0816766820506aa18f423986670e260d340108ecb055e3b6473e812b0b6e1fdc4898a37036e09ba102c3550cce081430d870b0dd63b2c1a186a504161a2c395841109ee145c7c394b886c33ddc38a43558cce0d541b083a90e2640a41ab85b686c30d841aa87131e750d86333835506c2002c76c8363114e1c4c39a873729aa494491a93df182e302c08e86f30c2a12e445587151746228c208887d1ac10d8e34d85fb11990d861028ea906a10d7e2f0818b16490d762a7885a86b7154c42d4359872216921aac7130b66199c1aa83a906af3b2c68b435580163b641a9c713246a4f7c1a4925c83db1b840f694c286a311cc2308c5882830504651434f87f61f921a6c5e9249d0d2e5918b1d1626111ca26434982464dfc897871486871a9421841419e5e0502198c71f05bd09760e4804f04b90cbe66086c507b90cb604a9202863707e425a831485e715447f842d1991e327465794c118c10ade8a48200856315b4454427f9ba624a2137c00713cd0996149823e84af1c2c1d3911d0e5d092e31386a5073e481a123c9f30972278a122c9c50e6e277a11fce6f267908de1508ae9134508a647d88e103f108465f78c270972304a100c21b245d05d637e817483ef08946d841e981860c5c1808e9305b6140435f4175a35a2daa09cca61174d04d639b8b58826704cc5c086f9172d04ce37d86fd192104b61da84dc814f03dc2a5402398ee113462e400b8eea251c011800b014e1c243fb874d023f28dc73a40a780460fc40ba4063840639d201ec5632599008e0058ff90016018c011823f07ee527ca1a831d00de1b7c371832f1b622c3416f40238016018c053832b04ca008c01e87f70232047c09683ce823f002c19582650fee0464467835b1abe142208cc6a51b6e1b2201ec02300c6029c19582650e16002c3778119023e04cc2f188150ec204b4385803d00a6012c1df850b0a8e390a096c12d014d04ce03180a70e16008c0058119023e0cac37781331b120f7c683413380c6029c38580230016047c2da412d920a002a08fc32b0016233c096939104c610b208cc32b04ca04ca011c063014e0cac132870b00161bbc83d92a11f8608dc122811f023204cc676802282671a946db86ba823f2ad440a862b125104660538063254208dc83d871f0e160cac00586ef023e04642d784eb242e1b1a08cc70b0231047e3528210814f047c377800b03ee029c09c81e8814f047c384800b0dde179c467869b0ab6029c096813506a2400496681330b0e1412053c11f0e121a6c0c8800b00c608042ad85e7014e255c1b082371fa9029e38486a5194e029c2cf872a842342a435d411f823e16ca100c00b048e194ca408fc080471c7c4af802b056e4acc21b802280c7002c1e180631f563fa2031c00b00c609dc1aa88cf20a905d600588cf0b65018e00586ef02ea018c0fbc5e311221c82031c13900c607a20e8cbe9151207420f4ca07142e3fc492e873914e652945e441758b66018e03183c300161bbc08f85a70e121a6c2ad87f7119e06441a483570dce0e2c7d281e102ea04cc31588a9146e061e6a38282826718a4720411f9672002a034c4851d85018e0058d5f0ca616e2005c00b00c60cb4a4f8069004201a4031800b17b60fa2031c00b03d2251c03483f900161bbc031832b0e1609947608655185241c408f85b30fee2d1c6b880cc823f01a40318c290b71018e00581f7048a04e4123813300c6047c0348a8d05a21fdc26c87090f561bbc1ac87a7004e0654100835320e20d2a099c11f03ee091c03483f9001604cc11485e9030d047e0fb8247045604e403180690016308c2db902d023d07de031806907f2002c09c836506ba357408d86e50dbe0cbc12587a7042207dc7dd843d100e22c2125c139001601a46ae83f906ba0c8c1b2811b0422308c179825716c230945f78c0917a22ff2108c06900160fe4996406380d20fe400586ef27de07a46538063244907a642a949e82a714d4305406982a6002c034832d293e4084122940d07e207a44b3903683d3054c00583e900d1054e0a9800b00d21614a0641538dde4fc40344119865641ec950871f046e091c122907e821b) (ReplayFast.packedGroup 6 0x12d22aac05f0106146486444c5898a51a2153c98b1d4607c460b412f8dfe04ba023c4870e1a1b1c2aa82a7008e0154391cb4709691c36243870d241212b452a870c8da3005c53b44878aaa1c341fa82a70da2121c927861b1b4a17a495d44878e1a0a9c368800b04321b1c2438da1003a316c364c6c91b491b466db86d08e1b00843d546d1843229546cf46c98d0e2b7a305c60b092e12946a946c78432002c12846b18d4a36941bf8a5501ee1494618837b0db6422c10546a1974a19040248a351ca2030ca31469ba0f20ec2342c22f23fd19b600583ca809b013472e93ef11c1199e06184168cb703543ca46558a22138487544ef892a13ba329c0e3217a1da415a84df28fd18fe1f192e48c631de484f858f0a3e4a3c2204627930627aa305cf1b093e35422ffc669000d17de9b7910a8b8700647a944d5a74613522dac0c323f5165617d906a8af7221c2bcc1f103de2f622b6ce191a16126470b456580b2017c6c245239cce346c24c8e648a431ae46e5450b8cd2262a284c33720991406556899715a9026e75a809a895722e404d4479804a006412844699eba147c7b140178016005a230c46703db07b431d445991ea0b6221cc6e91ff90d662f88e44855f0cdc22c420596422ecc6318abd18ca0c9c8374017840a005c2bb8be0802f0d641578016813b2e94375861b087202721dbc6eb0e161a9410583430e564a7420890850a56173c30043598e6a005a04ecba51a3a3aa49bd891d2411005e00b85770a15005e2bb9235013a124c2bb85b90e1615dc00b86ed08d217ec42b92eb119a4df434d8359076e05542304469892601da04ec577246a15dc7f8857708d2027424983578aee16e204ec3a9174a1dd4375870b28f251f452f802b1a121b9c306861b06ae0ea4291856508f21684193809c86af1c2c3fb835702aa28dca4486bd0e524272234c01721c50ede61083b713f9118674781ec88730ccc216c63b0c7a01544af42c784a238cc16343c39b6e14321b1c32702d90d861fd9444858723f47f04265800221c415e8e5e84ab05ec599417182f643f20a9cf2f071504c60988468802f15dc00583790752142c00b850102a60ccc0b88711246a1ce497f84110872082c4eb85ef0bf64434090852102f2249a0b8c3a90e161044105847882a70de400580170a0228b4291850b0752054c0b88509246a1ce476587f713ae28dc066812104aa25748d88079134a249414442558c5a19a416141718ad6054c1bc800b002e140451685230c1e2574334844b1d96108442b85211b6e09543c889a482a70de4005809d002e140451685230c1e142c2b286f90a9e48d439c885b13ae20cc9e641198896118200bc00b0c5a0ea4376801706661c2c20884390026082c886847906c60d8200bc379001628b429180170e223b2c08c85a712b90466005809d0fee28dc2858669246a1ce40a988cf023236dc05885090d7e2acc349822f04c9054e4eb86690c1e26942e193110a6a12ac43584b702e2217c0a985ef0ff21cac3528210813b239c5d3401786f2002c51685230c1e142c31683a90aca1be43858ecb085a16dc2b583c30bce1a9c23188cf1ade02740e180168787002c91a8739174e0c9c1e18ff104222f9a2b5c70b04162e6c52a43c38dda002c2ae856b028222bc1e1456b8ec2002ca6d89b11a9912a622484a90b85159659689ed076e3022291c9ff184a0edc5a04521966627cc1db8c128a17306c4fd83b7167514267ee8a01076e309a280c9e917fa0edc5934461890a1be481d9057107217bc43984610e5513de2bb925c89d72e9c26e8c2688731c2c21c4225844a24b226ec333082249d2269c36f0055132e2f3894b1c2113263858b451319131619592272541121e02882508907131446344798e16104429044618d261ada1bcc00b06f111662b3890e887b3b2c3fb8db7187d10ee6db931a8873104469743798e6a0abe1578378885b009419a826327210fde14c83f7013e003c18e83ef1b550fde005877507ed074636e86e103a10fde1fb89e6838300dc0e04421a6361fdc51b43958bd60fd49fa839487d317f4a46439fa4ce06521cac4cb18390b2e8e993d500050a6614c800b0f7107460e8837a8533002c14c866d001e0fa431683f085330fa4007839f05320fcc1508395240e104c262811885330fa400782990d4a0e7c165841f0b9a490439a8b7f001e34c439b8ba316b228fc6058c17180205ec30785531132416c42785ef0b8e12dc89b441f8d4a02c4175872103d2105a1cfc39f13cd0fe617587f7082604621cfc00f07d20a641a988cf07fa0fdc35885cd21060e7c38643f78e2648d439b8735045e2d647408c1685331a9414c8e890dc21b6c241820a87e30c541f5c6a509d500b6265802d14b61b8424143e980161cdc3dc9241065e08ac39a8b59064a10243ba8c1687cf474c719432f865e0d346a243bb81620ff2197c00b0e6e0cbc39a837987762c1a197c32f114d0d86208908319da063a197c00b07aa267c1a68713065e0ccc20883790dda1cdc39a92ff276614bc1f3923521060d843008c5f00e6063c69043618dda17842fd9285155612341b043e787aa0f7e208870b04150de619783d508221c2c4cf834d0e261cdc39a92ff0bde420c105925d24a21b443a885fb18150cbe39b837907aa4904197899f0e6a3df45d183272546))) (q (ReplayFast.packedGroup 6 0x3d4414086530a720b9c171882b1eb23d343c68219059a470c82040f3821204dc09e8197036215bc70180ef89ce1242057cf6501de47342c5923f011a359401c899f009255b40798f5d1eb611a47b0849723e612cc408930115e221dc79880af0c5e1f3c33840f3a39a162c01c80492ada3d747ad8f63092e0492077c08d1aca00e476e80ef1cb6066407f80491eb603cc00c807b092612cc7b08f651eba038421481b31ec6078c08941b39eba017c2898039238e267c0d98b171a6a3d6477a8f4c83673d747b387cf12224b62089c03901e6006403d8f5d00be12cc7b0851301c2124c0898027004a01247ad8edd1cb603fc0cc81d300fe334c7b18605018a380c0d98f5902ba0e648f181e71ea20a0432982e305d23d347b382cd1c09079e01c801900f63d9400580491eb6396c13c8f310c5e079c47d8777081a26a20f3d4c31f5906ce03f83ff03663bd47a88f4d05ee0b24a8a87e1055503ce01c80491eb644747b180f309663d847ae815903c7124c2c58125901e431c4168e6a81e7396c01c804903ce4c049dc800b038e3d94798911d1eb618bc0ac803f0b163d742348429092e47cc2fc894c809312c4024897d04f22bc2077c08d1aca00e40228107001601ec902916c81cf002c09d408d80ce079c04684691eba05ac72d8591020e03640ac858b00161eac7ad9367006a49548f940c589ce26b473b40c383ae07547ac855f1d3d023e0478f5c80ab14447af4039807203bc43886c28073039c7018f5d1aca00e44388f610a26224402a40538b16203a01cc4df0072039c70188711ec2138c7af84e71eb63c2406280c31eba014c77d8c2d2635014e7018d6510e23d842898891019e079c029808d0f4620b40768f5b01e614dc3d784df09c63b74a5b8f5e81e721c43048f6081db144c273853881cf00e444880e501ce359477d808d225a21c47b0803901ce3bec0748f510ea61d6c40b90ad1eca22cc7ac87291ece1f3c1e0408f8b16167c2378e9e811b3bec42a8d6480ab033c97687fc807300e44388f611ec6181477d80ed01e60a1a01ccf631eba239c70180391df603b402a88971ebd01560768d65005e02344388f610a2a224477c80f31ea203b46b2807d00be21c47b085151122033c0628cd309be139c21393951eb63d3421993b505c6135c33b808f0f7643443de90e50ed64ea412f81df1d3e015476e810f0ea1023e15c82e300be0a5c96d820f1e62247445c865b03be078c76e810f1d3d00e603e805f10e23d8444883a1011a21c47b08515112204946b280ef1ea20b9c1718f591e9a227c416882b218e206486b80391ebe10bc27188dd073612ec2c78edd0b763a7c1f29088807321c47b080cf01861a1c21380391e62086493786b5056a0f94455808e884f137c27388f708663d6a092c8711ec2145444880cf00a620b429e405380ce079c44888711ec2334c86390e5101216440b5881b1cb6041ca56858b0e22166c4078c951eb6109c02985870f621312046cf67011a3d440778d6501e63bec44888711ec239ac416882921ca214c40481250b2205ac2c58838811b01f402f88711ec2145444880cf018a334c174891f074220b441588291df6439486b8861001a237c076825f03c63d6476e8d65112e3a7c0178f5f021e023426f84e702ae47347ad8399299a086c48e48e781d20394143425f9aca097c79848b9a1ca1ff2455c19b1db9227e44888711ec2033c29e48979aca00bc4388f610a2a53cc448c8711ec23d7424d8f64910f3b74ab68e9e90e7127c7b2487181ee03c4143485f83b2075c7b187291eb121562c8816b0b3e20e2046c08d01160ae40cb93071e9920e6a568e5a904b167c74f481b9df635942c8816b21b2396a40ac9e503ea26022c0c6ff0b01201e3338ba88fcb36dc476476d9a0a43d232ec6ab0cb901860e7828b00c115a62b48f9300550e561ca80208b1b16343b6936c854f0a9c4e947cda8d624d23e5c29b05b51f2639c89f88767005c1d98b2d17020eac60447c78ba625423dfc0d31a911ee629380cc8f57161ca34477f8efe1eac6f28ec88f57125c24d8eb88eff3b0c75f84a11d6d17de1b385338292057476144d38bc61dfa22bc6c3095a1902031c40504da018c1e386ff28c2150a031c00b00c609d62bb923480c709c40318274860b15f423d427588ae14cc01283051fce002c138837f04ea09b420290ef09a617dc3d5941c8bef0c142fb85b10026105a2fbc3050bed1eae012801b026e1eac2d68d37096a152405182d90f721ce44d0826515011ee616c89a704ca2a0a3d5c209062a474c334860b054e26aa269c029004a006c00585a90fee16aca19831503f244c420b860b09a6008444f86950cd22c2a22bc00b08ae3ccc91a43598aa60d6222bc00b246a09d437486ff20d6150c1838221044622a42cc8457062a17de2d68d370e45115e24985b123a62d942fb81f8880b002c91a4265880a099422b44a7810247f224ec49d094e127c24d8d54894f3c942538d528f4f1e9c13982790f9e3cfc7b289531f6d1e9e6c786471b191e663cc8bd48f3b04740f894908f331ce461b479585264e3c87f47918c42439a39fc73f00d9127624e8d588f13288c0438a928ea305646dc81568e8f4c1435e4741a61645dc53d470d8e1a466c35286bb1b8e1af2386d17b09ae50c429687308d8f18ec30e861b2616) (q (ReplayFast.packedGroup 6 0xc3a9882d01f6427c0a781e31d3e167c643400d8866162c02d803900fa05bc24984b1095a3d746b285651ec23d9406e88090a2601143a9882d213e122424780110f9e053c2968e9f0b3e3d8c006920082df05bc7b0852502ff13c407991311df505be0b7817f1ac905be2c584331eba05bc06b805b0082396c01b806d0eba20c42898753213e1224008814f1d3e167c7b1805f00fa00e40d8852d019a00366f482e1001a3d620d8cf5d0a26162c02d80411cb600dc06b806d0ea6427c24781a98f9e3d920a7c05b1dde408c289814f08823b747b190b30f8d05fe01c8fbc82df14c401c80491c0102260208e5b033a03fc3a987550f16435c044818082a3010472d8edd033a3594018805901fe01fc02d8f5b1cda3d847ae93670852226c4048f650ea61d5484f878b0e76435c0a8820f01123d9c0c0817f272a1ae42dd83cd051e4dcc0b782ab1e9902260208e5b033a00e40ef81dd1ec63d642958ba916ee0222083c1d50082396c0cf805b00723bcc3bd90b521ae1e8c3a284df09ca3d6c257910b0f7e3d8a077c4f50352380c3b1876521ae01f406990b50f4a041c0778edc820f034c0208e5b033e016c0e991dd0f5d03be0208e5b01de174c80a858b0b3e3bcc74f40ef9eba017c01c8f6308d20764077876a81e7149401c80f303623592079c1071eba14940208e5b00b600e403381bb0ea61d6484f87a501e6065c0cf8e03014622f43f68cc9003a174c7ad936709ae3d8c23484290c62122474f858b247a4b5c72182a107e6103a079c039037a3d6c7b287ad1ece217c0798e42837b149401c84ad0a9506ee020806b1cb5041e0208e5b00b63b7407f819903a606ec6b2803101b206f43d187a121ca1e340368181020e4d9a0dec1bb1aca03640208e5b1dba074c0cc805b224906ee2928039036312cc2a541a98082396c26f84f502531d1470140f380b60bf41848f5101e63d62083c5bb200903ce06f918481df0b8472140a58b16163c8e68e9e811752a489a865480ab137c27c80550a6d02267a680891ea1013601c8048808f2024068920c80833d9402080ef1c06022c0cb80a51eb60134249805b1eba10a46918d651012226c3a982b5213e4b647b386b91ea20af415c8f31008e3d32077c08b0082383466991d881db2184062c2e10199029602084ad0099023e29780cc80e3038402d91a51059002601c800905ce3d9c58b8f58808b359402d91a480833d8402684930082016c0388efb01c203147ad808f1aca01147ae800b085245b407981071dba3a7c05280e78f66203a047c0c51df6023c02d8f5b29521d7441880e1009a124c01c80e71c060c3c30484df0a7d039e02d94a90eba20c4070849301da3d72047c05b018a3d6ca5487590f4a3bec0708041032e39b470181c30362071476e81d303fe18147b1808f239e16ca062cefb018a03bc74f40c5809a3d742588d65008211bc052c58b0251022e02080e680e33d840268493007201c47ad84b1040e3d846b280dd1eba016c0cb81bb0352380c76e802f10121d4c3aa878b21ae022c97d84df1ebe10cc9cf8d010f56031407d8e9f03b618c40c094b31ec501c6026849300823d7400585130276065c0dd8e030076139c057404d9c9e01060268f610ade334c2c385851eb601c402084df014a359428681bd05020b4c39041bd809a161c5128070825710a440590c7100620b4082c8b51e6209e47a880e309dd0296046805b020901c60268f610256137c03885a9014904ae0268f610b0e3d6c046856f00b600e4a508d65020b00d412f94a8814b161c7ad805b09ce380c9dc8d6509460912020c04100b6169c2d6950113d901060268f6100b6162c03885ad13c2161c7ad858b1eba10a4289805f0b5a124c02d803909ce380c189804b061e029477d8197036204ac76e807f03a606f46b2801500823d94235810504f23a7c79891ed0c5e267c4fe41bd83a6038402d94a90eb21e9430481fe80e33d742c38f5b0b0a01347b0849500b600e44ec85b709ce380c025830f0e860292026c039037a01342a5910b0a521fdc50285b6809b161c7ad82951ebe10ac0de856f00b6348c2d68d651eca01c47988da51ebe016c6698ed913c6280427284b91c0601344f94295837a0a54358930a852b348c6b2805b0ade161c7ad81bd007214942a58f651eba10a40388f310d8e16142bf802900163cbca6d82c6837b137c2b78587052a06f446742959eb6348c6b28efb26ca036401a805b00da097e7ae87551006331a129c2d50b7108ce72787190dba530a02dc05b03cf3bec01c820c83c73d7446e848f1ebe0b143e7419b85fa14b490040ef8016031608387aa815f035c882808a811b12847b2405b807202346b280af1d3e057c72d8049008a348c7ae8f5b1ec210a424a8513001603847b280f31dba041402d8e030336139c0628e7701de0a540f186050ece38dc7a8883104a5016e0578e9f02be396c0468d65008a00e40248f5b1a463d847ae8429092a002c07080f31dba041403f851303aa016c00a81e3024a01048a541e3815e3a7c0af8e5b011a359401c80491eb6348c7b08f5d085212540708f650a2609e479888b5100a20b43048536802b3d9401c84df014a0ad40208279261200547988f4d089a113c109823280833d441408653059a369a00ac27926123cc47a680410c5e084c00a412580fe) (ReplayFast.packedGroup 6 0x3640368753213e122c37c875d1062439402f80830072334c00481d30186075c76e8f59021e4b5c58b83991ece4524326802b041e1cec0808103235a155a004c0031ebe146402f8083007221841708009019a3d442978f67094e3d340558538806f010472d819f006d01c601c8049009b000c7af8f5d085e14647ad8071091602bc02680d901be3d4435c87a6809b02bc29380031ebe3d7428c842f002a3d6c026805f010600e405080c50ed502be0018f5f1eba10bc00a8f5b009a20ac7b080e11c6902860e981d5110d01c600a80031ebe3d74217880b009b200c0208e5b007e000c7af803900e23d84293854b09be0132038c80309c20136229862d0629011e7ae80031ebe01040268e5a802b3d740018f5f0082396c2498047002a01362c5859f11ba030474f40478926000c7af8f5d085e146402f80411cb6016c01c84ad09623d846b28f6501c200c403680450ea6427c24587cf162e3d640eb957b1a6a3d3200ac0031ebe3d7428c805f0106016c01c8f5b002a149c2598d651eca036478091230f9e1d4c42f80ec802b3d6c0018f5f1ec213840708f5d1eca13bc416882b218e20641cb88e50f9e16ec9ec40038006380c00a8efb0082396c0cf803701de03ca001cf5d002a3bec0388edd03a601fc026804709ea3d8426f80031eb600e406284950a26017c070876880e3011c27d8cd324f6013401c8071019a174c48081910032028420982a280e3011c27a8f6100063d6c24a8513002a3bec07084df0082396c02d8f63015e076430281ff0a6e06644168edd218e0294407404d808e13d47b080031eb6125428980151df6038426f80411cb6016c29584c31ec602bc0ec860503fe14dc0cb819910523b74318914f1d3d011e00a8efb00063d6c02d80471ec20384026852b00e101360238f61002a3bec0018f5b0082396c05d804d0b16167c7ae8e9f0a2612548f980c1a04a3bca026cf5d009a3594a3f88fb01760054020837502d21794300404d808e3d8428980031eb610a402f804d017617bc00a8efb01c2010472d803f096e016ca548f010ea6427c3c5880f0df20dd476e807f01fe074c0cc889d0302467c39d8fe30aa60c9c30b90588177005477d80471ec203840018f5b00b601c67b181d90c0a02bc0ff819711f6359425180711cd502be7ae879f0176013402d80031eb61e8c87294a91aca431c7b180151df6010440780a50c62014e0898e9e809b000c0468f5a808f00540798efa802b010472d80031eb600fc01c8cd3008e380c00a852509ea44c47ae849309663d940298f67009a1eb2029c4f50a4a07f40df93c509ad01366b2805b29f100567b08f5d00b6000c7ad80151aca52a43ae883121ca037402c804d008e380c01c80531d3e05648e6815d00323b7403f80af03be07747b18f59082a0302057c51300063d6c01c90c905c203342968f67094e0ba47a684ef1ea202ae26f930880a7144c026805300b6000c7ad80151aca52a43a9877921ca037402c803908823d8c1ba80c11dba0b8403f81db2191014e02080af1cb500560238e0300063d6c01c804300f6124c7ae8f6500be10a428980150256014c24587cf0a5a37a40558f590ef203447a880e305ce23cc15a93a721563b740cb81dd0249034602d80390336370474f84411ec502ae21488011052041200ac039008e380c021807b1eba144c0018f5b0852017c7b284930082396c26f80a30356065c76e807f01fe005405581df03b63d8c0d98e9e809b000c7ad805b01761d4ca54804d1ac902ee2c580031eb6427c4078f5c809b162c0238e0300063d6c0208e5b00b6010c9dc84931eba3d9402f8429101e144c09584df03563b7403f80ff01ce005474f81df0b3e3d8a023c0030082011c02680bb006e065c80840bb8a4a12cc8988fa51c9d013602380851aca03446b2858b00063d6c0208e5b00b63d749b3873f0ea6427c3bc91f3017611a49fb8824808f000c0208e5b009a3b740ce803701ae4d9c02080031cb6013476e819d006e035c6b28f5b007e016c023889b09be0ad40a840d7896616dc1198208809b000c7ad80411cb6016c8e68e9f01fa0dd47b18f5d08d211042c78783102647cc008c4971ec90036220858f0f06204c8f940038082396c02d80031c0600347ae80111ec200dc06b819f033a3bec76e900f1aca380439f8753239a3a7c31883751ec5004629284ad02fd000e21980411cb6016c01c801109f2013c0518197009a3594018816f092612b47b080dd00da1d54849800308fa15bc09380af81fa03fc74f91cd1db9000e027803909f2028c865946d000606c49db85e5015d06c60b78493095a3d840268f5d1aca037402288890a263d94027803909f2028c295852d190e3d9c3e78a750cee1a62057c03909f2432c02780af014505be027803909f2028c865843329b611da057c3fb19a61c82044d4fd00d9014e0208e5b01fa03fc74f8edd239a014c7ae40379eba3d840208e5b006e144c0448f5b09ce12540574089809a3d840208e5b006e016c6b28e6d1eb6380440480470ea61d7426f84e30f1620c47af800d02de3d8c1ba8e791dba16ec3fd80891df505be73581e6802300e427c90cb0162004495e82cb029f160c92740119eba013c27c803922ca432c219858b0082396c02d8493096212b42d38d651ec23d9423e803101ba144ca36806d008a))))) (q (q (q (ReplayFast.packedGroup 6 0x13249d994db09d60ffc1b18a4681cf16b420280d1075a16ec2d385ad01ce324c2f88b6b0cae210453f87d310921184a6d8b7905a208bc57140e78e7203442d385ad01ce154c60440e78d4a0c9439c8c0916d605d4420860d109225cc34540df81ae16ec06885a70b5a3234655855318f232942b58b9100162cec1d685cd1952183c82287d11a96418453994db15b5035e06885a70b5a035c62e8c8d0972154c07080df1722002c59d80e30d261aaca14867b195217bc43d86f925fe224c1938bc881c71c2c9d9872b07fe10442f78bc91fc60c9c0b6885114e61fc4a6d941915b5037e00580df167503862d6860d0c22245c65240df864a0eb437e85530972549c90e88950d2617bc3ef87730e61035e2d385ad0e72302439c85ad01ae002c58740d78e72035c33b85bb0b5a08445238fe529b61184009884d156630845d3887b1cd1035e2f885530e7216ec06885a70b5a047432b807116c21c143858ba70822176a068d4d50b5a544a062c02d0459030e2ae85d919460f646b440c18d461e4205fd0072602190205dc6410c76187411c40158aee005205bcdfd1bf2163c6e640af890a17da056ca7f14d612e452b40ab848e2802052c00f04221ed444584b91fba0eac5cc40a187fa493a037c747086101863e788a4805b00b41ca806100dd026610c90f880df00b42f1875f0a82010a030c4c30087080c08f402d87e600b418e804305be0b5c04c829b1a6a0182021c0430bc60fcc390802d00de0a6c16687e480df0c7436c83f305b628f404c8b170d7e15044774043805a0fcc2f185d30986010c39083f30db20c749df83ed175202642a380a0808700b426384c30ba6178c1f9802500320cec6ee83ed17522da414d809905be0f0c00c85e3249e46c4021402d805a178c1f993f50bad00b6016806f019102861f982db05be143414f891c811b06242f2928512d21b6418e87610f6e25644778729065a1afa045c00b167502261d4884700e3002c368406d88220ccc0a240619b6e1afa02fc0f10d85016602c89a080b728dc46040598e72269a02ad18b217e1b0a029c7390081013637086390b1101262a8824e808f17ac1fd809f00c20b72022c029003a0942021ce7117d901065fa804114b2011c0058b2313ca082409d811d17410106020804518ce49742d58c2f00862afc1fd925d063a421ca2286c318da14c4294843906ee080c6248c750e9e12e41218edf18e101162c580450b61011e020804524ba15dc0218abf185e19a4638831d04861f34350947a808b00dc92e404397ea453427b8b7500862ed419483770eea372463a8c730d2618542ac4043a4ba002c59184f716ea0ad41bb8037004227942d88a591a9604740f787f70fb228dc3cd88c1034e021c62440418eea31ca01cc785263a3a3201bcdc91dc2370a018cb47187d00561b883071629003605882de8007000c0f3400987ca4fca001c05b007200240ec800d1ec200dc07086051c0600c47ad801509be45940cb81ff00061e8a00ac0430007005400680371c063d7400193b91c01000e0018f5f085e4394863800d1ec203840208e5b00b63254023934b1ac9010e00680091ec2181407080031ebe20b429d4031802a00340048f610c0a000c7af851b03b2010472d805b08561384046800b007e038429b882d105e20143d2845103fe048c58940159eba124c01880151eb500c60018f5f085e00240068f610c0a038428d805b09c2022c29b8d65105a011c8638c94802b124c00680371c0600247b0860501c2076402d8039096201143d1882d002a07fa006c0311eb6000c7af80411cb6003470184e50e8a435c0248f5c801b00c47ae800d20364d9a006c00d0082396c0188f5b007e00240ec80031ebe016c0218555218e439403688dd008e3592024c00d00063d7c004851b03b2020c02f876b0087034c06c8e0320363592006c0431aca00347ae80478b1600242f78041014a163c029404380623d6c9b280311eb600247ae805b0082396c01f80ad00da1d4c0018f5f0a363c043188e9f00863d4435c81a8801b02b40208e5b00623d6c01f80031ebe016c0068d651eba4d9c044400d801a3a7c0218f5100623d6c0018f5f0082396c35c8f671eba406c70184e51eca1d1492d87ac808700e417382e91eb246847b3400d816e0b840018f5f00623d6c21580411cb600fc004851b03b2020c02d80fd1de6476c3bd8819008e35940838e03001a010c7a882e31e9a0a0416684872155010e021820f00063d7c13c8f3104263d341649309055a137c33b84bc801b010472d80fd00063d7c28d805b092600347ae4047a0461d640dd40318062401c6b28f65093e3d72018c0470092000c7af80090a3607640208e5b00b600e402c803101b201b43a98759213e1ffc05f87a505c207fc06685291ece3d7421788dd27d617c434b84be8093401c6b240478082396c0cb819f0fda380a00ac19700aa4592008c8b31b6a1f12004c0091eba00540088f5a802b00e40048f5d009221cc6b240099ec600540208e5b00b600e402680711aca00c406c806d0eaa435c00485270a96137c27f81288013016c0208e5b1ec601c46b2803101b201b43ae88310ea643940268f5d1ec200dc701804f008e3a7c0ea8008808f3d8c02680371c06013c7b08015008e1e647ae80031ebe1464217805b0082396c0388d650062) (ReplayFast.packedGroup 6 0x18e07988470c8601a403180f9221e090c18e8457030d03e602c8643108e018c5778069166a19a418e8b1323621b0c2d585ad163a12b4594815d008205242268ea10c963ada079cb0700d248d4080843901e62c4c2d680590d2a082407c40f3a46a01a40808439142a03cc59786ff02062ca42428107166a0464020825b07e6031c0c8817b1ded041e03487cd0201040e0808069020e2cd421e8102820f01a491a86ff020210e405891cf020e3f740798b2f04b6423c02041078fee02c4352820b03d22da421d410180d227c458e92350c863f7430a8275020e2c4c2d585ad02022ca43878040820f09d457786fb1fba185458e8103166a3db4431886f10f2124c0349087063a1a4c36190510d6e4c5c075848505160b6c0588b288207124c91a86ff00d2190ca3685430486443c18e818681f3010409d80f91ca9040659a85ab16520164034946d0dfe124c15a8aef0a8605740a48ea50486443c74e84b1095a34fc0b38ec880d3490459d8377007300e402ac775166d00e601c8b3524822cec6e486ad00b6490459d8b0715063f7430a857715de37243498069018e00843218ba50dfe150c02a90ab28221704141405595063f7430a9241167615dc5778dc90d262c1c03480c70042285458e80870d2a01543218ba50dfe150c6f88dff0c9637e2034cc190ab100e60818039018e0404010810315de490459d8a83163a28540438b0700b2082434a81070b52019c594815d162605243348068820f010409d844d01f200049b48e4c80733f7430a924116762a0c2bb8aef18322c1c02c8e8d0ab200e43f58693165220dc2d591b30b520d2a081cfdd0c2a490459d8a83020651bc58380c70aee2bbc60c82030ab21a4c2c04103a4822cec0798b2f1fba285408180c702f615dc30a924116762a0c5778c190df608f43f588810aa2154c02085a91651040e9208b3b0dfe1d346db8103020b3cdc51b4103a482230459d4101a48203fe2bb8b3a81fb005c15d40f38dfe1d8402140ef87e60c5c3e5403f845e1844193829321ea3ffc19c87d70fa200fc3e1887b0fce0b0415f867d0d02478406a819d09ca0bd428e81dd219903b6a94867281c74ce49ae941881bf094c10440c7818e2d2c07e800b15f234c406f8971179203fc4e040df81da027604e801701e62d2a04ecba301de2e8c04e809b00822eb4005857715f22d2c5958d310fb220ec4e0944b079e21747938bb9177a111c2698bb0813b040406f822b00162be4320843f013601042bb8d31262a270204dc0e31792037c5d6800b15f2026c5a586f7075e1dd45e2866b0e2a228c3e993990956046c7e5409b8136197406f409b81c616dc06f8bc501c62f244cf80170de61c5445187d3013608ac0058af904860d1c08d83c517620d04367947d04722e94a3c8849013a0abc5e3817913823fbc08e8bbd1b7e28ba071c0e301bf037c080c9711791037e5e181010aee037a063c971018d04064b88bc90aee25c45e48bb100162be45e18bad1382197c5e281010c1e19a4020812103e504064e080e317862f142d485ad175a19a45dc8bc516962eb4242853281c716a407189c081ff16b42d5804114ba2ee207ec00b15f203ce1d58ba281bf2d2c0058af901be2f241d783f681bf002c57c8d3116962e8c1bb8bc701be2a748438fab063a2eb42c68a2f210e1a4c18e8ba300162be43ba89c1178a352c33488590fae248c0a483bb1771037e0058af907564a8c117877513822f143348bad0b5a16ac06f8bb881df1cdc5e440ed80162be2071cbb90b5a2eb42bb947d01122d2c0a48619178a12140059479174a2be401580e30fa2352c517877d27322ec42bb8d1d178e08745de940302ba2842071cbb9169603860a486fd0fba20fc2cb83b881bf0f3c02040d788ca151451240d1926a0c7422b8fd2818f15dc5e440359a1a125c687402f805e00d4711408b9e523c8424c8d5880cf16b40458ff101be16b400585e10dda019c115902901ae4a1406392e30a8a12b40a040c78d4a29242fe8b690d79019e2d693b101a23ec4038800b246a019c063856b0795031e2f0855d01a204741a387d90f36069c0d1808502f21a9c2ee83b5018d019e2d680d11f620824038800b246a169c071873914e604741a38e490fb2161c3c3817302ee03840338ecb0e45038e2d680d11f620824038800b246a169c60d8c09148e047432b83471c922d843ec85871d961e6c7868b47034e3c4c04284e70d4e4e9206fc00b0aba1bb423094db0262037c071870b13623b2c3858761019a2d1c2b58a3700f246c41418289043a0e0c13186e7005610dc25a40e38b5a01c400585e10aba03442d38f8f0796038474c8eb313620b1c38382171cae3a7c3258eb081c3344c39c8cbf1919037ea6d84610b5a002c06bd23521c608bc566408b8b5a035c06f808b0b4e16b406b80df191a154c5f584b70b761bb40768b910ad632ac07087750e16038c6548693242e1be433d83231f8d03b606885a70b5a32340a485e70dda1c843ba8ca918362164539823108c22b6c5c58ca481bf2fac25b80d10b4e16b439c80df1812039e09f8b6a81bf1ce42d680df0ad62d8206fc5ad0eea395c39c8beb096e16ec2d386ed24a218546048b610aa617c437c870b243a0c8c90b93a31f91035e2d680d701be039c92885ad0b4e101439c85bb0dda1a946048b610be2)) (q (ReplayFast.packedGroup 6 0x824027866d00e21c24005855b1cf63b3c051804b1c92078404888b100f63c44056811d026d012e028804b015702c43fb8b6905bd02460518e7b03520824027866d00e21c242ad81e111623c443fb874d015a2da43b780911c7d028e73d81a90412013c33680710e12002c2d3855b0dda02ac37194bd014630cc19d8153116201ec78880ad02ae1cf471f40a38016013c33680ab1cf606a403882091d9e169c72480d9277203fc09b811d0802028a09bc25515f5028e02780b11e16199c46780a281ff19b44c781630222055a06cce3f276102ae376855b259a39ec02787090016169c0588775238206a4104866d00e222c47888f91015a24d463d8423031a38fa047d11b05bd01ee33680710412003c05581a91e21013e2d394db026e01ec0a785a9011e013c388855b0dda39fc10d82b7256603fc06c827900be4c0206cc58b0412005c0aa8f151b1a3ebc7d980d91f5103fe376855b0e22013c047814f00f604dc15b820119da40741c580b104da0c5412b8411045203fa0aac209133e06a40458314826f01ec12081c30b0a156c04786ed0c461c442f085e904ce01ec10d802b02aa0abc1d38411032101ee2d3807b01622c2203dc0b1119e02c404781ab029e16a402787110ab61bb40dd94c3065e0c5473f8137003a082403d81be8377053c047804f0e221bb463d8e7e8367345446540d981b20e720a7c0b1029e443a09bc62b0402006c112408f8b4e536c04740df85060e0c144408f811e0cac19b83350666013c05881372062012c884408f837a0cd4199804f0162156ca618fa5011e090406f80ff863a1f8c16d40dfaa422384361408fa2124ee418e8b3e809f06ac06f824103761b8c06f801d0ab6078440681c1053a16a419994db0016005c19780ff012223ec02785a70366072434591990e22005c32c8385011e16920e4c01712a2400ca0783850cb10706346893b0d2103fe06f80b1043d037ea6d81bb066a0cdc05880df005607042d486e31b761a2c2d3838b0666002c00b832f01fe08240d981a9039201ec24e41c98d723f6203dd3b91eaa01ea0e0c1bb066a0cdc06f802b0b4e0e2c005855b1946530c2d481c1066a0cdc01580b10dc65164a078393099e2da41c28efe8383005c199832f036602c44968337066a00ac37194590a5646f40588711002e1cb45b4820903520e0416f818da7722b0206fc5a703761b8c19a8337031a073c199802b039203fc0de85a92412037c19a86e3066e00aca2c852b0dc6005c15a8b69062a4c6c35281411b5e2c340788b15000638fc6bc856d0382148a0e7c0b10ab617a4a6181cf1b760b3434841c9837607241c887110e5d07263888c38838b0d0402a418d83760cdc19994db031906ee26e81bb035639fc0e185e90bc2064415782411a81070e05886ed0e4106ee0d587110162156c37681c31a860abc0dd855b19463e94a6181c90321070e2d485a70356002c058855b03c206f465194c301be09740e193b91ad5070e00b832f036606fe0d4808a837b02c437681bb8b061c820d9cc3b18d22c6c5d78c430f3a29420d5c0b10dda23fa0d4cfb1116d028602a90f5018d003638587f7146e1af4006863b0c8202ec371815503565222006c1410fee28dc36180eb01e21af4349837f174a15dc0d486eb001a43e4050833308224bfc1aa842d1a4217bc2fd860d0c7205e418c914f069a06cc13281bb157906ce0de89e281431fdc51b837f174a050436180eb001a43e40d4874101e21af43498efd0eea15dc385800b0dd606c405081b306a230e419b8f3d0bea3a6c2f7860d055e0d340bc8205037609940deca010b8a27ca0ddcae30b8a2b4a0d9cefd06ad028638587f7146e0dfc0d486c30e8206c40a080eb001a03d4005815506a20284a348ae4836317ec5d588d2801b1c2c37580b1001a493c11d94c70c7210b41998db08143002c2f680a083571ca482e41a99d9636dc3fb8cb4834f330c39041a38cae0734020419d8aa236ca00cc019003a135c40f419b85b2440c14141998e160fcc2088ab925fe09bc39640e79086039c2df81748313370c066872d05f61afa0c0c2fd0b2905fe0bf8180830f1bfc745418192ea26440fa899482ff28241468a0282ef02dc45d82b91e063c142c78e8282e729c439c8a4482df290c39c8a6e82db20544e4416994da1ce452041679b2e358a0acc31729c9049e224816702d216b45b381270cd22e340608b8f06722dc469881590026288a0b4c041136e049c4974167824e059c511863710da1f6c0ac8346826b04d45c8416796b2059c2d685ab008226dc1e78b7c82cf049c5b38167068e1f5c43490fb267a2e340608b8e82cf26dc090804102ce004c0634167936e0484020811b0dd20c9c1e685e9024e10649b1843f171e530c7fd81d082b304744db4151a7f2135a0a2c21d07f905063fb813f9d96033209dc739018d04b601685e702a604b423680c50a0a4e6c265408b8c16022a099c22b069903160628e94826310d4182412b8cd212a2094c3fb065903fe2ae80fe824f005c9494125914e4e9208fc5e307d104665bf8132822700941b7410f802e1ed2083c6eb04fd040e36d831082030fec3a740ff804e133207cc2430f9a0d32068c9350486536c068406f80de3472079c58308e90156031805481af035c206406381e6018c4cf80fe80c703cc0318ed91675) (q (ReplayFast.packedGroup 6 0x32c33480970aee049c117816302bd049e04b8037019619a41bb8847075215dc0b5812715a24adc5484127812e00dc065866906ee211c1d4857702d6183c0aa88c116da1ce4093416b98222aa450f8b56819705ac0058b31019605ac2bb8b8481970c94065816ba7161aac360901502c716a403140cb908e0ea41bb8097006e327c567822f1182032c19c415f93262a440578ac8807f00fc0af8b05143e304201fc00515da24545c3803f1691057e0aa8fdd15ee0ca42ac4155845e4d1c59541539662303c5df8c9f159e2e1419388c282833bc47cc8d151d760b947b54137826e07c40f78c0a826f27340fa89ee812f025c08bc1090a824b8a084cb69118103fe5318a6914ce04ac5294097a5c6018c01b84930eea012ca6d86ff0dd215dc85f9015210e0c741bb90c1074a152c3499285022603c40758583298e198c045828b04561e4c98b92c1012d03a62a5910b2181025e87d80970197112462a4097a5fa43ec64f4063812e018c06586ab05de4d62065cc970e72303a031c00b019603a403140cb806e19a4065844b058503a639c8b04806f34ec01b40e582820c8475340379b5a00dc7f840d399321ce460840cb92c62732037c6a500dd030e358800e816b166ca2e406b82d601aa03dc38902ba43bc8dd807a80d7034c0cf81d91a9e01aa059c41120cd025e0298bf2812b1bac390834329620f6c38640478236011a043cb211436021c54340839fba2c8450d8b3315f63f34543407f985630ec62383591885017e23686410c7648243be8add01861412002c0050e6e017a03ec5c90191017e49b8735000b020c462800b11f2001402f807d0f2e1f546a58577121901f604188c5001623e403e8005023a01fc0d240838106002c046800503de017c03f807d023a06843cb87d51a961ce42bb8918811b1ce402a4081995a172c97f4005800a23ac002873911c50016002805f928a1ce44b74005800a0fd4374922d00be020c005808100be1ce402a896101fe0102041c73911a9020633c800480bf0014374805f1d8e24c202fc005001623e4009892b01fe2312002c05f0dfe020c9fc808d000a3ccc50294a3012a02043338de8812b1a1c5f44081819a005c1b3807f01021fcc7718b6301ca03a41c48387111d0016046808300be1bfc374807f01020254002906b041602cc00583650fe650c404b8dc28167005c1e38ee2800b023402f8083012a1fcc9fc86ff00161ba405980050bf64ffc88f901f012e2bd4a944005811a017c04180950fe602cc002872927f21bfc30085e5016a33fc04b8188816b0ef4374807f01021b9c05a801707023b8a05ac08100fe3bac1e98edb0cca24f43288ee48167020c02f808d012a1ca4040807f1dd61a3403f80810c4224f477286471dd102569fc86ff0dd201fc03e8dd517d21a24343906b210a2ea428b85cf012e18046ef8ded255238746f3408d81061bfc02f86e9011a2fa43438a0520d60984842408d8106032c9fc86ff0dd202d4059807d010202342e983750ba242240ca92e5073e13542c592cd1ba2042433b85eb0e421a0c00081ad1c2637cc779869d0f01023603e80811e66528c20b8017078e3822041c05f0dd2023404a811700be1bfc03f808301023b9c5f48301118e020c03f80811dce017c37f86a517d1045e02f86ff00fe020c04081171dce082c5f4411780be0234065c6e9012b06dc0dc8720811b1bfc374808300fa0204707884517d20234799906b0ba23814181408d80fa020c0408e0f108a04dc969405f8dd2020c03e8081011a0d840a9805f012a383c4228f33140a528c0ca863f004a045c9d582b2812b4fe402f8361011a1ba404a87f30dfe10e4799863f09a9025602f815306c246f4502405f86c21bfc0a9808d0dd201fc03e808108720254295945712a2180401393a300be065400b8de11bc646f41c0906a812b1bfc374884525ca174437380cb0c0216a40058094819701f404180811c1e032c29786251c5e389449e86471c59054ea378361011a1ba40a986ff27f24ffc26a82a102aa0f8c3f9415587de26bc2968b6882a7023403e815300020d8404180811c1e21141f282a1108a0fec374807f010601f404090671e6641ac2f786930e4206bc6fd815511a2232436588da82ab020c03e815f0b3e375a0a9c08d02a605544224137878e04da0a9c361011a4fe40a94155836a1d0a0a9c4d916d20fba09bc0171c3502361fd86e927de023400594db012b01fc041809512c2031c020805524d6418c69e4095826e025439c8930812b01fc041809524d504de39c892a812b34a442887f11a7a1ce4490408d826e1bfc04a809f07f601fc0418081011a056411b93ff1dce0b243b7414f904e1fba09bc1b90e8503fe090929081db1a943fb885705d61a3c11b880681b3279c056c7350147002c02a822f0e2603f4056800f0cee04d41928409014502b60058055045e005c4cf848d11460242051c7350e6e1c4c60b94d924a102464cf80170e2a0a44362934680f704448f4403f807e1e52025d4db00950146038866d04123c540d482991311012e025804f00a21bb420f405f801603b2028c0b1119e012c02782371f1e41d2025c5a9009e003ca6d8709009e02c42ad866d0412012c91f80910fee0144a658109032222c43a6807b16d21dbc02f8162812302c446740518162532c0c7404b8352) (ReplayFast.packedGroup 6 0x360068096814713dc046c08d17ee02bc0058b01045e2a9418e822b00821dd45fc8b5307aa2ff497180a3096627242d5828317e23f9c32b8593147102363ba8bf901662ff405180d10aee0ddc06b8b53011a2fea059c0f9012a017400740af89ee0f545fe8b3d09ee0f545fe877517f22d4c37d860f008202bc3348bd30b56002c5f889c9160205240d183251472039c5f985e50e862a9483087d10fba0df432580e0815f13dc5a9877517f2183c319800b10da4ae458040a58fee0422051c57716a60ddc5fd80a317ee0344052808c81470ddc5fd800b160215dc5a983250dfe1c644e483a917a619a495180a3154a2fc4843831d01621a4c49187d71a9628e421c8a8d17a601045f185350aee2d4c1bb8bfb02b6023476f80d117ed028e2c580ae811b010439c89c900162c041d683250cee0d9c0078bfd0dfe2f8c552808d17ee418411787d70fa20ce443d87e7103a038c2d58b9d17e200840d18a38811b19dc1b3800f17fa1bfc0058b01139201043ba8dc9005e1a4c35780b70dfe00bc33b85ab0145004602983770dfe00bca1b8847075202343e4800b1fba1ce409081cd1916282c00880d2811b002c046820306ee1bfc01794370166004405bceed0b6102ce1928847075202cc11586410c7a10fc30693fd02421ce4a7f89ef0df64e32059c325108e0ea41a087d10fb220ec059873910ba3c9c6298447006d02ce39c94d313ee27bc37d861515b1029637f802f00b5028e0449437002201fc5fc8bd317c6056c5f985351da621fc44187d5104e2de4a0f84e880ff0c94090911528564ff2035c09500ba003c72b94e9012a0174007807f00d6028c2028acd014a025492840a5812a10fc320822b16f21f4431d861d0c1a1b8403f805d001e41142b885511fe246cc2fd80bb0d26177c3ca818b0271028e03f806b087e18ec30686410456002c04a805d001e48d45bc87d1208a153ca85407f800a4972035c09500ba003c202832500d6494430a90ed2a1501ae04a805d001e10141928fdf00d62a3492883250df61854179935080d7025402e800f2761018601780cd1b861af417d872c80bb15dc00680050b6500d64f38acc80231c2400685631ce62a348d9931f0d5e236420b915d0316041c0668249146e01d401a4005800a1dd400682030b52004419086c301e219b474b40118fee0332002c005002200ee35e8ff31b8500d631e861f1e323942002c0050022119c8148a250d7203dc396872b05f61ee2008c0110b6d00be3569161243500466e486ad146e00bc01a86411b921ab431e861f28fa004404a94df08e617a42b480130b5a414436180f120ce3c640c340358bd20014a3e8847002207b423985871d3609dc10182391b921b0c6e28115039500be42387750b5a004404a87130c5a082401d91cf2996160c2c286410132005413d941100fe4144067936f20ce2234030802f02ca00d43cc805d006d00d6104808b02fe076401a402f841231a4045817f03b2189c01a906911ae028c829802f00d6036c2408e2a80ff09dc423403b800a16b4008809500160ff43a6803b0afa4574026807f064203a46e186ba80ff18f423990510d8603c46e9835f01663942026c47328fa30cc74d403b800a002c1fe874d0e3e0824a3e87750b5a211c008809529be1c4c316863b0c822864370804d059e40748a9801504f609dc8178f1701f64144361831f202a033c030803b0f3200dc634805d8be215ec0bb8ab680770824045817f03b200d4051803b1f423e2c15c8e2a8077050424c805d0076344201ac0350a3e127c24b8d671ae6192c05c403580fe029415c8035094a387a052cf95094a35f203fcd75094a3e0a030c20900c23654045817f00fe3e2471482b91f3d01fe24f84971b350186104879918d215ec6ab8f2d0cea02da008c0950016233c3be812d07f9001638386ff012a1c2c0078e570db6245c0058ec50c7618f421f812714ea080c1b880050d7a1aec7688277014a0182002c7070dfe1c2c0078e570e12002c349872500fe001407e83b3014a0bfc0874005801e395c349807f0d5a004429886b922623fc40028c511926428c94b8ed2800b003c03f9251090a18540929429017a25ac2a985070b7a17cc7cd8fbf000a3c8a03fc799188e185403f41278db651f431e863b1d8a025400594cb04720d7c0a2405d80ba126428f84291aee398c10a812681473dac6d48d6c812b028ca58917b0d4a0d0c904846d12ca0edc364834329621c3418085e1012a105a051c61b0c7652c48bd86a50686186c37580a30e120bac00689650602105c23882a91b9d028e3528dc90c3616bc31d84ad14a902464cf80170e6e1cd40058ecb00aa052c00687f7182a028c555804b008202441a4822b02024f7a0a5c735133e005c39b8c010dea1c52030c26b0d720182008c6c304f209dc3d44005800a004206dc00501b5051e0029178826f0014a994127800a426a07fc5b7009e16e2065c3fb0bca4fbc33f86d51a5a1caa04bc3f3249e02040cc40698c06428a01fc16300d20c8401f80639b86281201fc037092601a406586ff0016025c316871907520ddc13e83210aee018c106852103f2127420381470b0604dc07f814b0d76004c34981530cd2183c01f815e81ff124c31693d5219603fc0098ed681974d6413889dc80d3025c00580cb160a1ce403440cb806e)))) (q (q (ReplayFast.packedGroup 6 0x192432580430642014c115828523761b4c36c83a719ea2c5c3a440538dd201c4029805b04ee332c3258cce80b7000c3258cde80a7334413b8ce480931bb4006404384e209cc17c871b0e3a1ba437686ef00e232e402182690036009409e81a702ae33140b0800d2a25010e13882730dd201c465c826b199a00cc67283210b16267c72b8cdf0c8e127c67386b900ca338c67080dd0719003e5f0800106290036389800d24a200340218ff50c5a003c04888a310ca3b643898a212a2e2f8401b8fab114d010e0598d44801b010c1ef800d00a6016a021c00d00a6016c006800b00923b2c21d831d008628da02dc2991a890126197822b0122228c3e980170e2648d49ef897724b9003606187130046002c04888a30fd20034765820b07be0ffc0248dab00be092c14592350e6a016a02fc6a51d96215c2f287610196033409480b880ab015402dd1e1018d012600683df00de00da021c6b3090501061fd8c830edd00360208091114621944cf87130e6a1cdc92e9251001a3514510938117c210fc58c8ae6801b1cd404888a30fa6005c005800d28d604cc050404180ba00de4f380ad1a89008e385802307aa1bfc87180230e1601ec0074023806e008c36e811f0085008e37f870b00462e4437f870b29cd008e37f87090092323402087071cae1b6c0118ca50c76018c21f8cab0c2a01fa011c6ff00921c24646804100b60c943838e570c1e008c876404980921bfc92e40498092016c37f87071cae1b6c02f863b00c618f421f822b207620f43ed8b2b00fe1854613405f8092017c37f87071cae183c75e807f8a9e016c19286f126a1017e37f8a4e80931bfc3849504806f016c37f87071cae1c2c38486f10db62ac4024803718d62e04192805f26a2183c30a8c8f00c6324a02fcc51087e113431d8c8e806f012437f870915621c2c36d803716f62e445c48b730be2017c2b9883320be3f9482584b71b4a2e6202fc43f089a18ec5ca403780921bfc3838e5700be01fc04a80370256315a04ac6ff0e0e395c03f860f00be016c19280490e122ac437885f1243a12dc37f8da50e72084203fc6ff24ba025401b849300fd025637f90e30dfe016c19287091562025437f86db0e0e395c378863b087e4d4430a9250812b1bfc02d805f0be20c94024870915621c1c72b870b0de201fc9048ba5087e116c43a935120ae040c32786451ef5017e02d80490dfe1c2455887071cae1bc436d804118ba017c3078615194a32ac03dc6db00c5017e1929351087e113431d8ca480931bfc3848ab100b61c1c72b800b0e161bc402f807b013202d404a80411722329464d804915b61c9c60d40b5956231ac5c08c85191e0c94822889926a21f44419884f087e15d408d812314ca181c1d990611595025637f87071cae017c03d80990e160254a7340998c1e1854657409580b60c9403d86ff0e122ac43838e570b4620ec04a85a118de402c64e409580b61bfc3848ab1064a00dc0ba951280f71bfc38486db00f501fe37f8f7280f7508c2d74063a9a2025202fc6ff0e120fac2d7404997224fec2d1884b107615d402494ec80b7002c37f923480a71a9404a866f00dd0136158854280731b9469595291b15005639a81c48003002c000401180821ce4051400181a200141bb85770002211c1d486ff005e080c30c8ba50bde00542d585fb1b92016c51b86930d8622fc728822b009a014c02f801100c600e4605832510b9018e03f8afd160a2bfca1e8fdc80bf017c39c8b57169e2d7ca1e8b5080bf2e345b78b83033a2e3a029c57701a20014029404d8aee03440028053002a16ac63486ff005e15dc068800500020ddc2fd805b009a00444da89b7137250f44d9404d939a271c4ea943d139d005637f802f04063bb400a4027864a2d5200ac0d100290006000832100c500063618001096603c405f40018d861af4013917b00021a949854001804e013436184f100be00042d8405f974a002c068947914be179c02f8776809b1b0c8d884ad0d8d009e01d8619004e03440008015800a16c2000c6c30aee186400a92090c76187437186e101a2190404c87170b4a48fc2ef8001009a0084097404da47e43541b5871f07da04ba000c63b0c3a482437085770c32005438b85a5247e177c0a185a90d8642fc068800b0c820ea4a6283a521b200840268053000201ec50e807f141d01ee380857915fa0c345a7400181a21ce400880391ede2dbc3c4800080a7014c046404d98d2022c380879302da26140f58986804f1b0c2568ba501a2005438b807b0c36347412c937b004e01342d840278e2e1bac6e7802707920614a07407b8d8642fc03d4015850e0054144407b8d8612b42bb8ba501a21bac05a85b504d2394474b8a350c721bfc7998005243e01eca0785b0816b1b0c256846d0b621c0c27e91cf01a2456c2bb800b0d7a1bac06990d9247e055c05a81c7022225243738d210775034e36184ad08da16c4381845f0b4a1b842b382390c790326361909105b5031637c835c815f110c18e824322060ec2018c3f3015e534436d861d005e02f4018872f11de2da436180eb220100c61f986eb250a0564a36872900622da430086c31cea012c83285ed05be09343f040bd8d7a1cb4525872a817700b406280c9274613049a440b996d21afa05bce93046a4502057c34f1269025e60287391911) (q (ReplayFast.packedGroup 6 0x1fac31a80e302420fc4928400d832e0494a6d811f020e008c92e803f0aa210949288069097200341ff805501a2438a02ac00b01fa018c91a8057064e0494090833904560c7419882d7010a0a2c276814f00a901a639c94db24ba065c083803f0aa2002c91a8057064e049492881230eea04b430a80c901a2036487190450df604844108069243903269288197020e00fca1e800f0aa2536c011800d17364b8a02bc13b022100ee01d805707e6233ca6d83f3063a032202bc05700760fcc0398413004605142f687610285051618e804082872da406440578826015a0a0d08f002100ee18e803a8273008c030403b80760c0402bcdb725c500ee01d82a10016015c1f283f300e6532c03e931f0b5d015e1509251007603448718611001e0a2c1f9803f024a4ccc224813910fe021443380568273184425c9333089211fa09bcd83026712e409240d38ac2034a087c121120e4972084d38110d6209c41d90a31896043a02bc05705bd00360068108820f00340834083801a020a043c00d010d04c60069512825b003472b4129801a2d0a093c00d2a19048e0068210821b00340864121801a3af208fc00d0461046e0068940822f00345dd4111801a2e9a087c00d189903e60068a0c81b300345b040bb801a2b6a059c00d1765028e0068a9e813b00345a6409b801a2eda048c00d148d02060068a3280cf00345324049801a28a2023c00d00cd009e385841125d6420c19983f3277e00c4039923b0102034c0c7400d816600346a2401582f254ac01f400d86f200340138015065e536c06c401581b20034a6d822b0532267c04888a310ca18cc36687d300160052013c0d907ee267c1e8833f0222009c1998047017601241a9404781b21754013c0470bc6036407c8027008e178c1e883f70122228c43e87d310ca22844cf80d90dea026c04e861127024cf439b843f04562ffc515885b206a003204ec09b008e04441e883f70122228c3e980d9013a43fc051409d81360fdc04888a3008e04441e887d301b2027487a80a394620fec05a409d8236026c08880d9045633f439b8a4481370f4408b809d07ee02444518835022e003c80586f507a21f4c43288a1133e0c9c87f811b013618449c087370e9610fc2a687770145026e1fb83d1133e0f74088873713a9011e08883d107ee024445188490fd21f4c450836709be036401f809b008e047c08785530c22184c39b8a4502f6412493890fd0b8e17cc0f282ed081612f440c87f4823f00341fb80d9009e009e39b8026813b1cd404e409b801a045c39a809a82230fdc06c831d0221045e01b800c82233b2c21d410f8dea0d6a004c2db0012071a085c0db22d90426841872f0e5a395c2f786931b65041e11880b481f302c403140c1820e030425084951c563d2415e8fa08183030407c849b1c460af47a24107820e042424b8f971e860af471041099f463d2c15e8e30820f389c7ce82bd1e8d040e0818f251e56125c78f410382063c8424d8f1a8207128424a8f28815b28d41418131015903ee2a8935481f33d0415e8e1e81833e6424d8f94812f03345d4927c809b0224013c02701f6300c077800b0aee2c0c5aa83250eea0ddc04b8c070c1e01343eb87d110d221ec3f39045018203bc3ba80970dfe08bc07190fb173e003c016803707ad03060778117154d013607789cb0aee2d540058b03004e03ec60190611a962a9c21c8a3a804f009c553804d13e2301a026c0fb18062f940138aa700162c0c0778577063a421c9718b550d260c9408489cb067208ac02685ad262a028a026c04d20a22aec075949c804f03e407780fb18062f9408181090182301c1178107004e0ce2084c44d0892028c2d6800e820f15dc077410381de040c2bb8b54820703ec60180970c1e2f9407781030cd2003c0058b0320c21f5c4348685089a16b4051410381f6300c0058b03045e4d1c83040fb800203ba023d0f521fe08ac02340f980162c0a077d51b1811013600786690eea025a001c003009902ee00180ba81cf000c1b240e1800641ca06ec00317bd036e001810a81af000c5ae40d38006142201ec0030079032e00181f6818f000c10040c38006263205fc003083502e600193a2816b000c9f740ad80060e8a050c0030f1d027e00188ae8133000c0c2409580063852049c003258d01fe0018ffc80f7000c2ce407380064a12038c0032599019600188a880c7000c390405f80061b9a01bcd6f08c61514725877d006e019a00ec01b003a18aa02dc6a50e55014e00182cf0745012604f80ef0bd63642021c003275d00fe02190330002267401f9032808740cc000803f181900ce06880048057000c38583df08224bac9d98dc30d5a420c7658333005a233c6db814d242e024c930845d0c02000c199807318be01b4113802a8007000c28185490da60182001c6c300061ba437685b280071dd401980430dd21bbc13e86d119ca337c001864b1db2395a019c0430dd2012472b805304560a148dd805b19b632f40198cbd0dae28dc287916319f233cc9538651071233ec67586b905e20794a88814719ed016e02186e90092395c029805b196e00cc2c58cd519ba127c35c8cd901ba0e342228cd680b7010c37480491cae014c11582852376192c324805b071228dc8b18cbb006633d46748cf10d720bc40f2813719dd016e37480491cae) (ReplayFast.packedGroup 6 0x11401c818104fa07e435c858080731b0c01c8282808b01ec02280c708f20cf201cc8c1117d007600185ab006e1bfc00087750016024c2e1847b00360cf40388377003900de00185a90022000c015c6ff187a39841d24029a08e017a012c00b25ee042c09e8029050500460018011005614842a48182802b1d8465a401180060094008906b24221b0433380e880231dd400186ff007215740248011004a00dc3fc87290d5e1d8400085e10bba027c0cb80cd0362057400a8053001628dc023404980ca150a023c00f050651fc078919300ea035c060877f1f02040c280804706e601243348999155e07ec56b40499eae381c85c8f34808f2a4c5478a8b02562a5a01cc0030dfe00440128037036216c201bc6ff0016039c0a84025804a00ae36180030dfe1d8451b4015a5c60054012c0030a8e1bfc0304015804a0052014c01b0a85009600181590dfe4b8c2a48761019900569718025002a000c37f876101d2029c2da80eb0082531c39940258022000c37f80010eea002ca6d855d0bc2027c67f85d900722d9200ac01100061bfc3b0910317d236c410c92e3012e03c4330401186ee000e00192510022005401286db084900961bd8025285e0dfa012c6a50d1613441bd8857054a28dc75385b6802b004400192510d4a005405f80c30db60dec34580250052400c4a886bf2422466a012c2ab208248848cd4015800649441f5806f21c600542db4011800627c4928400d845e43d43eb87d110f61f9c19380e28007009402b8405001a000c3ba812d006a002c8718011023600ac00a805501dd00ae8718615005600fc01b87d50da2418201bc011045e0a4c19387c10fd621fc16082bf047a506498b8e6901aa05f420190de805708bc193855d0bc222143f5887f047a1d5c7344011949a3a32006c0570006002c91a8005004a00d43ba812d0df60c9c01186150526497405e86930ab20db433e83ff10fe22042a8854f007e39cc0264003801619dc05790e3063a004400791b10d7a1b0c2a48003076208ac006811f246a049480980c8801b19dc00680b6802319dc05790e3002a124c2db40078eea3f9c1bd86db0c52150a001c00b0086438c3ba8fe7040609a41b8822306f64944001895b000e0c2c91a80110069009605a81348023015c11780890ed9001e3ba8fe704060dc4001895b032e0044021826904461af46e1801b0d864afc298837b24a200943ba812d21c6183c2a480f101ea547400791d30cd2026400380bb15461dc41b484490365000e0088775040609a4014802500363f9c001831d08b24ddc361400380221dd4005802b004600dc00185ed0776018a01ec10d0cd2042201bc00b0eea3f9c02190e3040609a4111837b0022006c054802b1a6e011c01180650a9a02f49288221007a046401b40478252049c0438e0a806f00dc05980810146115404d40378d261dd4096860f064e224c43d9339006900ae3ba820304d2088c11083bf0022006c054804321c63f9c1bd8029004a04b4307800b07fa018ca65803f0326136c041802b006e09cc02486bb0b06011c2c2800f20fa1c02024c6b90b06012201bc7751fce080c134822306f6010c8718221077e002c1fe94cb007e04b43078011003602a401484db010600ac92886bd0d2600dc059809d2a4e045a01bc32702f64c9c01a40118eea080c1348223044200441df80370b6d0046101877504d23f9c0218023005e088c1bd92511266008c032854d21c61dd4096800f0cd2420400840498d8609cc18d40438eea2e946d1402d802a438a015c09100ce01248dc80f8802b0214007800b0e1248d4015822b045e00d4025925d089600b4928804326324e2c39583ff007604b434980570cd23f849618863096e1f9c03f801521f9010e058806301564194971402d8162018c38487f700b62da40559065263500ae0158085001e02343ba8823025a219c87d402ba4a201a4016803f001648d43848085001e18b43ba812d21f619a443687db01b21cb4349813700864f940a0802b01890366034800b246a104401d802127ca0316062811d026103160059235068a0d1c19280fd016b1ce406c408d8e1201a43a6802d007e1fdc042800f05d6016c1fc823708421dd472381251a3e00d4298913101d604b422483db07ca38f487d806327ca21ac2f481c7107603ec92e40698e12041c02b802d007e002c91a808d025a420c1ff807f0fd61f54034407f801648d402b832702e250649f2803500fe0032046c00b246a0c9c016803f0e12021400790fb0cd2218c43593630fce21e441d801701fa038c39c8c4b006a012c046402d801648d4042800f10ae46cc2fd8e7324a21a4c355802d07fe04b402b90fb0cd2218c6c187e7096e43f40bc931e810b0214005923501ca04b430780c5007e215c8d985fb1ce6494434983ff005a015c193836d052600d402580b124ba038405a812520264f92016d251001648d4050802d119a043c9f240c5808e03148d8832102710316023925d01ca04b43078709010a0494090863510c621e40628107884a4942062c0c5189e3b4a072c0851fa21aac9c589d124a246cc2f78125007e0314064c04724b903166598a8520950216115800b246a08bc01a877501620564072831d0d3501a636890f480ab1be42c585af0926183c117862d064e4974011854f018a224c440886310f6))) (q (ReplayFast.packedGroup 5 0x242bb80150a9216da00ac001000615dc3ba800500121c2c00589b1186a157400a80790b6d005638580df0506017c13190a70635004e00080030e16002c00289b1002630d43b08ecb0e521fe426b80b9071e0e0434f40138002000c38580bc80231c2c00b8057006a003491a40098e161d8409f40058002000c002800781a20172002c001000600142bb802c800b001400080031d962d1c2d840058002000c38580148003000408286c280031dd40008009000a1c2c765805d08220ccc61a910d004200a45a38e7300ed00160048001000e0084002874d0eea150c05e86b90036007c02183711fce01846db8b471b8a03c400791d3006e022a002c001000e002401180050042080c37f90e30eea04b45a3800f0cd20142004c0010eea0fcc00486df0e16044c3544009801205641f980010eea109405e80270d723f9c1b882d68013056400087750026008c01780bd168e04041368e390e3203fa000c2030eea002c5a38db7001e007400082b5006201cc008802b20a21af406780f501d603c4349952f06620a2c1158009004a04b492890e30cd208fa012c22b001e1dd437f87191e6600940798047008a172c01440259e66003c1e680a11d22419c0458c1f0b3e00940b3803905e23464020402583ae1072004c07320a203ac198822b2a5e0a2c1f9808f0d7a1a4c07880f50062003c3ba8725082200ec96983e10e32011402480470026002406d8024808f011c0b94049a7aa0252023c08b02d2142c11f4045801e065c02284750e02036c80e40458b0a160c380402b96221ae4290803b0e6100761bf8da501ee390a000c0451b6e00846648b4720fa00742908001005605ca000c0210eea00ac0b780010016008430a828324de0f9c000800b0dfe11e438c901d001e011c036808b02ae05fc4c4866902ca01644bc815512f5011e37f80010016011a015c0010dfe1c640058021005600fc141804788f226c42bb85b102ae234a015c6ff001616ec0154029831e3fb408a80288057003c14180ad08f240740c78700803b01140108b47001e36dc2988775025a494401580f7003a438c01a93e51b3a0492015d2511b6e1dd40968b470016370c721910b1da21cac0158022808b36dc5a38775001603c46e18e43221603a4395812d24a2008c768802b919a04cc01f401d8eea000472c806a802301f427994528007000c008801d005501067578eab1d5a14647ed40399afe35ec24b8d7c803b000c37f801d0b320e9201bc989054e17fc0bf401d8fee000c01b80110dfe00740588b69239e02942f680ed0196080c020401d80061bfc005812f0b4a00743ba80490b56003c000871906ee) (q (ReplayFast.packedGroup 3 0x15dc358800100061c2c00b9251000e438c002840500ae003401a40058002000c00492eb00221b0c298800100061c2c017800721c61ac49288775025a001401f8ecb1cea2d1c300800f009e00f2004c0010006005c00886c30e1600bc3589251000e438c0058775025a2bd45cd80eb01e2003c33480090456066a003c001000e000a008c0010006001c00080030aee0c74871800100061ac4928800b0021002602b88ad2469001600080030e161d840028033146e000400180051d9639d4004804f002639ca004c0010006001461a870b0eea034c7658e750bc215743b0800b0012536c40f801901ba361a004c0010006) (ReplayFast.packedGroup 0 0x10006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38690 : (runProg 6 (evenMask 217) (s38690,get4 s38690 0) p38690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h64 h69 h76 h79 h84 h96 h99 h108 h112 h116 h118 h120 h127
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38690 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,(R Z4899 u76 76),Z782,Z782⟩,⟨Z1554,(R (R Z5618 u96 96) u112 112),Z1554,Z1554⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z6957 u116 116),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5195 u96 96),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1770,Z5784,Z1770,Z1770⟩,⟨(R (R Z2744 u54 54) u61 61),Z7189,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z395 1),Z4282,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1169 71),(R Z5342 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1965,Z6715,Z1965,Z1965⟩,⟨(R u121 Z3046 121),(R Z7421 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z621,(R Z4741 u76 76),Z621,Z621⟩,⟨Z1368,Z5479,Z1368,Z1368⟩,⟨Z2171,Z6839,Z2171,Z2171⟩,⟨Z3428,(R Z7650 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3671,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),Z4956,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u64 Z1616 64),(R Z5641 u96 96),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u121 Z2544 121),Z7011,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3858,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1058,(R Z5235 u96 96),Z1058,Z1058⟩,⟨Z1830,Z5830,Z1830,Z1830⟩,⟨(R Z2851 u63 63),Z7219,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z456,(R Z4371 u96 96),Z456,Z456⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5371,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u7 Z1996 7),Z6742,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7466 u116 116),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z4786 u76 76) u96 96),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1390,(R Z5513 u96 96),Z1390,Z1390⟩,⟨(R u108 Z2225 108),(R Z6863 u99 99),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3470,(R (R Z7716 u99 99) u116 116),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z4985 u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1713,(R Z5689 u112 112),Z1713,Z1713⟩,⟨(R (R Z2612 u116 116) u118 118),Z7060,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3994 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5271,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1898,(R Z6074 u99 99),Z1898,Z1898⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z7275 u99 99),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4461 u96 96),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5410,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u120 Z2059 120),Z6764,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3321,(R Z7539 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z693,(R (R Z4819 u76 76) u112 112),Z693,Z693⟩,⟨(R Z1419 u20 20),Z5564,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6894 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3530,(R Z7777 u99 99),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨Z1746,Z5741,Z1746,Z1746⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7116 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4070 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5305,Z1129,Z1129⟩,⟨Z1925,Z6546,Z1925,Z1925⟩,⟨(R u121 Z2961 121),Z7332,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z548,(R Z4623 u112 112),Z548,Z548⟩,⟨Z1338,(R Z5441 u96 96),Z1338,Z1338⟩,⟨(R u121 Z2119 121),(R Z6799 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,Z7592,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4852 u76 76) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,(R Z5596 u96 96),Z1484,Z1484⟩,⟨(R u126 Z2380 126),Z6920,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3583,(R Z7846 u116 116),Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z4930 u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R Z1577 u63 63),(R Z5623 u96 96),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u64 Z2474 64),Z6972,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z268,Z3821,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5209 u96 96),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1787,(R Z5797 u112 112),Z1787,Z1787⟩,⟨Z2764,Z7193,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z418 65),Z4306,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),(R Z5346 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u118 118),Z6720,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7441,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z635,(R Z4745 u76 76),Z635,Z635⟩,⟨Z1373,Z5486,Z1373,Z1373⟩,⟨Z2187,Z6843,Z2187,Z2187⟩,⟨Z3439,(R Z7670 u99 99),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,Z4964,Z859,Z859⟩,⟨(R u1 Z1663 1),(R Z5656 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),(R Z7019 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1067,(R Z5239 u96 96),Z1067,Z1067⟩,⟨(R Z1839 u44 44),(R Z5845 u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2855 120),(R Z7231 u99 99),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z472,(R Z4430 u96 96),Z472,Z472⟩,⟨(R u57 Z1248 57),(R Z5383 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2013 71),Z6748,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z3257 127),(R (R Z7472 u99 99) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z679,(R Z4793 u76 76),Z679,Z679⟩,⟨Z1394,Z5522,Z1394,Z1394⟩,⟨(R u108 Z2271 108),(R Z6881 u116 116),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3495,(R Z7746 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),Z4992,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1724,(R Z5710 u112 112),Z1724,Z1724⟩,⟨Z2620,Z7072,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),(R Z4007 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5277,Z1105,Z1105⟩,⟨Z1903,(R Z6206 u99 99),Z1903,Z1903⟩,⟨(R u57 Z2941 57),(R Z7285 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z503,Z4478,Z503,Z503⟩,⟨Z1315,Z5423,Z1315,Z1315⟩,⟨(R u120 Z2075 120),(R Z6777 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3326,(R (R Z7550 u99 99) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z700,(R (R Z4828 u76 76) u96 96),Z700,Z700⟩,⟨(R u84 Z1435 84),(R Z5570 u112 112),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2323,(R Z6899 u116 116),Z2323,Z2323⟩,⟨Z3547,(R Z7798 u99 99),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,⟨Z969,Z5031,Z969,Z969⟩,⟨Z1753,Z5755,Z1753,Z1753⟩,⟨Z2669,Z7132,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),(R Z4094 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5316,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z6574 u99 99),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7341 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z554,(R Z4658 u112 112),Z554,Z554⟩,⟨Z1346,Z5448,Z1346,Z1346⟩,⟨(R u121 Z2126 121),(R Z6811 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,(R Z7605 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z759,(R Z4866 u76 76),Z759,Z759⟩,⟨(R Z1496 u125 125),(R (R Z5601 u96 96) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2393 126),Z6926,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z4940,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1592 127),(R Z5628 u96 96),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2512 57),(R Z6980 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z285,Z3830,Z285,Z285⟩,⟨Z1030,Z5214,Z1030,Z1030⟩,⟨Z1791,Z5809,Z1791,Z1791⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7200 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4330,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1206 u56 56),Z5353,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1981 7),(R Z6729 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),Z7447,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z4771 u76 76) u96 96),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1379,(R Z5492 u112 112),Z1379,Z1379⟩,⟨(R Z2210 u44 44),Z6848,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3446,(R Z7690 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,Z4975,Z884,Z884⟩,⟨(R u1 Z1678 1),Z5666,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7029 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1074 u69 69),(R Z5243 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u108 Z1859 108),Z5864,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u127 Z2862 127),(R Z7250 u99 99),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z484,(R Z4439 u96 96),Z484,Z484⟩,⟨(R u121 Z1271 121),Z5392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2030,Z6754,Z2030,Z2030⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7491,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z683,(R Z4801 u76 76),Z683,Z683⟩,⟨Z1400,(R Z5535 u112 112),Z1400,Z1400⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),Z6886,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨Z3503,(R Z7753 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5000,Z915,Z915⟩,⟨Z1734,Z5723,Z1734,Z1734⟩,⟨Z2632,Z7076,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),(R Z4019 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5288,Z1114,Z1114⟩,⟨Z1911,(R Z6394 u116 116),Z1911,Z1911⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7299,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z518,Z4558,Z518,Z518⟩,⟨Z1320,(R Z5432 u96 96),Z1320,Z1320⟩,⟨(R u57 Z2089 57),Z6785,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z7578,Z3341,Z3341⟩⟩,⟨⟨Z704,(R (R Z4832 u76 76) u96 96),Z704,Z704⟩,⟨Z1464,(R Z5587 u96 96),Z1464,Z1464⟩,⟨Z2334,Z6905,Z2334,Z2334⟩,⟨Z3563,(R Z7815 u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3787,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1001 84),(R Z5038 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,(R Z5768 u112 112),Z1757,Z1757⟩,⟨(R Z2690 u20 20),(R Z7153 u99 99),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4226 u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),Z5325,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,(R Z6642 u99 99),Z1951,Z1951⟩,⟨Z3018,(R Z7375 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z563,Z4674,Z563,Z563⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨Z2145,Z6819,Z2145,Z2145⟩,⟨Z3388,(R (R Z7616 u99 99) u116 116),Z3388,Z3388⟩⟩,⟨⟨Z771,(R Z4878 u76 76),Z771,Z771⟩,⟨(R u126 Z1533 126),(R Z5608 u96 96),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2402,Z6933,Z2402,Z2402⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4948,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1611,(R (R Z5634 u96 96) u112 112),Z1611,Z1611⟩,⟨(R u121 Z2535 121),(R Z6994 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z3839,Z289,Z289⟩,⟨Z1049,Z5220,Z1049,Z1049⟩,⟨Z1822,(R Z5819 u112 112),Z1822,Z1822⟩,⟨(R (R Z2846 u56 56) u63 63),Z7205,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨Z436,(R Z4343 u112 112),Z436,Z436⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5359,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u7 Z1990 7),Z6735,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7459 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z653,(R Z4779 u76 76),Z653,Z653⟩,⟨Z1386,Z5504,Z1386,Z1386⟩,⟨(R u108 Z2216 108),Z6858,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3455,(R Z7710 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R Z4981 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1703 65),(R Z5680 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z7046 u99 99),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z314 7),Z3955,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5258,Z1079,Z1079⟩,⟨Z1879,Z5990,Z1879,Z1879⟩,⟨(R u120 Z2914 120),Z7267,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4446 u96 96),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 Z1279 121),(R Z5399 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2053 u56 56),Z6758,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7520 u116 116),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z687,(R Z4809 u76 76),Z687,Z687⟩,⟨Z1407,(R Z5552 u112 112),Z1407,Z1407⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u112 112),Z6890,(R (R u108 (R Z2294 u76 76) 108) u112 112),(R (R u108 (R Z2294 u76 76) 108) u112 112)⟩,⟨Z3519,(R Z7769 u99 99),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3757,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R Z5014 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1740,(R Z5732 u112 112),Z1740,Z1740⟩,⟨Z2657,Z7084,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z339 7),(R Z4030 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1125 u118 118),(R Z5294 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1921 u69 69),Z6430,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2953 121),(R Z7313 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4594 u112 112),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1328,(R (R Z5436 u96 96) u112 112),Z1328,Z1328⟩,⟨(R u57 Z2102 57),(R Z6791 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3355,Z7588,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),(R Z4838 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1474,(R (R Z5591 u96 96) u112 112),Z1474,Z1474⟩,⟨(R Z2344 u125 125),(R Z6915 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3569,(R (R Z7825 u99 99) u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3800,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1008 84),Z5045,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1761,Z5774,Z1761,Z1761⟩,⟨Z2735,(R Z7170 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z386,(R Z4263 u96 96),Z386,Z386⟩,⟨(R u71 Z1161 71),(R Z5333 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z6702 u116 116),Z1957,Z1957⟩,⟨(R u57 Z3032 57),(R Z7404 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z599,(R Z4736 u76 76),Z599,Z599⟩,⟨Z1362,Z5469,Z1362,Z1362⟩,⟨(R (R Z2161 u46 46) u58 58),Z6829,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3422,(R Z7625 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z776,(R (R Z4885 u76 76) u112 112),Z776,Z776⟩,⟨(R u126 Z1545 126),(R Z5612 u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2427 u63 63),(R Z6939 u99 99),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z783,(R Z4924 u96 96),Z783,Z783⟩,⟨Z1564,(R Z5619 u96 96),Z1564,Z1564⟩,⟨(R u64 Z2462 64),Z6961,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3808,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5201 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1771,(R Z5789 u112 112),Z1771,Z1771⟩,⟨Z2757,Z7190,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z396 1),(R Z4286 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1171 71),(R Z5343 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,Z6716,Z1968,Z1968⟩,⟨(R u121 Z3047 121),(R Z7427 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z625,(R Z4742 u76 76),Z625,Z625⟩,⟨Z1369,(R Z5481 u112 112),Z1369,Z1369⟩,⟨(R u108 Z2173 108),Z6840,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3430,(R Z7660 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4959 u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1623,(R Z5643 u96 96),Z1623,Z1623⟩,⟨(R u121 Z2547 121),(R Z7014 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3859,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1060,(R Z5236 u96 96),Z1060,Z1060⟩,⟨Z1831,(R Z5839 u112 112),Z1831,Z1831⟩,⟨(R u120 Z2852 120),(R Z7220 u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z459,Z4382,Z459,Z459⟩,⟨Z1235,(R Z5375 u112 112),Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z6743,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z3254 127),(R Z7468 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4787 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1391,(R (R Z5514 u96 96) u112 112),Z1391,Z1391⟩,⟨Z2228,(R Z6864 u99 99),Z2228,Z2228⟩,⟨Z3471,(R Z7725 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3719,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z4986 u96 96),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1715,(R Z5691 u112 112),Z1715,Z1715⟩,⟨Z2613,(R Z7061 u99 99),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3998 u76 76) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5272,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1899,Z6130,Z1899,Z1899⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R Z7276 u99 99) u116 116),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z493,(R Z4462 u96 96),Z493,Z493⟩,⟨(R (R Z1311 u30 30) u58 58),Z5413,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u120 Z2062 120),Z6767,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3322,Z7541,Z3322,Z3322⟩⟩,⟨⟨Z695,(R Z4824 u76 76),Z695,Z695⟩,⟨(R u84 Z1422 84),(R Z5566 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6895,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3531,(R (R Z7780 u99 99) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),Z5021,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1749,Z5745,Z1749,Z1749⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7126 u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4071 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5308,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1928,Z6550,Z1928,Z1928⟩,⟨(R u121 Z2962 121),Z7333,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z549,(R Z4650 u112 112),Z549,Z549⟩,⟨Z1339,Z5444,Z1339,Z1339⟩,⟨(R u121 Z2121 121),Z6807,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,Z7594,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R Z4857 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1485,(R Z5598 u96 96),Z1485,Z1485⟩,⟨(R u126 Z2382 126),Z6922,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3644,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z4933,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨(R Z1578 u63 63),(R (R Z5625 u96 96) u112 112),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6974,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩⟩,⟨⟨Z269,Z3822,Z269,Z269⟩,⟨Z1023,Z5211,Z1023,Z1023⟩,⟨Z1788,(R Z5798 u112 112),Z1788,Z1788⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7195 u99 99),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4318 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1182,(R Z5347 u96 96),Z1182,Z1182⟩,⟨(R Z1975 u118 118),Z6721,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7444,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z644,(R Z4746 u76 76),Z644,Z644⟩,⟨Z1375,(R Z5488 u112 112),Z1375,Z1375⟩,⟨Z2189,Z6845,Z2189,Z2189⟩,⟨Z3441,(R (R Z7671 u99 99) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z864,(R Z4966 u96 96),Z864,Z864⟩,⟨(R u1 Z1666 1),Z5661,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2556,(R (R Z7020 u99 99) u116 116),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1070 u69 69),(R (R Z5240 u96 96) u112 112),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1844 u44 44),(R Z5848 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 (R u120 Z2856 120) 127),(R Z7241 u99 99),(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩⟩,⟨⟨Z473,(R Z4431 u96 96),Z473,Z473⟩,⟨(R u121 Z1265 121),Z5386,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),Z6749,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7481 u116 116),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z680,(R Z4794 u76 76),Z680,Z680⟩,⟨Z1395,Z5523,Z1395,Z1395⟩,⟨(R u108 Z2276 108),(R Z6883 u116 116),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3498,(R Z7748 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,(R Z4995 u112 112),Z908,Z908⟩,⟨Z1726,Z5713,Z1726,Z1726⟩,⟨Z2623,Z7073,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z332 71),(R Z4010 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1107,Z5283,Z1107,Z1107⟩,⟨Z1905,Z6350,Z1905,Z1905⟩,⟨(R u57 Z2945 57),Z7293,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z509,(R Z4486 u112 112),Z509,Z509⟩,⟨Z1316,(R Z5424 u112 112),Z1316,Z1316⟩,⟨(R Z2078 u112 112),Z6780,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3327,(R Z7559 u116 116),Z3327,Z3327⟩⟩,⟨⟨Z701,(R (R Z4829 u76 76) u96 96),Z701,Z701⟩,⟨(R (R Z1443 u76 76) u96 96),Z5575,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2325,Z6900,Z2325,Z2325⟩,⟨Z3548,(R (R Z7801 u99 99) u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3782,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),Z5034,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1754,Z5759,Z1754,Z1754⟩,⟨Z2674,(R Z7135 u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z364 71),(R Z4095 u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z5318,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6594 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7342,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z557,(R Z4665 u112 112),Z557,Z557⟩,⟨Z1347,Z5454,Z1347,Z1347⟩,⟨(R u121 Z2128 121),Z6813,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,(R Z7610 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z761,(R (R Z4869 u76 76) u112 112),Z761,Z761⟩,⟨(R Z1497 u125 125),(R Z5602 u96 96),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2394 126),(R Z6930 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3651,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z4942,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1594 127),(R Z5630 u96 96),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2515 57),Z6981,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z286,Z3833,Z286,Z286⟩,⟨Z1032,(R Z5215 u112 112),Z1032,Z1032⟩,⟨Z1818,Z5812,Z1818,Z1818⟩,⟨Z2825,Z7201,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z428 65),Z4334,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5356 u112 112),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1984 7),Z6731,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3071,Z7448,Z3071,Z3071⟩⟩,⟨⟨(R Z650 u69 69),(R Z4776 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨(R Z2212 u44 44),(R Z6849 u99 99),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3449,(R Z7698 u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z4977,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1692 65),Z5668,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7038,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1075 u69 69),(R Z5245 u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u108 Z1862 108),Z5958,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u127 Z2865 127),(R Z7255 u116 116),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z485,(R (R Z4441 u96 96) u112 112),Z485,Z485⟩,⟨(R u121 Z1274 121),Z5395,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2035,Z6755,Z2035,Z2035⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7494 u99 99),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z684,(R Z4802 u76 76),Z684,Z684⟩,⟨Z1401,Z5540,Z1401,Z1401⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),Z6887,(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨Z3505,(R Z7757 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3750,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5004,Z917,Z917⟩,⟨Z1735,(R Z5725 u112 112),Z1735,Z1735⟩,⟨Z2634,Z7079,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4022 u76 76) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1116,Z5290,Z1116,Z1116⟩,⟨Z1914,Z6410,Z1914,Z1914⟩,⟨(R u121 Z2949 121),(R Z7300 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z519,(R Z4562 u112 112),Z519,Z519⟩,⟨Z1322,(R Z5433 u96 96),Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R Z6786 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,Z7580,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4833 u76 76) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5588 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z6906,Z2336,Z2336⟩,⟨Z3564,(R Z7817 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3789,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1002 84),(R Z5040 u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1758,(R Z5769 u112 112),Z1758,Z1758⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7156 u99 99) u116 116),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4254,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z5327 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1952,(R (R Z6646 u99 99) u116 116),Z1952,Z1952⟩,⟨(R u57 Z3020 57),(R Z7377 u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z569 u44 44),Z4702,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z1358,Z5462,Z1358,Z1358⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6821,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3390,(R Z7617 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z773,(R Z4881 u76 76),Z773,Z773⟩,⟨(R u126 Z1535 126),(R Z5609 u96 96),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2412,Z6934,Z2412,Z2412⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4950,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1612,(R (R Z5636 u96 96) u112 112),Z1612,Z1612⟩,⟨(R u121 Z2538 121),Z6995,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z290,Z3840,Z290,Z290⟩,⟨Z1051,(R Z5222 u96 96),Z1051,Z1051⟩,⟨Z1824,(R Z5821 u112 112),Z1824,Z1824⟩,⟨(R Z2848 u56 56),(R Z7208 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z440,Z4350,Z440,Z440⟩,⟨(R u84 Z1220 84),Z5361,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),Z6738,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),(R Z7461 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z654,(R Z4782 u76 76),Z654,Z654⟩,⟨Z1387,(R Z5509 u96 96),Z1387,Z1387⟩,⟨(R u108 Z2219 108),Z6860,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3456,(R Z7712 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3713,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R Z4982 u96 96),Z897,Z897⟩,⟨(R u65 Z1704 65),Z5685,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7051 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,(R Z5261 u112 112),Z1082,Z1082⟩,⟨Z1893,(R Z6002 u99 99),Z1893,Z1893⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z7270 u116 116),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4450 u96 96),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1280 121),(R Z5401 u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2054 u56 56),Z6759,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3317,(R Z7524 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z689,(R Z4811 u76 76),Z689,Z689⟩,⟨Z1410,Z5557,Z1410,Z1410⟩,⟨Z2295,Z6891,Z2295,Z2295⟩,⟨Z3521,Z7771,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3758,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),Z5015,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1741,(R Z5734 u112 112),Z1741,Z1741⟩,⟨(R (R Z2660 u99 99) u116 116),Z7097,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4035 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u118 118),(R Z5296 u112 112),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1922 u69 69),(R Z6442 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2955 121),Z7320,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u76 76),Z4598,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1331,(R Z5437 u96 96),Z1331,Z1331⟩,⟨(R u121 Z2112 121),Z6794,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,Z7589,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),(R Z4839 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1475,(R Z5592 u96 96),Z1475,Z1475⟩,⟨(R Z2345 u125 125),Z6917,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3570,(R (R Z7830 u99 99) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3801,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1010 84),Z5047,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1762,Z5775,Z1762,Z1762⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7172 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z387,Z4266,Z387,Z387⟩,⟨(R u71 Z1163 71),Z5338,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,(R Z6710 u116 116),Z1959,Z1959⟩,⟨(R u57 Z3033 57),Z7413,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z609,(R (R Z4738 u76 76) u96 96),Z609,Z609⟩,⟨Z1364,Z5471,Z1364,Z1364⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6831,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3424,(R Z7630 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z777,(R (R Z4887 u76 76) u112 112),Z777,Z777⟩,⟨(R u126 Z1546 126),(R Z5613 u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u127 Z2439 127),Z6940,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4926,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1574,(R Z5620 u96 96),Z1574,Z1574⟩,⟨Z2463,(R Z6964 u99 99),Z2463,Z2463⟩⟩,⟨⟨Z247,Z3809,Z247,Z247⟩,⟨(R (R u84 Z1020 84) u116 116),Z5204,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1773,Z5794,Z1773,Z1773⟩,⟨Z2758,Z7191,Z2758,Z2758⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1172 71),(R Z5344 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u118 118),Z6717,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3048 121),Z7431,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z631,(R Z4743 u76 76),Z631,Z631⟩,⟨Z1370,Z5483,Z1370,Z1370⟩,⟨(R u108 Z2175 108),(R Z6841 u99 99),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3433,Z7661,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),Z4960,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1625 64),(R Z5645 u96 96),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u121 Z2548 121),(R Z7016 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3861,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1062,(R Z5237 u96 96),Z1062,Z1062⟩,⟨Z1834,(R Z5841 u112 112),Z1834,Z1834⟩,⟨(R u127 (R u120 Z2853 120) 127),(R Z7225 u116 116),(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩⟩,⟨⟨Z461,(R Z4422 u96 96),Z461,Z461⟩,⟨(R u57 Z1239 57),Z5376,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z6745,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z3255 127),(R Z7469 u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4788 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1392,(R Z5517 u96 96),Z1392,Z1392⟩,⟨(R Z2241 u99 99),(R (R Z6867 u99 99) u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3472,(R Z7741 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z4987 u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1718,Z5696,Z1718,Z1718⟩,⟨Z2616,Z7068,Z2616,Z2616⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3999 u76 76) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5273,Z1103,Z1103⟩,⟨Z1900,Z6194,Z1900,Z1900⟩,⟨(R u57 Z2939 57),(R Z7277 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z499,(R Z4463 u96 96),Z499,Z499⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5418 u96 96),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u120 Z2068 120),Z6769,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3323,(R Z7544 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z696,(R (R Z4826 u76 76) u96 96),Z696,Z696⟩,⟨Z1424,(R Z5567 u112 112),Z1424,Z1424⟩,⟨(R (R Z2319 u46 46) u61 61),Z6896,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,(R Z7789 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),Z5027,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1750,Z5748,Z1750,Z1750⟩,⟨(R Z2665 u99 99),Z7129,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 Z361 71),Z4082,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),(R Z5314 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1931,(R Z6562 u116 116),Z1931,Z1931⟩,⟨(R u121 Z2963 121),(R Z7336 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z551,(R Z4654 u112 112),Z551,Z551⟩,⟨Z1340,Z5446,Z1340,Z1340⟩,⟨(R u121 Z2123 121),Z6808,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3376,(R Z7595 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4861 u76 76) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,(R Z5599 u96 96),Z1487,Z1487⟩,⟨(R u126 Z2384 126),Z6924,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z4935,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R Z1579 u63 63),(R Z5626 u96 96),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2507,(R Z6975 u99 99),Z2507,Z2507⟩⟩,⟨⟨Z270,Z3823,Z270,Z270⟩,⟨Z1027,Z5212,Z1027,Z1027⟩,⟨Z1789,(R Z5800 u112 112),Z1789,Z1789⟩,⟨(R (R Z2767 u118 118) u125 125),Z7197,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4319 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5348 u96 96),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1976 u118 118),Z6723,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3058 121),Z7445,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4747 u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1376,(R Z5489 u112 112),Z1376,Z1376⟩,⟨Z2200,(R Z6846 u116 116),Z2200,Z2200⟩,⟨Z3443,(R Z7672 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,⟨Z871,Z4967,Z871,Z871⟩,⟨(R u1 Z1668 1),Z5664,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2560,(R Z7025 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1072 u69 69),(R Z5241 u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u108 Z1855 108),Z5855,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u127 (R u120 Z2859 120) 127),Z7242,(R u127 (R u120 Z2859 120) 127),(R u127 (R u120 Z2859 120) 127)⟩⟩,⟨⟨Z476,(R Z4434 u96 96),Z476,Z476⟩,⟨(R u121 Z1268 121),Z5388,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),Z6751,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7486 u116 116),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z681,(R Z4797 u76 76),Z681,Z681⟩,⟨Z1397,(R Z5525 u112 112),Z1397,Z1397⟩,⟨(R u108 Z2282 108),Z6884,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3500,(R Z7749 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,Z4996,Z909,Z909⟩,⟨Z1729,Z5715,Z1729,Z1729⟩,⟨Z2625,Z7074,Z2625,Z2625⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),(R Z4014 u76 76),(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1108,(R Z5285 u112 112),Z1108,Z1108⟩,⟨Z1908,Z6362,Z1908,Z1908⟩,⟨(R u57 Z2946 57),Z7295,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z514,Z4494,Z514,Z514⟩,⟨Z1317,Z5429,Z1317,Z1317⟩,⟨Z2083,Z6783,Z2083,Z2083⟩,⟨Z3331,Z7568,Z3331,Z3331⟩⟩,⟨⟨Z702,(R (R Z4830 u76 76) u96 96),Z702,Z702⟩,⟨Z1447,Z5579,Z1447,Z1447⟩,⟨Z2326,Z6902,Z2326,Z2326⟩,⟨Z3550,(R Z7802 u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3783,Z163,Z163⟩,⟨(R u84 Z998 84),(R Z5036 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1755,(R Z5761 u112 112),Z1755,Z1755⟩,⟨Z2680,(R Z7145 u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z365 71),Z4098,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),Z5319,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6602 u99 99),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7355 u99 99),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z558,(R Z4666 u112 112),Z558,Z558⟩,⟨Z1349,Z5456,Z1349,Z1349⟩,⟨Z2131,(R Z6816 u116 116),Z2131,Z2131⟩,⟨Z3385,(R Z7612 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z769,(R Z4874 u76 76),Z769,Z769⟩,⟨(R Z1498 u125 125),(R Z5604 u96 96),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2396 u112 112),Z6931,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z4945 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1597 127),(R (R Z5632 u96 96) u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2518 57),(R Z6990 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨Z1044,Z5216,Z1044,Z1044⟩,⟨Z1819,(R Z5817 u112 112),Z1819,Z1819⟩,⟨Z2837,Z7203,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z430 65),Z4337,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5357,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1986 7),Z6732,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3095 u44 44) u58 58),(R Z7451 u116 116),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z4777 u76 76) u112 112),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1384,Z5497,Z1384,Z1384⟩,⟨(R Z2213 u44 44),(R Z6854 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3451,(R Z7705 u99 99),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z4979 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7040,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3895 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1076,Z5248,Z1076,Z1076⟩,⟨(R (R Z1867 u99 99) u116 116),Z5962,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u127 Z2866 127),(R Z7258 u99 99),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z486,(R (R Z4442 u96 96) u112 112),Z486,Z486⟩,⟨(R u121 Z1276 121),(R Z5397 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2041,Z6756,Z2041,Z2041⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z7499 u116 116),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z685,(R Z4805 u76 76),Z685,Z685⟩,⟨Z1404,(R Z5544 u112 112),Z1404,Z1404⟩,⟨(R u108 (R Z2292 u76 76) 108),Z6888,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3506,(R Z7761 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3754,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z928,Z5008,Z928,Z928⟩,⟨Z1736,Z5727,Z1736,Z1736⟩,⟨Z2635,(R Z7080 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4023 u76 76) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1119,(R Z5292 u112 112),Z1119,Z1119⟩,⟨(R Z1919 u69 69),(R Z6422 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2951 121),Z7301,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z535,Z4570,Z535,Z535⟩,⟨Z1325,(R Z5434 u96 96),Z1325,Z1325⟩,⟨(R u57 Z2097 57),Z6788,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3352,(R Z7581 u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4834 u76 76) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5589 u96 96),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,(R Z6910 u99 99),Z2339,Z2339⟩,⟨Z3566,(R (R Z7821 u99 99) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3795,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),Z5042,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1759,(R Z5770 u112 112),Z1759,Z1759⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7161 u116 116),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z369 71),Z4258,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),Z5328,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1954,(R Z6650 u99 99),Z1954,Z1954⟩,⟨(R u57 Z3021 57),(R Z7378 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z570 u44 44),(R Z4734 u76 76),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨Z1359,(R Z5466 u112 112),Z1359,Z1359⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6822 u99 99),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3413,(R Z7621 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z774,(R (R Z4883 u76 76) u112 112),Z774,Z774⟩,⟨(R u126 Z1536 126),(R (R Z5610 u96 96) u112 112),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2425 u63 63),Z6936,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4953 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,(R Z5638 u96 96),Z1614,Z1614⟩,⟨(R u121 Z2541 121),(R Z6999 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨Z1053,(R Z5228 u112 112),Z1053,Z1053⟩,⟨Z1825,Z5826,Z1825,Z1825⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7213 u116 116),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨Z452,Z4362,Z452,Z452⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5366 u112 112),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1993 7),Z6739,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),Z7462,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z657,(R Z4784 u76 76),Z657,Z657⟩,⟨Z1388,(R Z5511 u96 96),Z1388,Z1388⟩,⟨(R u108 Z2221 108),(R Z6861 u116 116),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3458,(R Z7713 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,(R Z4983 u96 96),Z899,Z899⟩,⟨(R Z1706 u99 99),(R Z5687 u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2608 u116 116) u118 118),Z7054,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3986 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5266,Z1088,Z1088⟩,⟨Z1894,(R Z6022 u116 116),Z1894,Z1894⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z7272 u99 99),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4451 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1282,Z5404,Z1282,Z1282⟩,⟨(R Z2055 u56 56),Z6761,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3318,Z7525,Z3318,Z3318⟩⟩,⟨⟨Z690,(R (R Z4813 u76 76) u96 96),Z690,Z690⟩,⟨Z1413,(R Z5559 u112 112),Z1413,Z1413⟩,⟨Z2310,Z6892,Z2310,Z2310⟩,⟨Z3524,(R Z7774 u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),Z5016,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1743,(R Z5736 u112 112),Z1743,Z1743⟩,⟨(R Z2661 u116 116),(R Z7105 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4042 u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1127 u118 118),Z5298,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1923 u69 69),Z6446,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2956 121),Z7322,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4602,(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨Z1336,(R Z5438 u96 96),Z1336,Z1336⟩,⟨(R u121 Z2115 121),Z6795,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,(R Z7590 u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4842 u76 76) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1476,(R Z5593 u96 96),Z1476,Z1476⟩,⟨(R Z2346 u125 125),Z6918,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3572,(R (R Z7832 u99 99) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),Z5049,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1763,Z5777,Z1763,Z1763⟩,⟨(R (R Z2741 u54 54) u61 61),Z7176,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z389 1),Z4274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),(R Z5340 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1961,Z6713,Z1961,Z1961⟩,⟨(R u57 Z3034 57),(R Z7416 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z615,(R Z4739 u76 76),Z615,Z615⟩,⟨Z1365,(R Z5474 u112 112),Z1365,Z1365⟩,⟨(R u108 Z2164 108),(R Z6832 u99 99),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3425,(R Z7636 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z779,(R Z4892 u76 76),Z779,Z779⟩,⟨(R Z1547 u96 96),(R Z5615 u96 96),(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R u127 Z2441 127),Z6943,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z4927,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R Z1576 u63 63),(R Z5621 u96 96),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u64 Z2464 64),(R Z6969 u116 116),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨(R (R u84 Z1021 84) u116 116),Z5206,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1782,(R Z5796 u112 112),Z1782,Z1782⟩,⟨Z2761,Z7192,Z2761,Z2761⟩⟩,⟨⟨(R u65 Z415 65),Z4298,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),(R (R Z5345 u96 96) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1973 u118 118),Z6719,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7437 u99 99),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z632,(R (R Z4744 u76 76) u112 112),Z632,Z632⟩,⟨Z1372,Z5484,Z1372,Z1372⟩,⟨(R u108 Z2177 108),Z6842,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3437,(R Z7668 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3677,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),Z4962,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1659,(R Z5648 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2550 121),(R Z7017 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z297 u69 69),Z3862,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1064,(R Z5238 u96 96),Z1064,Z1064⟩,⟨Z1837,(R Z5843 u112 112),Z1837,Z1837⟩,⟨(R u120 Z2854 120),Z7227,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z462,(R Z4426 u96 96),Z462,Z462⟩,⟨(R u57 Z1242 57),Z5380,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2012 71),(R Z6746 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z3256 127),(R Z7471 u99 99),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4792 u76 76) u112 112),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1393,(R Z5519 u96 96),Z1393,Z1393⟩,⟨(R u108 Z2270 108),(R Z6876 u116 116),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3475,Z7743,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R Z4989 u96 96),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1723,Z5703,Z1723,Z1723⟩,⟨Z2619,Z7069,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1104,Z5275,Z1104,Z1104⟩,⟨Z1902,Z6202,Z1902,Z1902⟩,⟨(R u57 Z2940 57),Z7280,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z500,Z4474,Z500,Z500⟩,⟨(R (R Z1314 u30 30) u58 58),Z5419,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u120 Z2072 120),(R Z6772 u99 99),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3325,(R Z7547 u99 99),Z3325,Z3325⟩⟩,⟨⟨Z699,(R (R Z4827 u76 76) u96 96),Z699,Z699⟩,⟨(R u84 Z1429 84),(R Z5568 u112 112),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6898,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,(R Z7797 u99 99),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,⟨(R u84 Z952 84),(R Z5029 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1752,(R Z5754 u112 112),Z1752,Z1752⟩,⟨Z2668,(R Z7130 u99 99),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z362 71),Z4090,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5315,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z6566,Z1937,Z1937⟩,⟨(R (R u121 Z2964 121) u125 125),Z7337,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z552,(R Z4655 u112 112),Z552,Z552⟩,⟨Z1341,(R Z5447 u112 112),Z1341,Z1341⟩,⟨(R u121 Z2125 121),Z6810,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3380,Z7596,Z3380,Z3380⟩⟩,⟨⟨Z758,(R Z4862 u76 76),Z758,Z758⟩,⟨(R Z1495 u125 125),(R Z5600 u96 96),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2391 126),(R Z6925 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3647,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z4939 u96 96),Z811,Z811⟩,⟨Z1590,(R Z5627 u96 96),Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z6976,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z271,Z3824,Z271,Z271⟩,⟨Z1028,Z5213,Z1028,Z1028⟩,⟨Z1790,Z5805,Z1790,Z1790⟩,⟨(R (R Z2769 u118 118) u125 125),Z7199,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4322,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5350 u96 96),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1977,(R Z6724 u99 99),Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z7446 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4749 u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1378,(R Z5490 u112 112),Z1378,Z1378⟩,⟨Z2207,Z6847,Z2207,Z2207⟩,⟨Z3445,Z7689,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3692,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,(R Z4972 u112 112),Z882,Z882⟩,⟨(R u1 Z1672 1),(R Z5665 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z7026,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1073 u69 69),(R Z5242 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1857,Z5858,Z1857,Z1857⟩,⟨(R u127 (R u120 Z2860 120) 127),(R Z7246 u116 116),(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩⟩,⟨⟨Z483,(R Z4438 u96 96),Z483,Z483⟩,⟨(R u121 Z1270 121),(R Z5390 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2023 71),Z6752,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7488 u116 116),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z682,(R (R Z4800 u76 76) u96 96),Z682,Z682⟩,⟨Z1398,Z5530,Z1398,Z1398⟩,⟨(R (R u108 Z2289 108) u112 112),Z6885,(R (R u108 Z2289 108) u112 112),(R (R u108 Z2289 108) u112 112)⟩,⟨Z3501,(R (R Z7752 u99 99) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,Z4998,Z910,Z910⟩,⟨Z1730,(R Z5718 u112 112),Z1730,Z1730⟩,⟨Z2629,(R Z7075 u99 99),Z2629,Z2629⟩⟩,⟨⟨Z334,(R Z4018 u76 76),Z334,Z334⟩,⟨Z1110,Z5287,Z1110,Z1110⟩,⟨Z1909,(R Z6374 u99 99),Z1909,Z1909⟩,⟨(R u57 Z2947 57),Z7297,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z515,(R Z4526 u112 112),Z515,Z515⟩,⟨Z1319,(R Z5431 u96 96),Z1319,Z1319⟩,⟨(R u57 Z2086 57),Z6784,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R Z7571 u99 99),Z3337,Z3337⟩⟩,⟨⟨Z703,(R (R (R Z4831 u76 76) u96 96) u112 112),Z703,Z703⟩,⟨Z1461,Z5582,Z1461,Z1461⟩,⟨Z2332,Z6903,Z2332,Z2332⟩,⟨Z3551,(R Z7810 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R Z5037 u112 112),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1756,Z5766,Z1756,Z1756⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z7150 u116 116),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z4102,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z5320 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6634 u99 99),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7370 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z560,(R Z4667 u112 112),Z560,Z560⟩,⟨Z1352,(R Z5457 u112 112),Z1352,Z1352⟩,⟨Z2136,Z6818,Z2136,Z2136⟩,⟨Z3386,(R Z7613 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z770,(R (R Z4876 u76 76) u112 112),Z770,Z770⟩,⟨(R Z1499 u125 125),(R Z5606 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2401,Z6932,Z2401,Z2401⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z840 65),Z4946,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5633 u96 96) u112 112),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u57 Z2522 57),Z6993,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z288,Z3837,Z288,Z288⟩,⟨Z1046,Z5217,Z1046,Z1046⟩,⟨Z1821,(R Z5818 u112 112),Z1821,Z1821⟩,⟨Z2838,Z7204,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z431 65),(R Z4342 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1212 120),Z5358,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1987 7),Z6733,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3107 108),(R Z7454 u99 99),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z652,(R Z4778 u76 76),Z652,Z652⟩,⟨Z1385,Z5501,Z1385,Z1385⟩,⟨(R Z2214 u44 44),(R Z6856 u99 99),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3454,Z7707,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z4980 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1695 65),(R Z5673 u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7043,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z312 7),(R Z3947 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1077,(R Z5251 u112 112),Z1077,Z1077⟩,⟨Z1871,Z5978,Z1871,Z1871⟩,⟨(R u127 Z2868 127),(R Z7265 u99 99),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4443 u96 96) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u121 Z1277 121),(R Z5398 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2052,(R Z6757 u99 99),Z2052,Z2052⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z7510 u116 116),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z686,(R (R Z4806 u76 76) u112 112),Z686,Z686⟩,⟨Z1406,Z5549,Z1406,Z1406⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),Z6889,(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3517,(R Z7768 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨Z935,Z5010,Z935,Z935⟩,⟨Z1739,Z5730,Z1739,Z1739⟩,⟨Z2652,Z7083,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z338 7),(R Z4026 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u118 118),(R Z5293 u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R Z1920 u69 69),Z6426,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2952 121),Z7310,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4574,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1326,(R Z5435 u96 96),Z1326,Z1326⟩,⟨(R u57 Z2099 57),Z6790,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3353,(R Z7586 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4836 u76 76) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5590 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2342 u125 125),Z6911,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3568,(R Z7822 u99 99),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3799,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1007 84),Z5043,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1760,(R Z5772 u112 112),Z1760,Z1760⟩,⟨Z2719,(R Z7165 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z370 71),(R Z4262 u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5332,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,(R Z6682 u116 116),Z1955,Z1955⟩,⟨(R u57 Z3022 57),(R (R Z7381 u99 99) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z572 u44 44),(R Z4735 u76 76),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z1361,Z5467,Z1361,Z1361⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6827 u116 116),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3415,Z7622,Z3415,Z3415⟩⟩,⟨⟨Z775,(R (R Z4884 u76 76) u112 112),Z775,Z775⟩,⟨(R u126 Z1544 126),(R Z5611 u96 96),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2426 u63 63),Z6938,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),Z4955,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1615 64),(R Z5639 u96 96),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2542 121),(R Z7009 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z293,Z3854,Z293,Z293⟩,⟨Z1054,Z5233,Z1054,Z1054⟩,⟨Z1828,Z5828,Z1828,Z1828⟩,⟨(R (R Z2850 u56 56) u63 63),Z7217,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨Z453,(R Z4370 u96 96),Z453,Z453⟩,⟨(R u120 Z1224 120),Z5369,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1995 7),(R Z6741 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),Z7463,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z663,(R Z4785 u76 76),Z663,Z663⟩,⟨Z1389,(R Z5512 u96 96),Z1389,Z1389⟩,⟨(R u108 Z2222 108),Z6862,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3469,(R Z7715 u99 99),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R (R Z4984 u96 96) u112 112),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1712,(R Z5688 u112 112),Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z7058,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3990 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5270 u112 112),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1897,Z6030,Z1897,Z1897⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7273 u99 99),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z491,(R Z4454 u96 96),Z491,Z491⟩,⟨Z1288,Z5408,Z1288,Z1288⟩,⟨(R Z2056 u56 56),(R Z6762 u116 116),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3319,(R Z7529 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z692,(R Z4814 u76 76),Z692,Z692⟩,⟨(R Z1415 u20 20),Z5561,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2313,Z6893,Z2313,Z2313⟩,⟨Z3527,(R Z7776 u99 99),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z5017,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1744,Z5738,Z1744,Z1744⟩,⟨(R (R Z2662 u99 99) u116 116),Z7107,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4058,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u118 118),Z5301,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1924,(R Z6542 u99 99),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7325 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z547,(R Z4622 u112 112),Z547,Z547⟩,⟨Z1337,(R Z5439 u96 96),Z1337,Z1337⟩,⟨(R u121 Z2117 121),Z6796,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,Z7591,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R Z4847 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1481,(R Z5594 u96 96),Z1481,Z1481⟩,⟨(R Z2347 u125 125),Z6919,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3574,(R Z7842 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),Z5052,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1764,Z5781,Z1764,Z1764⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7181 u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),(R Z5341 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,Z6714,Z1963,Z1963⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7418,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z620,(R Z4740 u76 76),Z620,Z620⟩,⟨Z1366,Z5476,Z1366,Z1366⟩,⟨(R u108 Z2166 108),(R Z6837 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3427,(R Z7641 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z780,(R Z4896 u76 76),Z780,Z780⟩,⟨Z1553,(R Z5617 u96 96),Z1553,Z1553⟩,⟨(R u127 Z2444 127),(R Z6944 u116 116),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38690 ok38690)
