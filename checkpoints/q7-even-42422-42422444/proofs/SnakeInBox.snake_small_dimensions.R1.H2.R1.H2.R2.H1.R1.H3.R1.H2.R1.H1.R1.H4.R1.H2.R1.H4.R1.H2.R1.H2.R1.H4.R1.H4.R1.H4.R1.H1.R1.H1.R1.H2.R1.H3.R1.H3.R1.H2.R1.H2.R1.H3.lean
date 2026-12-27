import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s23859 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131956697645110) (lf 548869) (lf 548869)) (node (lf 16040452267) (lf 82473304375316) (lf 16040452267) (lf 16040452267)) (lf 53332689952801) (lf 3441023)) (node (node (lf 1187979) (lf 128657222451272) (lf 1187979) (lf 1187979)) (node (lf 8523341879) (lf 855785094605422618) (lf 8523341879) (lf 8523341879)) (lf 136355080093924) (lf 15705145483)) (node (node (lf 118209782210711) (lf 1144042962440667220) (lf 118209782210711) (lf 118209782210711)) (node (lf 129207314784459) (lf 108862791794726) (lf 129207314784459) (lf 129207314784459)) (lf 16712130791) (lf 125358017019928)) (node (node (lf 53328528777241) (lf 828753600028393480) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531270608053633044) (lf 108864805060676) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3375389) (lf 1117009263874179100))) (node (node (node (lf 7158066364012550996100) (lf 15704064058) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388643) (lf 87970862596116) (lf 12282388643) (lf 12282388643)) (lf 15504007363) (lf 1035911486239457304)) (node (node (lf 1140957193) (lf 139653278580808) (lf 1140957193) (lf 1140957193)) (node (lf 13356277955) (lf 127555161292832) (lf 13356277955) (lf 13356277955)) (lf 132507192090831) (lf 16108044427)) (node (node (lf 101715631349911) (lf 131956697940058) (lf 101715631349911) (lf 101715631349911)) (node (lf 112713499443340) (lf 130853293113386) (lf 112713499443340) (lf 112713499443340)) (lf 16712122600) (lf 1053965468308340760)) (node (node (lf 12013854883) (lf 1044939576281907208) (lf 12013854883) (lf 12013854883)) (lf 135804653068487) (lf 3506491) (lf 1117019159478976540))) (node (node (node (lf 188423) (lf 1144031961552699450) (lf 188423) (lf 188423)) (node (lf 11437512780695877238806) (lf 114359142055956) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 13208400242012121219110) (lf 136348770959388)) (node (node (lf 1812111379) (lf 128657491853402) (lf 1812111379) (lf 1812111379)) (node (lf 125908377182341) (lf 8781587015776552484896) (lf 125908377182341) (lf 125908377182341)) (lf 9372022478413690945710) (lf 128653061226520)) (node (node (lf 86871821664394) (lf 9372063005305799114848) (lf 86871821664394) (lf 86871821664394)) (node (lf 16040845519) (lf 14899609694) (lf 16040845519) (lf 16040845519)) (lf 140204243140798) (lf 100060390408220)) (node (node (lf 127005875364007) (lf 81373255860236) (lf 127005875364007) (lf 127005875364007)) (lf 122610245066907) (lf 3539285) (lf 1116992771199549494))) (node (node (node (lf 1138699) (lf 16108044346) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925142) (lf 127555698081814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 135805726941351) (lf 15301296139)) (node (node (lf 10268876947) (lf 8043744303011894837332) (lf 10268876947) (lf 10268876947)) (node (lf 963883583311200390) (lf 114360215797796) (lf 963883583311200390) (lf 963883583311200390)) (lf 1859795) (lf 981868287690752024)) (node (node (lf 4228112407) (lf 76974940848136) (lf 4228112407) (lf 4228112407)) (node (lf 5839167571) (lf 127556906319946) (lf 5839167571) (lf 5839167571)) (lf 3162383) (lf 15301296156)) (node (node (lf 128654337392778) (lf 91268860657676) (lf 128654337392778) (lf 128654337392778)) (lf 123710025162959) (lf 3309935) (lf 8486466144289054965814)))) (node (node (node (node (lf 1204357) (lf 9371981917422762115126) (lf 1204357) (lf 1204357)) (node (lf 8781505959783715651750) (lf 828747003763834900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 193520556703776) (lf 83572212072472)) (node (node (lf 1695889) (lf 1008926169741606984) (lf 1695889) (lf 1695889)) (node (lf 105015575691422) (lf 122056126218266) (lf 105015575691422) (lf 105015575691422)) (lf 131407411962027) (lf 1144031961552699403)) (node (node (lf 7896026205551489900678) (lf 9150593984532266614870) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8043708269824413548682) (lf 15570616358) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114783959) (lf 9371900836136794882072)) (node (node (lf 123705863905425) (lf 101166882029576) (lf 123705863905425) (lf 123705863905425)) (node (lf 14295908500) (lf 15570862148) (lf 14295908500) (lf 14295908500)) (lf 3309863) (lf 1117010363385823260))) (node (node (node (lf 10000343173) (lf 123158993305658) (lf 10000343173) (lf 10000343173)) (node (lf 12416606357) (lf 792727002838024212) (lf 12416606357) (lf 12416606357)) (lf 8634112179769926238370) (lf 1116976279800709144)) (node (node (lf 9731940489) (lf 136355146301512) (lf 9731940489) (lf 9731940489)) (node (lf 13624729795) (lf 127555698163744) (lf 13624729795) (lf 13624729795)) (lf 140203907735759) (lf 139654083887115)) (node (node (lf 101715631349897) (lf 9371981937213971415130) (lf 101715631349897) (lf 101715631349897)) (node (lf 5302214727) (lf 114361558761552) (lf 5302214727) (lf 5302214727)) (lf 16712007864) (lf 1035953268822163480)) (node (node (lf 8338730055520019054755) (lf 1044943974328483848) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 999917328870719638) (lf 3408193) (lf 136355548954652))) (node (node (node (lf 1237127) (lf 125359358738490) (lf 1237127) (lf 1237127)) (node (lf 135802505339063) (lf 7010456384819777716246) (lf 135802505339063) (lf 135802505339063)) (lf 128108608643271) (lf 1008906381149601846)) (node (node (lf 10403094675) (lf 128657894506592) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276495052932) (lf 101166882258980) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 132506789224625) (lf 819738698957897752)) (node (node (lf 981871590588432522) (lf 136355549839480) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 132505178595533) (lf 909831590682116158) (lf 132505178595533) (lf 132505178595533)) (lf 3227907) (lf 125356539822108)) (node (node (lf 1035927981531652230) (lf 6272586616372495335436) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 122060489179290) (lf 3391835) (lf 1008906378532159542))) (node (node (node (lf 614411) (lf 139654083887162) (lf 614411) (lf 614411)) (node (lf 12416639129) (lf 114359276273686) (lf 12416639129) (lf 12416639129)) (lf 9076870068535266394278) (lf 136347495383051)) (node (node (lf 14295441557) (lf 1026940576035717204) (lf 14295441557) (lf 14295441557)) (node (lf 8486466157489704943750) (lf 1071984265669754916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023543) (lf 128653061472280)) (node (node (lf 10805829783) (lf 828743704423596040) (lf 10805829783) (lf 10805829783)) (node (lf 14698586323) (lf 1900728) (lf 14698586323) (lf 14698586323)) (lf 3195157) (lf 136347495383068)) (node (node (lf 303117) (lf 855785093665898508) (lf 303117) (lf 303117)) (lf 140202833862815) (lf 3408249) (lf 8265123229802647207990)))) (node (node (node (node (lf 1335431) (lf 1117024661198012470) (lf 1335431) (lf 1335431)) (node (lf 131953275027600) (lf 6051252713483388846100) (lf 131953275027600) (lf 131953275027600)) (lf 123709957996704) (lf 83572212318232)) (node (node (lf 1302663) (lf 125359358738504) (lf 1302663) (lf 1302663)) (node (lf 1144019320927797406) (lf 1044925284241145888) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 130857655943338) (lf 126459138850827)) (node (node (lf 13745439023113) (lf 131957100560470) (lf 13745439023113) (lf 13745439023113)) (node (lf 8634058124478159274122) (lf 11812552746) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577650871) (lf 9150548914451132366872)) (node (node (lf 1008894837821472912) (lf 855785093397463048) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1761367) (lf 15570878534) (lf 1761367) (lf 1761367)) (lf 3260715) (lf 1035951066443415580))) (node (node (node (lf 11074117765) (lf 139651667968058) (lf 11074117765) (lf 11074117765)) (node (lf 12416491669) (lf 127555161194516) (lf 12416491669) (lf 12416491669)) (lf 128108474179749) (lf 9328607260)) (node (node (lf 10805715081) (lf 1144050653250650184) (lf 10805715081) (lf 10805715081)) (node (lf 15235375299) (lf 8191210140623480274976) (lf 15235375299) (lf 15235375299)) (lf 140203773485263) (lf 83566776254488)) (node (node (lf 828746454143238280) (lf 1144046261378203738) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14027448519) (lf 909831590145245246) (lf 14027448519) (lf 14027448519)) (lf 1720444884563640382) (lf 1080990364607496216)) (node (node (lf 15369281669) (lf 15570370568) (lf 15369281669) (lf 15369281669)) (lf 9076798001593970114710) (lf 3547567) (lf 954863182198292534))) (node (node (node (lf 4899086345) (lf 1117015860944044090) (lf 4899086345) (lf 4899086345)) (node (lf 105015642841255) (lf 87970996813846) (lf 105015642841255) (lf 105015642841255)) (lf 131407277777063) (lf 128655075401782)) (node (node (lf 12013723795) (lf 136354744336504) (lf 12013723795) (lf 12013723795)) (node (lf 56629748359235) (lf 127555161325604) (lf 56629748359235) (lf 56629748359235)) (lf 132506722107568) (lf 8486322012608304431128)) (node (node (lf 18143888187405) (lf 9372063008604333998182) (lf 18143888187405) (lf 18143888187405)) (node (lf 132505178579089) (lf 127556101013566) (lf 132505178579089) (lf 132505178579089)) (lf 3514795) (lf 1116992771199516700)) (node (node (lf 19864535048) (lf 84671790792716) (lf 19864535048) (lf 19864535048)) (lf 53332690034775) (lf 3318163) (lf 1144014369366540342))) (node (node (node (lf 1663115) (lf 136353133035592) (lf 1663115) (lf 1663115)) (node (lf 136351858475160) (lf 6272613645666841002010) (lf 136351858475160) (lf 136351858475160)) (lf 9076870067985174806694) (lf 123154362794056)) (node (node (lf 47832447000599) (lf 1053965472334872660) (lf 47832447000599) (lf 47832447000599)) (node (lf 44535120437257) (lf 11812519974) (lf 44535120437257) (lf 44535120437257)) (lf 8121147447) (lf 963853888912949272)) (node (node (lf 12819095707) (lf 828744803935240200) (lf 12819095707) (lf 12819095707)) (node (lf 14430134467) (lf 1044942878440718398) (lf 14430134467) (lf 14430134467)) (lf 3277079) (lf 15301410844)) (node (node (lf 7449468971) (lf 104463000387596) (lf 7449468971) (lf 7449468971)) (lf 140202699579599) (lf 3506553) (lf 9150566945342316298294)))) (node (node (node (node (lf 1597579) (lf 117653516124218) (lf 1597579) (lf 1597579)) (node (lf 3691405331) (lf 828750302298767380) (lf 3691405331) (lf 3691405331)) (lf 15772459235) (lf 1008889888475185176)) (node (node (lf 1695903) (lf 126459138850888) (lf 1695903) (lf 1695903)) (node (lf 2621472) (lf 91270202834976) (lf 2621472) (lf 2621472)) (lf 69826438291503) (lf 131956831477862)) (node (node (lf 88520954929301) (lf 1026943874973302874) (lf 88520954929301) (lf 88520954929301)) (node (lf 114912724033677) (lf 127555698245674) (lf 114912724033677) (lf 114912724033677)) (lf 25233924214) (lf 9150566928849641881624)) (node (node (lf 11476967587) (lf 12349145096) (lf 11476967587) (lf 11476967587)) (node (lf 12618104422856248573974) (lf 130855843250256) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3424567) (lf 1144037459110920220))) (node (node (node (lf 13221798021) (lf 1144030862041055290) (lf 13221798021) (lf 13221798021)) (node (lf 34638307581975) (lf 127555698065428) (lf 34638307581975) (lf 34638307581975)) (lf 125909249589412) (lf 119856096296988)) (node (node (lf 14027071633) (lf 131955624083540) (lf 14027071633) (lf 14027071633)) (node (lf 125908377182403) (lf 8191246169420499304480) (lf 125908377182403) (lf 125908377182403)) (lf 9372026984762366017742) (lf 981868287690506264)) (node (node (lf 50031738724379) (lf 9150621011627589025888) (lf 50031738724379) (lf 50031738724379)) (node (lf 14966972619) (lf 13288996934) (lf 14966972619) (lf 14966972619)) (lf 140204310257855) (lf 1117024659184746520)) (node (node (lf 30239724199971) (lf 6272559594774731063308) (lf 30239724199971) (lf 30239724199971)) (lf 1558297154224275482) (lf 3375445) (lf 125356539854902))) (node (node (node (lf 684626317392527492) (lf 136354743648314) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 135802505322647) (lf 792727002972241942) (lf 135802505322647) (lf 135802505322647)) (lf 131407143526599) (lf 1144014370239397942)) (node (node (lf 7748434236364146507923) (lf 136355146989688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98531217785703672605851654) (lf 127555698196516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 679987) (lf 83567716024344)) (node (node (lf 2214846487) (lf 1144050660901109880) (lf 2214846487) (lf 2214846487)) (node (lf 1080978823360118928) (lf 127556503666756) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3178765) (lf 116553870163996)) (node (node (lf 129204361715875) (lf 828750301761896460) (lf 129204361715875) (lf 129204361715875)) (lf 123710025195735) (lf 3514795) (lf 1144026467752984630))) (node (node (node (lf 918813498284261508) (lf 981902372551442504) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1414164371814563866) (lf 7674566195271317061658) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 136905372803301) (lf 136348502523976)) (node (node (lf 100615582834835) (lf 131956697890900) (lf 100615582834835) (lf 100615582834835)) (node (lf 113813212455107) (lf 12349390886) (lf 113813212455107) (lf 113813212455107)) (lf 7986798679) (lf 128653061586968)) (node (node (lf 14966841503) (lf 828750301493461000) (lf 14966841503) (lf 14966841503)) (node (lf 8043744303020015894674) (lf 114361960628286) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3195163) (lf 15302492188)) (node (node (lf 12819243183) (lf 15570403340) (lf 12819243183) (lf 12819243183)) (lf 9371954918371161194654) (lf 3416479) (lf 1080987068085829686))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1117018064128245814) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226791) (lf 6051225691885624573972) (lf 12819226791) (lf 12819226791)) (lf 193520556818512) (lf 3506559)) (node (node (lf 1187975) (lf 131955757334600) (lf 1187975) (lf 1187975)) (node (lf 69823216705591) (lf 127555698114586) (lf 69823216705591) (lf 69823216705591)) (lf 136355549880550) (lf 1035944469373550603)) (node (node (lf 6715326495144419672198) (lf 1117024663211278420) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 129206509461699) (lf 1044943976341749798) (lf 129206509461699) (lf 129206509461699)) (lf 16712130775) (lf 1117004867975446552)) (node (node (lf 6509830173) (lf 91268592222216) (lf 6509830173) (lf 6509830173)) (node (lf 186922681532436) (lf 1044943978355015748) (lf 186922681532436) (lf 186922681532436)) (lf 3391773) (lf 1144030862041055260))) (node (node (node (lf 1409359877) (lf 16106717242) (lf 1409359877) (lf 1409359877)) (node (lf 12282388627) (lf 792723704303091732) (lf 12282388627) (lf 12282388627)) (lf 15504007331) (lf 131951596986392)) (node (node (lf 2214731789) (lf 131956831207496) (lf 2214731789) (lf 2214731789)) (node (lf 13624713411) (lf 855785095008075808) (lf 13624713411) (lf 13624713411)) (lf 132507192090799) (lf 136355146457208)) (node (node (lf 101715094462601) (lf 1117018066544164954) (lf 101715094462601) (lf 101715094462601)) (node (lf 114362968211596) (lf 104465954111550) (lf 114362968211596) (lf 114362968211596)) (lf 136905708339384) (lf 1080987066072563736)) (node (node (lf 15235080355) (lf 107761266884616) (lf 15235080355) (lf 15235080355)) (lf 122609976533143) (lf 3522875) (lf 1144040757645852700))) (node (node (node (lf 319495) (lf 125358956036154) (lf 319495) (lf 319495)) (node (lf 11437512784544503480342) (lf 122055723565076) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 13208400238163494748198) (lf 100064886734902)) (node (node (lf 5570207763) (lf 1117012568046501978) (lf 5570207763) (lf 5570207763)) (node (lf 1026937276964839618) (lf 122056528871456) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 132507192074449) (lf 131951596109848)) (node (node (lf 981871590588432522) (lf 1117019166726881382) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1712209) (lf 1900720) (lf 1712209) (lf 1712209)) (lf 140203706269886) (lf 112162400288796)) (node (node (lf 819750800901554310) (lf 5682272791614206427148) (lf 819750800901554310) (lf 819750800901554310)) (lf 122610245001371) (lf 3359063) (lf 112162400436278))) (node (node (node (lf 106507) (lf 136355146301498) (lf 106507) (lf 106507)) (node (lf 9076626847213796245654) (lf 104463671476246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 131407143297191) (lf 126450682773515)) (node (node (lf 117108257235091) (lf 8265105231896812109908) (lf 117108257235091) (lf 117108257235091)) (node (lf 1035941177349128326) (lf 122056797306916) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1859763) (lf 1008889885857628184)) (node (node (lf 6375596055) (lf 5682263782215928414216) (lf 6375596055) (lf 6375596055)) (node (lf 6107603027) (lf 13960151120) (lf 6107603027) (lf 6107603027)) (lf 3211535) (lf 126450682773532)) (node (node (lf 2885984269) (lf 855780695619387404) (lf 2885984269) (lf 2885984269)) (lf 140202833862871) (lf 3482023) (lf 1053959972763385910)))) (node (node (node (node (lf 1335429) (lf 131957100298294) (lf 1335429) (lf 1335429)) (node (lf 11879694480) (lf 7010456383720266088468) (lf 11879694480) (lf 11879694480)) (lf 123710025113761) (lf 819738704125280280)) (node (node (lf 1302667) (lf 125358956036168) (lf 1302667) (lf 1302667)) (node (lf 139650796011694) (lf 15570518042) (lf 139650796011694) (lf 139650796011694)) (lf 131407411765419) (lf 1035947767908483083)) (node (node (lf 7896026205551422750854) (lf 1117018066275729494) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8634004080183119200394) (lf 1071984265803972646) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 17114783927) (lf 8043744270026546003992)) (node (node (lf 88521290481808) (lf 855780695350951944) (lf 88521290481808) (lf 88521290481808)) (node (lf 117112082825364) (lf 114362497499206) (lf 117112082825364) (lf 117112082825364)) (lf 3424553) (lf 125358956036124))) (node (node (node (lf 11074084997) (lf 15302492218) (lf 11074084997) (lf 11074084997)) (node (lf 1466533) (lf 101166882127892) (lf 1466533) (lf 1466533)) (lf 128108474425541) (lf 100059182235659)) (node (node (lf 10805715085) (lf 139653681233992) (lf 10805715085) (lf 10805715085)) (node (lf 14161600707) (lf 7305766425083811184672) (lf 14161600707) (lf 14161600707)) (lf 140203907735727) (lf 1144050653250650123)) (node (node (lf 6789122479188201341064) (lf 131957100593242) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 7449731143) (lf 1507504) (lf 7449731143) (lf 7449731143)) (lf 2089087) (lf 131956697399320)) (node (node (lf 1351717) (lf 114358336749576) (lf 1351717) (lf 1351717)) (lf 1108007568553951382) (lf 3440961) (lf 1144050653250650140))) (node (node (node (lf 1368199) (lf 1035951066443415610) (lf 1368199) (lf 1368199)) (node (lf 101717107859607) (lf 8191048005539336503318) (lf 101717107859607) (lf 101717107859607)) (lf 128108608643239) (lf 1008906378532012043)) (node (node (lf 12013707411) (lf 1117015866581385312) (lf 12013707411) (lf 12013707411)) (node (lf 8412670172895966150788) (lf 855780697230000164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507124957392) (lf 819738699897421848)) (node (node (lf 18143888236565) (lf 1144050660095803512) (lf 18143888236565) (lf 18143888236565)) (node (lf 132506252353743) (lf 936853188446388286) (lf 132506252353743) (lf 132506252353743)) (lf 3260675) (lf 1035927976698888220)) (node (node (lf 8486322024707295297670) (lf 828747003226963980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 120410617757850) (lf 3440987) (lf 125356539969590))) (node (node (node (lf 1155211) (lf 1144050653250650170) (lf 1155211) (lf 1155211)) (node (lf 16711622839) (lf 15570485270) (lf 16711622839) (lf 16711622839)) (lf 8781695141208057757862) (lf 136348770959418)) (node (node (lf 14295408773) (lf 9150566961834990714964) (lf 14295408773) (lf 14295408773)) (node (lf 44535120453701) (lf 93469628776486) (lf 44535120453701) (lf 44535120453701)) (lf 8523817079) (lf 131951596355608)) (node (node (lf 12819112095) (lf 7010429355525432049672) (lf 12819112095) (lf 12819112095)) (node (lf 14295916739) (lf 127558248497246) (lf 14295916739) (lf 14295916739)) (lf 3162391) (lf 139646432919580)) (node (node (lf 164929563033612) (lf 936849886958714892) (lf 164929563033612) (lf 164929563033612)) (lf 140202699612375) (lf 3424633) (lf 1026940574022451254)))) (node (node (node (node (lf 1597575) (lf 1144046258962284598) (lf 1597575) (lf 1597575)) (node (lf 16107577488) (lf 6125039689778361270292) (lf 16107577488) (lf 16107577488)) (lf 123709957996704) (lf 83571943997464)) (node (node (lf 1433735) (lf 128657893621832) (lf 1433735) (lf 1433735)) (node (lf 1144019320927797406) (lf 792724804620042272) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 129207784521898) (lf 136354743648267)) (node (node (lf 18143619768329) (lf 1117021364810612822) (lf 18143619768329) (lf 18143619768329)) (node (lf 114912724082885) (lf 127555161374762) (lf 114912724082885) (lf 114912724082885)) (lf 9372063017957162926262) (lf 9371909843336049639448)) (node (node (lf 123156108083344) (lf 882806691161735176) (lf 123156108083344) (lf 123156108083344)) (node (lf 52232641372183) (lf 15570911306) (lf 52232641372183) (lf 52232641372183)) (lf 3391789) (lf 128657893621788))) (node (node (node (lf 13221601413) (lf 1008922871206674490) (lf 13221601413) (lf 13221601413)) (node (lf 1351829) (lf 855785094202769428) (lf 1351829) (lf 1351829)) (lf 127558718603460) (lf 9060286492)) (node (node (lf 11879456905) (lf 1008922878454530132) (lf 11879456905) (lf 11879456905)) (node (lf 1613893) (lf 1044939577892519968) (lf 1613893) (lf 1613893)) (lf 140203773485231) (lf 83567715778584)) (node (node (lf 828750302635278472) (lf 9372063002007264231514) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 14966989007) (lf 12752126014) (lf 14966989007) (lf 14966989007)) (lf 1720444884563509310) (lf 9150620972045170425880)) (node (node (lf 125355399856260) (lf 1071984263790706696) (lf 125355399856260) (lf 125355399856260)) (lf 1794139) (lf 3227975) (lf 963870381587251254))) (node (node (node (lf 4899151881) (lf 1144037459110920250) (lf 4899151881) (lf 4899151881)) (node (lf 105015642841239) (lf 90170020102166) (lf 105015642841239) (lf 105015642841239)) (lf 135805324288199) (lf 131953610252342)) (node (node (lf 14161207443) (lf 139653279219838) (lf 14161207443) (lf 14161207443)) (node (lf 47834058006599) (lf 855785095276511268) (lf 47834058006599) (lf 47834058006599)) (lf 974899) (lf 1053942378563813400)) (node (node (lf 1279039888305635348) (lf 136355549888632) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 132506252353681) (lf 891820490707484740) (lf 132506252353681) (lf 132506252353681)) (lf 3547567) (lf 1144014369366392860)) (node (node (lf 19864518664) (lf 6051252709085342334988) (lf 19864518664) (lf 19864518664)) (lf 69825498701915) (lf 3375457) (lf 1008918478931623990))) (node (node (node (lf 1155085) (lf 139651667968072) (lf 1155085) (lf 1155085)) (node (lf 34638576050203) (lf 828750302701420570) (lf 34638576050203) (lf 34638576050203)) (lf 132506789404901) (lf 126452897726536)) (node (node (lf 84022336846697872777953286) (lf 1080987070099095636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1477220814650114056) (lf 127555161341990) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8523800679) (lf 981868287690866712)) (node (node (lf 14966579355) (lf 82472499068936) (lf 14966579355) (lf 14966579355)) (node (lf 14430134419) (lf 108864402407486) (lf 14430134419) (lf 14430134419)) (lf 3293463) (lf 15704064028)) (node (node (lf 7449600047) (lf 8191210129628363997196) (lf 7449600047) (lf 7449600047)) (lf 140202699579551) (lf 3539321) (lf 9371927874227233570870)))) (node (node (node (node (lf 1335443) (lf 123151745351738) (lf 1335443) (lf 1335443)) (node (lf 1499315) (lf 7010483405318030360596) (lf 1499315) (lf 1499315)) (lf 15369789635) (lf 1008889888743620632)) (node (node (lf 1695919) (lf 15705342024) (lf 1695919) (lf 1695919)) (node (lf 4765294659) (lf 1044926383752790048) (lf 4765294659) (lf 4765294659)) (lf 1648386740299874350) (lf 131956831207435)) (node (node (lf 84122774184073) (lf 9150593986731289870426) (lf 84122774184073) (lf 84122774184073)) (node (lf 114362968260804) (lf 104465013653546) (lf 114362968260804) (lf 114362968260804)) (lf 25233924214) (lf 9371927857734559154200)) (node (node (lf 12013838499) (lf 127555697967112) (lf 12013838499) (lf 12013838499)) (node (lf 122609976631495) (lf 15571075166) (lf 122609976631495) (lf 122609976631495)) (lf 3522871) (lf 16107995164))) (node (node (node (lf 7231862348606289805445) (lf 1008923970718318650) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11437260579116744491030) (lf 104463537258516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 127558718357668) (lf 126450682527755)) (node (node (lf 14027202705) (lf 125358688534614) (lf 14027202705) (lf 14027202705)) (node (lf 125908377247941) (lf 8781541979780278698016) (lf 125908377247941) (lf 125908377247941)) (lf 9372026984762366017710) (lf 1008889885857382424)) (node (node (lf 85231410240267290920763402) (lf 9371981940512506298464) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16040714443) (lf 127556637818950) (lf 16040714443) (lf 16040714443)) (lf 140203773386943) (lf 1144046256949018648)) (node (node (lf 88859811120685952352403462) (lf 828743704692031500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1558297154224209946) (lf 3391829) (lf 1035927976698921014))) (node (node (node (lf 79174032212100) (lf 139653278580794) (lf 79174032212100) (lf 79174032212100)) (node (lf 135801968320663) (lf 11812388886) (lf 135801968320663) (lf 135801968320663)) (lf 131407143526567) (lf 9060286522)) (node (node (lf 1220629) (lf 139653681873022) (lf 1220629) (lf 1220629)) (node (lf 118211393151171) (lf 104464611000356) (lf 118211393151171) (lf 118211393151171)) (lf 2023651) (lf 112160387055640)) (node (node (lf 2080595991) (lf 5460866824533992112136) (lf 2080595991) (lf 2080595991)) (node (lf 1080987069898670224) (lf 936857586492899398) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3195149) (lf 117653516009500)) (node (node (lf 95668988559498) (lf 7010483400919983849484) (lf 95668988559498) (lf 95668988559498)) (lf 123710025195727) (lf 3424615) (lf 8265096208204882935862))) (node (node (node (lf 112159850864778) (lf 1008923970718318664) (lf 112159850864778) (lf 112159850864778)) (node (lf 1564735) (lf 87971265249306) (lf 1564735) (lf 1564735)) (lf 1117024664621465828) (lf 139647037456456)) (node (node (lf 100615985504407) (lf 1117018066141511764) (lf 100615985504407) (lf 100615985504407)) (node (lf 120410416455883) (lf 127555698212902) (lf 120410416455883) (lf 120410416455883)) (lf 7986798647) (lf 131951596470296)) (node (node (lf 8191210140627843104918) (lf 87970057289736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 186922681647172) (lf 8191291221909447508030) (lf 186922681647172) (lf 186922681647172)) (lf 3244315) (lf 15705145372)) (node (node (lf 16040468655) (lf 5682272796012252938260) (lf 16040468655) (lf 16040468655)) (lf 9371954918371161129118) (lf 3359103) (lf 9150593966940080570422))))) (node (node (node (node (node (lf 1106053) (lf 1144039661892517942) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 6125012668180596998164) (lf 16040452263) (lf 16040452263)) (lf 193520556818464) (lf 3539327)) (node (node (lf 1302673) (lf 1117010363385823304) (lf 1302673) (lf 1302673)) (node (lf 140200551833775) (lf 8191210137324945391642) (lf 140200551833775) (lf 140200551833775)) (lf 136355549880548) (lf 1008923973335646294)) (node (node (lf 7895918115861830975622) (lf 9150566962934502342742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 129207314800843) (lf 114360350015526) (lf 129207314800843) (lf 129207314800843)) (lf 16712130743) (lf 1053958871238475800)) (node (node (lf 6509830169) (lf 1044926382142177288) (lf 6509830169) (lf 6509830169)) (node (lf 117112149942421) (lf 114362363281476) (lf 117112149942421) (lf 117112149942421)) (lf 3440925) (lf 1008923970718318620))) (node (node (node (lf 1409392645) (lf 136347495497786) (lf 1409392645) (lf 1409392645)) (node (lf 1515699) (lf 7010501419716539875348) (lf 1515699) (lf 1515699)) (lf 15772442819) (lf 131951596077067)) (node (node (lf 5435957261) (lf 1144040757645852744) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 12349341728) (lf 14161584323) (lf 14161584323)) (lf 140203907735783) (lf 139653681233931)) (node (node (lf 88520954912905) (lf 1144039664308437082) (lf 88520954912905) (lf 88520954912905)) (node (lf 6376005711) (lf 107764488994884) (lf 6376005711) (lf 6376005711)) (lf 16712122552) (lf 9150593950447406153752)) (node (node (lf 12013887651) (lf 1044942874816839688) (lf 12013887651) (lf 12013887651)) (lf 135804653068439) (lf 3350935) (lf 16108044316))) (node (node (node (lf 581639) (lf 128657490919482) (lf 581639) (lf 581639)) (node (lf 105015777091751) (lf 15570468884) (lf 105015777091751) (lf 105015777091751)) (lf 13208400242012120989734) (lf 100064618414134)) (node (node (lf 1812127763) (lf 1144034165810774106) (lf 1812127763) (lf 1812127763)) (node (lf 954875284410613892) (lf 15570567200) (lf 954875284410613892) (lf 954875284410613892)) (lf 132507192074417) (lf 1116976278524887064)) (node (node (lf 119857371897994) (lf 16108044516) (lf 119857371897994) (lf 119857371897994)) (node (lf 53331750363153) (lf 15973351534) (lf 53331750363153) (lf 53331750363153)) (lf 1148553160883421374) (lf 981884780365135900)) (node (node (lf 1035923583015338118) (lf 6051225687487578062860) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 122060489244874) (lf 3490135) (lf 963870381587365942))) (node (node (node (lf 221195) (lf 139653681233978) (lf 221195) (lf 221195)) (node (lf 9076653869361651826838) (lf 8191210135125922136086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 135805189808295) (lf 15703949323)) (node (node (lf 14295408787) (lf 1080981572540874836) (lf 14295408787) (lf 14295408787)) (node (lf 1035945575395639430) (lf 15570599972) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1728691) (lf 125354526588952)) (node (node (lf 6375858207) (lf 5903624711100845686792) (lf 6375858207) (lf 6375858207)) (node (lf 6107619411) (lf 127557308973136) (lf 6107619411) (lf 6107619411)) (lf 3244303) (lf 15703949340)) (node (node (lf 352293) (lf 11812306956) (lf 352293) (lf 352293)) (lf 123710025162911) (lf 3252619) (lf 9150548930943806783542)))) (node (node (node (node (lf 1597573) (lf 1117021362663129142) (lf 1597573) (lf 1597573)) (node (lf 16107577518) (lf 7305604288900155785236) (lf 16107577518) (lf 16107577518)) (lf 15101313232) (lf 819738698689216523)) (node (node (lf 1433739) (lf 1035947767908483144) (lf 1433739) (lf 1433739)) (node (lf 139650796011678) (lf 792723705108398112) (lf 139650796011678) (lf 139650796011678)) (lf 130857656139978) (lf 1117012563684425818)) (node (node (lf 1253401) (lf 9150621006130030886998) (lf 1253401) (lf 1253401)) (node (lf 8634058124478226456714) (lf 101166882308138) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 16577781975) (lf 8265105198911463276568)) (node (node (lf 123156108132504) (lf 11812274184) (lf 123156108132504) (lf 123156108132504)) (node (lf 117112082825364) (lf 1044949476047454278) (lf 117112082825364) (lf 117112082825364)) (lf 3457321) (lf 1117012562409111580))) (node (node (node (lf 13221568645) (lf 15705145402) (lf 13221568645) (lf 13221568645)) (node (lf 1515685) (lf 891809493175287828) (lf 1515685) (lf 1515685)) (lf 128108474425509) (lf 100064886702108)) (node (node (lf 11879456909) (lf 136355548954696) (lf 11879456909) (lf 11879456909)) (node (lf 15235342531) (lf 7674701306558673305632) (lf 15235342531) (lf 15235342531)) (lf 140203773485287) (lf 1144050654123114616)) (node (node (lf 720660063086346376) (lf 1117021365079048282) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7449862223) (lf 15570763952) (lf 7449862223) (lf 7449862223)) (lf 69826438225983) (lf 1117018062114979864)) (node (node (lf 303109) (lf 1044949471886704648) (lf 303109) (lf 303109)) (lf 1108003719927611542) (lf 3506497) (lf 100060390441014))) (node (node (node (lf 1630343) (lf 128657893621818) (lf 1630343) (lf 1630343)) (node (lf 135802102669479) (lf 792721505414021142) (lf 135802102669479) (lf 135802102669479)) (lf 135805726957799) (lf 125356540518454)) (node (node (lf 14161191059) (lf 15705342156) (lf 14161191059) (lf 14161191059)) (node (lf 1026937276964839556) (lf 891809494249029668) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507124957360) (lf 918834389742698520)) (node (node (lf 18143888236557) (lf 1117021365884354662) (lf 18143888236557) (lf 18143888236557)) (node (lf 132506252353741) (lf 12752191550) (lf 132506252353741) (lf 132506252353741)) (lf 3318163) (lf 128655074705436)) (node (node (lf 2617548809) (lf 7010456379322219577356) (lf 2617548809) (lf 2617548809)) (lf 999919527894007962) (lf 3490139) (lf 131953609736246))) (node (node (node (lf 1269899) (lf 15302492232) (lf 1269899) (lf 1269899)) (node (lf 136901614297241) (lf 6051252716781923729434) (lf 136901614297241) (lf 136901614297241)) (lf 9076843046387410583718) (lf 139647305891898)) (node (node (lf 954846693886673028) (lf 9371927890719907987540) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 40136939708425) (lf 101166882275366) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495) (lf 1116976278525132824)) (node (node (lf 14966595743) (lf 81372987424776) (lf 14966595743) (lf 14966595743)) (node (lf 14295916691) (lf 130857454469230) (lf 14295916691) (lf 14295916691)) (lf 3211543) (lf 119852807815196)) (node (node (lf 3154468903) (lf 12349177868) (lf 3154468903) (lf 3154468903)) (lf 140202699612367) (lf 3449251) (lf 1053962171786674230)))) (node (node (node (node (lf 1204363) (lf 9372062982216054931510) (lf 1204363) (lf 1204363)) (node (lf 3959873587) (lf 6272613642368306118676) (lf 3959873587) (lf 3959873587)) (lf 15101198496) (lf 112160387719192)) (node (node (lf 1695879) (lf 1117015860944044104) (lf 1695879) (lf 1695879)) (node (lf 2621502) (lf 828753601639006240) (lf 2621502) (lf 2621502)) (lf 1071985919098699946) (lf 139653278580747)) (node (node (lf 18143619751945) (lf 1117024663345496150) (lf 18143619751945) (lf 18143619751945)) (node (lf 114912724082829) (lf 855785095679164458) (lf 114912724082829) (lf 114912724082829)) (lf 2039929) (lf 8265123213309972791320)) (node (node (lf 2886000675) (lf 891813890416492552) (lf 2886000675) (lf 2886000675)) (node (lf 12618104422856248672326) (lf 122059750096976) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359031) (lf 131956428505116))) (node (node (node (lf 11074183301) (lf 128657088217146) (lf 11074183301) (lf 11074183301)) (node (lf 101167016476820) (lf 936849887495585812) (lf 101167016476820) (lf 101167016476820)) (lf 127558718603428) (lf 9328721948)) (node (node (lf 14026940553) (lf 125358554316884) (lf 14026940553) (lf 14026940553)) (node (lf 117111747289283) (lf 107762877497376) (lf 117111747289283) (lf 117111747289283)) (lf 140203773452495) (lf 112160386809880)) (node (node (lf 828750302635262088) (lf 131956697989216) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16040730831) (lf 999903582692819006) (lf 16040730831) (lf 16040730831)) (lf 1720444884026638398) (lf 9371981900930087698456)) (node (node (lf 1368103) (lf 6051198665889813790732) (lf 1368103) (lf 1368103)) (lf 52232909840411) (lf 3457353) (lf 981884780365168694))) (node (node (node (lf 79791760533807327459983364) (lf 15705342010) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 100617327796375) (lf 828753600967917590) (lf 100617327796375) (lf 100617327796375)) (lf 135805324288167) (lf 1116992772475125814)) (node (node (lf 12013756563) (lf 1117019165116268646) (lf 12013756563) (lf 12013756563)) (node (lf 56630151028807) (lf 936849888569327652) (lf 56630151028807) (lf 56630151028807)) (lf 811091) (lf 1080963976328036376)) (node (node (lf 1279039888305635340) (lf 139654084771966) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1080987069898670284) (lf 936856486981271620) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3383707) (lf 4832313372)) (node (node (lf 1400875) (lf 6125039685380314759180) (lf 1400875) (lf 1400875)) (lf 69825498701911) (lf 3440993) (lf 128656552149046))) (node (node (node (lf 9887580933094851559428) (lf 125358553333832) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1414164371814629418) (lf 7010483408616565243930) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 136904835916005) (lf 15704612936)) (node (node (lf 84023517438318590189256710) (lf 9150593983432754987092) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1663051) (lf 855785095410728998) (lf 1663051) (lf 1663051)) (lf 8523800663) (lf 1008889885857742872)) (node (node (lf 12819095703) (lf 5903651732698609958920) (lf 12819095703) (lf 12819095703)) (node (lf 14698569923) (lf 8191246185913173721150) (lf 14698569923) (lf 14698569923)) (lf 3424537) (lf 136347495497756)) (node (node (lf 11879702699) (lf 108861046964236) (lf 11879702699) (lf 11879702699)) (lf 9371954918371161194702) (lf 3187075) (lf 8486511180285328752694)))) (node (node (node (node (lf 1597587) (lf 15301410874) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 7305631310497920057364) (lf 1466531) (lf 1466531)) (lf 15369789603) (lf 125354526310411)) (node (node (lf 7600842271574581133446) (lf 16107995208) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 5033730115) (lf 93469226123296) (lf 5033730115) (lf 5033730115)) (lf 132507192090855) (lf 1117019159478976523)) (node (node (lf 101715094462613) (lf 1035953273251348570) (lf 101715094462613) (lf 101715094462613)) (node (lf 936861435992506508) (lf 122057199960106) (lf 936861435992506508) (lf 936861435992506508)) (lf 3080313) (lf 1026943870544117784)) (node (node (lf 15235063971) (lf 104462731952136) (lf 15235063971) (lf 15235063971)) (node (lf 122609976631447) (lf 15973810286) (lf 122609976631447) (lf 122609976631447)) (lf 3359035) (lf 136354743648284))) (node (node (node (lf 1105927) (lf 128657222451258) (lf 1105927) (lf 1105927)) (node (lf 11437512784544503578662) (lf 8191210134026410508308) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1892455) (lf 15704612892)) (node (node (lf 7674638256168252833928) (lf 1117010369023246422) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 117111747289221) (lf 114359947362336) (lf 117111747289221) (lf 117111747289221)) (lf 8855513644349823500462) (lf 125354526343192)) (node (node (lf 85232590831888008332066826) (lf 1117021365481701472) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14966972615) (lf 13960085584) (lf 14966972615) (lf 14966972615)) (lf 140204243271902) (lf 9372062965723380514840)) (node (node (lf 100617059360931) (lf 7010429357724455305228) (lf 100617059360931) (lf 100617059360931)) (lf 1558295504352788506) (lf 3424597) (lf 128655074738230))) (node (node (node (lf 83572078723204) (lf 1117019159478976570) (lf 83572078723204) (lf 83572078723204)) (node (lf 7010591510958326464662) (lf 855785094336987158) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 127008828350631) (lf 9328721978)) (node (node (lf 46731190542357) (lf 136355549642872) (lf 46731190542357) (lf 46731190542357)) (node (lf 127008023044291) (lf 8191210142822503530532) (lf 127008023044291) (lf 127008023044291)) (lf 2023635) (lf 954846689523875864)) (node (node (lf 4228112411) (lf 5682227753418909384712) (lf 4228112411) (lf 4228112411)) (node (lf 1080987069898653840) (lf 13289062470) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3244301) (lf 119852807700508)) (node (node (lf 1053937981793255562) (lf 7305631306099873546252) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 140202833862875) (lf 3457383) (lf 9150539923744552026166))) (node (node (node (lf 112159649513604) (lf 125358687567944) (lf 112159649513604) (lf 112159649513604)) (node (lf 4228341815) (lf 101166882177050) (lf 4228341815) (lf 4228341815)) (lf 1117024664621465828) (lf 15302492299)) (node (node (lf 118209782161559) (lf 9150621005030519259220) (lf 118209782161559) (lf 118209782161559)) (node (lf 120410282221763) (lf 104464745218086) (lf 120410282221763) (lf 120410282221763)) (lf 7986667575) (lf 1116976278525247512)) (node (node (lf 1318945) (lf 1044923083607244808) (lf 1318945) (lf 1318945)) (node (lf 186922681647124) (lf 122058542137406) (lf 186922681647124) (lf 186922681647124)) (lf 3277083) (lf 136353133035548)) (node (node (lf 11745452199) (lf 792716007721582612) (lf 11745452199) (lf 11745452199)) (lf 9371954918370892693662) (lf 3383707) (lf 9371954895824997842998))))) (node (node (node (node (node (lf 1138821) (lf 1080990366620762166) (lf 1138821) (lf 1138821)) (node (lf 16040583343) (lf 6272586620770541846548) (lf 16040583343) (lf 16040583343)) (lf 1585320401457250336) (lf 83571943637016)) (node (node (lf 1433745) (lf 1144031961552699464) (lf 1433745) (lf 1433745)) (node (lf 140200551833759) (lf 1044939577489866778) (lf 140200551833759) (lf 140200551833759)) (lf 131407411962059) (lf 1117010364392734806)) (node (node (lf 7896026202252887867526) (lf 9371927891819419615318) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 129207314768067) (lf 122056931524646) (lf 129207314768067) (lf 129207314768067)) (lf 17114783975) (lf 9150539907251877609496)) (node (node (lf 123705863954585) (lf 93467615510536) (lf 123705863954585) (lf 123705863954585)) (node (lf 14295908548) (lf 1044949475913236548) (lf 14295908548) (lf 14295908548)) (lf 3490077) (lf 125358687567900))) (node (node (node (lf 9463472261) (lf 139646433034298) (lf 9463472261) (lf 9463472261)) (node (lf 12416606373) (lf 7010510426915794632724) (lf 12416606373) (lf 12416606373)) (lf 15772442787) (lf 1116976279532273688)) (node (node (lf 2214731785) (lf 16108044360) (lf 2214731785) (lf 2214731785)) (node (lf 15235326147) (lf 999900283084193824) (lf 15235326147) (lf 15235326147)) (lf 132507192058031) (lf 136355548954635)) (node (node (lf 101715094446217) (lf 9150621008329054142554) (lf 101715094446217) (lf 101715094446217)) (node (lf 7449747535) (lf 108864000622662) (lf 7449747535) (lf 7449747535)) (lf 136905708339384) (lf 9371954879332323426328)) (node (node (lf 15235113123) (lf 108860778528776) (lf 15235113123) (lf 15235113123)) (lf 1108007568553951430) (lf 3375425) (lf 136355146301468))) (node (node (node (lf 1122439) (lf 131956025802810) (lf 1122439) (lf 1122439)) (node (lf 105015777091735) (lf 5903651740395191353366) (lf 105015777091735) (lf 105015777091735)) (lf 131407277777123) (lf 981884783653765174)) (node (node (lf 10134659219) (lf 125359359623264) (lf 10134659219) (lf 10134659219)) (node (lf 1026932878448541828) (lf 91270471270436) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 132507191877809) (lf 1143997876691763224)) (node (node (lf 119857170497674) (lf 136355147186296) (lf 119857170497674) (lf 119857170497674)) (node (lf 123709085573325) (lf 130857454403694) (lf 123709085573325) (lf 123709085573325)) (lf 3195139) (lf 1008906378532012060)) (node (node (lf 1035927981061849222) (lf 6125012663782550487052) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 122060489244826) (lf 3359067) (lf 981884780365283382))) (node (node (node (lf 352267) (lf 136355548954682) (lf 352267) (lf 352267)) (node (lf 9076653868811560468630) (lf 108861718052886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076870068535266394310) (lf 16106602507)) (node (node (lf 10268876933) (lf 8265123246295321624660) (lf 10268876933) (lf 10268876933)) (node (lf 1035945575865442438) (lf 130852890460196) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 135255098540210) (lf 1035911484024504344)) (node (node (lf 10805829787) (lf 792714907404632072) (lf 10805829787) (lf 10805829787)) (node (lf 14430150867) (lf 14899675230) (lf 14430150867) (lf 14430150867)) (lf 3260687) (lf 16106602524)) (node (node (lf 352269) (lf 127555161128972) (lf 352269) (lf 352269)) (lf 140202833862863) (lf 3375481) (lf 9371909859828724056118)))) (node (node (node (node (lf 1204359) (lf 1144042960427401270) (lf 1204359) (lf 1204359)) (node (lf 131953275027600) (lf 84672327663636) (lf 131953275027600) (lf 131953275027600)) (lf 15101313184) (lf 819738704393715736)) (node (node (lf 1695883) (lf 1144034160575987784) (lf 1695883) (lf 1695883)) (node (lf 139650795946142) (lf 90170691190816) (lf 139650795946142) (lf 139650795946142)) (lf 130857656139946) (lf 1117015860944044043)) (node (node (lf 18143619768341) (lf 9371981935014948159574) (lf 18143619768341) (lf 18143619768341)) (node (lf 8634058123378647646346) (lf 855780697632653354) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16577781943) (lf 1026938372985896984)) (node (node (lf 123156108132496) (lf 127555161096200) (lf 123156108132496) (lf 123156108132496)) (node (lf 14295793812) (lf 122059079008326) (lf 14295793812) (lf 14295793812)) (lf 3522857) (lf 125359358738460))) (node (node (node (lf 10000375941) (lf 136353133035578) (lf 10000375941) (lf 10000375941)) (node (lf 1515669) (lf 11812372500) (lf 1515669) (lf 1515669)) (lf 125909316706469) (lf 3892543499)) (node (node (lf 14026940557) (lf 139654083887176) (lf 14026940557) (lf 14026940557)) (node (lf 14161633475) (lf 104464342564896) (lf 14161633475) (lf 14161633475)) (lf 131407411994799) (lf 819738698689249304)) (node (node (lf 828750302635278484) (lf 1117024663613931610) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14027448523) (lf 130854233178222) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640414) (lf 1144039659879251992)) (node (node (lf 15369281699) (lf 122054918258696) (lf 15369281699) (lf 15369281699)) (lf 1108007568553853078) (lf 3522881) (lf 112162400321590))) (node (node (node (lf 1122313) (lf 131956428505146) (lf 1122313) (lf 1122313)) (node (lf 135802102669463) (lf 828750302432985110) (lf 135802102669463) (lf 135802102669463)) (lf 131407277777095) (lf 1035927976698888203)) (node (node (lf 10403111059) (lf 16107995340) (lf 10403111059) (lf 10403111059)) (node (lf 47833655337027) (lf 11812503588) (lf 47833655337027) (lf 47833655337027)) (lf 132507124760752) (lf 1026920780799590424)) (node (node (lf 15944730714125) (lf 1117024664419237990) (lf 15944730714125) (lf 15944730714125)) (node (lf 123709085556881) (lf 999903583229689918) (lf 123709085556881) (lf 123709085556881)) (lf 3449251) (lf 131953609588764)) (node (node (lf 19864535076) (lf 7305604284502109274124) (lf 19864535076) (lf 19864535076)) (lf 1826911) (lf 3539291) (lf 1116992771199664182))) (node (node (node (lf 1400971) (lf 15705145416) (lf 1400971) (lf 1400971)) (node (lf 16711622809) (lf 6125039693076896153626) (lf 16711622809) (lf 16711622809)) (lf 9076870068535266164902) (lf 117656804573256)) (node (node (lf 1237015) (lf 1026943874570649684) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 891809494383247398) (lf 44535120453641) (lf 44535120453641)) (lf 8121147479) (lf 1143997876692008984)) (node (node (lf 10671579287) (lf 792716006916276232) (lf 10671579287) (lf 10671579287)) (node (lf 14698602707) (lf 107764890763326) (lf 14698602707) (lf 14698602707)) (lf 3227927) (lf 123151745351708)) (node (node (lf 4228243499) (lf 127555697999884) (lf 4228243499) (lf 4228243499)) (lf 140202699612319) (lf 3473785) (lf 1080983769550897206)))) (node (node (node (node (lf 1335435) (lf 13690798138) (lf 1335435) (lf 1335435)) (node (lf 3691405347) (lf 792721505279803412) (lf 3691405347) (lf 3691405347)) (lf 15504023779) (lf 963853892201398296)) (node (node (lf 1433759) (lf 1144037459110920264) (lf 1433759) (lf 1433759)) (node (lf 21475344416) (lf 7010510433512864399392) (lf 21475344416) (lf 21475344416)) (lf 1957999) (lf 128658296324107)) (node (node (lf 1261025489527668744) (lf 9372062999808240975958) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 112713566560397) (lf 12349423658) (lf 112713566560397) (lf 112713566560397)) (lf 25233924214) (lf 1026940572009185304)) (node (node (lf 11208532131) (lf 936849886690279432) (lf 11208532131) (lf 11208532131)) (node (lf 12618104419007622332438) (lf 15570960464) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3408183) (lf 1117015860944044060))) (node (node (node (lf 13221666949) (lf 1117009263874179130) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 12349243412) (lf 1499191) (lf 1499191)) (lf 1044961022799544484) (lf 117656804573212)) (node (node (lf 11879587985) (lf 128657089200212) (lf 11879587985) (lf 11879587985)) (node (lf 125907840311491) (lf 108862389141536) (lf 125907840311491) (lf 125907840311491)) (lf 140203773452463) (lf 963853888912588824)) (node (node (lf 1269787) (lf 1117018066946818144) (lf 1269787) (lf 1269787)) (node (lf 13893198023) (lf 13154779204) (lf 13893198023) (lf 13893198023)) (lf 140204310388959) (lf 1117021360649863192)) (node (node (lf 6912663591) (lf 6124985642184786214924) (lf 6912663591) (lf 6912663591)) (lf 1558297154224275530) (lf 3342667) (lf 1008906378532044854))) (node (node (node (lf 684626317392527492) (lf 16107995194) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 105015642742935) (lf 91269531746326) (lf 105015642742935) (lf 105015642742935)) (lf 128108608413863) (lf 1144014369366392843)) (node (node (lf 14161240211) (lf 16108044492) (lf 14161240211) (lf 14161240211)) (node (lf 56630687899719) (lf 12349374500) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 9371765728147973521432)) (node (node (lf 1279038238836817932) (lf 1144050660498456696) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1008921229322190992) (lf 13154844740) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211529) (lf 13690683420)) (node (node (lf 10994520702000933650442) (lf 6272613637970259607564) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 69825364451415) (lf 3490145) (lf 1117004869988712502))) (node (node (node (lf 79174300680324) (lf 1117009263874179144) (lf 79174300680324) (lf 79174300680324)) (node (lf 1414164371814629402) (lf 7305631313796454940698) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 136905372803303) (lf 16107233352)) (node (node (lf 84023517546408279781031942) (lf 9371954912317672259668) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12175256455500754599946) (lf 936849888703545382) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8523800631) (lf 125354526703640)) (node (node (lf 14966579351) (lf 792721504474497032) (lf 14966579351) (lf 14966579351)) (node (lf 14698569875) (lf 1044943977952362558) (lf 14698569875) (lf 14698569875)) (lf 3522841) (lf 139646433034268)) (node (node (lf 11879702695) (lf 122055186694156) (lf 11879702695) (lf 11879702695)) (lf 8265145767599913156766) (lf 3219847) (lf 1053965470321606710)))) (node (node (node (node (lf 1597603) (lf 126450682888250) (lf 1597603) (lf 1597603)) (node (lf 1466515) (lf 7674566191972782178324) (lf 1466515) (lf 1466515)) (lf 15772475619) (lf 125354527252504)) (node (node (lf 1187857) (lf 136354743648328) (lf 1187857) (lf 1187857)) (node (lf 5033746499) (lf 11812470816) (lf 5033746499) (lf 5033746499)) (lf 140203907735787) (lf 1144040757645852683)) (node (node (lf 88520954929289) (lf 128658163056730) (lf 88520954929289) (lf 88520954929289)) (node (lf 114362968260748) (lf 15570649130) (lf 114362968260748) (lf 114362968260748)) (lf 136905775456441) (lf 8486511163792654336024)) (node (node (lf 11476983971) (lf 8191210127429340741640) (lf 11476983971) (lf 11476983971)) (lf 118211661586583) (lf 3391803) (lf 131956831207452))) (node (node (node (lf 73735) (lf 1117010363385823290) (lf 73735) (lf 73735)) (node (lf 11437512784544503578646) (lf 108861583835156) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 61029808136231) (lf 136347495137291)) (node (node (lf 1543675923) (lf 125358956970074) (lf 1543675923) (lf 1543675923)) (node (lf 125907840311429) (lf 8191291205416773091360) (lf 125907840311429) (lf 125907840311429)) (lf 9372026984762097385646) (lf 1035911484024258584)) (node (node (lf 120407194820755) (lf 1117024664016584800) (lf 120407194820755) (lf 120407194820755)) (node (lf 16040714439) (lf 127557308907600) (lf 16040714439) (lf 16040714439)) (lf 140204243271870) (lf 100059450884124)) (node (node (lf 127005875298467) (lf 7305577262904345001996) (lf 127005875298467) (lf 127005875298467)) (lf 122610245066955) (lf 3490133) (lf 131953609621558))) (node (node (node (lf 83572548509830) (lf 1144040757645852730) (lf 83572548509830) (lf 83572548509830)) (node (lf 9076653869361651925158) (lf 12349259798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 135805726941383) (lf 123154631229498)) (node (node (lf 10182728842672787832836) (lf 1144050658485190776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 127008023109831) (lf 108862657576996) (lf 127008023109831) (lf 127008023109831)) (lf 2023603) (lf 963853888912834584)) (node (node (lf 6375596059) (lf 5903588682303826657288) (lf 6375596059) (lf 6375596059)) (node (lf 1728595) (lf 127556637884486) (lf 1728595) (lf 1728595)) (lf 3260685) (lf 123151745237020)) (node (node (lf 128654538793098) (lf 87970325725196) (lf 128654538793098) (lf 128654538793098)) (lf 123710025195679) (lf 3285391) (lf 9371900852629469298742))) (node (node (node (lf 81605370723245044590002182) (lf 1035945568885194824) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8523341883) (lf 855780696558911514) (lf 8523341883) (lf 8523341883)) (lf 131957033582820) (lf 126457528238091)) (node (node (lf 118209782145171) (lf 131957100544084) (lf 118209782145171) (lf 118209782145171)) (node (lf 129206375243971) (lf 1044939578295173158) (lf 129206375243971) (lf 129206375243971)) (lf 17114800375) (lf 1143997876692123672)) (node (node (lf 2214830105) (lf 90169080578056) (lf 2214830105) (lf 2214830105)) (node (lf 1531270608053633044) (lf 15570812990) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3326235) (lf 139651667968028)) (node (node (lf 12819226795) (lf 828744804740546580) (lf 12819226795) (lf 12819226795)) (lf 9371950412022486253726) (lf 3408255) (lf 1035953270835429430))))))
set_option maxRecDepth 524288 in
private def p23859 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb2212cc25904a6139a5eac20717a931f620c849298f70cf4170405d805201722b8c029178d000e07a8571000531e6090818a98ef007c1634c75833606ca2a5c127184d126e2a5849a98c331841444c73867e0fe2638c02b184d3186103853c97bb102c0c745f98a1214f22fbc43105910c66057831900f117d615382a509cd17b60b5818a8bcb14241f1853c83af053c0eb45e384ca04122f0c0af00ed0996288825e83af03040eb425d84ba137c13245dd8156062a2edc04d17b90ea61d483aa83af07bc0eb40238182008a2ecc15918c104ee032813a827b019409e41bb808606ea07bc04101ed03d602080f481e7010407942f780d20bda03ac06300e916c62f685da8b3317b42cc458b8bda162a2bac5ed0ae9164e2fc85928b0717e42c145498bca15222b0c5f50ac116be2d885ae8b4716c42d1458f8b62163a2bbc5b10aed175e2ec85d68b9b17642e645c58bb217122dfc5d90b7d161e2ec85868ba3178c2ee45b58bc616d22a5c5d10bc1151e2fb85468007152c00145498a92000a2a3c547000531be0548027184d30460258c1098db140c2924be980de2fa25f5c06f17d52f7e0378bde977701345dd430980e20c2203ec06b00f9070e02581c2861701c4185430f80e20c3a0e5c04b0395071e02581c6838b012c0e241c9809607220edc06f03b5077603781dc83bf01bc0ef4bb580de2ed20f0c06f03c10b8e02682e282070124081410980920422085c0490215017e023805e80f301ac03c407b80d601ea083c049020d04160248104828701b40a1414180da05020a3c06d028d0b9602682e485cf013417342e1809a0b825fbc50117ed2f6e1548bda80b700ac02d4c6b816a30ba5d2c04b174930e61038c3898d301240b481210205308e0b480490232308a633c425004101de035807698cb140c29041d780ce057413981d702750176023812700b9318e018857d80d602ac03b42e9809a0ba20ebc57d03ad16de1b783ca8b23127c2a1457d8b2215f22d2c5a50b6d318605f810f01e5317e00e82ca98bb065c0d94bb780de2eda62dc0bb0666027239fc2810e7d30b603781f501390c36038830c80ff01fc61680f498b302b462b431180e20c4262bc04b03ee027262ac33307fd314e11882608ac3158403f457b84d209822bcc27f0f69083e264820e8ac715bc2bd4557800601fc2b1854681bf07ec26040a784e601fc2bc813a80ab07ec2654023804600fc053814b00aa155c06f4c5198860a62615c1971855313e1b283d1077131360fc828e9897073c624c58d0bdd311e13f82948bbf17fc2cfc5f90b3d16462ef8590988b02b410545b380d602b42d94c438bd616aa608c1f7038516362f1858c80af021404880568a370d8c28d45518aa216fa28cc4eb0a3117f62ff85c98bf217222cec59d0bfa30422f5c5ed0bd516ee2fc85ba98830a542aac5550b3930fe1a684ce987b13d41ea85329877085414182768bf702ac61045698bfa17ec60545578ad217dc2ab4c39866a02722b2c0a90ac930de0248175048e040a61ac02b178d30ce2fe859c80b300a402c455b8bee156a2d9c03100ed1596035802700ed0b6603f82d90aca17942d94c3186720ffa617c02b1791015e01480568acf159c03f456f8bca15ba616c56f0bca15922b3c5670ae203ca610c06b184115ae2fa856a9857080c0258245038530a62ef857c984f011c02b45798af2158e2fb8562828b01b40a24c25810a082a611c0c702052f660378c228b1301c45ec454d8a9a1622611c1ff03bd052603680cf029130860178076983f02140438292983b012c10181970389306e275853117672ecc28b4c19805a2f0a60bc06d02910a3619e840c85170a3404b828a982b0264147459b894a14fa2a9c5530b35304e0d081a309cd146e1be85bf0a3615462a885f09823169c14b4c0f81fa098a606c4ed0a2d054e09c8152981713ac299454f8bd6153c2d58294981313e416b8394980f14141358524980b16b414b4c03833600822aac5550b4d300627b853297ff0a5c11f8bfd8b4e16562fe85948b7b03c411f45858b0a17b42de4bfb89fe14fa5fcc5cd0bb216822e3c5fd0b8d2fde23b852097eb02dc1054bf3872a2fc62dc85c38bfa170a5f7c4e717db006c00e842897d707fc0ed4be983fa07725f3c2bb06351756180831a86bb145c20185eb0bda17521aac35501120d725f2c4f7050208f25f1c36106f52f86004801d05892f7e0cc81da978f011c02e412585522f1a02cc0470162049402c45718bbe15c25eec2e308a7112422984e6833b023c04a80208337066c0ce84e6875314341d4804d066e0b8a5edc04d066e0b825ecc3390621047e0588169023e062a5ebc4cb09a207ec5eac34101392f4e066837897a3136c27083aa979f02c4023812900ad064e0418091031d06360c9808503192f3627f85249797025c0c7405b808e02cc02d4bc9808e016a5e3c071066e0c221d7c3af09ba0ea25dec07105462ef25e2c33107f3013415082e287eb0fe404c83f49787011c05a805a97830ccc1fd4bbf808e0cc41714bbd86260cbc1844bbb86620b825dcc1b1035e00825dbc20103bd2ed60cf81da9767179c5d8c5fd0bf52ebe277851a975b09b4292414381ae050a5d5c4f10a352ea61b5836d00412e9e10a827d04e92e960cf81fd03952e8e1e88ba186ca0eda5cfc1b7039d) (q (ReplayFast.packedGroup 6 0xd3418f464180e201b41ee83c88c6301bc3408631029a053c50a46318d0201ac03789b90296275a316c07100de19f22dec36306f916de038806d0b6d13f627e85bc8b6f0da41e542cd939208e44fd8a4702a2270a11fc2cd047e18c400a808b0206042c04682890c5a16dc4de826f0c811a3623c85208b6f31b4320821500e201b44e685a304ee04e42db868c939b01b430289cd0d1a04e454049cd80e201b41b78659079a1ab41e78c008c5b00540458103021618b432a8c6d137b048408e8642859b08fc31880150116040c08582cd13792726035806d14de28140a889c6937b09f432a468180d601bc03689c914e20544503467d8d0231f433e465980e201b41b783eb07991936038806f191d191e6a28a808c8701ac03685538c72351a11fc08b002a042c519864d0aa608fa31cc9bd1436053c4ed423f8c6218e432384f1042a03bc046808b00d60a2413e8643047e26f413b85978b3e165a2a9c08b002a042c3268631011a01ac03682890aa618b409c8b15192e196413f8a0b139a054453a8c6915012c560458081031e2c522a9c4f1042a03bc13e85529a8f351c53a4b158c5a04e4035806d162a283a2a9c23f0a2e154c2f94b1594f605444e8464d81160234144864c8ca30f8c207464d962a01c4037864d0ca12c5600a808b0206047458a86309a970d6c18f4b1580d601bc13e8b1503ce27a25ffc3d3077128ce038806d0b6d193663e864c8c8713c410a827d17fd18c631886431465352624f84ce9a8317cc28b4643802a022c081811d0242190c085808d00d601b41448d410306197c64b866d050226f46a3ca0b02a227324dec14b029a26f26a0c06b1a8228846a1c14f13bd35060368a7a9467190c00a808b021602341448d410c86022c00a810b011a0a24040806b00da308c0c78c970cda0a0454089e9029e28ca6a0c06b1a82351413e8d429a8b27a40a68aa29a870a043368c970cbe060c5524d4180da29cc540818304fa0a0432f8c970cd934fe0fe819f038934f619e85da9a7706940d384e69a73065c0e24d3789e614c269ac16b013934ce05b8d3182da0272697c33f05cd34b60fa8bde9a5705ac6904d29803a34645d480ec8ad315a42f343a186e20e8415684e6848701241214d27807231fa2fec5fd0771090e02683ae847708ec26982428277056c062813a9a4b080c1444d238406070a690c1f90511347e0b582889a3b021c144407f808201fa68dc039004134662108d178a1e139a68ac09b011207140058bc89a2705bc067810a9a230cf4173469f866e1a7a109c17103fe0a22106c213010e0832687c1b715e934361b0837c9a1704544ce4d098a0a11e42914d0786de0f1a674c369070d334e1008bde8d3f0aa4171469d845e1492166c5030cfd0b0e161800d059901e605780788d3700cc18b869785460b12348c5210d17136c21a406980d21a74348869b0d2e11e420c85290d0708b421a467f84de14922eac36907110ef61808cc480d301a434843bb86d20e320abc27f04f101a633f83bb056601a467485e90b9201940ab83bd0d06334c345869b0d2e10642ea83010866130c24643bb80d233a42f485c900ca055c1de868319a61a2c2f38bb10b760eec34f837b06be19fc34b8cff89d6106418083c519fe12321dec3bd071a0aec33f4d0586d20aec1c64d0381fa0ec628883b09a0314441304cff892e0f3c2974cfd89c210d42198039054a0b1267dc367071133e615d838e99ef086c11a4cf5857610e2679c0c9028133c61a6841499df144407e826099db10642464ceb86020f1231dc51101fa0eaa2c1c41d00410ef6032806906be0da41de415781b601940318ce90bd2160c0ab863a99d30eec28c869e99cf07fc1474ce5883a106c0104ce386d20f12670c4dd07890ef61de868a99bf12ac04e4cdd89de145c66dcc43052d33661a6840c8cc70f2426e85410c9f05c465d43bb8d220eec33145a1986616021ddc64f00ca01a4033867f0d2e1a6c20c849f091a14f429f83cf04f60c0413c868b0b4217341dd4cd7883210d2627c06500c6313a327c4ff0d3a142c3278067175617a42cf8ba70cc5313e0c181548b97313c2e585eb0a2d335619983530139334e1b183bc97bb14242a24a4b80d602ac04e4a4985420b820b2c30d06220a8c191415f82ca056c0af416582ca29240b18a8482cb05840ae81651495299605c8bdc82bf057c0ae8a648ad715ac2ac4cd1883e1232667c2ed166d33360fc8c9c804f009c03c43c182de033c0a041438782050a665c0d5028133260598cc7805a2f22662c36f07b20f12661c135020533060648cbf82ce050265ec2a1074631ea65dc141028a035c1e24cb98166017a65bc4c706b5319e2138c66995f07ec657445f88b2117c2734cb58852139a659c0b7031532c604b818a995f131c1084cad8a1614f2655c0b70316025c10541ef855a0aac27340a780ce07bc0534ca98bea0b12653c33105c532961b38386994712a429e4ca186c60eda612c0971849327e059820a993b02ec1074c9b815a308264cc40b0321325e28483e30a8131e60b48c78992b2ff414a4c93896214f22a5c0b30a95324620c8432991f127c248454b8052152a646c09b06ad322e0bc8288991307e40bc8c5a97ab05e45ea4c87883e124a642c4a10139320e0fc820a9903031c0854c3982ea012461c4c7f8bea) (ReplayFast.packedGroup 6 0x4446bb804701b601240968607012b05440a589d08023004c4ba820f145e044420582430022185c1c98094807b35b466740118026102c121817d12ea083c0088095007a028e628851c812b25d417780930c4100f61c98548802728bc107811112ea0044009803d079e0e4c12185490c2d00f6009820f145e044406d8049008e06440c986268027083c517811101b602440418049008e004c30c818f0259004e2ac8975041e28bc08882ef01b6012c01e851d0be2175c04a8d731612004c5778b9313f20ca414f80a30811025604a80830ab20d6c10789750992333c4ba820f0a3a17c42eb8095010615641ad8a2f02220bbc06d8091009600f457785610baa33ec1fb855d059e0e4c1698b0713ee028c2034561809617dc2374559945e083c4ba82ef05da036c4b28b850ade1584024804d075e025404885588ac3012c2b08b048adf25d410782ef05da2e140258b0512ca28bc06d8095012215741c98b9507ee17542b0c5f71ab51576517820f022225d417780db0092011c34286170a3a04b42f8817d0bae10222acc5d512ba0fea2a4c26f0d0d083e0238ccd131906e62eb85ac81e7137427282668147009403180bf02b235e4051855d0ab215bc2a48561037203ca008c047133225d4177804d00960014008820f17e22bdc5b281cd14ce2b52107c97505da024c041804d160230241078b2496032e0c1088b0116a52e0e6668b2c92eb01344ba8b5c8027004c0028313177a17541624aef800a0c62566cb8305e22e324bac975045a33340268aef039a2b326bcc1511af1151e03381950a8d35e605180749aef024400781409ac713741c44d5989c20e32108c4c9042129062a8851c945f29046ac822f145d35665958a419ac629040498c9d148929060268d59147e0bbc5204d639aee08bc6b14d77812608bc64e8b689ac701346b18b5d1aeb0bbc5b149659ae225926b9c2ed171135c61778b969adf07345844d6d812632745c44d6b83aa2e9a310c621172915a62b485189ac7011c4cc4d6189fe1482108c093010608426afc48b03b9356e0e68ae09ab3011c4b64d57882e10d26a9c4e109b60eb2666c0930106082a60bc4850906302e20b843888df11bc0e68b0509922bc2237cae109922b3a235c46f09b611aa604cb5905da2d7a5f8cb5b16ab0bb45aa45f7802600142fb4b539592356a580c4311aa5299e21881b293bb0f1460b49cf939e29dc0a789dc939f05440a589ce94af15445f14a01822628020c9c1930259294e180848c92eb011c02689a692cb011c4d849638a0e35824afc27f181525762848d7092b725744b2895b029a258a4aec95d12be053c4ba495d82a2052c4ae49838c162652329c36117e23022324c53b04cd18de02982d71351188e27f85228c170bbc1788b5283231a640488d5701060644311860b009218dc6b686131ac6295c5288ccd022208c451046378122355c04181910c16358c56146238c16355c0488083008e06446b1897a8c17355c5298d5f1ada35ac290826b0122020c0c8804d009601240238013000a188c4b989a7130625ec17589a30c16192432980f10592356431b81830d09188e026804b05de299c580860b8c462fdc3054d5f809a011c4d782ef171d299e026804905de299c0898ab69aaf355c6af4ccd8126020c0e68acf199a08426afc26f16cd355e1378d6c8d3314141358d568ca711d423c8653036e1a62577c04d00962bba6acc5031ae133365fb8d5894a735bc1378a52968307344c64a539ade294c30c809101060644025826b1682357c54c4b418126020c3058bf704222d0459e4a538122020c0c88d6f0092011c1358a5714a625cc4d5897b0c9208e44ce898d199a26c2529c0910106064452b80491ae6044c08a81cd140208c45294d7394ae01245288111144208c40e68a538092011c529897f02262a3a52bc04b0092011c4c18a5702262a626b8c04d00920d9c1d64d6b812a02442818d6a968302540418bf706b518865cd8c9d1681182e310860a9adf2d9c6b6c095012214946368d6b89fe0ff24b8c10f12e127fe6b58113022a27fa6b5ca190222293a6b4c0930122012c024828f04b9359e1408c011acb0a54302c5af0c0919260c286489ac719c40c286129ac3013402584a508dd18860db86209abf060c3034bf197e20dea6aec05312f1356e0258aec959307345644d598c8a06dc3394d578096012410d82629aab105c2364d53800a00440d94d51808e2f2402f8007030e02725fecbfd052d353e27084e5035135360168bc69a8f00340098019003e0e2e5d4838a9a8b0cfc1714cd3883e1252643c4571a7131a6151830898bf142c29f4c239826070a07bc15b018a03da58ac37114eb0ac427341ed823204120ddc1ed037529c666d851c948f0cec24382b1061526e61e083aa84a70f8c2f28c9719f619444dc840d1846094c1b383a7070e2f1422c84e6943704141334a158096071400b809c94171294504c5070a79281e1b389fb8a22139a4f1c36908160f1c66085d493b7106463e8cd30919275e18083208d2f10d421980390d2d273628883a69393002462f49c385020a5a4dec03300f926ee038806f190d166e283859a93730d9c1f185090755190e24e84cc8c632864504814d13750b36318864304e60b324daca11029a26d2166c06b00da0b34321468183c6278a33ec07100d6))) (q (ReplayFast.packedGroup 6 0xe9a72dc20709812c8619e82e2963b2c842968b1c9cb321ac13e88149caf026c1474e5584fe0a5a729c41919da124c0cc8e3e9ca3086c4fd4e4f860e33b22f1c5e304b939362878e3709cd392e71e84e68f5b09fc3d640c184fa2192053c0c1014d05760ae812a9c93078471f8cec9c8f098c722c0d309cd390e0438085051d39062888cce9c7f124c25181da9c7b087410f80209c6f088471b431980660c6271dc177026538e6043808909812e765ce8b7f0a5a2e6a71bc223004138d619983569c6708140e24905963e2dfc1398a8a91c30f54482470d91c21c3269bcaf915ae07344cc4c0f8a220dcc11184e68a5f14c4607852e83230f3c0c84c0f9af609fc3db83d30f6914d629a8d37124e0f4c49c4aed8a22303a473c4e504bd1ece13f82810f65238e13e86ee8e1b238c1eb88e68e171c2c38a83d70e191c4e38d83d10e252b265768ac913110ec6140827f0f81033608083b08197032c06684e69c4713ac7114be582d60a3a434c1b717c9204e409827d10d1243e276890e9c630dd418542f9863e059417c85889c5f0a0460d4e2d8a1a11a2715cd13025938a615082e49c4f0a0414a4e2587c6282a711c4f509ee1f92710c6050a61387e04483fe868f0d3c1a3809c9c3b08342428b429c37143427385618842158270ccdd10041385e1b3838d1c2b00e41638e13803e06ca5f4cbe91879384601c8c749c1f129450584cd1912132a2fec4f506ca0f5c2fe85328b83141413585c09c1b00d462e470b87a60f543854441836e1102705c33907ed382619d8a750621381e00f83789c0b07bc1744c23840a308a1fec08907f9172e27785ca9c0702641ab4e0186e22ee26ffc3711b2537f61b884e69bf70acc0c9426d84da149a6fcc339061510de20b84369bef0d8c1dc4df58016007c1624d17873a139a5ffc4171a2d29061b18bfe86ff29041bf4df386720ff26a5c06b00e202040478d4a8c2700443094df1972e2b142008b9a9ae3120c6b84def98320c7a6f6c4eb09e213b44044deb81120fda6f4c3d11229379e5578b7908022df26f2c41d0351361e6c383209bc707d40ee4de185460c2a6efc4750a4d35966b28530959b0f5c5664ddd88da11a46edc33f05c137661ea81909b130d946c44dd7856210ca6eac48109a1374e3f88281126537462878dcf8846139a6e6c3d707a624226e5c4e109ba06fc2384dc986d20e1c2ea82a31b8f00dc1634dc5882e11cc2194dc38a1a139a602c587180937061b48039006a0e326dfc54f0a2d36466c88516861b0cbc1864dbd80720b22186c34d0619365e02a8d969823002c60845c587aa14ba2c1c43b086a0afc2c145bf84f60a5202ac05509a1037e06f84d0872b175c2e285bf09ea0d841ea83948d1b143c13145758a061a3208bc5ab0aea045a4e6c36f139936ee1a684108b8311dc29145778b8215dc08b4db9869a132a6dbc17f053136d627f853c9b5736ac1854db3806201f253ac2af14e936c623c84ca9b57026c0448daa9b5f132c26681f783ee36b605d820a9b57082c6cf4da9858a10e26d3c0110c893696197840c9b47105c23984349b43060c6be4d9f865e0cec2674d9d865e0c2a6cdc2a9066e0c2a6cccb7916e60bac5b74d9786761302338c0110ce1365610384ce9b2714242734d918bd217245d14d8f865e0d6a6c6c18302fe1c726c5c50d08e136261eb83b69b0f0c4419783229b0b060c3604d8384fa2fc233dc0110cf5360600886789aff305c21d41b983720a626becc510a2d35ee27b82810a6135e6283841708e135b619d82011ad935de28384709ae70ac415184329ae3069c0cc84349adb077400f831097d32fa43004d5b89c2136c1d3414982de052258acb150621354623a84170a02119a470c3d307aa23826a1c1830f4d0e561bd839505d6100a66dcbd309cd333e1b984e6999b24f41e9892c9987171c2e9451b81ba146a4e8c9d1026532b613f885899030b842384bf199b62eaa5f4c5eb0a312ed60b3809c8c6700443194bb3840213325d7c4ff0a81177e1418c3b0bbe14c20aec1771985029e0ae80a6959702c46a846818d022b2a342c0b7031d0e5e27783968a8f0d0c34240438086151a5cacd731721008e08a8022970702b41214b53804a35e20f6c16903d9094e2848252960f0a046004a6582da29922ecc0410bb10b3e22582ce960b07fc5ef414382e6050a580c1fd17692bde100809c8aa315445d74aef88ea148256ac19703852b3627a852e94f707dc0e44a69832e071a517c4e504c527460848c81026925d6057807a837706540dd496587d6341a1cbc361072d025604a8d4314f5257627c84ef09ea2542343c5110a1e0b92342c2ef1599189e287841708cd18864d88d71172102a628883a304c5009e05480268c3300a4063811b01d9185e0cc81b28c0f0da41e345f782e633ca2b7c4e70bea15862118020832313ac0c8455d889e35122acc19f17d11526058805e89770a3c65682888973109417f848c880f12e404d84ba859f136c2708c1303ee0712121c03300ed084602f8bc7011200341704011809225d4008824305de29a4535821114b5090e024804712e5083e116843883270d8c1bd4191976614ba01ec54f0a39004e1bc84e68023004c4ba820f05de0044049841517ea2cf2008c20f12ea0bb401e8a2f041e00440498aef03222b1464e8a9e8323) (q (ReplayFast.packedGroup 6 0x3d2e1b38dc29e9316bc6234edb84d233da506c4e109ba3b6a04ac09514193d1e15d8ea899a703a467d4c2b897a14f2551c507082e11a404580810b3637146d184cd185632f402d818f0265288e0f18a2294db023c00c84a50bca0b82508c07100de334a501c4df09c6119a4eacaa3022629724dac9b51405274e4e98a6d029e28424e7c14f13a926fe4e789be9e8b01ac03786809e87023404582889a3f141c20f8d1e9e830234045828e879b0dbc1e64f3f8d3e329c18f4d598576356467a4dcf8a0e373a79ec01d06ea3cee1e5896f07893ce6037807118f93cde1f585f89c4309fc7108e549e6b34fc167848e9e67061c1f2840e9e630fc4651472786a61c9a699cd3309951c9e0c484148e271c2c38987269e5f143c1334e2d890a38b2796c41f091d110627d84409e1b11e46d88f0d09993cae7708a7b099934261358d0894c32bec530823916a13ca620f8f27895a123a792c17907ed3c8e14381049e430abc1df83109e3f097c13181751c8e281c0824f1d86d20e242fbc3cb0bee0f12128c4e708e2304c1284d1f895a119a63bc00b18ed0946101825103851c76017807c8ce311dc68f461b8e3a186c3388eb30e453c6e1788b369e330aec1c34e419c820082759c4a508e63acc2654d33868234ca78bc50907e6150278ac507095a11a275fc1b71d7d3c4e4c78af3039a2b42786cdb519122fea1aec4ef07a20d72783ccfb006e0e1a5f9cbe306c22fca141c283042a09d2745c41f1d15272e7868f0713953c461a6831a9e1f12746684f0d82a2272a4e3c1510296271a473c4dd11cd348e0cb82571a453c2e20384bd06821502784c20103b93af627d81b71d79284e19882e6941f2e9c13e8c40940b18144e149d9881a02e420749bf940a26fa4dbc9d9136d28364e08a0f029a2882502ca1d029a28324ecca05029a284a4e5c9d90296272a783c14f14e53c164cc811314bd3c0e4c6811314b53c060e481c5049a304a77fc019058d3bf669d81da9df70ce46344ef999f605dc1c4836d02093bde15382c69deb34ec5f54ef3810a02641ac4ef181a6042a6f0c32f1bc13bbe0048eee93fb085413b496f82e605024b3c177021122f64fe896f12cd03c638188bd01e21f5a777c01d058d3bb660c8414978302d402f47918f22061435f433782ee2f020cfc19f03fa070a02bc0c700ae040a0b7cad50056021c61340cf819e05ba154c33705520ba2775c18503061ada774cee90f3205fc3934ee9830a060c3634ee786020f2a772c3dd078d3b8e06381069dc308140e44edf82ea04226d2c3db1b4a0f1276ec0fd02653b6e25284669db309ac28285229d1f105c7318da2856309a410d8e8f1cc1090627083c707960ac46fc40f5847a09040b080f48aef15dc1c14ed78a1214f41f58ed586720c22769c49718353b466cf84a109193b3e250848e9cc309a47304bf997f20ee252bca570a313b3621f8b5e96a7304c0e345d9816210520d3c1df03b6069c246456b96a615ac2ec49fd822a044c4fe4ecb8832123a764c49f09993b1e24f848e9d8b2be411c8b4c9d87181472a4ec189160c2a75fc21504792e1e1768b869d7b085413e823c9d7716ec5f1430d9ab210e20b2c30d02c935b62318e329a53122c6b641ed818e07b25d6c50517592bbe00f8d288acf01042b347d58a022bba1b2c7d506c92ebe0bf837c901713fc29e8207175d1f563ea834d101512de28384b70a7d3ae626484829d6f2da475ac4c916553ace50584a50b3611cc64484cc9a3f383c2cd47ed806e0b12274c4ff0cfd0d9620a84e906ca337a3f1c16b18c10d961f187e307ba1fb41b283cf02fa1d3414c85a90b920ee409c87bc99bf14f42a082071a3d13a627484ff101a05f46be45858952337a1bec36301ba0df42c281529a6707ec6994eb187ba1042757c1830809037e06f84ca9d5b28dc4cc811114bd30061e98c009d57123c58084709d5301ac03883209d4f01b403883ca972b2e544d84ea58d3e329c18d4ea381fe354a750c0ff075a2c841d54e9f81fe098a720ce371c81092612484e69d3b03e41314e9b84fa0a5231dc0fd0c7613946804e9989ba137c06c4e9788360ae42194e95887610d420d82c492df0454087896e9d27138c26d826088c311842734dfd84fe1b22573c50f08d92b8e56d8ae315cd23866e688e112352bd657a81cd132125ce20e897292bb14446fe490f92ba243a6b7cae51ade26c2748ce39099d3a3e0cb8aec9d1b086c68c49ff849e139a4bcc4a31cfe133a4b8c3d91a0d25a64ff897912e225a2179c05305e509e60ea813704f1351e15c8d469d1712742474ccf89a614ca58ec50d199d2c6e58e8b1a8d031a045874e6980e239a2744cb1113ca078c5674e8784fe09da571c52d15c53a16040808d04153a0e2358e2d17b53a060fa81de93f70dbc4fd4e71813639c273fc1f503f6123a73ec4191b461274696848e9cf71a5c6764e7983ea076a73bc2711699380e0428e0282df05bc0824e75807210ca321c4730c8539ce7218c829ce302241054e6f83320782736c357099d39ae15783789cd30a8c0104a01879e15a24b9c00b003e36a24b6c973144228044b649739cd225cc08a8a509cd3043c088897a9ccf0abc1844e6584c6097c0ba81049cc73944700ce411c01387e0428e1e9cc303f45768d011cbf080c0e24df39be60f2a72ec69f1bf2) (ReplayFast.packedGroup 6 0x3f842cb8ebc824304840c642778b3e172413b84d9077130160b981448b3b09f42ce8fe08fc71eb44134153980a054a0a4cdf719863aba06ac0b1185d03360a380d7003a144406a8145029202640b980cd02e23f541714651800e3bfa2e7c50907c615043f186508b47173c2e685a30c06333a7b0c3e51ec13fc606d8cfa9b2b0a3c0fc8d94851b0cc41464fef89c613847f6c0ff01b13fae5908d5297f3103c09081691fcd12be2578cd093fb04e41b18bf913f93fa677b8203134d1cfe7ef873e9fcf27640c5840e9fcb11241fc4e8789a63a1a7f1c27f199f333c7434fe184fa27f27efc27f04fa1d4a7eec1831ca92fbe6658bef02810ea61b783a89fb731bc6a68fd997820c8a7ebc1831c413f567b282669fa70d342684d85830a05fc3af43a987520f124dcc3d919b11e4e1b783eb12ca14244dc47239eca098a390cd850f2605fc39046c38e46060c3614fd1927e060c3d44fcf8d661dbe0c2876e87530dbc1d48d069f9b291c1e24fbb84fe15a279ec17119953c564b883d91e293cde20c84350d2e276a42dc7b910b53cc624f8f369e2b32fc20940d581aa051a3f3c4f109d61f9a783c27f1031391e47089329c1f02e47dd4e0b830a3f122e2c4f50b8929b62398a6c85fb0bf479e4c9982da32624b1c9630b3532de05d8cb69a4b095c6924b8581662e12657c0bb195d31660358c589c03107c78a40578236015a487c515121d37462848f3098070d9c7834aef80322bba5c0c21b1c012bde1118e4692c7258c707490f89d6243a110c2211ba121e643c888f07aa222219fc48d09260cfc57b49dd86ce27725adc3c31c1528be01a8c02934f1374517485f90be269c5c0498393062d6a7e5c4db09c63e2a7e4c99918d62d8a7e3c203039136160c28d849f8b3954621cc430a313f0e13e821494430374510423d8b3208f275fc3d5140913ee27d8ebe87db0fb46514fc18a0235446aa8d57040a2b52502c18314093efe0df81a889fb135c11e4215842a13f2302c4f504fe311c30285329f7b16bc7134ce399d2268c6714fbb866a0bda583c0dd0aa23432581c1b7160528165028b06934f269c5c54dc186d2370463a4fb993b20d642064fb7882a30640964fb585860b24019831e93ab27544c84cb7866a32da7d9ccbb07913ec62568cd09e47142c12f8f2304c5275e18085f706ee03b401b802f13ad3d76249848d040212fa699cd3309a10ea61e083a89b87105c6e14a5588f210d24c0c26104c6080c7ae4113952a295408989809f5f08bc63645a1827205fc13e81530b4227f234ec4dd0d39398e10d8e629f5b304c7194fab86de33aa7d4c5b108813e9e2bf84e11dcd3e966d684ca987b09fc61e4fa388a23b827d0c50707ce12d625a853c9f3f05040a3817307893e760f782e09f37002c00d80ec9963021c6584f998036007c6fa858305913e5e01b8c7e9f2b02ac03d4f93806631fa630cc610a8134960ba8d249f230cbc1844d1d82d634740c74f8f8102022c0c74f8d8866324420d8d869c33086c7468e189f1707bc1724f8986ee0dd45dc4f879dd206345524f85893e142429f4f8384fa16745d34f8191c225027bfc01f03b6078410084b89653141c27f848096170c046474a9393122ca41788b24951b2a344bb81cd15252ba600d8009036526ce5858ae9039a26ca7bec49f0a7d321662585168947128c6424f7b89c206c416084389ef30af41c64f77843609a4073823499df086c1348cee9e67086c1348cef1e660a3a7bac035005604c27b9c21b04d22bb27b8cb51163209cc5414e8f84363a3a7b6c323063e0a8c1884d3180e20ce46984ad195a2279a782c50f04c1382e0b98e0a9def137427282609a6b38cc2474c29812e07124d3c85f05e2269a589cced1dee1232393cf5b0e4e0272471c04b1ed91b5e7828aa48b4b1214741457f8602124a2afc31b0bc20c82192c4e309b6097a17bc2071a6904f636b828111c5000619280a5076a04f42bf8c290b4a157c17b800100e92b4658981e315a101e618a8079001a3672203c407097e0cec2494f6f810e070a7b6c1971a35089e1138d1a9ed707d41054f5d9826071268acbc91a2a3d727b4c4190871357e1008d5e9ecf035406b8f6588ba1194273446188b611826e5c53d09b612324ffc2211b963742128c22301a627fa0a1c14304a13d8e22b81c485d30cfc1744bbf82ea042a533c19714cd0956025825509ce17d40698ba906f103460688e448ac7158c5df4f2188ae34541714e59808e02cc04e4dfd83de2eea68dc5f51a3537860bb8104982302245e44b8598222f224e5c3391e4126ae07d826093470c4c6f04563801a2f0a09dc0f70ac604ea2c2c09d0b0a328c19984ce90bf217c4d182ef1709217e17582ed135514d629884eb0a6918c64e586309013217c13e880890b7201413e885a8f730a0413f87b88f770a043dd48e391c61b5e6fe86d687630ec472c4f61820214441d54a2b939628aa7afc48109953d7600682e29eb70f9c6514f5980720b2a56ccad915f607344cd4f57830e103a7aac27f05021eda7a9c22d1e253d460e282668f5b0a043d648398fbe09f441c4841908209f43f34f4f9cfe128c266426d8a0a09b20dcc185037210123ddc27f0f75269617782eb13493d3634b82c2954708bc1c44a6d9546105c252850714da119a551c417094a282c2838aa308cd)))) (q (q (ReplayFast.packedGroup 6 0x3b1c1098ee48edb091c76f469787ba159c7dc84dd1b4919c62858566829321d44e28149113a207460386710d2e1db4444888d0f8e060c6674671800a19c47a1859a938b001440e886d0292227433e86711389274e09c8596938b222c3b888990272165c3e5cc070f9526d674284cc935b066476349a589be138c10e8f7d17d63b1a0a4c875113a20744d2888b11221dc409c8149079e0f4443e85090a7a127c44d49a983ba3c240ff853e934b22744d2886c930b3fe44c28076934b1a64055c34d19b2105417c80ab0afa3fe44c2c00d0b111a661a6849f0972179426584cf0d320f9c1708481165225f620f8eaa8d33127c20885910a7a142c69546978ee222441be84e90ded19ee019857c831f063c0ff81a70cde3bd20c7cc8f031e3b1a33cc005093e132c764864d1b96123464484db1ef919de00d8e068ce7347c0928fb08cdf137473387e71925196e25981da8c9f01f44de80311ed1191667e83c48c670c0432783c88c4f120c21a461389061a5a243c3dd09c2136c1e284870a8d15ae0028c668acf00141ee86412006151a2a8c1891d61151e1ee853c831f109476a40d1895a2822049c3dd081d02461f583aa810702ec62b4049818e0412023c0d1020900160c7809301060124023820b1e062a7c04180050122062a24acd630a410eb6548897d039a2a6a148caa102a2279a11cc26709ca0eb20c7c0050c25044e272838c802311f47894005800a09a40028011022609bc33c41138022191400884f10a2e17cc2d78495052901362a88be280973b1452f400f84fa2752002c2910096012402380111b0201342a3800501d218cc309817f0226293c0c7864504722fc2002c547001e00140768049008e04ca026c091010601340c5418f8096012412e827b14e101360488083031e0124025856704ba09ec0be82911b0200440268cdd0cdd159e008864502fa0a446c084f11af9151e0248047025625a4309449584fa196a148c6990126024424a8bcd0522369c2a384770ace0a0433d45678022012c68786728a8f004433b449581260244311829100221254322404d8092012c4d3804d1a060f8c6b4449580960124530446d94a613846754465a02a298a22dc0e90ba90cae14d88cc85270a4c4d68b8717190c9e27184df09ca11b46118a028537123424982011df90a4e2a389a5135109565ed8cec83e33cac0db8984839702c4663838e8343032c1c28a2e82df10740cb843482b70a1c78b40e381c626d2093c06d1769038e4e981510296271205fcd15013e00b415080bf17922f1c044812705c6056c17040bf805a0a8468a809f008e02fc0718ba51c522c84171869f18e6023c04d80990396006c0d081a31f32277424a83671b260a4c7b88b6b16a22db4296886481c7353405f8b85005a345404f804718220a840a1846505c20d9c0ad80e318260084037816180d62b420adccfb0287355c16440bf805a2f24150802d008e02040448e3705c60b840df845d1c81027e023802b032e2f247668081010e022469c809f1a2a117405f82a11c6e3904170409f832e00ac7668bc9010e34e404f845108b6050c0158bc9008e020410d850f201e30d480984e7175202d404485651c86347c05f8f6d195102fe01580be82b32e245c882eb172d050e023802b032e2f2404f80811d9a021c69c845b04363904287900f08a2095405fc4330365027e61a8159013e049c5ae409f82b215944fa829b02b205bc0f8802b1792021c69c8c35032e3b34313844b0a1e043411b809f01aa018c1958a1d157602fc193856702b605840b18a771556050c55c432b82b205bc01581971d9a016c11b856b14590a6e0ac802b179202d45c541598056065c7668c3504d200ac5e480871a72065c76686270aca02d4533829b13d600ac5e480871a7230d40cb8ecd0c4e035404f80b5046e143c22581f114ce05bc14d89e5021a018c0ac8a1f158202fc195856702b6058c5568a7902862afa0acc063186a04340cb802b1d9a08dc5e480b5013e05641958b9882b305642b380bf1469279602781271f910a6e0b781f100562f240438d39087a027c02d80d50aca2d1454f89e5166e056403182eb053505be02d8a5b00b605bc59541f183e22c0402d8a59168907c601581971792021c69c8c351d9a016c077901303e2065c5f541f1968a07c45884a5980b607cc0f88a591a462c3a556c15902c22ab23f3c3bf0672399a2fec1390bf90b6627787e685370a6c16c4e4192ba390280acb7d07262dca16cc04506560b62809c50f0af5404672f8e3318bd15ee10d857aa01f139c806c37706ea0082746c81104fa219a157c2af1d19402e29f83fe8c4f189c62e4075804a053c03a416f8246092c0b7500997f20eaa803c41502da1032802c419095e3d725e9c38517a5400e2a0840f1c1e1032800c09906113ffe1a984ce9ffb0b5c4df4fdf96022f6412f4ec186763b02790c37701b134567908457003e345404381c48ed7021404c835a8e7f1cfc7ef876a9fd70f4c1e888869edf3fac5e84ecd9ede2f2257dc4cf0a7a02d471a447b88f62da2511cb6d1d9a2bea4e0ca231381092671b82489ff70d34268831f015a3fe618f824306353fde2628eca9feb09fc3d54ff39f3a11c27eacf1909c233d277fc48319ad0df60c0837c9bef04e42ce4c9584fa325475e4ccf84fa330e5fe8ebc8b2f) (q (ReplayFast.packedGroup 6 0x36ec1b08d0d079e2194758814b0772211278bc4f10a2e17cc2d7829504fa20b24dcc4f10a2e17cc2d789b91d3621324dcc4f10a2e17cc2d789e50ecb13c428b85f30b5e1d9242ac4f10a2e17cc2d78e9b10a91d9674d876481230dbc2848090930b33c41a689b919b206244c282f899f303a467c47878f0e34325a4c417169139a60d8838a83970e3c78b81cb1cd13c5e1c4813502620db40c3810a9e1b37fc4f585829e170f3c66c4a6f9e8e3f5478c82bb14de0e3a369cf0b0da614742f985af1b6e1d32785c4f10a2e17cc2d78f0b052a09f43744f0b89e2145c2f985af052a09f46db87649e130a5413e88349e07105c7a5479582fe1e52762c2b9149d3ace26e8540952b06dc54a47878f0e3f821f8c3f307e1372e6588a2c9b4b29144d881151589360e35088d719ea372c6ac47878296360a3b0c6bd0f0e3f0c3b04795830a1e52233c4171b490296286846680eb029403a4abf802e2afa66fc4df19bd39861a6832297a70a945e94a6d94da29da64cc0b9193137fe20d8eb294b7138452d4d8d88ea3f0255fc00b157d1e3e10d8e608e8f363435e81850f1d1abe3a381850d5d2e2e26e8b8a96e30ffc7f349a196ee26841768b709a63347c185809919e634c266fc4e51d8a3b92601c3590c412efe27385f5070a1fb255dc36719f6300c0728aba884310846ff4b4f9516291456280231361030614a8e2701812d2e1ee8cdf1d612d262838b8494df03944e7c36b13d5271e1b68388901304cc4048bbe838708140b781c2901304d4063813280032d2c5a48b4f150200044f445f987e617e23ddc7bb101126de4db89c7139e29ba3f0c4ed0fc13bce60c843a9d9b002479d47e189de13c43f04ebb89b63aea762c3dd1e7a1502726c21b1c993af6142850b17321c9a75dc4e107ba3f342a34eb3856e10ca4d5c28713553aae7658c7d09620c22065c0cb01d93a8606982609d3b06fc12f4e9586ce105c7284e8f8a16308c29f820504cd3a0e1b98e30850b0a142558c5e9c970ae47254e699dda04d26e5c41b1b95129e26d84e309c226040638105012e05d42534e6781fe381a731c26918b627aa726c1af0362279c5ff4e4b882e0b046724e41974a104271ec3671ec138de1168e949513106460749f793ee2a240a68ac29a6b34fc69a44a1894231a2253c41d038a0c92234c50f094e07042344e318a223a8270dc79102fe060c38f4e1983623dda6c0c4e31b0136be7198dae9c1f30d46a6843a9b03136c6c04e0793d6106c52c458388760adc2c14dcb883a319a6d3c13101aa04ba6c0c2631b0209826d2c41b1edd365e1a88349013936060b78e5e9ad309a40984d63882e29625ccc50b050e2e6269dcdb9069a365c7fd4d33803e00340d94d318c0e0ce468f4d2b834e1242691c12f026600a45e14d1f86d217da0bdc10102f50ff604283fc9a3708bc1314d15870a139a687c49d0995340e1b484e699cb279c5484ce19d7617fa66ec25f0246099a66acae906f128be0068a2e98cf03ac633475d8eb60f5c3ae4cd186363e4c18f446789c20e6c2334ccf88c60eba649ccb3082932265fa8414819303240a349cd87b22732633c0e50041316e1118e9c98a32e045564c2d818e098a57bcaf71cc9280670088a196023ca21b8c3711575226644c889e913705f4500840e913305243d687d11123153c28c488b860e123243dc87907a60f5c43d48759e9217ca3f1c19f1d051f460a488a08f5b1f8c13e87ad0fa11f2e43a8cd08ee334ec0f04149913a052440e86f78f9609f414a8a0f0b5607542cc889b1d7a3a2c44c469987ee31822e5c4c3081905260a4889e83730cf47ce414983721dc434c881d113a0524436889b111a334c44581390b9506e637b889f0ee21a64448817f113a35f40dc84ed079e282c44c46998d3222720c7cf7d031e14f234cc86d0d32226a611cf0b0a7d30461b38aba97fb279c1c44b6d96da14f25f8c0e91db52f5e28e818318a112e625684b897ab3bcc20844b989720b8468f4bcb80b208d25dcc08717952ed622884471e3d12ee2a1816b09752ea628384ad0a892e96044809903150fc61f8809c97330fa42a044b58a120fc425a44b7850a12da10ac27d030a2ff410a4b8d808e099a5c5c4e109ca3fca5c3c0990979172e448887d0b96222a0d0c0ad00f5001600281a0871700141c54127800a049a5c2c005201d2e06002900c96db00148014b37800a3902124c00504910cfe002833e962300147074b0f800a34ca585c0051d1d2bbe0028f88958300146984abf800a3e622b0c0050ac12aee0028e1a957300147254aad800a3862393c0050e4d128e00284a29557001468d4227800a089a17bc00505ed16160028584952300147264a79800a339253bc0051d65299e0028f0c94c300147344a5b800a2e0252cc0051cc5293e0028e3c868f00141a34a4b800a38da2c1c0050b0515be002856e946b00146164a2f800a2bba516c0051495287e0028cd4943b00145ea4a09800a3222501c00518b527d60028bd693d700145dc409d800a0272010c0050041279e0028ba893cb060c14c49dd884a37fa4eac3dd19d527161ee8ee51c620f220a4c149113a21b444d888d893e0c045858a53034e136c444c1ff1ef921d65ed84708427127c2c8853d09ba136c28583c704263b1a3e3cce10a8d121e24f83dd0a8e121c2c884dd0a16) (ReplayFast.packedGroup 6 0x2f5261bc14502ce05cc5ea454583b62fac04b809b0966402c2a2422984522efa526d015126d24d67468934942f0dcc1ce8c370a8124263b6890892ef05140b881730a8112c65f581ff0512007c8004303860612c424648bd991614f2088c8bd142e25dc0888a4c92b73ee470f895b147940b61ac860aa0570ae463340138bea004a7dccfb901323f9a814c6710155409e03b80ad201d409633e834d0a160a145cc8f5b18fe0c6c04e8a7503123ac41885023972a0522810c4c910bd407e7a08324a03b128c247501b80320b2475449218ad62484010488b958e01bc2b5888b00413e4624f8f911eaa133c26d8e791d8d406624f834d06923fac76384db1efa3c9429e4feb97be2fac04b8faf87ee16427c8cf551f223eba183c30718cd3a6e10d80e11d3608d27f0cb9907c63f9a74dc0f918b6027c098465b8ad6008453a848d0cb6124a710ce1f14790ad615a8a750abd337e2db8e2086830d047ae4cc19fd62b3a42bccdf0126159c11a880189ba330477247ff90ae1ffc28b85f30b5e3a6c4004fa78b3e030442b8801174f3f847d38ba6a02f127c76484cb1cf2007c7c8418f893e1424798818e9eab127c0c749d589e209f46df463387ba27543198eb28fff13b427887fe96f73d545bd50158e5a200c42c821512153e9e0ea81371f4d404e0bf81850f2d403e71c8ffe9cab03044a34e218ad6340a5a0c41903522d026b5ce551c4216a424b859f1ad63b2a806c27f05021efa801c49708d928c64dd8e471461013641c87b3009a0ec2639c69f18e612327f9c34107fd3fae00d8f3a9f33107c5808461091d3e4e5ca8387066213747ce4761850215e23a4c7610e912ebe39688fb124621645d7879c9f133e643624e13956a2af4178897a933f34bc50984ca90f321e44cf48418d3e3e4c00f884095632aac11a4a8596b2384a51ed0070316105209fc13f078d267e51e8ab1150a008c4cf428d851a0b9a5b7cf8916dd3f0e63f8fc3058538ee71d89d09d8b0b04762415d82ba10427e6c41f095e2f7c2494fc98eae05fc36d47af850209fc3d74fc38592136c4904d8f9b1e0c825bec28b16f93f0639f87ad0f663ff43dd4b758e262dd20f7c10b0255057e0f7819d1c0900060af8a5d150203140004f7f884a24867bf892096f7214c13e87fc897f021c04484be9083109471f47b38f66210211ec4f70a6208f43004b75933e2dd41778b7a87530f641d44839907209fc14087b09f5f136c71f4acf89262b3c24649f195b607a44f8429b9ed2298414d4fa18c621cfa7ccc1830e49230e461877c96f32de44ce82ef16e5230e41787d70b42230a723ca4f1efe391a7c9c2e31a8a1a7c04d8d2a9c7f38fc2464b1394c238fc58949fd803a27f25bec13d16f93e264ce82ed16e52df61fa871316f93e06228848e860f0c1c68f4993932623ea1bec37d0e55391e2718921149d37ce0ed840693fb0c1c79d4935920620443d4892f13fa219a470c3f511c119b64828b9d0cd9248617f849291f337cc1e348e196ce1e6e4708f811c8e0f4448b437d8f3624d442b88f906fa24823accded0a2d1b76177899883031b740c087589edf10c42404d5989062da2193c2dd064d26366ac898c92b70ccc1ac40e381c6256a5ebc03917ad0cfe20c833e9463107c1b84291852228c27b0c1af082e0dc658e837100413d2620f8f4a85270c6c34f8292967b00741644b39931a2cf41778b389e7b105c2534f1f97122e5c17889b08fc7127478787e31d1539a60d784311cd13c6e24e897c96ab107421c49b797122e545aa89b081c7038c0e689b69d9f2f6c6978cec86133b3c1844f17833e3e8c7654f098e221c641eb873c9cf7023469c4d7599d22d940a4887907ea2e6a5a0cf6914c231f2575ce8b1d96120230bcac700de185c2b58f0d1cf52b8630b8ac68d732d746ba89988d6f02545cd86b70d720f5c3634407880e123a56fcbdb089e33b2567c20103b52b1e247849100e215aa4f0caf116822b3a4c3c037019525fe4bf8ae105de2b7a4b0c9e1039a25840f1898693c32b1c4f081e315d5384e01b82c89ab33c6c59e4be788622f5a592cb27164a0bb44c44bd79c260b225b2cb8913622e541788a13172d2d6600e800d01d92d561788bbb172d0d7635b835d0d712716170885e90f707bc0ce8f9c90f321ec43c8feb112d265e173885e93072d944cd82f116b1182e4c1860b16aa265a4dcc99b16ca0bbc5af490992ce1502430c86116ad1e26388890903021e224c9c79d10b2200c4fe89228c17182c175899292230cf417082fd07ed21864cc82ed16b921567d78cfa908b29e45258a06907b3c441888589174a36ea407cd590fef0aec6a38d87006201dc04480af06222f9a3c3ccd9069a3c448038c308bbb33c41a68787200e17723decb990a1619f414287268a8f2e6428583dd0a8e3ecc19d830b138a00740a047a58a16151a2a8cb991f4212dc1a3855101391e1e1a682f919b11d3668c856115210d962858540818303043a68365101e14642f985af188e1ef23a6c0c10e9a2f5c3fb476580ee00240a046d38bf601dc1a784148227044c11a40c189e2145c2f985af01821b4c42a89b91e2e1d9467c85cf09e2145c2f485bb0b3e23fc3d288610f0e24423b2c6d310aa3c5c67c84f10a2e17cc2d785e90b9216ec4dc834d130a389c3b28f09052a0a6413e817d107a))) (q (q (ReplayFast.packedGroup 6 0x4aa09fcd59004f083c3198027027e223472a413f804e3954107813f0c66009c1ab883f04262d6c24f8a51012a23443f085170be616bc307829494a306844ba84ce92cf071c0cf81a31d8d20fe24f8d1d17722fd42c88a65099d0d5e24f8c8f091a136c444412381760d5a013c63301b2083c09f8027111a08b44ef8de905fa0b9406087a71bde15940918095026e0f0c4b3818315862adc5288393121a1f942cb883e9bdf04b46f783c1012937be18a831710be22a26f4ca9d025a15946f78320953b0f041e583c907de3bc24efc12917722fd4475c1c913c1009e1078633027e23ac2ea8305004e1e9a342ca65161d009e06c820f027e18cc47585d5060a08b44b981c703c21a140138129012a04dc4b381830f8f2a7454781e313bd1a164f08c250d0a06847158094860b127c20c8ecb19da1a5c18287c692cf1fec49c859710a123ae060849f08323b2c67683050baa1a5c3e3c08706ae25e234bcbdf12e6076a319c20f11d6252446787e10a2e3e9c2f4413f827e121c0608633069a23441a68ebb07ba08b421a84390986268c3e3463387ba103209fc13f0d2e18cc72a413f87ba190434b8483045a3c3421a837709b604fa107c967041e37a47f5cf211ca93ebe16b8b029e43120476fc49f1d92132c7388c250176320c7d74ed59cd23952755c5af13c939a624f8f5509b63b1c24684b10b220ce476a83f7003e025c0ed4de992ce083c6d9ce551a87127c51b84811b7128de2408678841f259c06c820f146e297e0608a5f0f4d274e3fd89d31271297e52f886297ab030446c4ae1818220bc3be80c114bf2b844064a37893e0c0c20c8f691d9633b45de8979099e2fd40ed8c251992006c085812c841f259c10780ab069a127c20c8a36841f259c52f820f11b12b8649689d31299297e060849f0832083c1a68a3792f2133c5fa8cf0841f127c6768ecb083212c42c88efb041d259e475894911d61ffa49ac92f126a37a449f479f83561f8428b85f30b5e17bc2c6879f13ca23f6819829491d708b410a483791d61f7447e89d3106d1e7e3a78b9f0f3d18266a1893c842b3bfc604415187120426270862681b3182406c8271046a042481a82151caa29a4446815091172ba45704215846a40d40d781b1042a394c24f82131116259c5ad8f208d5f32fc800410984e208d430480d9021240d44a28ae90d5e0c0479d84e1202d12f670a83ba821309c411a860901b212f40c686af12d203040848a5f0e6e28dc0878aa492d30c044ed46af94d205466d9818d13da2be451b8aa502a21abc0db8790897b09c411a860901b22bbc1ee8ee51a262f540608737097a3ac45e0896897ab09c411a860901b22bbc1ee8ceb0d2d2b1e2188b2c8c1301b4003806b0102022c11f818b184e09c44b486310c11185e45b81931181042676f896702110366138823501b22f5482384bb042b030410a44bb893e0c0c5748d33097616cc80c800b0902185a2d9c4cf0b6634b41918039158d0c0e24f81af08323b2c82583031fd534a66358322986f3aac76a8b051a52150a5eac27117aa26b62408b6889773d547c884db13590e366a38d3281b309c411a80d91a660e340608c090bba2da461a843110e20a34430438d81b209c411a8d3308363dfc18189db18d232442418ec71a5a2caa06cc271046a0e3406c8c09097603041388235036230d417280ab058a21844384c098182254a06cc38d04e208d406c8c37097709c444c8481186a0b944cd84bb1c2a302261bc271046a2f560d781b117f903661388235041a03643fbc47d165903660d781b113d61fdc4f38bd5186e03621c6c271046a0e3420c8427036600ac01c80311cd239847c84e6988fa26de4db8898871b09c411a838d1cd2411c825cf9120934064763897917bd411e1388d58a08b176451e4e698016006c0cc81af06f23b1c249848f09ce11f429b8e6911322f1c4db4e69977a10321c6c271046a39a427084db0832109c1c68ae9156139a61388235208a39a40d98e9980720e3a734c271046a06c44f5838b13ce39a415d84e70cf22f5461b8e98a08b09c411a8199035e3b1c23d5043841a2cb2820c0eb18211e96256888a827f04fc63045518c821e942a884ad0a8d3ff620f84ad04b235dc15583789187230c381476786d217542db8dcf18cd085643187371226203410a893c8e1f060c3b346bd8d7a1ca47fe870ea05f0d1c18f49ab85ae1bf22c4c50b135512ee7fd84a98b120c446dd809b095212ea2d0c5a10e59264e009843887e340bc4c9417b813a0fc4143817aa07f0d1c17c503d86221624720503b89c6293c15f843891133ee444488bc8957179464b83e309560a240b58dba897b2e9425e50398c9a109c32d44bd996212f425d5037801601da81ac56707ba024c26e8fe702ce0f1a819c84f04fa1fe22fbc5f7061637e404c8cf3078d3886710840c86130c2471f4cad995a252a818c4dd09b610e42fb8df514c122f624f88bd1ef90e061c088fca05f216413e8802a02f124c24684b317bd40566988a751a3d1d5e28582611bc21502307c74304fa1d5a166c60f0c120b34308500b9e3e05225c3ca13172919e633c8f55202e136c76341098212150c04b8b868b431e7440189230b422162645c7471915400626e8ee49f732edc5ec853e9917248c3ce88591bee200a611c28918452f564b3810902d2) (ReplayFast.packedGroup 6 0x5620fccb65029107be174849082bb066c65a40278a0e12b4068853f06723c92007c0270a12003c1f5854118c205c4683400f801e0b74013815d018212f45058a6d079e334c1f8415d85ba009c28488bd1f0a094c0ff8e8a801f009c3c9802705ba003c50583f30b3609c414481f91655003e00782dd004e142412980c103de152c255818d02ba14dc060827112ee14e229bc2710dda1da429b818301ba071c7cd8a188a97094c5ea44bd94be094e16e80270a1222f47c2849f03f207fc765823f89023b22007c2dd004e094c00787930979003e00380810116023411f864d1f1e309c0608271051219ac32a800f0c5112f616e802704a612f4505859b14ee0fcc14481ff1d16030464544bd804e0d9c2848b5305ba25dc1298271031a222425e80c102ba14dc29cc7a7031a060c5398139125914de42e87c10ed2060c54a44bd8a1222f47c2849f03f22bac266434f818220ba16ec027069e14dc01382dd1022219c3d485cf0a710b76013834f097a105c28480c1095a228476582dd08e112f61a78027097a14de29b8c088a7324fc10781370272259449744bd804e0d3c60484170a1212b44508ced097a11c229bc41f095a228471642dd85ba07fc2fc828885bb0b742568a11083e14245d4839b1b262ae40d8903a897b0b742568ed6869f0d3c25e8e8d129e20444338fd1198512f61a784bd100e1d3c3fc84ed1b4112f627885170be616bc47e8295053209f4387434f8b9e009e0138507069e166c4448f431d1629dc72a44bb95be1212258c4ad0a0e12a620f87ca890f1384577843887df16dc20b8ec51a050d5e2428b2c869f0d5c1a7895286af0d3c060433986723ec21a7c0270a0e0d3c4448e8a869f009c256850714021214182cced17b625f20aec15d10a1083e0c1859c82bb246c4e98796804f083c013815d134a11f410682251659083e060894702bb009c0ae822b041d0c0e682880e841f087c10e84e309be139421a8439057e0adc5308a4f033a120c036808b0cfa0f2c34c415d804e08ac013821f09c613940ae8c090872297c79d81cb854636aa0aec9a51dfd04ae241843a80973ce47628f68804f009c06d81cb009604ac0ae820f060622344a34303809604ac01380db03960574468820f818222343f0813f916a145c2f485bb1a1a22ea095c04b039604fc0958027041e0904060823315ae079440688630c123e0a120c88d0609083e1078c0908320902107c20f11b90a4e0e38f1702dd083e0608419041e0906180857f1ae22b3a107c7e10a2e17cc2d78299052a090447e404b839604fc095802701d2347c107804b149a009c095813f0396347c107804b018222346e442418306183a025c0e9031a3b8c2db80eb01ca29e41198d031faa10e42b882b90dae36ac4b382130a72012c366420f841a1fdc60485b7060e06bc77f41cb827e05747f5820f02ba04fc09580270396297c20c849f06ae0c0c7b48ec7062625e426781db184a2fd466489d11f35072e09f81cb02b9083e0ae813f004e072c1198fd51fd5072e7348bd482bb04ac6ac413f804e04fc04988010acd04fe0ae813f0902072c1a68db91ff6103424f85371c11072e33c80c111a1057609f8e55004e04fc0ae80e9119e226423e80e71f86072c2b285e10525072e013815d01ce03a409f88cf1efe0b947e1889908fa0c8c1a78bc9172905965ac8a85090215c44db415d827e009c0ae848103963f4c6dc8ffb1ce2326c24f816482bb04fc01380db039628dc0ae41cb825611ec09fc12b004e072c07380e901c204fc1198857041e09041a6867d081a29e417c8993193614dc26742419812083e013813f039608cc07080e71e72335c4908f1709062d041a6849f03b2322426741ef906e1e020e5c027027e08cc7ea8f9b039640d42ee8c08839710647b48cd7159e0c4c2418415200e28f424f8cb31ffd04fe09f8bd482bb0304461413f804e106409f848706ae3b1c25885911df608cc7b4413f804e08cc77f412b845e009a06ccd6f0a962d0a013c0d9004e08d409f815d039607bc72a8ae9093e12ec109888b07de00ac085812b177229945fa84ce83df1ffc4a441cb95d211ec0e584811fd60da41dd8f3b0626134402a8c2500b62fd40f741cb897a3b520aec13f004e08d406c81af036205740e5820f018209046d3823f0782297c5c083c705f612a404a87a689531a14532843106450bee2b2857d026909060138235027e05740e58bd5041f127c20c830314a60c120e5c15d004e08d40d881af01b233e40e585d515c1072e32684191d8e0e2c0ed84311e9d057609f8027046a03640ae8cf90f3e24d44b4895282bb0574013823501b2120c0e58f371b4e0f0454e82410c25072e2ea815d804e08d42418c0913b63cdc6a38c36827f009c11a813f15d211ec0ae834d03962d2c3578eb08397350c055415d804e08d409f847b1a662ba40ae83dd090e36ac3318f3a82bb009c09f8db308f504fe013823501b206bc0d8813f03960d3433e883f02ba083c1ee8aef1d620bec31983c6841f083c254415d869a00741518e610aca15f40ae483f9e2210c47fd41cb839619041ee8aef090e0f1c1e28d131b56007465f81410256021461741cb83962f52319c18918c6049c191843100a9083e20c90488397072c0d7849f08323e44765801d160a1a5c2c88087012e25e4617810b0816)) (q (ReplayFast.packedGroup 6 0x361c2188b428bbb18cc2418f0c896f066c2708627035e003c285821b1a6a19ba1bac20d00220e3c15d848116850d1e008819b09c20ce4007867117323f9c1f383751e4e12dc4e5834703360044007867117323f9c1f3833909c20dd479384b713961954285820d04360dac1c782bd1a9a05242428f9d0c42377418c8c5d0bb919561818347868e18ce00a801906f10d1e1a3902f145a10521bac19b0b0a195400841b9894a282c0dc8d7680230ce40088f2906ea23322eec48515a10dd60088375094a29dc23989b48a13066c2708d57087235344f084510af90dd619c80111e52235a0ffc20d1d110046008819b09c20ce40ff8ec711990ba60d489e683ff184c008c19b03fe0ba4284800f050a00440cd84e10436142c0ff8d0306ea0ddc0c6843512e636a421c81c5005a26f44f08c25098a011c0a08c5f12da025413d86328a13066c0ff85dd05d318b457741ff83361384007850b043607fc17482850a121a1669c866f845a2bda174c339033619bc46b41ff8022066c19c836b06da3dec03e81ff05d218b44f542e99ef613845e3800f043610d417481a913c23a144f342e98afa0b2e2628e8883ff066c1b6814703363dec1b6836b001e0634270850b04363e2c1aa8483178e025421a86210c6a27aa008c19b09c2003c285821b0ce200447ad8e0505d20b2c0ff848102921a145e08b648d0b0b0c24085f982b20522284c99317c210e2174c2cb071e003c5cc8fe70a16086c00882850336138402385090c1214ec1338c7703890b2e007850b033613845cc8047059600440078b991fce12ec14283390a123a22008c00f0ce2066c342801105d212466998cd485d31a1419c84bb0bf10046007850b033613845cc80470672086c1b68fe70fce124c74782e9001e2e647f3850b03361384023821b06721f9c2498e8f0a760e3c3428cf70afa124400846858b0a066a337c66f18f91776084819a8b0b003c28584e11732011c24182cb086910a62568eca85d330742ee42cb835e08b4270821b15ee3fa40e2429198de3f620ffc9c90025066e00782910336086c6e781ff036600e4116858483ff003c10d819b1b9e142c165829106720ba40ff8e1d050a282c2cd84a5050e0fdc0a4891107da3a9c04e8d97099e3964056896112fd07fe007821b0336373c1748cf71a32142c273841f059619c4055820d03fe3c4c63784911b0d0ba6007821b096615f20ffc00f0ce2086c28584e70336107c16580ab052212120cdc2cb0522003c10d850b09ce1a140cd8d33036610a4015803100720ba433181fe85d3398417446858522003c30982850d0a120464f8b428d0b003c10d850b09ce0a4416586490caa184c3318bed050a06344f08c2504162fbc08280ad0cf325b404a86c08cc722347904655801e19c45cc8fe70c260a140558509047d1926007850b182638cc2be45858436373c0d9802b15d23c8c2c28d250ead183e4e281488b0b086c28584e7045a098c391844b20450fde2c883f70416023c2c242cb801e086c28584e70596107c14888cc85970a441658389001e142c10d8d3315d23d640ff82851a7217761168e648597003c10d850b09ce0a441c485dd05961924214800d0c1d19262ee800f0a16086c273829107120b2c005860f978e12040fc42cb8bea0b2c00584288bbb003c148860f19ee184c142818d0436142c2738339084e10942ee8ea71efa127c64783ed042609ec143876d14a20f0c11f80951cb225b4319c03d0d89184e23e85068c1f0a44007821b0a16139c33883890c1e066c69981b31eb210a40158f9105d1183e0078b990ce20a4410d850b09ce0ce467b8fe7097617e41428f550a122fb408286091e021922304c481099917e623e820d15a117767c888ce8b3b00e462e4591810a37aa2bec00f19ee091462f44b388c238ca148c00f0436142c2738bff083a4044259800f0436142c273841917fe15f4216842f036230d47c58b950a0e0a14148820b015a02ec2c84291831a134455085e105223f3a2bec00f0436142c273841917fe0ce42be843b0a960a147c5859d18de017c0598e888b3b278464e820b015a217c2c8c32310dd15f66a6800f0436142c273842b1add152e10689e10a8b31bc74444b3801e086c28584e7083a2ffc25985399c6614de72f853e8967106400786710a1625dc5cc821b096610b42178c351f162e5428382851eb619d404e835313b22c3c5a74507841a2d0a259c00f173233dc7f383e709660a14283843b09223c4c284ce851966280c20a4507897a27845658bc1082912f664e8c9289773e544ba84148967003c67b820d090610ec7898491805a2f3c77643f3841a3c4a19cc33907e3003c2858fb886732c04007850b04360ce427083f103322f7c5f5809717190fc6007833907e60fc4248820d01a212ae23e8b4281a303441df8fb089230a144468213093e1f9c0d343f1801e0ce42708b010a160fc42488edf093e36e47aa44919602003c19c84e10a1615141f88e0100162f1c00843f3801e0ce42708b010a1610d41f9856706d2090424184ad097635e21f9c4e1086a003c285821b0a8a006c4c98cf51eaa19bc7d8848287e3003c2858481095a1f2a19cc50b1dea3bf42598c5e85d3120c16ec149172a329c8054011841a00420ffc47d03fd094e07080e7004107be15481ee83ff052417281f918d6) (ReplayFast.packedGroup 6 0x2d640088dd1050a056c285821b045e098c07f861901da001c01b809d05c62cac05d820b90be21ba0fcc1f9012208bc2b8848115b107e60078011012203ac072821b140e3f543168a7881af003c008818f0122142c10d89dd0c9a3df4798827b03f2035c01e8bae83f3086c503842718cd063e0488233050d0246055800f0022142c10d809104161e4c0fc8d3305d2063c0ae82fd04f60b1c5d742fd8a16239c50b8266831f003c0088ae902b60a140c7864d093e365c2d942e9801e3f8400841f98022003c0ad8793028a082c0fc808103163ce403580950c790b1e3908a7084170044007820b1fc20b1c240818d0e422b12163c091001e004410582b502b60a14326849f1b2e3d7a15ac011031e2332105c011001e02440ad8793028a33dc2858fe1031a0ad41058f7d093e3da467682471a9a0c5c4b68095058e1b12105c00f00221e4c6e882850a16086c58a82e91eda0c841a88c1904162782174c565188a2782163c50b1efa09ec01e42b5802202440c788d90022003c3c98091031e3f840ad814519ee0ad4123818d08ce10e44de8d4d0cf10ad600780110122142c2a083cf031e3f840c2c51d0be223242eb8405030a3abc35a4091801e02ac00880910f263f841be4091850e003c00882b50122196473342b5801e004414381f91e72003c14380110d4207e610d8e0703f22962143c2b5050e11f41068fdb1e250ad646782878c4e10641f8854a83f3142c7f780ff028a0a1c13340ab99f6004203bcfa50999009e7bc8e1680230044119800f004e0a14008850b00ee3e6c05581c50b36368c14381db1d1604ac2258457019615c40a48007033a261c6cb885e833b368c466412b894a26d44b140ab801e0044285821b0ae22784612812a80ef003c01382850022142c10d80e501d601dc7ea822f056a3c8c3ab8b01050e3494055819d14161d9c1fb419d801e086c28580eb056a08bc1428981038a198c1b48385002e0fdc6c38d971946159430740ab801e086c28582b50cfa00840d18d031d8e02aa03bc01101d6039400780270a16086c03b859b145e368c0fc81bf048a319c0ce8081184e0b1c0a48f9d10c101de008800f0436142c0138077050a07e40e28c13070a2d5446641f9801e086c285801101ca08bc732419b85d2139a03bc0eb01ca337c7aa4027802208cc008800f00ee086c285802703360bf40fc894485fb2d6420f89d719b501de03b8011041a1c740ffcb011d1107e620b8987087101de0078011004e3e6c285821b041a1c7474481db17d601da0cdc0110466003c00880271f36404410680110ae22782095c0491a3501de03b826681af10644c38f6880ef025c02440278256035c03b819b06d2009c4a2419b8256035c007850b0436139c20f89448257184c06bc00f00ee063400880e50a16086c09580d7145e105c0cd823113d62bdc045809f020a1b5c30a419b80220394007821b0256035c5ff8385181504ae78c8fd51e8e273a06bc01101d60394007850b0436035c66f901481af0044072800f0a16086c06b84e706d604ac11889eb1cf62bda095c011001e086c28580d709ce2f4c21c4077801e083400880eb0a16086c3388b991fce0f9c2b880770256066c3698f9d0292121425c8b951f722f4c63a8ad08337003c00880770ce20834285871d033619cc7dc823315a1066e242812b801e086c0088077145e19c407580e517fe2f4c0fc812b0da6361a095c0110e3a003c28580e5043601dc517867117fe2f4c0fc8fb9046607fa03bc0110ae2003c5cc80e5020a19c4095847d00ee2f4c1b582dc80ef01dc007412b8256161478c412b8022003c2858b99043603940828671033613845e9836b03f23a3c0958231183a2bda0fccf3913d63da20cdc00f0a16086c27380d78832235a03bc50b043608bc4c040118022066c2708339001e142c10d8077050a3b1c81480d71416166c25281b913960a1c0df857d07ee244468182fd141a11cc0d98dbd00620c8206bc01100ee003c285821b01ae0dd40fc8f8b0292353402f835102b107e6007819b09c201dc00880d7068e12ac67b830306ea0ce47639029031a0d7c4b6835d03f112ae14284e10a16086c342437581ae12021aec2b3063a251a1a3c0d7001e066c270833900ee3b1c0089029031a142c10d8369071e25dc6a684811f1605245628a45151626c45c8814b022a0bbc35d835d0d89035e007819b09c201dc142850b04361a1406b43038a16011c0bb824706c9035e0cd84e1067201dc7638011001e40a4181818d050a0d7c285821b19ee10d421c82b3057e353406b824b048a25b41b283cf063a1ccc37e87070ca61c4218ec51d0bd216ec1bd870481af13840d489e11d0a082c2628b810b2214f203bce1d033600441ba8347041a142425b8375068e0ce40cd84e11e4e003c1068509036230d40c6850b04360c7406b80d312da186c360809500ee178404485911f3a37c461a843109550c7619c819b09c200441ba8f270606003c1068509036206bc61a850b04360de4009814710f60abc18e85e10957217c453431d86ea0d1c19c819b09c20044793800f041a142461a818d0a16025418e876b008e25b43604375841a12ac1a38011033613843138375096f352c577437583361384008862703620d1c1ba800f0a1612dc2ee801d0caa01dc04380890b2230aa32ac627041a))))) (q (q (q (ReplayFast.packedGroup 6 0x3af40748007004d0326009800f01560a1410d801104d216242858edb0212098c08d80c907ee328c702815f81a2120481140d1801e142c10d801100263b6c0748f96819303a40078285043609a42c4850b0e4e12047cb801905b9004e007801101560a14134850b0436032469c825f18b603440098233001e004410d850b036206bc05e8f8f1d0a01c405582690b12057c7548fb3026a14ec57d415f835e003c285821b086202461208aaa80270344007821b015603240d781b10a16004413482851a72316c04882630b120fdc29e8e0902be004c119814102de159408f832103f109067428b4283f315940cec0950ef505be09a8bf51655057e0d781b104d203a41c489e701023e3c617813481a30324119800f043602ac06481af0362142c0088269050a34e462d809102be162406887270ce20204319801309ce10b46178b950ce90346007801104d203240558ebd1d0a2b1c1c740c98156003c0088285043609a42c4850b01a2032469f81c50212005c0b783ed033a159472c8e88833b0044007850b015634fc134819d1a4a14fc2628b2a833b00440078edb01560a1413481330bf62fd474440c9801e3b6c07080e91eee09a4285821b04c6046c0ce82411fbe032453c81a917090676007850b0436264c0648a7881a30044007826901a2215c08440d1801e0044134821b0b123b6c05582850a16098c08d872701933a144f040ab80220324055800f1ee603f40df826901a206747ba81b2833b003c10d80c9002202ac7b9826901fa06740df84211db63ddc12980811f1e2f2409940d1801e086c064801101563dcc07e819d04d22ffc068809f14b63e3c76e419d8bca0f8c66740d1882e3dcc0df821b0842334c2858edb1eee10d41298451087217946a58ca88157003c00882692086121400780c901a202ac10d8bff035e06c457783770f4a1a820c7c0e91b820fbc1dd40ab81a208cc14380d1031e027c064800f0022086c0fc846108c612b40558491031e0324007821b0022034404f81f908c2142c134828708c612b40558e9b033902ae1b6836b01563a6462e40ab93d606c467c80aa850f03440c7809f001e03240088451046607e61348c5f1a4a04c20c7c18f046603420c7c00f002209a40c79042833b105c0098432831f0344064800f0436063c0ce8017000e18cc5ff81b2833b1214064800f04360044134868d0a16097c62d818f1ffa03444f581b100260abc17d832111ad063e007801104d2086c06880c90a16063c00b80070102023c4dd81b3086233e47ce8675179240b20c7c00f002203441c6850b1cc612120bdc2691655058681180b50bf10346007821b002209a40648f771db603a407080d1041a0d5a068c50b17fe105c4c9843901a232a42a88fdf1a963efc5a4415b8aca17ec76e41099db603a428581091a4a14fc719867718250426134821b0af6260433b8e5e81af068c53c808d03890326007801104d2356205eca79170902ae04780811792300c33a4013885e004a048cf390cb5009e0d980170a160e3c70a8b6d05f640fa008c00f0022024405580bd02123834048800f002202ac0138b011d1602f4084859b048a3494712818d02b60704285821b0256112c22b8a07130e05242b8885f033a1b5c30f8d96817b003c00880910156009c252859b048a070410d84210afa027c095844b08e6321c50381491b7a2182013c0110f26035c064800f041a024405581c1002212d4174818d004e00a40178161000e02f40bd416181ae009c0178011001e086c048842101562c0479480371b0e0ba41aa4027801e004404880ab01ae009c28580cb01da11747514027801e08340558b0101ae02440df8011043610845038c67004e112c0b041098a16086c20b8f030196261c0d8843881af387400780ab0122004410d8bff160210a406b86a114b5035e2be84511aad02ae0558011001e024406b850b141612940fc841709c231d401c8149186a0a1410d822d025602a45958c9d10bd035e008809101ae04244a240d780220244055800f043606c47b08f390d41009e007850b04363c0c1b38c7501d6009a055c0ab01ae0244143818f001e0044505821b029215c4542822f01522182143c00f0122004467b818f1416166c252812b048e07e42248d5283f339441cd8d8a831f141c06b84848213107c2568e2c8157003c00880910436281c2118421015603ac63380811d0a309c1178ac881af02446d1820d082e10e405dcd4d13c10246008800f0a16024405d80d7032e34e460e8e33011a025c1428c9717ba0fac0a2837d0436381c52c80ff18a63fba06bc00f0176024469f80110a16086c06b810902b60a146e88a15038a02040d18f9b13f63b1c2be8e09056a365c668410981ae02ec0488d3f041a11f40848f9b038a021c6108ad08213035c00780bb012200443248cf706de091464b837c81af003c05d80911a7e0044285821b01ae056c1428dd1142a0714040801f03463e6c609897302de2d544fd8ec70afa33dc1af8d970aba13141598d4d04963db4516896d063a2ce437e40d7801e02ec048850b01ae3e6c29c40d78212192205dc0910022003c285821b140e0d9c0d184b30a6d02460488233012207e406b800f0022063c6e8828502b6142c10d80bb0f262c5410d822f04c603fc0768007006e365c18d40bb83f202440c780d7001e) (q (ReplayFast.packedGroup 6 0xa6c6d18f1701ce00b40688a2712d6073451240d191b21f5c3be88d5105e03440a5859681e3009c007828b04e20ec45a6402b801e237c013c01109c6009c27284df0182003c145885b0212233c009832a804f0044013800f018200ac7b440bd82820f1a026c04d0529012e57a8ad2804f012c060401397b63c6a008c02711a200440048027002600746d4841911b1009e00780bd025202f40078026817b0044060801317c23da2009c01101ca271a008c011017a03c400980110256039c2b0812b0182003c06d80e7025a0b6409f412d9ed2335c78b8df5177e2d04530844d095e069a095c0ed005200dc13880c11ed2233c787889917b62182078c013001e03a4083812b051609c41d880f114b904ae0a88011002604b4095814d06d203a413880c1060e04d47cc84530ae2226463b860b09922b220a8c011002604b4095814d01d6158468f836901820c1c4fe8f9903523b042d2414d829a05420adc3b116450536074814c82a3335c21b82b91a6105366d184550ae209c41068ac8825b004c0a3812d01d2036c00785a104e21c7416c85170bce17cc2ca85af0516216c54089e90e92053414b412d8022368c00980e904e2083459540138022003c009812d0252234209ac49d083e13347a78dad1a1d04b66d188dd001e105c21c802b856600aa094c0c10516216c467849d14a227c2092cecb19da076c04d8c68802700442ea8013017b23446d188dc8027004c060838909ba233c78d81251e1d004e060800f028e08d41388da31aae193c78b820d0516278409480950e7e2cca008c013001e144c008812b017a234400782d901b604fa05ec00f0a260044009812b025a25cc05e800d006e121c2fb412d801e144c0098419177e3da2095c0eb1a0615ac80a4013801e004c013410989022dfa009c011046a004c5ea800f0516144c14984191ed20acc2fa804d1b5200b456d8afd039a2672068c8df0fae35ac417402b809a0b646df401388b609c2008c02b0026004400785130516184c5ea80ab01ce216c73b402b802203a4009802b01a2030452640d1801e03a407585130ad6139c5e984810ae235d2015c0130022003c289802b0c2605940738e55015715ac09a402b801e0a2c0098011028e144c07480eb04e200ac05584e70ad604ac1a784811ee102ae0748571001e2f4c710889909023e4a015c0e9001e256a009c011001e144c08480eb14f2345421c4011801e009c00785130026004452f40138026351c18682c1004237941498ae08027003c00980278516120442d8b7e8027003c28980d10026085400782350a260c347c582c1004e02146128bc9033e2782013c9bd07ea0a2c0a3810b004e0ec43cd89f303d22b72013c9bd07ea0a2c13882d90a2e179c5d88027025a332460c84cf092e3f046f385350aa61e62013c9df04e1004e11a8027002600ac72a800f051609c40a38513015610940f7889909020b0c42d89a1150e159409486390ef102ae2738e6b092500ae0138013119e08d41388389071e1384015810b1f6e062480e88cc8027009c0078513002602ac084c01117a902ae007828b0a260e242708f7b097610d40cd8fa315d629ec06083b10d01009e00785130156233c0848027025604d627383790cee29d471f412b8212109c2448e790c11009e11a827107120e3c270802682132edc7408608804f00ac0858fb70312009c25181f50c1102ae00785130156034600880c992e60782055c23504e2004c6a38389061a13847bd802117aa00ac0ec80268057061c7ab81771f6d009e0858fb717ea0624768809c8027003c28981511812004620c8992801f003c00880ab0026009c7b981bf043610845368e251ba203f41348cd300563dd462e402b894a29b476d8f7701a2094a013c011001e004c0558dd101fa3dcc1348cd3050a086c2c4850b0f1e0ac469f8a151302068c76d836f1d8e2c54013802b06a23342015c00f002209a4055801319a63dcc6e8878f05620a1410d8589142a03f428589811db634fc0d18ec7119a009e1b7897306a2056c7b640138156004c252801114da003c142821b04d2162428580c91a66009c1f6818f029236f417089ff0366001c073802b013a04d405c885e804f02ac00880131416003c142821b04d2162428583f70156004c0088a6d019234cc007828517be3a2c10d82690b122ba4285802706f231d40038726804f0a1410d82690b12009a064c0ab002612940088a6d001e142c10d8edb1eee03a407080c907da15447ce89ff18a203460408e85203639b2064c00f002209a4285821b0156004c09580c91fbe29b42c48edb01d23ddc505828507ee409403e87271d0a3a22064c41f1e36115c0dc401381a2003c28580130436032400880ab04d20a1469c825f04f600f44a340c9801e004405580c900260344574850b043609a41428109047e08cc0158bf502690346007850b043602ac06483ed1c0a004c142801104d216240ae8a1501a212040b0415d801e0044134850b043602ac0648edb07da381400982630236057a084c49f2072084c24683bf09cd032600980ab001e0044285821b01922ba4699810902de0de4790815c82df0044055801301920424007850b043609a4142858901d20fdc1c78ca3007206cc00b816f183239646ea41099a662ba40078285043609a42c4850b0f7a3d540ae8379004f) (ReplayFast.packedGroup 6 0x4fc08f8f7319de34fc13d8ed31d95047e28a84390906042415980d1023e0c040af8565063d047e28c85e90b76145400783f507061c345b340e7809a01e428a800f01ae10d424184391db63ddc07080a3021225e415980db01a2039c7998e5101570d7c28e837f0be616bc05540e781b61454007890f027e145c2f485f30b7616bc1c180ab8f06279447b40a385660134068821b0a2a003c6fa8bbf162640c40ae88da80f31454055843908361384068804d023e10ec6bf80791c62028c076802f045e3ad419140a380f214540558439001e01347b4841b023e35fc0a68467014614642f985af087633dc125814b1d4a0a4481089e080f302ac21c804d00f208bc25340798156047c14880ab1ed2028c28c85f30b5e1454007811f1afe05140a5843908360b9426d84e10ee201e442f80e7062a3b342f0414b90421dcc7ee889281cf3da46bf843b0872136c270877101ce0c8a03cc04d0a2a003c7b48d7f028a33dc21d84390836136c10d8d8707ea052c704831100f2054673884ce82970c6c26184c913c2091458d81e515c5028e28a80ab023e35fc7b484390836003c0a5814d1dd2028a0a6ce61069a20f481380091e29052e28a800f121e1454007814a823f02ac7b4843909b6138420d804d01a2054428c85e90b7605342338e311cba0f0408f80db02ca33141e683cf030905960b788b6823f3da446b85150872003c0b2862d14f200ec08f819c82df16f4460416580f638e4528414d81563da421c84db09c21dc40a8843908360b940688f690a3217c42eb886f116e05340c688c9072a3bac2048ab505d62ada0a6c4bb029a05865e09044829b3da421c841b11ae0b9421d886f10be039e2648e888157034405580e7029a058428a85190be616bc00781450e420a620b0c5190bd216ec1598be10396057479d835f06f622da0aec5190bd216ec30b414d8a2a08342418b4281cf01346a680ab01ce1454007821b029a14442fa815102ba06347748a8f12f62b140e6842b153e2a644fd8c251ce2132462c8f6c82bb0afc69d834d204e10ac18f89fb2079054628a800f11b5053628a800f121e236c0a5c14b028b0d340a2414b9dd235f2073c515001e2552055c151083231cc28a8cd70906353415980d1009a14640ae85e90b7605340848979015639441af837b009a33dc28c85f30b5e03440738c25097a13ac6be8c47030220ca073c9e1099e092c24b8191075d02ae28a8cd7090610646a6814b1a9a106466b85150906013410d80d102ba05340af810912f20afc67b81510a3217bc2da8f390566006c33b80ab028e3c0412789e11706309465984bd012a25b43858fbb01cd053666b8483083235340a641519a9a034428a815102bb335c24184191f36052a0a8c515009a054420c82b301a2003c28e85e90be616ec2d7815d1ca20d7c1bd87831b6e1c220aeccd7090610646a6815f02ba006c0a5415f94a615fc2628d3f13c1057666b8483083204244bc82bf1efe33dc79c8d4d0436003c1bc80ab028e3c0412789e117063094659809512da1b1a0a8c51519ae120c20c8d4d01a205366fa814b9a6a00ac4f040d7883a106c1348edb1eee038412980d7203d05166788a3d200e32cc807413f881a33c4369818915820c7a084c313098633b2068c0d118160134068830d01d603945f88515001e10e4652810881a301340688da31b06368c106850f17e2353410d8cd71e9204a6182845113c1034606881291faa04b6416812b90ea1462094c04d01a22fc47ea812881cf1d6c358876301ce1d52094c5190be616bc28a8cd7090604ac096827f1836125c094412d8a3217cc2d785e7176217a42cf812b04fe257c60d83cf092e181c13c8eca82573f2414c412999da03c42678e7118d1042610d84db14f2035c0458f41143503460268bf11faa145400788db1ed2353416082b9009a106479c80d11b46339410680f5837e2782068c5151ed2335c2418d4d01a21754117899915ae073457c8b2b098a3cd2073c2d705e503467b48cd70a2a120c078804d04361064503800f01a208bc7108f8681a314547b48cd7090610647ea82b901ce0342078c4c3177a33b2073c147028a006c04b81db0611034628a800f009a086c20c8a07121e145c7ea864f0efe02542f985af02fa0a62026c515004e00440608f6905663f5402680d10a3217cc2d780e70bce2ec42f485bb018210640c980f11836125c5298c470f6903c60c980c106f60d7c67f857881cf311c3d840d1809a030e28c8fbd0be5013628a802700223f540608f690566013400780c30ea61f7c28e85e90be616ec2d7819305321fcc0c183bd0ff9030e28a802700223f540608f69056601347bf903b0832003c27885170bd217bc2f385f30b7617442ca85af01861cfc14a40c3801e3f5405e839106f60e0c1af84d509b2030c06e84e70a1a0a543dd87ad036e110422180f503e60b5424d8572817b20e414a404d8a2a003c16c85170be616bc28a800f0099009e79c80c08023004400788d30a321ebc2a74011804e004406880c10f5e306c2b48497079e3b2c7b489730d2e04945f0809706de02f2068c0c119ae3c5c7b4800f0516004466982711a9a1ebc0254027801e20c44ea87d88023004401388d0805739e47fb4011804e03c40158e230022087c10e84e309be139400783b10516236446e84350872))) (q (q (ReplayFast.packedGroup 6 0x8841388159008a02dc1a682af18ee071c117849505f313244f042af845e0e3a05bca3d082a021c05b88ea84430884637805f178e021c05982258016076c7444221845e02ec1388159008a08840c68225060e0be41578347020e25b41928313066a14846b084dd1e762df219ac2710a3e132463f800b06810c9613886210a3e31fc00581c7063b0c744f08321984a13146908bfa863b0a2c09e8b78855f0abc13842f982b209c402280bb045e0c1c11282c3055f0c9415783210669088611780bb04e20564022831b044a0c74678834d19b22e946588cab02da0ce431084cf145a088428f849f0ace0be218ec31b058612ec19a885f172a2ca44848567063a25dc195c96d0d790c6e68882e71426390205dc22f063601140a4815906560b0c1a3810705161eb47148d4d044206344b68b7314c61bc41c980ba844333c41a68cd9174a32c433d8cab063e401c267822106021302195c045045e0c6c1388159092a052414587ad1a9a17541c4836d028e0cac2ea81491a9a38841a684c918ee0d02195c18d07ea21e218dc04506560c6c0ac432b82920a2c3d6818d0e8e2aba18dc14910da1e1c66c8cf11cc205b41ed8dca82b308b402281591a9a11fc117832b06350d1e0048b3c865711fc24a827086372afc0e383f282b3011423f82710a4211fc1388d6109be136c18d805f04222f1c04380b5001605646f988a68637358418d8325970e0ce218dc28b0f5a2dfa022c271008a11e4116869081771bfc6b386ca808b08b41068045052602ec1924045845a0c9418d8d4d1c5208bc022820d114e0cac18c89e1033e3a221a0c1c713c10cae145832b16f101167148d4d05761754145838912b60db40c6835507ea041c4b6813d16ea011219fc08719190c961168324866b0a2c19a43399e3e217c28f8f8a864b08bc18d82711ed210ec1c7847905160c945e08a13114e0cd65b7832b8e7e04f43dd88390f660b5c06e8a3e864b09c421d8479041a147c7b4822508723e2c2708771114e151442f431b863609c41168324808b1bcc359804502721b62192cd6108f20c5427f8f69062e017c043808518450c6e18d827086430c544f0431d99322db218dc3151ac210c46a68479062f08344f043159f8e3b845fd431182fe1dba022c6cb0dea1b6410786b2807f00fc0228994861306345528789202626ac70d415f861200d40d7815f14b10c2610d8235035e06c40af8b36860f284c1738d2f02a10abe73884c9132d0a6e4a58cad0bfa2162024c21b0a0a0a6c024821b055d057e270841b0a22292c0af802083df3fa40f742798a2209e2182cea109cd0c0e6128e7107fd0bfe20c89731b5210e400e8b12843b088c10e42219c3e088217ec419080d05965db84891abe392209fcce902ca04fa17dc49705e7106452942e99f9638a421942dd9bf6324216ac1971a690b1e20f8b011f0106a6335800f0d5a3d0413f81a883e7143c0f942bf81ca410215ac27f07a6072c09c85a28537086c14d82af846a2ba47328c1d1a72098404b810480930124072869d1826399214dcf9b0093012472f8c2d1cc90126130825f18520122148cd8f06a90a1e4e08a2884f3088c74f4241813a128c6cf8d2a847f33842e2422198623fe2009c0131e1d08761b98fec842b159469442139e82112c19241f9812e026426041f38136081c64041ef851e3bda0f6c41f0fc507a605b812683b30d0424641cd85fe00820e5c139148106e61e0813083472ddc21f8afe8023145402687790022231c0c1800f11a63f144154011809a23340268515001e234c00887790a3217cc2d781a3116a2fc46db87008347013428a800f11a600443bc85190bd216ec0d188bb1a1a2c1c06d8edb0e01068e008804d0a2a003c46984eb0ef206440d187010a3622fa008c515001e0a2c026885b002206a67428f448347086c4fd841f0345069e24f85e4832333bc0c882031ee5068e662869f139906460c88f32833b3ce419f419b803a3a0a0c8c4e9001d063e2878bb4830b026c80241818a2a003a0b7c00b038d05962db836919d20884725415f81fe26020aec1ed1bc2103a094cf391ed22a24094414d8832124c2508eca8297026c60a4145837e099a09fc367057238c4094c2c10572211208fcf1d0baa33a41518d308213132420a40f59b0210d2073c5111a2e340206bc49f1d9503463d987ad05ae1eea051c4c91cfe322203cc30114a63d7425f83351ff1013628a800f009a086c03c850f082e368c10680a304d23b6c21c8bff0bea02ac129806b00de3a22055c1bf1f7e1a3447380fb19cd028e28a80791b4635fc02680791b4614742f485bb01a2028c159821b17fe0d7c1bd88fe81473534159804d00f2368c106850f01a2086c5ff835f0156028c15f80f5146102ae0948cd6814714742f485bb06f622e203cc515001e013403c80d7087210d424182691db603847bb80d10146039c05585190be616bc08485bf19dd042628a82b30906036c7148109079e336475b85150906003c08f85190be616bc5ae8b630dba052a08fccc91d22331a084c5190bd216ec1c18fbb106902ae28a800f01ce013403c8edb1eee038406b8439086a120c05182b301b603440848e51130a02aa084c90f0566036c28b85e90b760e0c48040e7809a01e41348edb1eee038428a800f01ae10e421a84830146036c084897901ce) (ReplayFast.packedGroup 6 0x3c0258da3076206441348cf70232016414680f5063a3ad435c416b89e635920a6cb2107f2051e1568438824b0bb4322404b9956012a078c08d011e1302025c04b099e3ffc658818b02d605a404ac34d009a2f046d180f104e202544b981c513c1025671e809481e30134078821b1d2609746808439038a02546fa40f183922b22025cda3001e00b6015900f03f2062a015c02b069a00b40258fd3099e03c433d8431063e122c74440f1805a00ac20c84390147318c730404b805a00ac20c834d12f22fd2016ccf1005700ac0d88419087200ac016804b0c86002c69a89e0805700ac5e185d9179100ae05184790096190c015800f10e20b342f985af10e6311c40b402b8096190c051816d081a130c0a6802b08323b44173814701e204920a3c2e71c9e278c162814682db0534051804b0c8600ac20c8ed105ce102c0b68d4910be0ffc21886b9045e175417f414d8096190c051841509863b2c69f802b08323b441738147086227820a3c419024b10e411688608147335c01189da8097012c20c80a28097008c20c849319da13146968cd68057012c7298023035e00ac1168b2a8097049420c8439086a012c26180f11c9e0ea2092c4190872086c4fd8a07029a25cc092404b8832051c21c8575009a10d40d38f3905260ec41458979082a401c051832504820624138804a83330c1c76541479cfa190a08ac199021307746f18bb281e725040c187aa81d7087c4f5903a812b301c13e837b01d6025428784171b4610e411481de812b0dec60380eb001e08bc18682c117fa353400d841d086a120c4de85d50712051c0798e21031a1e6c1fa80951586290c4d781150d8903ce26480f101e63a22075cc07043633dc0758f3d087210d42b882b9070a40ac5df8a910d0e120c5ae8d3716560c240de8bf502110dee6038233035e06c45fe827d9e721a8a0efc16511b903ce2ac81df17b2025c08280f281eb08bc07a4265801e2562095c4791ac1035e09587db11de23c445988f304ca23d423c8d6111ee13dc06b426591e622cc47888ef02561f6c27880d78fb620cc13e8a0f052a09940ea85a701ae3b2c5d888f7092e14ba095c83311e604ac68488ee825723d4007812b11ed0de627a8d6486ef0a046b24375873a3bc21b6cf131f5a2d1a1afc3b116a10bee7b980270d4507d60fa8dac84ef0cc42ed42758906120426484311591099613e8c41174d079e3ca86c283cb292c13240018c8e0002039c85d06be1e8446a807304fe311c2d485a71286167c5d881e502ae09d44a6813909a6249c17d853080e709fc3d08c470b52164c2cf894d11aa250c20c807303d60754765857f092e249c6b281391d0d01ce3d0894f188e16a42cf827f04ee24e44a188d50b7601cc0f38e6102ae09d415982bb029e13641c042778f42311c2d488d5129a169c5d8827f04ee30f4493890d06d6250a13bc3d3027209da1b5c41906020dbc660435f801e2542102c451040a34e21aecab712f60bbc55e435787660fd2193c019064e0dc21aac0e906560e22081c103115a003c45785190be616bc1aa4103820622721aacc47104505262808dde8207301c0a4828b041a05244578c070f9a0a040818b22862f105c23a85011bba2b5404d820505c23542081c35504d611d40818293114d040e135826f08ea0d5c3e688a3036e052445782810df60c5c02f80b1183e040c54b43578f9a228c0db8a69041a2bc21aac26b18ca0cba0a4c823180e1f3464a814911450d467618c3c866b2f247bb805e84ab21f412a887f066a1f1464a8818866b0d4412a887f052a220c2d58d090bd60cd21a8c3411e0e221a1a7c22d00990d0600782c7067309ac1974335981a2212197c26f008909564418255093a220212ac255110105263ea814884ab0cbc19a825510f90cd63e28885001e030c443432f8a1e22041978885001e21f4443804d09d612a40d581b519090cbe2e0888284ab09546a8432b89ba19fa0a2c4e509ba0512192c0b1198d0b3628b851905990c76458827f10490b3627688a48553038c36241e9912a22c4412805587aa1812011c2cd00e2134426580550676291c219843518d20a8c1858d0f03d225c418e82a907be2c3c72c8233045a28e454189b91552008c4cd41e9878607a4208431d97ea1042183cd2d09990b3616682ed9b3a268c6eb42cd865e324463484191e9a17541198cd6847331ac02d84ce821f144411c410384d608bc0818d0b1475040e086805f178e15c404280090206298c0878a3a858f2f3400742bd9ac2003a0b2c26b19ed04960b281248513249c0db87f0844b351465384ca830b31f40c28bde8443140c2934159889e34ba083c5110a160ffa05dcf1f1bfa2e52022c22d04e20114280852104e2011405d82c717ee11d44a240bb84e201145fb820d017631bc02f8bc7010e089205dcbf7062d0116022808b011a0a2400a8107000e2f1c00b81c70102062c117896d059901161168044816f2ad455b82ed12f5011611080450ae235341c74045816e063411080bb008a0564509822f071e175418c838906da041c0a3832a855f13fc6304159816e063411080bb04e20564022822f071e175471486210a3e0c1c15e838906da279c083831d1a9e22244b683f505160aba18eca7b1f46133a183c38f1c5218840c68eef18ee041c0e3896d06390abe09e8b74816f)) (q (ReplayFast.packedGroup 6 0x212c684808c80b310f4424884f08f2206c02c8c651076267c16b826f16bd0166427884908f215d402c409383561d7c049885100f6035c40d80950566025c13786e301ba014c6c28576812f2124049885116d211e4427409590923da44264093809a212203dc07b10a2206c049884b09da145c2f7858d109201340d581d300a61b8c67c88288127024c03d88511092197c726804c8127012c03dc84f109211e46328e971a1201ec424884b0f6e11e4632881b05d220ec16b8f2b160502366e28d8d054215d403dc3171aad016642586e31076206c707899f0c6d012e00787b710a2030c429402b84fe2562011c0930ce20f7401183c9078a059c26e8c6080470f740118db5001d008e1ee833b004600ac04282af001d00ae32083dd024e0bdc7598ee480470f74405800e800b001423c804b00b200ac46c400580f60014025808d078a0f74002804b011a01ec011801d1e75008e002807b198a012c04683c50046028c1a980e707b60b840648097012a2e5204bc08d012d039e6178ef281c725b411786d6812f0f141e780968193012c002802b023d025e4398d670f8501ee6b9807a8047012c002808d0046368c1158bfe8047012c02c802b0046141446c409597c23cea011c005009600ac011811f0129008e0028023005610441ed80de812b012c0158005011a0bb409283cb07be332c79d83c11302002471b408d86d233f203dc04b004600ac6fc8d9d08210166002804b005601642a380c080b300ac025812d11b500b673a8434800b0014011840e800b00b45fb802d08f2001404a802b00f60164311407b8606025c0fc84cc805b003c0158005011a0c0c016847300f607e45a2407b9fe63154267402d800a387c025830300f600b404a80230056133404b817303f2368c3be822d046618c204bce1f18aa27d2016c515001e01340168005060608b4596402d800a00ac23981810606025c01684ce812f012c01585150302001470f804d185e0532016c1f91fe500160118415009600ac01684c30262023401684c309922cbc04a804b009a001408c802d09860d4c264807b07ca287c06481fd1d1100b61a9804b012a15d41f1802b000a0f8404680e3083610741718daf005a133472d8097185e331c21d40978836136c270836d085e08b40d88b9503ca0304438402d81c615d40158095000a10746d7810907ca287c1a9808d03f6025c641802d045a10ec60c89b281c70d4c04a857507c600ac00283e1086a045407184cd012e320c116802c81c710d472d8a59045a0642002c50d1b8a105c6d184730096038c67d8e970009038e01c8417058a33f46fa8e51064d0256015804b012a15d41f18e8501c603c426684cf020e09f2071c019000e371435182c51d2a030204ac08f01160ffc007808f011604ac1ff408d812a022c047808d07fe04ac04a808f0116039c046c095011a022c00a8017092e00ac2ba83e31d0a133423981c50d46013417d822b045a3d042f18026812b0254051c0230829025624b8095012e028c2648a09184a0d2c1a98a3518ae043c016804b07c606840158023045a08bc6028da3087601cc43181191992038c7fa81a2805b00ac602802c821f0d2c073c00f07fd028e23c8c651b62299c6128c54812f013401585151ce203046128097085a003c52c83fe812f00ac0608097184a013426580a318aa066c703409788e6105c2348fa4812b125c26784cd08e611e47ff804b0056008c602807b01ce025c0bc817707ca284c08380731152244c16b8131012a348c11789bf0ef9041e098804c81cf125c26784cd08f2003c1a5802b07fe039c02680c1085a2962073c497099e287c2668479001e0d2c1ff8fff009611cc01580231152043c08382030262039c5e4833502dd039e23c847301ce08bc67d8973038e33bc125896d0e05039e0078861169a10ac1d8821b01cd04c623c82390299043e23984790ac6053408c4107892e133423c847300e604c4064c4cd08f2012c2678a1f001e0d2c1ff8fff08e601ec602802b004603247b9810703362f0408782471c0e08bc4b682a8821f0824087839d0ee10326266804b08f2003c015828b04e20824669822d019104c657c843f164d028e1f48285143d012e67880238096008c21880a30262008c02580d5028e00ac0a6c4c9086210b4239800f045a08ac43788611426329c4ae80c10516056a098c131005621bc01184cf00960354218822d0456182c0ac855d07421032098c40d028e003c0a68023009603542398e71184a10b41ff8cab045a08ac11982b102620dd41d284e6829b053402580d51d0a32ac577822d046606e41e5414d8046012c015843101aa366c10540238046102c5878e8509a1008e66c840d004605343168b10829b008c4ec8c83099900b67b888628047012c206818906ca00b40b6863b030e00ac66c814d18c6008c1198e6f19763dc44f78b6b14722a0c418814f0eb906260b6802b028e06242a1819181820d7a0c4c40d02da131c596402d80962764638816d028e062c0b4800f045608cc7568cab099a00b4782813d16a105b6116804a829b338c092414788f203d663280590a51012e0258a5508f2319426d852300b33b64197404b80b2368c026800f0096061c01580f5081a36544548147067a05320a3cd99064a2de208ccca7178a051a07ac02b069a013446c4059809a) (ReplayFast.packedGroup 6 0xb8a01ec26b04d23c7c61a8063016613447ed803180222372003c68704362eec6538031007a009400381c11e5e0e7c728845f083e1dc410440258436114c22b839f1e5d001e01e80310152329c5dd83310436001c1ad8025013a133408084631e5d001e5dd8ca70152003c1988031007a086c00383a9013a033408083e51e5e2f442318b01091e00ea003c01700de001c0358a3315a206cc0028f8d06b100f60188ca7177602a410d8dad041a3dac65781c1099204d479783a30782003c01dcb9d120a2192018c00f1ce600bc0548269026217b40188231007900c6054800f1e8200bc13485ed00620914653813117761a1c10d803d057e032c2248f12806300bc0548031026200ec116802e807b091c13d826b04d225b401e8064806300c40b88764815f0dc420b81b280633084098800f1776091481b8f41043a008401889e08153329c5dd821b001e02a405780ff1c863cba057c081194e2eec10d800f015e00843a6839f1c860512057c02f045a02bc098803b005d02a605780810262329c5dd802f043606fc22e8371045a00ee117803a805f1a1c007812d1776329c0728e43001e1a1c6538bbb01ca3d04075821b02761a34054839f155a00c40178cf68277329c22b8b6881531a1c6538bbb01ca003c7a0821b0d1a02a45768c3902ea0e7c6268277099a062c2078290826302d4031412d8d0e003c096806301120b8c1708e4301cb086c68080e504bd04b610d800f130604b409884530892115c47389a702ea0e7c0f9828e826315740a882e2825b0834549412b801e0a2a08ac115070d049e29284df025a035606a8bca824b05fc0c18714823b223c4928127035604744998125046e14742f7858d01822e7c49480591261049e08e804d1265049609289290fe60474499851d0be616bc2f385c30bde163402681ab052a074c0e7827b00a606d438d8f7304d2241c12e82d701de0e5c4628cf911d9049608e89330a3a17bc2c681250e36014c02681ab03a504963f9811f08e624c208fc26916d1047608f8bf70239047e492811d023e1c6c029892908f2383c092823703e1049623c8ed90fe5047e494893108f209b46328f2b0fe6241c1748fae823b003c49840b9817231e2072c39f1ec901c665b8a2280d30044468406789ee177a032c7370e5a019c383870301ce003c39e80650e7200141b587250d8a0ad438c40678e5a1c0c3148fd5057606c40d7838b0abe0394038873680cb1cf438884f501ce09fc3028d65079e400c7844063985e0cd2030c00f00ce019408e80630bd2047c28b84ed00d2107c277851900c21a2452c804c823f047c03185e9023a2eac0078656823f018c2f485190239018e0318067801e04aa031c593023a018c033804d035607aa032c11d00ca019c00786a50a3217a42cf811e823b049c0328063023a05542c385ad053104760928127023a019c0be818302fe04c409d8a0f009504ee093817f027618740028624827704740be812c8263192c306812d84de0252092c11d001e0494684812b80ca019c34a86610256055a092c6a90cce0494095c555188d049e08e8067180e18ac507862e824b019403381570ccd047e0ab8664823b1a9c31f811f0d1e313c2c08c330239047e0028692823b19a4032806702ae003c35541198efa060c465407180e2073207bd0131f1103ae1b982231eca09e206cc4311a4d0316485829b124501d62428481093a2baa007c341001e0b1c13585cf001e13a40628075031a083454f40c583ce01d600782c704de09ac15e804500ea0f8c2e585e480eb003c163826f09fe063413582bd08ee0c5403a80c501b22a345e08565178e352400589a90f8d036600782bd058e09ac19040c5801e0b1c13787470256003a03ac22d058d010e5358b69023a2912012cb69072201b4037806b15162c7c4fc802514d6092c1238b0916fe065402181d71489010e5b48391004a29ac1258042804b01ac4fc806f163e2da40128a4503c608c4572404384620362012c23700da2a2c07b85730a9a15b42ad80c500e22e4c03589f900de2c7c5b4814f004a01d409d8b97120a0914584804303760a7c14e843d17222f145c440e7823e012c08c80e70d6206340c1812501d61baa092ced9027a0a2c559411f8dca001437541198dd6039c6b080eb88f21b92073c6eb01d61b7c00786ef0dda1b94002804b1bb21ba424b8ced05ea039c37082f30db503ae36d86e90dca10643768611009a06bc52c8f7f0362008436480eb163a1b9c16a81b704e22be203dc1190df2040c04684791ac21bfc68486cb020e125c03d41198dfa003c37f85190be616bc62386d8822b13741b383390a49043e42a83388213358c0af410789ee0dda078cfa30385039e2778d908157139405540d780da19b2064c0c702b9028e27b8d6a812f00e45f3409598da2eb420a840f1c762f0c691800902ee042a046c81d0fa209fc04686f71139024e6368048811b224444f407b8332335a02cc47303d9013e1808fcc8097213c02c885100f6206c046884b09da145c2f385c30bde16342f485bb0126035c025883b1a1a0b5c1cb8b9f03a61edc07780db009e014c6b486e280970164025805910a2023442584ed0a2e17cc2d78849009a0ac43718d850531023603d805910a2035c424865f14ee371442982b314ae20ec585804a80b32124427847900b2)))) (q (q (ReplayFast.packedGroup 6 0x268c2678cab19e21d1c1ae4031800e003400a8017003209ac242821b0a1e092c2fa8d4d00620be47da4031805a1384551402d802a143c003800d0496005c13584850032353423884c513c1006611680390a1e086c06c818f13fe06ca00bcb69002a001c006824b08d6005c6a68621098e3d4a00bc015000e00346a6850f16d2092c57384e1049608347088f12802b005400b847f003209ac11080488033005400b847f1a9a003400c801f07e608b400a801708f5007e10d824b0b3a08d200cc015002e08bc23d4017802a353400b800d0032092c106801f085e3c4a00fc015002e1a0c00cc01516d2005e6038482802b005400c8017086211e4002804d031a03dc1178aa4803300546a6800f000e003400c821b0c42007c1a680c90ca231dc288802c803f003c003800d1a9a006410d801f049e2da200fc18d150a0e146a68621001e17d42738dc706263c7419b8d5b158a26c45cd8ee900a61c2a00cc0c7006e00140768621070a0aec70181050a220e9c1998e3507f6020409f40159a9a003400380151db20064002818d003e06bc01889b907820c643188daf15521e440388b2c806306bc217821b049e0944048401f831a086c11a804d049603dc1d64019802a353400680070032007c1618031069a1882018c1210e8e2b1200fc00d003200540038cfb019e353400786210baa02e418c801f066e369435b401f9df22fe200ccb69002b005400bc48104d6024a00acd4d001a001c10d8431009a11e40028235024203dc125835d12f60d0c237400d801a353400a826b002e006400f8481090601340028065031a08bc4b6402d8bea00b2017c423054e00b66338f96803f00541178019001a3534003821b001e007c6558e731ce23a14612820d1e5e020c239835d082a1d1a00fc01700320054135800d1a9a003c00f82451c8617b4016811100c900b60078e430bda3d040268011090a00b43a38a8c805b36ec50e8c3e803f007c00b821b03fe3cba00fc0170436143c00c801504d600346a68007001e01ac019867b04860c6404280891c8602b479781bf08a2112c2678b37170a12145b8804d01ee0d7200cc017002a00346a680070436003c00c801f1e5e2c040168ad10632263c59d82ef167d00b60068d4d002e086c00a8019000e003c00f8f2f038236b4310401f848a007a00cc017002a003400c8245001e353400fce4319063c4a00cc007001a3534310801704360c6400a801904ce34fc0fb8ad0803309346b74017845a0056006821b001e0054287868d04c206fc7a080170bea08d401b8c670196008420b8346802f06fc287821b11c6005c06c8b68802f392c5744015801a086c00a82610a0a005c7b78b68802f35345b48481090601340028065031a1b5a00ac00d1a9a003c5b48c0709023dbc02680651c8617b436b400d801e0034739817a801b0034287850504d2097469f811f1ede3b6c56b8b171656078c64d89ec801b15ec134821b04c6080c0078e4317ca018c0994007802e0034003801905421a1c10d800f002a007c7a08aab004200dc55882451ce6278200fc0070542003c10d8687001a005c00f802f05c600541338261013a11746b681c11eca27ec7a580a5005a089c03780d6805b0a841718143006600b40ed82c3091e3db46d68ad0803f005415086870436003c5248bdb1bb62eec43d809b029600e4019803704ce05947b184cb063e00c200ac2a10d0e086c00780150012007c5248e2917b6376c63d809b011202640a5826708ba3d8c7b38ce50592050c0ce8e6f0075007e15086870436003c00f802f8136052c16f8f50803f0dcc1508019181e002400a86870436003c1718fe51eca099c7218c83015e3c4a00bc00d000e0a84343821b002e007c722802f073e394200fc2a10d0e086c00f4017801a001c15086870436005c00fc0fd01f221ec01c8f76802f001c1508017149238a45ed8bbb005e022420b8ff91ddd005e270800d000e0a84343821b001e03fc00b82e3003e3d04123856f006e2ac200fc007001a03fc00b8fe505420b8c20f8459197a003c1e081e10075005e00c82a10d0e086c047809b05be2aac0e28e7113c1003600382a10016005c00d800d084629e434f82e3194e31dc0448ff8801b006c00c82a10d0e086c006801f005e0e7c273402f94920264082401f85421a1c10d800f04d203f45248e2902963a7200cc2a10d0e086c0078d4d00c602fc7218cdc801b003408680170542086c00c801f174a0b8c55d82e0803f0a846fa86870436003c33d84e719623cfc5f281448033038c006c01700160a84343821b00320b8c0df826304ce003412440198036005c00582a10d0e086c007814b04ce15ec13088e3037e09ac1728065140e0134164400d8036005c00582a10d0e086c17182e1037e30447b98263059209ac0328a5b0099001e003801d055a003410d8019003e2cdc155874d05ce02240318a131ce22632003c007015200bc0428063001e39cc4c6402f805e001c01e80a9048e1a1c10d80bb019a34f41d540cd817600bc003803d001e02a47a0826b06e6033424289eb1afd033600380a9001e365205dc0a9001e395c17040a9805e09a4343821b01520b841728211013202ec22b8449171902a6003802f04d609a401e80a9013a023c16f84810906066c0028ba51c2627ac02680f68153018c044809d804a) (q (ReplayFast.packedGroup 6 0x3534089403b8f160036007811d000e1d84007811d001a001c14a892b0b521fbc2cf8107092e3b2c0ea8283108d003601a800f023a051c002878d1236007c00387f11ba6041c6b38e271d7e060c19685ab0b5a162c2cc85d708120d14496805900e60a2443484990476074410c8053001900d6003803500621faa01cc1d5092e3cb448f4035800e00d4002800f023a14642f985af00721d144f287e88073003c061811c806f1114221852d09f900d6007811d01861fba019c0dd11f500c627882370a2e17cc2d7800f005f216c14a402d833e3cb200fc103003e051c0464025800e030200fc007003e0304012801f009a06ac0078007020600140098473059a17cc2d7829500420a6414087c903061d02009c00703da004a012c0071131007e007800711621f3c0838497104a226450781d51d9622a200acca117422392009c01f002610647a78077092e00947178015001e37b4002802d0e9636843fa402d802a001460d827f009630342f985af001e279439f4025801e007c0098cd70356005400280219bda009460680210be61d4c75587fc804b24ec6d087a280432e7c6248c0c803f004c20c8f4f00ee125c00a8f2b028e003c0028073003e03cc40a81b715362fd4579401f802a051c00783b102d5004e0a38015001e03040398f2b05160ec4009816b10d6325440a4013892e068c26584cd03ea004a006c163001900661e9804a802f001c3ac4013800a267c34f822505b631f46ff812301bd000e0308002802301842ab400d80c201fa003c00d04d6001c008826900f6003c45588a91042382c13f889311363f12008c00d045a00341358015000e003c00b8255002600442404013802e001c28780130205005e0038103002e144400f8015001e3c6c0128e431ce6018c4f040178a22001c006826900f609ac00a8481002e01347b48129083200640c689870eea288443b401f801a09ac00a801f005a2c0403a8c7d00423da409484510d360b2c241401f801a09ac00a801f005b081458080219d9601d200fc00704aa00341358015001e2c0403a804d1d9622c418e849706f1004600b804d03d100365958011001a2c0467b8c9b15ae2c5c0f189ec802300440d8802c8023003400a81ab000e004412a81b5180e003c00f801703d2312c166401f800e00540068205032e00c40088255180e086c287844b005e00841828c5d160a3b2c0d581b5003d00be287821b001a29d40038015040a06ac0088255036a301c62e8ced003f073c454858f09de3502008c00d0022080c12b8007001e390c5f2806302661b5c03d4011800e00c4017800d180e005410d8d0119de040407f807b02822c04019801f041a39c464d82cf010613144fd848f1eda00444544033806a381c62e401f801a2c046038007001e2c8c00f831d0eaa209c6218db68063003c036806f1e821974742801e805f001c007802f1e8233bc018402f843608d40848ae9005d00c6036806b0102022c7428635031628aa017c21b046a381c016400d800e086c007800d0a2209e412f8f41005e08d4703808c805f086c006851104be3dcc2b8800f046639cc564400d84360054603800d002e1a34287825f02ea003c0a5828f040e2e2c5ff802c801b001c12a8c07001e07a427785170be616bc006877713ca225a006c4ef0a2e17cc2d785e70b860034623804a801b13bc57c821b1bb22fa41ea827b04be097428780ef001a10fc1cc401f94fa2c341398b22802b0054821822d003d0056003811f005a001400f818d186a01ec00a82311b4900b6003808c803f3b64003801f1152335c046401f800e0134046401580f606341888aa8801b001c007881f188e2292003c01f002a09a40b0800d000e2e5442f801f002a09ac1168c17000a0d34034401f802a08b400a826b04d2063400c800d000e02dc55a8ab702620bac55e401981ee01343a34015801a001c00a8860802f12040028482802b005402d8b2a802b003410d800f19ee00542b28063026215c406a811b0646021472180e1082a301c00881ef0282340447c88e0802b00340038860801b086c00a8269002e00347bb8bf118fe301c28789ac801b005c00a800d01de086c01c801901b603a463f85050a1e12040214019802e2f5c00a8269001a005c00f80fb001e0e244738c4d02f5005e00a8269002e33245954017802a09a470c8019056e01f4006821b0bea141415382a504b20a8c00b8007007e03e47cf802d1ede08cc4ed8e6f16c22d7c4cd8a8316a227bc51c8b19065202840a780a6805b003400a821b04d200642fa850504b6005c003868b04ea1ae200cc00d002a09a400b80f9000e006476d8bf1009a1fb460386b90352160c75c817a802f09a407c821b001e143c20b8bff0bea052400c8edb009a02ac0d48252802b005c00a80070a1e00346a6802d04963554218804d082e086c5ff847304d60834017817717f21dac59c402f805e011c1ce8fe701ee2a7a017c12102d2011c1ce8bf8805b105c287821b17fe17d4069802d046a0066218801913d500b61c2898680333a145964017802a143c00680070436003c00b8019005a33dc01b80c71f2e0e1427382130e9900b60068015002e143c10d826b090a00b42238031011e02640178e71099e0d2477782c319f60412018c007002a005c13584850436143c2fa802d088e107c6a680310616) (ReplayFast.packedGroup 6 0x26002826f178e017c043800b006a00f465c805d186a1594003800f0516076c340813d10721cfc06e828680031594003800f051600042b88bc700be152465c8009010a05047d08b2280030014000800d985e2f24014823509be1492000c00518da0014058800f000202541fe4001816202142b28007001e0a2c209800d00ae33cc00a8b7b00262f6c0004015800e003c1458de70e7e27dc552840116c5004e003800f05162dec23286470f0900360028355016202cc0448085010e2da42b28007001e0a2c195812f0782042c00e821f05c208d45ef809715d20854006814702920bf40498fc1007500160078005002629bc00a800f000b018403d809101320014003807d0142028c02440158026005c002800f002a001c0128059003601cc0478019007e026c0268df700b5006614a85a900321724034806d0072072c02240199ace325400c401b8832006a00bc015001e008400b808a8043011c03c8139013a011c62385a90b3e30ec0214017883201dc0188c7d159e07640d28064802b009420c802d006602041b080170042008c21c800f00c60f5c00a8497159a17fc2e483b705ea01ba00ac02d0066020400b8021001e018c1eb8419091a0bd400a802d0066020400b8021001e018c1eb84f50b9a180c0138532804700b40198081002e00841598be30b72171c01182f51b120272011c02d01020acc0198be30b722ec400b802119da125c566809c8043008403b802300c633b415984f5092e2f8c2dc8bb10a62009e0158046802f00b4040803300d6005c03b8ced092e008c159823f0139008e03b8ced0832124c1008bdf0871005e016806b01020f440198419005e0acc2198439002e120c02785d308060d0c0538023004e027c258402f80d602041e88be30b72013c02a4027804e0d5c5c7402d801e3dfc017800700b2023c016828b00e62bf45b981b7009601fa00dc071003501960388dc2807b003c42a8007011e0a2c669806504e200f4029899080ab01cc27c804b17e5013e2e38bb1083e01ac040804f05ea12347d884970b8a018a027c06b17460202013c083009e0f4402a401b80ee2b3c0468027003625ba00fc2d1003d02a6169801e814f0bac00f40a585e2007a028c051003d014e029801e81270ecc187400d878e0032046c3cb001901de180800c80eb0f64006407186de0032016c02d0525000e020800280df394c0c24043800e010a025c2d7003d00ee5988a7f076a2cd2012c025001a022c0258093000a01c4007803b00ee060c1a8806f00ea003c01d8a05079e341c0258137041d0096007803b07660094046800f0076359c03ac00700e9009604980050115004e009802480cb004c03240a180260462015c0130055027600982648137004c0794073802601ca04cc01311b9024e00989468123004c468408f80260ec2046c0131999022e00989528107004c6e640818026245203fc0130fc901f600987d680f7004c46c407980261ea203bc0130f4d01d6009880c80e3004c49e406f8026244a036c0130fb901ae009893e80d3004c3fd406380262562030c01311bd016e009886a80ab004c48b404f80262502026c0131029012e00988628093004c41740478026219a022c0130f81010e0098810807f004c3d5403b8026255a01cc0130ea100ce009890280633eac006402f85ca2f6c7874027878a0032012c79d001e252c0138937004a2162013c02f001e009c006894b10b20314623813919a616a447d85c906c60ee44a48f0b11a100be0078027001a01940bf8859195a00bc0198152805f003c013800d10b232b40628ff102a5009e4a58859195a009c48584f50c0a35941e7849711a211b44a3402790b2252c012893712e204dc62385a90b3e30ec013402584fe0a5446885a7176216a42cf80551216251c012800d1802009e0038802804b0dbc7738ceb026e0f3c7f1402390be007a010c0230019004e0038012802f2b7c7674013805e01340d781b1004a009c28a801f00260084218801700b200144208031098613245e18ecb007209c4592403999f20cfc0ed4031836206bc1c5801f046203a42b8860a804300bc01280131922009c02681b1035e40ac5fe40138026005e10680391655004e012802f001e016400b85f30b5e004c713802f004a01640028020802700bc007802500b2005c2f985af000a00ec01c8013005e00940138039009a06c4723800f035e00c428b85e90b7600fc28b85f30b5e02f201fc515004a01340d88e47041a06bc20c800f003e00fc057804f001a064c159843315be0854592403f883201e424182dd0019004e0178025009a007c28a805900263dbc420821510c100ee3a189e50fa500e61a7802e806337b405782d88043003c017804d03560082017c00f0062201428c85f30b5e00ba016c0f1005900d60038044801b003401a8923007609bc003800d001e04743c587eb050200e40be81831232049c6368809169900e6007811d000e1fac14089c30b5216ac2d3859f0b322ec46bd8843050613ec01c891c807700ec003801f001a003c08e878b0fd61c5c474828102fe03740298117052d00ee1aa801f001a00ec1068717021e00f402989888077043c07a847706aa001c00f800d18da00f401d811506361ae41a684c918ee38540e38ac88077007c007818d07ea00ec0928aa71aba1c4a01ecc350ae2))) (q (q (ReplayFast.packedGroup 3 0xc009852b05161eec00486d1003b000400b401b8a560024000820d05161b3c42d80531315000e00080070006006c002800902561b543df827f002d006e00380030033002409586cf0f72005a001c499050213cc6b38e27036e16ac2c585990b6221a411d8217043201040b18b9f03a200dc0d6805300a2007c001401780a6267200ac007025500160a3800480272fdc002401188ea0012001c0110152000a004c00504de0022006c00506720022005c00518da140c0388075201100260028009000e003c63680010a4a1404068899916ba38a45098b57014a2d8a004c007001e0a2c5a64001800a002400080b50019) (ReplayFast.packedGroup 2 0x240038001003e00540114001800a000c0004015802a0072000c0150002003c004800710b6005c3974003800a000400380030031008e39d80030da9008600780070f7600540008009002e1cc2001c003036e0a046bd823d0c02135c7d4401fa01a204a00dc0130036000c0048729050204ac00e401b8036)) (q (ReplayFast.packedGroup 1 0x141c0088009002a1caa000c00f000e00043dd8021002a00140078009000e1cd400d800d0012001c36880e70d7e019c27b8fd70272002c38f4001801e) (ReplayFast.packedGroup 0 0xe003c0008013003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23859 : (runProg 6 (evenMask 217) (s23859,get4 s23859 0) p23859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h32 h44 h52 h54 h64 h84 h90 h94 h100 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u24 := (R u32 (R u22 (R u20 Z1193 20) 22) 32)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u32 Z1606 32)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have u53 := (R u62 (R u54 (R u22 Z2781 22) 54) 62)
  have u56 := (R u62 (R u54 (R u22 Z2787 22) 54) 62)
  have u50 := (R u62 (R u54 (R u22 Z2790 22) 54) 62)
  have u38 := (R u62 (R u54 (R u22 Z2792 22) 54) 62)
  have good : Claims4 f s23859 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5496 u50 50) u56 56),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1171 71),(R (R Z7049 u44 44) u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2463,Z3883⟩,⟨⟨(R u71 Z318 71),(R (R Z5676 u53 53) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u32 Z1560 32),(R Z7353 u28 28),(R u32 Z1560 32),(R u32 Z1560 32)⟩,(R (R Z2716 u84 84) u100 100),(R (R Z4540 u38 38) u53 53)⟩,⟨⟨Z538,(R Z5785 u53 53),Z538,Z538⟩,⟨Z1905,(R (R Z7614 u44 44) u108 108),Z1905,Z1905⟩,(R u121 Z3046 121),(R (R Z4853 u38 38) u50 50)⟩,⟨⟨Z771,(R Z6808 u28 28),Z771,Z771⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7799 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3451,(R Z5019 u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5528 u53 53) u93 93) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 Z1276 121),(R (R Z7078 u44 44) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2547 121),Z4030⟩,⟨⟨(R u7 Z335 7),(R (R Z5697 u50 50) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1689 65),(R (R Z7442 u24 24) u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2854,(R (R Z4712 u53 53) u56 56)⟩,⟨⟨Z578,(R (R Z5825 u50 50) u56 56),Z578,Z578⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7684 u44 44) u108 108),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z4885 u53 53)⟩,⟨⟨(R u65 Z851 65),(R Z6854 u52 52),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2232,Z3595,(R Z5049 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5558 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z7163 u44 44) u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2635 u52 52),(R Z4116 u78 78)⟩,⟨⟨(R u1 Z392 1),(R (R Z5728 u38 38) u53 53),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1758,Z7482,Z1758,Z1758⟩,Z2877,(R (R Z4747 u53 53) u78 78)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z5852,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u71 Z2023 71),(R (R (R Z7727 u24 24) u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4954 u78 78) u100 100)⟩,⟨⟨Z961,(R (R Z6897 u44 44) u108 108),Z961,Z961⟩,Z2334,Z3715,(R Z5429 u93 93)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5581 u53 53) u56 56) u93 93),Z194,Z194⟩,⟨Z1390,(R (R Z7255 u28 28) u52 52),Z1390,Z1390⟩,Z2657,(R (R Z4399 u50 50) u93 93)⟩,⟨⟨(R u90 Z469 90),Z5753,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R Z1813 u100 100),(R (R Z7557 u44 44) u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2961 121),(R Z4818 u93 93)⟩,⟨⟨(R u7 Z722 7),(R (R Z6727 u44 44) u108 108),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u57 Z2086 57),(R (R Z7757 u28 28) u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3382,(R (R (R Z4973 u50 50) u78 78) u93 93)⟩,⟨⟨(R (R Z1074 u86 86) u93 93),(R (R Z6967 u44 44) u108 108),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,Z2432,Z3824,Z5476⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5502,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1177,(R Z7058 u28 28),Z1177,Z1177⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z3976 u78 78)⟩,⟨⟨(R u71 Z322 71),(R Z5680 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z7392 u44 44) u108 108),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,Z2758,Z4619⟩,⟨⟨Z544,Z5800,Z544,Z544⟩,⟨Z1919,(R (R (R Z7628 u44 44) u52 52) u108 108),Z1919,Z1919⟩,(R u121 Z3056 121),Z4867⟩,⟨⟨Z802,(R (R Z6829 u24 24) u28 28),Z802,Z802⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z7813 u44 44) u52 52) u108 108),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,Z3505,(R Z5027 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5535 u38 38) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1317 90),(R Z7107 u24 24),(R u90 Z1317 90),(R u90 Z1317 90)⟩,Z2556,Z4044⟩,⟨⟨(R u71 Z361 71),(R (R Z5703 u53 53) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1698 65),(R (R Z7451 u28 28) u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2859,(R Z4727 u56 56)⟩,⟨⟨Z589,Z5831,Z589,Z589⟩,⟨(R u7 Z1990 7),(R (R Z7692 u24 24) u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z4889 u50 50)⟩,⟨⟨Z859,(R Z6867 u52 52),Z859,Z859⟩,(R Z2237 u108 108),Z3615,(R (R Z5054 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5566 u50 50) u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1374,Z7179,Z1374,Z1374⟩,Z2642,Z4342⟩,⟨⟨(R u65 Z418 65),(R (R Z5734 u38 38) u53 53),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1762 u100 100),(R (R Z7512 u24 24) u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2923,(R Z4799 u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R Z5860 u50 50) u56 56),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z2059,(R Z7735 u28 28),Z2059,Z2059⟩,Z3321,(R (R Z4960 u50 50) u78 78)⟩,⟨⟨(R Z968 u84 84),Z6920,(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R Z2345 u110 110) u125 125),Z3735,(R Z5447 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5585 u56 56) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u90 Z1423 90),(R (R Z7283 u44 44) u108 108),(R u90 Z1423 90),(R u90 Z1423 90)⟩,Z2661,(R Z4415 u93 93)⟩,⟨⟨(R u90 Z482 90),(R Z5762 u50 50),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1817,(R Z7566 u52 52),Z1817,Z1817⟩,Z3018,(R (R Z4822 u53 53) u93 93)⟩,⟨⟨(R u71 Z736 71),(R Z6738 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u121 Z2115 121),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R u54 (R u22 Z1095 22) 54),(R Z6992 u28 28),(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,Z2437,Z3859,Z5481⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5506 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1233 u84 84) u96 96),Z7068,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R (R Z2504 u110 110) u128 128),(R Z3996 u93 93)⟩,⟨⟨(R u71 Z327 71),(R (R Z5687 u50 50) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1604 u96 96),(R Z7409 u52 52),(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R (R Z2769 u118 118) u125 125),(R Z4675 u50 50)⟩,⟨⟨Z548,(R (R Z5811 u53 53) u56 56),Z548,Z548⟩,⟨Z1923,(R (R (R Z7639 u24 24) u44 44) u108 108),Z1923,Z1923⟩,(R u121 Z3060 121),Z4874⟩,⟨⟨(R Z809 u96 96),(R Z6839 u28 28),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z2189,(R (R (R Z7828 u44 44) u52 52) u108 108),Z2189,Z2189⟩,Z3522,(R Z5037 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5541 u38 38) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1328 90),(R (R Z7126 u24 24) u52 52),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2602,(R (R Z4068 u78 78) u93 93)⟩,⟨⟨(R u71 Z365 71),(R Z5707 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1704 65),Z7458,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2865,(R (R Z4737 u78 78) u93 93)⟩,⟨⟨(R Z596 u108 108),(R Z5836 u56 56),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u71 Z2010 71),(R Z7699 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3233 u61 61) u64 64),(R Z4895 u56 56)⟩,⟨⟨(R u90 Z910 90),(R (R (R Z6879 u44 44) u52 52) u108 108),(R u90 Z910 90),(R u90 Z910 90)⟩,Z2241,Z3620,(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5570 u93 93),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1378,(R (R Z7198 u44 44) u108 108),Z1378,Z1378⟩,Z2646,(R Z4356 u53 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z5741 u38 38) u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1768,(R (R Z7520 u24 24) u52 52),Z1768,Z1768⟩,(R (R Z2930 u118 118) u128 128),Z4808⟩,⟨⟨Z663,Z5868,Z663,Z663⟩,⟨Z2072,(R (R Z7739 u28 28) u52 52),Z2072,Z2072⟩,Z3337,(R Z4964 u78 78)⟩,⟨⟨(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R Z6928 u44 44) u108 108),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z995 20) u24 24) u28 28) u52 52)⟩,Z2402,Z3756,(R Z5453 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5661 u38 38) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1445 u84 84) u96 96),Z7295,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,Z2665,(R Z4486 u100 100)⟩,⟨⟨Z503,(R Z5770 u53 53),Z503,Z503⟩,⟨Z1831,(R (R (R Z7584 u24 24) u44 44) u108 108),Z1831,Z1831⟩,(R u57 Z3022 57),(R Z4840 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z6754 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u121 Z2123 121),(R Z7774 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3427,(R (R (R Z4996 u50 50) u78 78) u100 100)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7005 u44 44) u108 108),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2444,Z3863,Z5486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5523 u93 93) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1251 57),(R Z7072 u28 28),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2538 121),Z4022⟩,⟨⟨(R u71 Z331 71),(R (R Z5693 u50 50) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R Z7419 u44 44) u108 108),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1632 u24 24) u28 28) u30 30) 32) u64 64)⟩,Z2843,(R Z4698 u56 56)⟩,⟨⟨Z573,(R Z5817 u50 50),Z573,Z573⟩,⟨Z1963,(R (R Z7650 u28 28) u52 52),Z1963,Z1963⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4881⟩,⟨⟨(R u65 Z843 65),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z2214 u44 44),(R (R Z7845 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3575,(R Z5041 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5550 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1358,(R (R Z7135 u28 28) u52 52),Z1358,Z1358⟩,(R (R Z2611 u118 118) u122 122),(R Z4092 u78 78)⟩,⟨⟨(R u71 Z369 71),(R (R Z5714 u38 38) u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1746,Z7471,Z1746,Z1746⟩,Z2872,(R Z4743 u78 78)⟩,⟨⟨Z609,Z5845,Z609,Z609⟩,⟨(R u71 Z2018 71),(R (R (R Z7714 u24 24) u44 44) u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3256,(R Z4901 u56 56)⟩,⟨⟨Z928,Z6889,Z928,Z928⟩,(R (R Z2318 u46 46) u61 61),Z3707,(R (R Z5425 u50 50) u93 93)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5575 u50 50) u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1386,(R Z7227 u24 24),Z1386,Z1386⟩,Z2651,Z4368⟩,⟨⟨Z436,(R (R Z5748 u38 38) u53 53),Z436,Z436⟩,⟨Z1788,(R (R Z7529 u28 28) u52 52),Z1788,Z1788⟩,(R u57 Z2947 57),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5872 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2079 u100 100),(R (R Z7746 u28 28) u52 52),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3372,(R (R Z4969 u78 78) u93 93)⟩,⟨⟨Z1062,(R Z6936 u28 28),Z1062,Z1062⟩,Z2428,Z3763,(R Z5463 u38 38)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z5672 u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z7302,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2703,(R Z4506 u100 100)⟩,⟨⟨Z522,(R (R Z5776 u50 50) u56 56),Z522,Z522⟩,⟨Z1898,(R (R (R Z7593 u28 28) u44 44) u108 108),Z1898,Z1898⟩,(R u57 Z3032 57),(R (R Z4845 u53 53) u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z6783 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2131,(R (R Z7787 u44 44) u108 108),Z2131,Z2131⟩,Z3443,(R (R (R Z5006 u38 38) u50 50) u78 78)⟩,⟨⟨(R u71 Z1163 71),(R (R (R Z7032 u44 44) u52 52) u108 108),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2450,Z3875,(R Z5491 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5497 u50 50),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1172 71),Z7054,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3885⟩,⟨⟨(R u71 Z319 71),(R (R Z5677 u56 56) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1566,(R (R Z7360 u28 28) u52 52),Z1566,Z1566⟩,(R (R Z2717 u84 84) u100 100),Z4571⟩,⟨⟨Z540,(R Z5786 u56 56),Z540,Z540⟩,⟨Z1909,(R Z7616 u52 52),Z1909,Z1909⟩,(R u121 Z3047 121),(R Z4857 u38 38)⟩,⟨⟨(R u32 Z774 32),(R (R Z6814 u44 44) u108 108),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z7801 u52 52),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3452,(R Z5020 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5529 u56 56) u93 93) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1277 121),(R Z7084 u24 24),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2548 121),(R Z4038 u56 56)⟩,⟨⟨(R u7 Z336 7),(R (R Z5699 u56 56) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1692 65),(R Z7444 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2855,(R Z4716 u53 53)⟩,⟨⟨Z580,(R Z5826 u50 50),Z580,Z580⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7688 u24 24) u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R (R Z3119 u122 122) u128 128),(R Z4886 u56 56)⟩,⟨⟨(R u65 Z853 65),(R (R Z6859 u44 44) u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2233,Z3596,(R Z5050 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5560 u50 50) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1366 u28 28),(R (R Z7167 u44 44) u108 108),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R Z2637 u52 52),(R Z4316 u93 93)⟩,⟨⟨(R u1 Z396 1),(R Z5730 u38 38),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1759 u100 100),(R (R Z7483 u44 44) u108 108),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2910,(R (R Z4748 u56 56) u78 78)⟩,⟨⟨(R Z647 u78 78),(R Z5855 u50 50),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z2030,(R (R (R (R Z7728 u24 24) u44 44) u52 52) u108 108),Z2030,Z2030⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4955 u38 38) u78 78)⟩,⟨⟨(R Z964 u84 84),Z6901,(R Z964 u84 84),(R Z964 u84 84)⟩,Z2336,Z3716,(R (R Z5443 u38 38) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5582 u53 53) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1391,(R (R Z7261 u44 44) u108 108),Z1391,Z1391⟩,Z2658,(R Z4403 u93 93)⟩,⟨⟨Z470,Z5754,Z470,Z470⟩,⟨(R Z1814 u100 100),(R (R Z7561 u44 44) u108 108),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2962 121),(R Z4819 u93 93)⟩,⟨⟨(R u7 Z723 7),Z6732,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u57 Z2089 57),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384,(R (R Z4974 u78 78) u93 93)⟩,⟨⟨(R u22 Z1082 22),(R Z6983 u24 24),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2433,Z3830,(R Z5477 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5503 u53 53) u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z7059,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,Z2489,Z3990⟩,⟨⟨(R u71 Z324 71),(R (R Z5681 u50 50) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R (R Z7393 u44 44) u52 52) u108 108),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,Z2761,Z4631⟩,⟨⟨Z545,(R Z5805 u50 50),Z545,Z545⟩,⟨Z1920,(R Z7632 u52 52),Z1920,Z1920⟩,(R u121 Z3057 121),Z4868⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z6830 u24 24),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z7823 u44 44) u108 108),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,Z3510,(R (R Z5030 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5536 u38 38) u50 50) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R Z7118 u24 24) u28 28),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,Z2589,(R Z4063 u78 78)⟩,⟨⟨(R u71 Z362 71),(R (R Z5704 u53 53) u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1700 65),Z7454,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2860,Z4731⟩,⟨⟨Z593,(R (R Z5832 u53 53) u56 56),Z593,Z593⟩,⟨(R u7 Z1996 7),(R (R (R (R Z7693 u24 24) u28 28) u44 44) u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3211,(R (R Z4891 u50 50) u56 56)⟩,⟨⟨Z864,(R (R Z6874 u44 44) u108 108),Z864,Z864⟩,(R Z2238 u108 108),Z3616,(R Z5056 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5567 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1375,Z7185,Z1375,Z1375⟩,Z2643,Z4343⟩,⟨⟨(R u65 Z421 65),(R Z5736 u38 38),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1763,(R Z7513 u24 24),Z1763,Z1763⟩,(R (R Z2925 u118 118) u128 128),(R Z4801 u100 100)⟩,⟨⟨Z653,(R Z5862 u50 50),Z653,Z653⟩,⟨Z2064,(R Z7736 u28 28),Z2064,Z2064⟩,Z3323,(R Z4961 u78 78)⟩,⟨⟨Z969,(R Z6922 u28 28),Z969,Z969⟩,(R (R Z2346 u110 110) u125 125),Z3737,(R (R Z5448 u50 50) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5586 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u90 Z1424 90),(R (R (R Z7288 u44 44) u52 52) u108 108),(R u90 Z1424 90),(R u90 Z1424 90)⟩,Z2662,(R Z4416 u93 93)⟩,⟨⟨(R u90 Z486 90),Z5766,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1819,(R (R Z7574 u44 44) u108 108),Z1819,Z1819⟩,(R u57 Z3019 57),(R (R Z4823 u56 56) u93 93)⟩,⟨⟨(R u71 Z739 71),Z6739,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u121 Z2117 121),(R (R Z7766 u28 28) u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422,(R (R Z4978 u78 78) u93 93)⟩,⟨⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R Z6996 u28 28),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,Z2439,Z3860,(R Z5482 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5507 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z7069,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,(R (R Z2505 u108 108) u128 128),(R Z4002 u100 100)⟩,⟨⟨(R u71 Z328 71),(R (R Z5689 u53 53) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1605 u93 93),(R Z7412 u24 24),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R Z2770 u118 118) u125 125),(R Z4687 u50 50)⟩,⟨⟨Z551,(R Z5812 u53 53),Z551,Z551⟩,⟨Z1951,(R (R Z7641 u24 24) u52 52),Z1951,Z1951⟩,Z3069,Z4875⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z6840 u28 28),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z2207,(R (R (R Z7838 u44 44) u52 52) u108 108),Z2207,Z2207⟩,Z3528,(R (R Z5038 u53 53) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5544 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z7128 u28 28),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4074 u78 78) u100 100)⟩,⟨⟨(R u71 Z366 71),(R Z5710 u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1712,(R Z7459 u52 52),Z1712,Z1712⟩,Z2866,(R (R Z4739 u78 78) u100 100)⟩,⟨⟨(R Z597 u108 108),Z5837,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u71 Z2012 71),(R (R (R Z7701 u24 24) u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3234 u61 61) u64 64),Z4896⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z6883 u52 52),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,Z2295,Z3645,(R Z5422 u93 93)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5571 u93 93),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1379,(R (R Z7211 u44 44) u108 108),Z1379,Z1379⟩,Z2647,(R Z4358 u56 56)⟩,⟨⟨(R u65 Z428 65),(R (R Z5742 u38 38) u50 50),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1770,(R Z7522 u28 28),Z1770,Z1770⟩,(R u57 Z2941 57),(R Z4809 u53 53)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5869 u53 53) u56 56),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z2076,(R Z7741 u28 28),Z2076,Z2076⟩,Z3339,(R Z4965 u78 78)⟩,⟨⟨(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),Z6932,(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z996 20) u24 24) u28 28) u52 52)⟩,Z2404,Z3758,(R Z5457 u38 38)⟩⟩,⟨⟨⟨Z247,(R (R Z5662 u38 38) u100 100),Z247,Z247⟩,⟨Z1461,(R Z7297 u28 28),Z1461,Z1461⟩,Z2693,(R Z4494 u100 100)⟩,⟨⟨Z514,(R Z5771 u56 56),Z514,Z514⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z7586 u24 24) u52 52),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z3029 57),(R Z4841 u100 100)⟩,⟨⟨(R u71 Z746 71),(R (R Z6760 u44 44) u108 108),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u121 Z2125 121),(R (R Z7778 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3428,(R (R (R Z4998 u53 53) u78 78) u100 100)⟩,⟨⟨(R u7 Z1149 7),Z7006,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2446,Z3864,Z5487⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5525 u93 93) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z7073,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u121 Z2541 121),Z4024⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5694 u50 50) u53 53) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u1 Z1663 1),(R Z7421 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2849 u53 53) u56 56),(R Z4699 u56 56)⟩,⟨⟨Z574,Z5821,Z574,Z574⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7656 u44 44) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4882⟩,⟨⟨(R u65 Z845 65),(R (R Z6846 u28 28) u52 52),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2226,(R (R (R Z7849 u44 44) u52 52) u108 108),Z2226,Z2226⟩,Z3579,(R (R (R Z5044 u50 50) u56 56) u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5552 u93 93),Z87,Z87⟩,⟨(R Z1362 u28 28),(R (R Z7141 u44 44) u108 108),(R Z1362 u28 28),(R Z1362 u28 28)⟩,(R (R Z2612 u118 118) u122 122),(R Z4103 u78 78)⟩,⟨⟨(R u71 Z370 71),(R (R Z5719 u38 38) u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1755,Z7473,Z1755,Z1755⟩,Z2873,(R Z4744 u78 78)⟩,⟨⟨Z620,Z5846,Z620,Z620⟩,⟨(R u71 Z2019 71),(R (R Z7716 u24 24) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3257,(R Z4902 u56 56)⟩,⟨⟨Z943,(R Z6891 u28 28),Z943,Z943⟩,(R (R Z2319 u46 46) u61 61),Z3708,(R Z5426 u93 93)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5576 u50 50) u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1387,(R (R (R Z7244 u24 24) u44 44) u108 108),Z1387,Z1387⟩,Z2652,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z440,(R (R Z5749 u38 38) u53 53),Z440,Z440⟩,⟨Z1802,(R (R Z7535 u44 44) u108 108),Z1802,Z1802⟩,(R u121 Z2955 121),(R (R Z4815 u38 38) u93 93)⟩,⟨⟨(R u7 Z716 7),Z6713,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z2081 u100 100),(R Z7749 u28 28),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3373,(R (R Z4970 u78 78) u93 93)⟩,⟨⟨(R (R Z1070 u86 86) u93 93),Z6937,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,Z2429,Z3787,Z5466⟩⟩,⟨⟨⟨(R (R Z297 u78 78) u86 86),(R Z5673 u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1553,(R (R Z7303 u44 44) u108 108),Z1553,Z1553⟩,(R Z2713 u100 100),(R Z4510 u100 100)⟩,⟨⟨Z525,(R Z5777 u50 50),Z525,Z525⟩,⟨Z1899,(R (R Z7595 u28 28) u52 52),Z1899,Z1899⟩,(R u57 Z3033 57),(R (R Z4846 u56 56) u100 100)⟩,⟨⟨Z754,(R (R Z6789 u44 44) u108 108),Z754,Z754⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z7788,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3445,(R (R (R Z5008 u38 38) u53 53) u78 78)⟩,⟨⟨(R u71 Z1165 71),Z7037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2451,Z3880,Z5492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5498 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1174 71),Z7055,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3886⟩,⟨⟨(R u71 Z320 71),(R Z5678 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1597,Z7367,Z1597,Z1597⟩,(R (R Z2718 u84 84) u100 100),Z4594⟩,⟨⟨Z541,Z5794,Z541,Z541⟩,⟨Z1911,(R (R Z7623 u44 44) u108 108),Z1911,Z1911⟩,(R u121 Z3048 121),(R Z4864 u53 53)⟩,⟨⟨(R u32 Z777 32),(R Z6816 u52 52),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z2171,(R (R Z7808 u44 44) u108 108),Z2171,Z2171⟩,Z3454,(R Z5022 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5530 u93 93) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z7086,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,(R u121 Z2550 121),(R Z4039 u56 56)⟩,⟨⟨(R u7 Z338 7),(R Z5701 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1694 65),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2856,(R Z4719 u53 53)⟩,⟨⟨Z583,(R Z5827 u50 50),Z583,Z583⟩,⟨(R u7 Z1986 7),(R (R Z7689 u24 24) u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),Z4887⟩,⟨⟨(R u65 Z854 65),(R Z6861 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2234,Z3613,(R (R (R Z5051 u53 53) u56 56) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5562 u53 53) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1372,(R (R (R Z7168 u44 44) u52 52) u108 108),Z1372,Z1372⟩,(R Z2638 u52 52),(R Z4322 u100 100)⟩,⟨⟨(R u1 Z398 1),(R Z5731 u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1760 u100 100),(R (R (R Z7484 u44 44) u52 52) u108 108),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2911,(R Z4749 u78 78)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z5857 u50 50) u53 53) u56 56),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z2048,(R (R (R Z7729 u24 24) u44 44) u108 108),Z2048,Z2048⟩,(R Z3263 u125 125),(R Z4958 u78 78)⟩,⟨⟨(R Z966 u84 84),Z6918,(R Z966 u84 84),(R Z966 u84 84)⟩,(R (R Z2342 u110 110) u125 125),Z3722,(R Z5445 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5583 u53 53) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1392,Z7262,Z1392,Z1392⟩,Z2659,(R (R Z4407 u53 53) u93 93)⟩,⟨⟨(R u90 Z476 90),(R Z5758 u56 56),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1815 u100 100),(R (R (R Z7562 u44 44) u52 52) u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2963 121),(R (R Z4820 u50 50) u93 93)⟩,⟨⟨(R u7 Z725 7),Z6733,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u57 Z2095 57),(R (R Z7761 u28 28) u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385,(R (R (R Z4975 u53 53) u78 78) u93 93)⟩,⟨⟨(R u54 (R u22 Z1083 22) 54),(R (R (R Z6988 u24 24) u44 44) u108 108),(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,Z2434,Z3854,Z5479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5504 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z7061,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,(R (R (R Z2501 u108 108) u110 110) u128 128),Z3991⟩,⟨⟨(R u71 Z325 71),(R Z5682 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z7400 u24 24),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,(R (R Z2766 u118 118) u125 125),Z4644⟩,⟨⟨Z546,Z5809,Z546,Z546⟩,⟨Z1921,(R (R Z7633 u24 24) u28 28),Z1921,Z1921⟩,(R u121 Z3058 121),Z4869⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R (R Z6835 u24 24) u44 44) u108 108),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7825 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3512,(R Z5034 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5538 u38 38) u53 53) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R Z7121 u24 24),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,Z2590,(R Z4064 u78 78)⟩,⟨⟨(R u71 Z363 71),(R (R Z5705 u56 56) u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1701 65),Z7456,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2862,Z4732⟩,⟨⟨(R Z594 u108 108),(R Z5833 u53 53),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u7 Z1997 7),(R (R (R Z7695 u24 24) u28 28) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231,(R Z4892 u50 50)⟩,⟨⟨(R u22 (R u20 Z876 20) 22),(R Z6876 u52 52),(R u22 (R u20 Z876 20) 22),(R u22 (R u20 Z876 20) 22)⟩,(R Z2239 u108 108),Z3618,(R (R Z5419 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5568 u53 53) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1376,(R Z7191 u24 24),Z1376,Z1376⟩,Z2644,(R Z4348 u50 50)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5739 u38 38) u50 50) u53 53),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1764 u100 100),(R Z7515 u24 24),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R (R Z2926 u118 118) u128 128),(R Z4802 u38 38)⟩,⟨⟨Z654,(R Z5864 u53 53),Z654,Z654⟩,⟨Z2070,(R (R (R Z7737 u28 28) u44 44) u108 108),Z2070,Z2070⟩,Z3326,(R (R Z4962 u53 53) u78 78)⟩,⟨⟨(R u20 Z973 20),Z6923,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2347 u125 125),Z3739,(R (R Z5451 u56 56) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5657 u38 38) u50 50) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1430,Z7293,Z1430,Z1430⟩,Z2663,(R Z4420 u93 93)⟩,⟨⟨(R Z488 u78 78),Z5767,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1822,(R (R Z7578 u24 24) u28 28),Z1822,Z1822⟩,(R u57 Z3020 57),(R Z4824 u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R Z6744 u44 44) u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u121 Z2119 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424,(R (R Z4994 u78 78) u100 100)⟩,⟨⟨(R u7 Z1141 7),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2441,Z3861,(R Z5484 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5508,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1248 57),Z7070,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z4008 u38 38)⟩,⟨⟨(R u71 Z329 71),(R Z5691 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R Z7413 u28 28),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1628 u24 24) u28 28) u30 30) 32) u64 64)⟩,(R Z2771 u125 125),(R Z4691 u50 50)⟩,⟨⟨Z557,(R Z5814 u56 56),Z557,Z557⟩,⟨Z1954,(R Z7643 u28 28),Z1954,Z1954⟩,Z3071,Z4876⟩,⟨⟨(R u1 Z823 1),(R Z6841 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2210 u44 44),(R (R Z7843 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3572,(R (R Z5039 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5547 u53 53) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z7132 u28 28),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,(R (R Z2608 u118 118) u122 122),(R (R Z4076 u78 78) u100 100)⟩,⟨⟨(R u71 Z367 71),(R (R Z5711 u38 38) u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1743,(R (R Z7464 u44 44) u108 108),Z1743,Z1743⟩,Z2868,(R (R Z4740 u38 38) u78 78)⟩,⟨⟨(R Z598 u108 108),(R (R Z5840 u50 50) u56 56),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u71 Z2013 71),(R Z7702 u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3235 u61 61) u64 64),Z4897⟩,⟨⟨Z917,Z6887,Z917,Z917⟩,Z2310,Z3656,(R Z5423 u93 93)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5573 u50 50) u53 53) u93 93),Z163,Z163⟩,⟨Z1381,(R Z7217 u28 28),Z1381,Z1381⟩,Z2648,Z4364⟩,⟨⟨(R u65 Z430 65),(R Z5745 u38 38),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1771,(R Z7526 u28 28),Z1771,Z1771⟩,(R u57 Z2945 57),(R Z4810 u56 56)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5870 u53 53) u56 56),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z2077 u100 100),(R Z7743 u28 28),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3341,(R (R (R Z4967 u78 78) u93 93) u100 100)⟩,⟨⟨Z1023,Z6933,Z1023,Z1023⟩,Z2407,Z3760,(R (R Z5460 u38 38) u53 53)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5666 u50 50) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1469 u30 30) u61 61),Z7298,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2694,(R (R Z4500 u53 53) u100 100)⟩,⟨⟨Z515,Z5772,Z515,Z515⟩,⟨Z1871,(R Z7588 u28 28),Z1871,Z1871⟩,(R u57 Z3030 57),(R Z4842 u100 100)⟩,⟨⟨(R u71 Z748 71),Z6764,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u121 Z2126 121),Z7779,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3434,(R (R Z5000 u78 78) u100 100)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7018 u44 44) u108 108),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2448,Z3866,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5526 u50 50) u93 93) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7075,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u121 Z2542 121),(R Z4027 u50 50)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5695 u50 50) u56 56) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u1 Z1666 1),(R (R Z7430 u44 44) u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2852,Z4703⟩,⟨⟨Z575,(R Z5823 u50 50),Z575,Z575⟩,⟨(R Z1973 u118 118),(R (R Z7682 u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4883 u50 50)⟩,⟨⟨(R u65 Z847 65),(R (R Z6852 u44 44) u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2228,(R (R (R Z7851 u44 44) u52 52) u108 108),Z2228,Z2228⟩,Z3589,(R (R Z5045 u50 50) u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z5555 u53 53) u93 93),Z88,Z88⟩,⟨(R Z1363 u28 28),Z7142,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2613,(R (R Z4108 u53 53) u78 78)⟩,⟨⟨Z386,(R Z5723 u38 38),Z386,Z386⟩,⟨Z1756,(R (R Z7479 u44 44) u108 108),Z1756,Z1756⟩,Z2874,(R (R Z4745 u50 50) u78 78)⟩,⟨⟨Z621,(R Z5848 u53 53),Z621,Z621⟩,⟨(R u71 Z2021 71),(R (R (R Z7723 u24 24) u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3258 u125 125) u128 128),Z4903⟩,⟨⟨Z954,Z6892,Z954,Z954⟩,(R (R Z2320 u46 46) u61 61),Z3710,(R (R Z5427 u53 53) u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z5579 u93 93),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1388,(R Z7248 u28 28),Z1388,Z1388⟩,Z2655,(R (R Z4376 u93 93) u100 100)⟩,⟨⟨Z453,(R (R Z5750 u38 38) u56 56),Z453,Z453⟩,⟨Z1805,Z7536,Z1805,Z1805⟩,(R u121 Z2956 121),(R Z4816 u93 93)⟩,⟨⟨(R u7 Z719 7),Z6715,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z2082 u100 100),(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3375,(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R Z1072 u86 86),Z6939,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2430,Z3789,Z5471⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z5674 u50 50) u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u32 Z1554 32),(R (R Z7343 u24 24) u28 28),(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2714 u84 84),(R (R Z4532 u38 38) u50 50)⟩,⟨⟨Z529,Z5781,Z529,Z529⟩,⟨Z1902,(R (R Z7601 u44 44) u108 108),Z1902,Z1902⟩,(R u57 Z3034 57),(R Z4847 u100 100)⟩,⟨⟨Z758,(R Z6791 u52 52),Z758,Z758⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z7791 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3446,(R (R Z5010 u38 38) u78 78)⟩,⟨⟨(R u71 Z1167 71),(R Z7042 u24 24),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2452,Z3881,Z5493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5500 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1175 71),Z7056,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2479 u44 44) u64 64),(R Z3974 u78 78)⟩,⟨⟨(R u71 Z321 71),(R Z5679 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1598,(R Z7368 u52 52),Z1598,Z1598⟩,Z2757,Z4614⟩,⟨⟨Z543,Z5795,Z543,Z543⟩,⟨Z1914,(R (R Z7627 u44 44) u108 108),Z1914,Z1914⟩,(R u121 Z3055 121),Z4866⟩,⟨⟨Z791,(R (R Z6825 u44 44) u108 108),Z791,Z791⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z7810 u52 52),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,Z3456,(R (R Z5023 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5531 u93 93) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1316 90),Z7098,(R u90 Z1316 90),(R u90 Z1316 90)⟩,(R u121 Z2551 121),Z4042⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5702 u53 53) u56 56) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1695 65),(R Z7450 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2858,(R Z4723 u56 56)⟩,⟨⟨Z586,Z5830,Z586,Z586⟩,⟨(R u7 Z1987 7),(R (R Z7690 u24 24) u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3121 u108 108) u122 122),Z4888⟩,⟨⟨(R u65 Z856 65),(R (R Z6865 u44 44) u108 108),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2236 u108 108),Z3614,(R (R Z5052 u53 53) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5563 u56 56) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1373,Z7173,Z1373,Z1373⟩,Z2640,Z4340⟩,⟨⟨(R u65 Z415 65),(R (R Z5732 u38 38) u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1761 u100 100),(R (R Z7497 u44 44) u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2914,(R Z4750 u78 78)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z5858 u50 50) u53 53),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z2058,(R (R Z7732 u24 24) u52 52),Z2058,Z2058⟩,Z3319,(R Z4959 u78 78)⟩,⟨⟨(R Z967 u84 84),Z6919,(R Z967 u84 84),(R Z967 u84 84)⟩,(R (R Z2344 u110 110) u125 125),Z3733,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5584 u56 56) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1393,(R (R Z7274 u44 44) u108 108),Z1393,Z1393⟩,Z2660,(R (R Z4411 u56 56) u93 93)⟩,⟨⟨(R u90 Z480 90),Z5761,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R Z1816 u100 100),(R (R Z7563 u44 44) u108 108),(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4821 u93 93)⟩,⟨⟨(R u71 Z733 71),(R Z6737 u24 24),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u121 Z2112 121),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3386,(R (R (R Z4976 u56 56) u78 78) u93 93)⟩,⟨⟨(R u54 (R u22 Z1086 22) 54),(R (R Z6990 u24 24) u52 52),(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,Z2435,Z3858,Z5480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5505 u53 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z7064 u44 44) u108 108),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,(R (R (R Z2503 u108 108) u110 110) u128 128),Z3992⟩,⟨⟨(R u71 Z326 71),(R Z5686 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z7407 u44 44) u108 108),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,(R (R Z2767 u118 118) u125 125),Z4667⟩,⟨⟨Z547,Z5810,Z547,Z547⟩,⟨Z1922,(R Z7634 u24 24),Z1922,Z1922⟩,(R u121 Z3059 121),(R Z4870 u50 50)⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z6837 u24 24) u52 52),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R Z7827 u44 44) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3515,(R (R Z5036 u50 50) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5540 u38 38) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z7124 u24 24) u44 44) u108 108),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,Z2596,(R (R Z4067 u78 78) u93 93)⟩,⟨⟨(R u71 Z364 71),(R (R Z5706 u56 56) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1703 65),(R (R Z7457 u44 44) u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2864,(R Z4736 u78 78)⟩,⟨⟨(R Z595 u108 108),(R Z5835 u56 56),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u71 Z2007 71),(R (R Z7696 u24 24) u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3232 u61 61) u64 64),(R Z4893 u50 50)⟩,⟨⟨(R u90 Z899 90),(R (R Z6878 u44 44) u108 108),(R u90 Z899 90),(R u90 Z899 90)⟩,(R Z2240 u108 108),Z3619,(R (R Z5420 u38 38) u93 93)⟩⟩,⟨⟨⟨Z141,(R (R Z5569 u56 56) u93 93),Z141,Z141⟩,⟨Z1377,(R Z7192 u28 28),Z1377,Z1377⟩,Z2645,Z4351⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5740 u38 38) u50 50) u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1767,(R (R (R Z7518 u24 24) u44 44) u108 108),Z1767,Z1767⟩,(R (R Z2928 u118 118) u128 128),(R Z4807 u50 50)⟩,⟨⟨Z657,(R Z5866 u56 56),Z657,Z657⟩,⟨Z2071,(R Z7738 u28 28),Z2071,Z2071⟩,Z3333,(R (R Z4963 u56 56) u78 78)⟩,⟨⟨(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),Z6925,(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z992 20) u24 24) u28 28) u52 52)⟩,Z2401,Z3741,(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5659 u38 38) u53 53) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 Z1436 90),Z7294,(R u90 Z1436 90),(R u90 Z1436 90)⟩,Z2664,(R Z4478 u100 100)⟩,⟨⟨Z493,(R Z5768 u50 50),Z493,Z493⟩,⟨Z1825,(R Z7581 u24 24),Z1825,Z1825⟩,(R u57 Z3021 57),(R Z4825 u93 93)⟩,⟨⟨(R u71 Z742 71),(R Z6753 u24 24),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u121 Z2121 121),(R (R Z7772 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3425,(R (R Z4995 u78 78) u100 100)⟩,⟨⟨(R u7 Z1143 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2443,Z3862,(R Z5485 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5521 u38 38) u93 93) u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1250 57),(R Z7071 u24 24),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2535 121),Z4014⟩,⟨⟨(R u71 Z330 71),(R Z5692 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z7414,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64)⟩,Z2825,(R Z4695 u53 53)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z5816,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1957,(R (R (R Z7648 u28 28) u44 44) u108 108),Z1957,Z1957⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z4877 u50 50)⟩,⟨⟨(R u65 Z840 65),(R Z6843 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2213 u44 44),(R (R (R Z7844 u44 44) u52 52) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3574,(R Z5040 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5549 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1341,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1341,Z1341⟩,(R Z2610 u122 122),(R Z4086 u78 78)⟩,⟨⟨(R u71 Z368 71),(R (R Z5713 u38 38) u53 53),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1744,(R (R Z7470 u44 44) u108 108),Z1744,Z1744⟩,Z2869,(R Z4742 u78 78)⟩,⟨⟨Z599,(R Z5841 u50 50),Z599,Z599⟩,⟨(R u71 Z2016 71),(R (R (R Z7708 u24 24) u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3254,(R Z4899 u53 53)⟩,⟨⟨(R u20 Z926 20),Z6888,(R u20 Z926 20),(R u20 Z926 20)⟩,(R (R Z2316 u46 46) u61 61),Z3670,(R Z5424 u93 93)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5574 u50 50) u56 56) u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1384,(R (R Z7223 u44 44) u108 108),Z1384,Z1384⟩,Z2649,Z4367⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5747 u38 38) u53 53) u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1773,(R (R (R Z7527 u28 28) u44 44) u108 108),Z1773,Z1773⟩,(R u57 Z2946 57),Z4812⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5871 u53 53),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z2078 u100 100),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3352,(R (R (R Z4968 u38 38) u78 78) u93 93)⟩,⟨⟨(R Z1049 u53 53),Z6934,(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2413,Z3762,(R Z5462 u38 38)⟩⟩,⟨⟨⟨(R (R Z294 u78 78) u86 86),(R Z5670 u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1470 u30 30) u61 61),Z7300,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2697,(R (R Z4502 u56 56) u100 100)⟩,⟨⟨Z519,Z5773,Z519,Z519⟩,⟨(R Z1893 u38 38),(R Z7592 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z3031 57),(R (R Z4843 u50 50) u100 100)⟩,⟨⟨(R u71 Z749 71),(R Z6782 u24 24),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u121 Z2128 121),(R Z7780 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3439,(R (R Z5001 u78 78) u100 100)⟩,⟨⟨(R u71 Z1161 71),(R (R Z7031 u44 44) u108 108),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2449,Z3868,(R Z5490 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5527 u93 93) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z7077,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R u121 Z2544 121),(R Z4028 u50 50)⟩,⟨⟨Z334,(R (R Z5696 u50 50) u100 100),Z334,Z334⟩,⟨(R u1 Z1672 1),(R (R (R Z7440 u24 24) u44 44) u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2853,Z4707⟩,⟨⟨Z577,(R (R Z5824 u50 50) u53 53),Z577,Z577⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R (R Z7683 u44 44) u52 52) u108 108),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3106,Z4884⟩,⟨⟨(R u65 Z849 65),Z6853,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2230,Z3591,(R (R Z5048 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5557 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z7154 u44 44) u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2632,(R Z4115 u78 78)⟩,⟨⟨(R u1 Z389 1),(R (R Z5726 u38 38) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1757,Z7480,Z1757,Z1757⟩,Z2876,(R Z4746 u78 78)⟩,⟨⟨Z638,(R Z5850 u56 56),Z638,Z638⟩,⟨(R u71 Z2022 71),(R (R Z7725 u24 24) u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z4952 u78 78) u93 93)⟩,⟨⟨Z958,Z6894,Z958,Z958⟩,Z2332,Z3713,(R (R Z5428 u56 56) u93 93)⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z5580 u93 93),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1389,(R (R (R Z7253 u28 28) u44 44) u108 108),Z1389,Z1389⟩,Z2656,(R Z4396 u93 93)⟩,⟨⟨(R Z461 u26 26),(R Z5752 u38 38),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1808,(R (R Z7548 u44 44) u108 108),Z1808,Z1808⟩,(R u121 Z2957 121),(R Z4817 u93 93)⟩,⟨⟨(R u7 Z720 7),Z6716,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2083,(R (R Z7752 u28 28) u52 52),Z2083,Z2083⟩,Z3376,(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R (R Z1073 u86 86) u93 93),(R (R Z6942 u44 44) u108 108),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,Z2431,Z3823,Z5472⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5675 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u32 Z1557 32),(R Z7344 u24 24),(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R (R Z2715 u84 84) u100 100),(R Z4535 u38 38)⟩,⟨⟨Z535,(R (R Z5783 u53 53) u56 56),Z535,Z535⟩,⟨Z1903,(R Z7603 u52 52),Z1903,Z1903⟩,(R u121 Z3045 121),(R Z4848 u100 100)⟩,⟨⟨(R u32 Z770 32),(R (R Z6802 u44 44) u108 108),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R (R Z7792 u44 44) u52 52) u108 108),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3449,(R (R Z5011 u38 38) u78 78)⟩,⟨⟨(R u71 Z1169 71),(R Z7043 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2453,Z3882,(R Z5494 u50 50)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23859 ok23859)
