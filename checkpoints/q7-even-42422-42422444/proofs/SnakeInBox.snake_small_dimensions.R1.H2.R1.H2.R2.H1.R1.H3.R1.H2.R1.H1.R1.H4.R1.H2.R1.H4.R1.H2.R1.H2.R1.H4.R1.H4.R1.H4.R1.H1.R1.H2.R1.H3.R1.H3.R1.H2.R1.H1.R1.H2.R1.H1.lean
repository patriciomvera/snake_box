import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 7822194198753371848744) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 7969741112153366380552) (lf 15369674949) (lf 15369674949)) (node (lf 7047258181) (lf 972868785957175334) (lf 7047258181) (lf 7047258181))) (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (node (lf 92919941079177) (lf 9150539918246993887276) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465227) (lf 7453367388276404027404) (lf 5436465227) (lf 5436465227)) (node (lf 13503584176538181550126) (lf 130849266532432) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801187861) (lf 819740897712504856) (lf 46732801187861) (lf 46732801187861)) (node (lf 7583703081) (lf 9371972910223507357750) (lf 7583703081) (lf 7583703081)) (node (lf 119311441748167) (lf 7305631311597431685142) (lf 119311441748167) (lf 119311441748167)) (lf 9372063017957162926262)) (node (node (lf 119859250954395) (lf 1117004865827602456) (lf 119859250954395) (lf 119859250954395)) (node (lf 1414162721943142426) (lf 8855464099248444571744) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853149) (lf 8191327230915257237530) (lf 14832853149) (lf 14832853149)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3490133) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 8264961092519480180776) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821735768159698950) (lf 909801898499457032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7969849220534656024624) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647185) (lf 126452897726488) (lf 647185) (lf 647185)) (node (lf 12550791339) (lf 9372062976718496792620) (lf 12550791339) (lf 12550791339)) (node (lf 1071978770998051014) (lf 675621314945531924) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 9372026984762097385646)) (node (node (lf 1237015) (lf 963862685005709336) (lf 1237015) (lf 1237015)) (node (lf 3959873587) (lf 9371909871923351961676) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 8781442895090918227990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826438225983)) (node (node (lf 103914654638229) (lf 1008926169741606936) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523341883) (lf 1103463281961631756) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 7969849211738563002400) (lf 69825364451407) (lf 69825364451407)) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 100616656707747) (lf 8486511172588747358248) (lf 100616656707747) (lf 100616656707747)) (node (lf 118760544960648) (lf 7969660049559096819724) (lf 118760544960648) (lf 118760544960648)) (node (lf 66527500754985) (lf 8781650074967428808752) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731789) (lf 1116991672695062580) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511117) (lf 7896161325630509187124) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698586323) (lf 7453223277486374420500) (lf 14698586323) (lf 14698586323)) (lf 1666396739890462770)) (node (node (lf 48929945346069) (lf 1035922479140667416) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 8855446078252865290324) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509781) (lf 8191327228716233981974) (lf 123709622509781) (lf 123709622509781)) (lf 17249067249)) (node (node (lf 2080595991) (lf 1144046255204073496) (lf 2080595991) (lf 2080595991)) (node (lf 401441) (lf 5903588682303826657288) (lf 401441) (lf 401441)) (node (lf 1144036915530088654) (lf 972865487422292000) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3473779) (lf 1630343) (lf 1630343)) (node (lf 3288670247) (lf 9371765739143089799212) (lf 3288670247) (lf 3288670247)) (node (lf 981897982156300482) (lf 8191048000041778364428) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15973564586) (lf 972881980096708670) (lf 15973564586) (lf 15973564586))) (node (node (lf 1204243) (lf 1144031961552699403) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 9371954894725486215220) (lf 7449468967) (lf 7449468967)) (node (lf 121510330785941) (lf 909808493958610964) (lf 121510330785941) (lf 121510330785941)) (lf 8523800679)) (node (node (lf 5972893705) (lf 837769590141796376) (lf 5972893705) (lf 5972893705)) (node (lf 991287) (lf 9150621006130030886998) (lf 991287) (lf 991287)) (node (lf 1558295504352788506) (lf 7453250302382673575962) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227913)) (node (node (lf 15033704604) (lf 6863008536317934354460) (lf 15033704604) (lf 15033704604)) (node (lf 8338874188302428700867) (lf 675614717875765256) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1153045214564941984) (lf 7453277330577507614758) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3277113)))) (node (node (node (node (lf 548869) (lf 3293511) (lf 548869) (lf 548869)) (node (lf 88255274414891845003001860) (lf 6715425583125804515368) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 7969786148149640167432) (lf 117111747289221) (lf 117111747289221)) (node (lf 134155788370084) (lf 7453340383171314171946) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 112709673787525) (lf 92368036757528) (lf 112709673787525) (lf 112709673787525)) (node (lf 96768366002340) (lf 8412697176895033917484) (lf 96768366002340) (lf 96768366002340)) (node (lf 5302214727) (lf 7969903243938975268876) (lf 5302214727) (lf 5302214727)) (lf 16175194287)) (node (node (lf 99516339626131) (lf 1008892084880637976) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030849705) (lf 8855355991966666555450) (lf 132503030849705) (lf 132503030849705)) (node (lf 135804250415303) (lf 8191075027137100775446) (lf 135804250415303) (lf 135804250415303)) (lf 141303956299993)) (node (node (lf 18143888236565) (lf 1026937269984591896) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222637226) (lf 9371981940512506298464) (lf 104466222637226) (lf 104466222637226)) (node (lf 14832804045) (lf 7453232291282698944544) (lf 14832804045) (lf 14832804045)) (lf 3326229))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 9371765736944066543656) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430101703) (lf 5534689831825006821388) (lf 14430101703) (lf 14430101703)) (node (lf 135805189808295) (lf 7969885249331675054128) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 139647037456408) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 7896026217641687826484) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502292496) (lf 7453178241490100633620) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856913457)) (node (node (lf 84023517438318590189256710) (lf 1080956277062172696) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557072917) (lf 9150611993433217990732) (lf 3557072917) (lf 3557072917)) (node (lf 1777753) (lf 8191210135125922136086) (lf 1777753) (lf 1777753)) (lf 141304358887647)) (node (node (lf 103914386137229) (lf 1026943867054456856) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015911309487) (lf 1103492969715548186) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658223678075989245982) (lf 7453376406470775062560) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 127005875314855) (lf 9150666016837537234984) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 5682272791614206427148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642281) (lf 7453376422963449479230) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473609) (lf 1035927976698888203) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580123788) (lf 8043744285419708792884) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14430134467) (lf 7010555462912068419604) (lf 14430134467) (lf 14430134467)) (lf 2023651)) (node (node (lf 1677910025) (lf 819754091852234776) (lf 1677910025) (lf 1677910025)) (node (lf 135802505322647) (lf 9150621005030519259220) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 1071939182069088278) (lf 136904298930391) (lf 136904298930391)) (lf 17248952545)) (node (node (lf 6375596055) (lf 6715371533333206204444) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 7969624018563054534664) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 6494001601647080685604) (lf 53332689952801) (lf 53332689952801)) (lf 3326247))) (node (node (node (lf 9740061023700435124228) (lf 3375481) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 7822338316140471222316) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921869) (lf 7305631306099873546252) (lf 44535388921869) (lf 44535388921869)) (node (lf 925741) (lf 999907975236288582) (lf 925741) (lf 925741))) (node (node (lf 5570224147) (lf 1035951066443415563) (lf 5570224147) (lf 5570224147)) (node (lf 12819243183) (lf 9371972909123995729972) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406084) (lf 972858889278717972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986798647)) (node (node (lf 32437673615379) (lf 1008906378532012056) (lf 32437673615379) (lf 32437673615379)) (node (lf 8120606745) (lf 9372062999808240975958) (lf 8120606745) (lf 8120606745)) (node (lf 122610245066955) (lf 7969849208440028119066) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 2617548835) (lf 8855392004271011168284) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 6125039683181291503624) (lf 55531042086981) (lf 55531042086981)) (node (lf 6778806307) (lf 7969849215037097885734) (lf 6778806307) (lf 6778806307)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 8412526037910170271784) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 8191210127429340741640) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 909820588586516522) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552966797) (lf 98965106622488) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 8412724198492798189612) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 76972793921548) (lf 7449731143) (lf 7449731143)) (lf 140203907735759)) (node (node (lf 117108525670533) (lf 1116978477548142616) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 9371972912422530613306) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976631447) (lf 7453232285785140805654) (lf 122609976631447) (lf 122609976631447)) (lf 136905708437720)) (node (node (lf 1279039888305635348) (lf 1144030862041055256) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12685107381) (lf 9371981942711529554020) (lf 12685107381) (lf 12685107381)) (node (lf 1826911) (lf 792721500716531744) (lf 1826911) (lf 1826911)) (lf 3277079))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 9150503887250951602216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466157489704943750) (lf 6124985642184786214924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108012517094375590) (lf 8191264192615101841456) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 1080956277062172683) (lf 1433745) (lf 1433745)) (node (lf 3020251149) (lf 9150404814656219037748) (lf 3020251149) (lf 3020251149)) (node (lf 12396716473473078755344) (lf 6493974571253223391252) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 62129454063665)) (node (node (lf 118209782145171) (lf 819749693805658136) (lf 118209782145171) (lf 118209782145171)) (node (lf 134152566636692) (lf 8265105231896812109908) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526963769431) (lf 7453376400973216923670) (lf 66526963769431) (lf 66526963769431)) (lf 140204310388927)) (node (node (lf 8117414157133615939732) (lf 1144037459110920216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015844192430) (lf 1103492970789290026) (lf 105015844192430) (lf 105015844192430)) (node (lf 140202833862863) (lf 7969903254934091546656) (lf 140202833862863) (lf 140202833862863)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 7822230229749414133804) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416455883) (lf 675616915288408076) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044840) (lf 909831583702794302) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5436219409) (lf 1035930175722176523) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 9150548929844295155764) (lf 3288719403) (lf 3288719403)) (node (lf 8043744303020015894674) (lf 7453340371076686266388) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040053)) (node (node (lf 2214797333) (lf 963869282075574296) (lf 2214797333) (lf 2214797333)) (node (lf 135252682399894) (lf 8855419057754612645974) (lf 135252682399894) (lf 135252682399894)) (node (lf 16711885013) (lf 7305631313796454940698) (lf 16711885013) (lf 16711885013)) (lf 3195139)) (node (node (lf 53328528777241) (lf 6641602571436743295004) (lf 53328528777241) (lf 53328528777241)) (node (lf 13624713411) (lf 7010429355525432049672) (lf 13624713411) (lf 13624713411)) (node (lf 12986944728738332016672) (lf 7453340379872779288612) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3260715))) (node (node (node (lf 11342520453) (lf 3473785) (lf 11342520453) (lf 11342520453)) (node (lf 2751766537) (lf 8486421102795223040044) (lf 2751766537) (lf 2751766537)) (node (lf 121509793849541) (lf 720652913172807692) (lf 121509793849541) (lf 121509793849541)) (node (lf 1957999) (lf 8781650087062056714310) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 1117018060974129252) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 9372026952319524274228) (lf 16040452267) (lf 16040452267)) (node (lf 9003002018649834291348) (lf 6493947550754970746902) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16712130775)) (node (node (lf 85232590957989897477251082) (lf 1116992771199516696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120508441) (lf 9150593986731289870426) (lf 8120508441) (lf 8120508441)) (node (lf 999920078253867210) (lf 7453376403172240179226) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293453)) (node (node (lf 6644097059) (lf 8855464061865049227292) (lf 6644097059) (lf 6644097059)) (node (lf 14295802051) (lf 7969714090555602108424) (lf 14295802051) (lf 14295802051)) (node (lf 15369789635) (lf 8191246172719034187814) (lf 15369789635) (lf 15369789635)) (lf 3309887)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 9371756729744811786280) (lf 95119098552453) (lf 95119098552453)) (node (lf 12027664488512300269574) (lf 7453376393276635529224) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 8781559999676346351658) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 918828892453732493) (lf 117656804573208) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10994520700901422022666) (lf 8855464070661142249516) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16040714443) (lf 6493929535256949604372) (lf 16040714443) (lf 16040714443)) (lf 16040911023)) (node (node (lf 954848892909928580) (lf 819747494782369816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1080961229026328720) (lf 8412670172889455689804) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804653068439) (lf 792716003158392854) (lf 135804653068439) (lf 135804653068439)) (lf 2007229)) (node (node (lf 103914654638235) (lf 1035945568885194776) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058205) (lf 9372026979807314968678) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701911) (lf 7231979448788838760480) (lf 69825498701911) (lf 69825498701911)) (lf 3195163))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 8043744278822639026216) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564237449) (lf 7231790286609372577804) (lf 14564237449) (lf 14564237449)) (node (lf 66527500755045) (lf 96764003221552) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695919) (lf 1035922479140667403) (lf 1695919) (lf 1695919)) (node (lf 103915460059301) (lf 7896125296833490157620) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933443) (lf 720657309608706068) (lf 5704933443) (lf 5704933443)) (lf 16175186096)) (node (node (lf 117659959222406) (lf 963864884028997656) (lf 117659959222406) (lf 117659959222406)) (node (lf 4228309031) (lf 8265123246295321624660) (lf 4228309031) (lf 4228309031)) (node (lf 53332287332377) (lf 7969903249436533407766) (lf 53332287332377) (lf 53332287332377)) (lf 1153061708850118846)) (node (node (lf 2214846491) (lf 1144039658134208536) (lf 2214846491) (lf 2214846491)) (node (lf 1144019321196298414) (lf 1103503968053215306) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1008928926708973774) (lf 972865486348484640) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195173))) (node (node (node (lf 581639) (lf 3309935) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 8855247897879028072492) (lf 1384489) (lf 1384489)) (node (lf 14698520779) (lf 7305604284502109274124) (lf 14698520779) (lf 14698520779)) (node (lf 16040681643) (lf 8781560010671462629438) (lf 16040681643) (lf 16040681643))) (node (node (lf 10805715081) (lf 1035944469373550603) (lf 10805715081) (lf 10805715081)) (node (lf 3154468903) (lf 9371927873127721943092) (lf 3154468903) (lf 3154468903)) (node (lf 12544182333624451366932) (lf 8781505944386189901844) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 2023543)) (node (node (lf 5972893717) (lf 1035926877187244056) (lf 5972893717) (lf 5972893717)) (node (lf 3691421721) (lf 8855446079352376918102) (lf 3691421721) (lf 3691421721)) (node (lf 52232909840411) (lf 8191075029336124031002) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 87046200935750735069642768) (lf 6715425576528734748700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161600707) (lf 7010438362724686807048) (lf 14161600707) (lf 14161600707)) (node (lf 123709890961569) (lf 8191264186018032074788) (lf 123709890961569) (lf 123709890961569)) (lf 3211569))) (node (node (node (lf 221195) (lf 3416479) (lf 221195) (lf 221195)) (node (lf 7046832169) (lf 7896161321232462676012) (lf 7046832169) (lf 7046832169)) (node (lf 120960038027404) (lf 7453277316283856453644) (lf 120960038027404) (lf 120960038027404)) (node (lf 13503584177088541540398) (lf 972888577166475338) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1220629) (lf 1144040757645852683) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 8855274924974350483510) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 693636812966674454) (lf 48934106488855) (lf 48934106488855)) (lf 17114783927)) (node (node (lf 120409073885339) (lf 1144016568389681176) (lf 120409073885339) (lf 120409073885339)) (node (lf 32439015923739) (lf 9371981937213971415130) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 8191264180520473935898) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244303)) (node (node (lf 11476983971) (lf 9372062967922403770396) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182403) (lf 6493992579054663139336) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007331) (lf 909818391173873702) (lf 15504007331) (lf 15504007331)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 55528357437477) (lf 8412490009113151242280) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295801989) (lf 747672311913824264) (lf 14295801989) (lf 14295801989)) (node (lf 57731139018789) (lf 999890383721447462) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824393) (lf 8043744281021662281772) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 7453376395475658784780) (lf 5436465223) (lf 5436465223)) (node (lf 16175194343) (lf 999917871512141912) (lf 16175194343) (lf 16175194343))) (node (node (lf 83417800140907063963435012) (lf 918820090991050776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91882494582086001678942224) (lf 9371981917422762115126) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441748119) (lf 7453205264187376533526) (lf 119311441748119) (lf 119311441748119)) (lf 2039929)) (node (node (lf 981886983818403986) (lf 1144026463994478616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 105016045559979) (lf 9371972933313251541088) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305045) (lf 972862188887408666) (lf 15101305045) (lf 15101305045)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 8412535045109425029160) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165251) (lf 8781559980984648679432) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941383) (lf 855780693203468336) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253963) (lf 126450682494987) (lf 253963) (lf 253963)) (node (lf 12550758563) (lf 6863008549512073887796) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 6125012668180596998164) (lf 53331750412365) (lf 53331750412365)) (lf 1974385)) (node (node (lf 47830836387863) (lf 1008898681950502936) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 9371927886321861476428) (lf 3691405347) (lf 3691405347)) (node (lf 9076770979996205891734) (lf 7453340372176197894166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720444884563640414)) (node (node (lf 121506840682645) (lf 1026940568519524376) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523341879) (lf 1103492968776024076) (lf 8523341879) (lf 8523341879)) (node (lf 105784551419033653416149022) (lf 8191210140623480274976) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774371) (lf 9150593959243499175976) (lf 127004935774371) (lf 127004935774371)) (node (lf 14497136776) (lf 8191020978444014092300) (lf 14497136776) (lf 14497136776)) (node (lf 66528037642341) (lf 1071953475720249392) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 3288473613) (lf 963870384875814966) (lf 3288473613) (lf 3288473613)) (node (lf 103915460010125) (lf 8265096207105371308084) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916739) (lf 7010510426915794632724) (lf 14295916739) (lf 14295916739)) (lf 2023669)) (node (node (lf 18143619768329) (lf 1080958476085461016) (lf 18143619768329) (lf 18143619768329)) (node (lf 65424633159703) (lf 9150593983432754987092) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564384981) (lf 972859989864153110) (lf 14564384981) (lf 14564384981)) (lf 17249067233)) (node (node (lf 4228112411) (lf 1144050653250650136) (lf 4228112411) (lf 4228112411)) (node (lf 175926021586976) (lf 7231754255613330292744) (lf 175926021586976) (lf 175926021586976)) (node (lf 1843297) (lf 999887085186564128) (lf 1843297) (lf 1843297)) (lf 3227943))) (node (node (node (lf 1122313) (lf 3506547) (lf 1122313) (lf 1122313)) (node (lf 26940786663433) (lf 8412553061706957799468) (lf 26940786663433) (lf 26940786663433)) (node (lf 1679437) (lf 6125039685380314759180) (lf 1679437) (lf 1679437)) (node (lf 15168258218) (lf 909835981749305414) (lf 15168258218) (lf 15168258218))) (node (node (lf 1543675923) (lf 1035947767908483083) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 8486529193584326639668) (lf 7449600047) (lf 7449600047)) (node (lf 117112149942421) (lf 7969903248337021779988) (lf 117112149942421) (lf 117112149942421)) (lf 8523800663)) (node (node (lf 1269787) (lf 918834384642424856) (lf 1269787) (lf 1269787)) (node (lf 434217) (lf 9371981935014948159574) (lf 434217) (lf 434217)) (node (lf 12765570287405265141786) (lf 765696606027989018) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3260681)) (node (node (lf 123156108116112) (lf 9150404801462079504412) (lf 123156108116112) (lf 123156108116112)) (node (lf 1613893) (lf 5903651732698609958920) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 7969786164642314584102) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3359035)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 95119098552483) (lf 7822230227550390878248) (lf 95119098552483) (lf 95119098552483)) (node (lf 125907840311429) (lf 792708308187611144) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099004218327990436) (lf 855777394668585002) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 92361661284363) (lf 95118293082253) (lf 95118293082253)) (node (lf 92919873962120) (lf 8855419034664868462636) (lf 92919873962120) (lf 92919873962120)) (node (lf 6375989323) (lf 8191264172823892541452) (lf 6375989323) (lf 6375989323)) (lf 140203907735783)) (node (node (lf 117108525670547) (lf 1026906483658555416) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390276241) (lf 8855392020763685584954) (lf 97318390276241) (lf 97318390276241)) (node (lf 119311441649815) (lf 720658410730946582) (lf 119311441649815) (lf 119311441649815)) (lf 1153058410315284696)) (node (node (lf 18143888236557) (lf 1035944469373550616) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222637210) (lf 9150666047623862812768) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832803997) (lf 7453250305681208459296) (lf 14832803997) (lf 14832803997)) (lf 3162391))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 9150422822457658785832) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503843527) (lf 5682263784414951669772) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720846534) (lf 891809490222497840) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 647215) (lf 1035913683047514123) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 8264961099116549947444) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 693635711844433940) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129856716849)) (node (node (lf 84023517546404981246148614) (lf 1116985074618007576) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 9371972922318135263308) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 855766399552307222) (lf 53332287348821) (lf 53332287348821)) (lf 141304358887615)) (node (node (lf 121506572181645) (lf 1035951066443415576) (lf 121506572181645) (lf 121506572181645)) (node (lf 140200551866551) (lf 1103492970118201376) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195735) (lf 891800692518862880) (lf 123710025195735) (lf 123710025195735)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 9372062974519473537064) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 6493929530858903093260) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13282196226605860044900) (lf 7969885257028256448574) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5435957257) (lf 1080963973643681803) (lf 5435957257) (lf 5435957257)) (node (lf 846771849111306380) (lf 8265105214304626065460) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134419) (lf 7453277320681902964756) (lf 14430134419) (lf 14430134419)) (lf 2023635)) (node (node (lf 48929945346057) (lf 837768490630152216) (lf 48929945346057) (lf 48929945346057)) (node (lf 135801968320663) (lf 9150666041026793046100) (lf 135801968320663) (lf 135801968320663)) (node (lf 16711885015) (lf 6125039693076896153626) (lf 16711885015) (lf 16711885015)) (lf 1157564758855909600)) (node (node (lf 6375858207) (lf 8264898035527627112476) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 5534689829625983565832) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 7453232293481722200100) (lf 53332287299617) (lf 53332287299617)) (lf 3162411))) (node (node (node (lf 9740061028098481635332) (lf 3408249) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 7896125292435443646508) (lf 57727112241161) (lf 57727112241161)) (node (lf 42336231399437) (lf 7453205258689818394636) (lf 42336231399437) (lf 42336231399437)) (node (lf 827469) (lf 108858631127110) (lf 827469) (lf 827469))) (node (node (lf 10134659219) (lf 1117015861950873696) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 8855473082258443518004) (lf 16040468655) (lf 16040468655)) (node (lf 9003002018649834406036) (lf 81370840432660) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986667575)) (node (node (lf 50031738740763) (lf 1026920777309929496) (lf 50031738740763) (lf 50031738740763)) (node (lf 335897) (lf 8412724223781565628506) (lf 335897) (lf 335897)) (node (lf 122610245066907) (lf 8191210137324945391642) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 2885984291) (lf 8412724189696705167388) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 7010483398720960593928) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024067) (lf 8191210143922015158310) (lf 6913024067) (lf 6913024067)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 8486313014205142695976) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151012419) (lf 855758702970912776) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616103) (lf 7969903260431649685546) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 774704907479523460) (lf 98959536357387) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90067113590792198824411146) (lf 8855446056262632734764) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 8191327223218675843084) (lf 7449862223) (lf 7449862223)) (lf 140203907735727)) (node (node (lf 117110136348821) (lf 1144000075715018776) (lf 117110136348821) (lf 117110136348821)) (node (lf 797232803100295312) (lf 9371981919621785370682) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 118211661586583) (lf 7453250300183650320406) (lf 118211661586583) (lf 118211661586583)) (lf 140754200461528)) (node (node (lf 1279039888305635340) (lf 981902372551442456) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12685107373) (lf 9150666049822886068324) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 7969786161343779700768) (lf 53332690034775) (lf 53332690034775)) (lf 3293463))) (node (node (node (lf 1409392645) (lf 3539291) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 8265096200508301541416) (lf 1368103) (lf 1368103)) (node (lf 14564253893) (lf 6272559594774731063308) (lf 14564253893) (lf 14564253893)) (node (lf 1108016365720617126) (lf 909823888732012592) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695889) (lf 1116985075625295912) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 9371765743541136310324) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 7010483405318030360596) (lf 1728595) (lf 1728595)) (lf 141303419363505)) (node (node (lf 100065692762246) (lf 837764092583575576) (lf 100065692762246) (lf 100065692762246)) (node (lf 1098981675319459988) (lf 8412679184486756958292) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287348761) (lf 7969885235038023893014) (lf 53332287348761) (lf 53332287348761)) (lf 140204310257855)) (node (node (lf 8117414157133615939724) (lf 1035953265466703896) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139650796044470) (lf 1103492971191943216) (lf 139650796044470) (lf 139650796044470)) (node (lf 122610245099727) (lf 8191264183819008819232) (lf 122610245099727) (lf 122610245099727)) (lf 3277089))) (node (node (node (lf 73735) (lf 3162479) (lf 73735) (lf 73735)) (node (lf 8486322021408760414342) (lf 7896017206044386557996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13893214411) (lf 675616916899020812) (lf 13893214411) (lf 13893214411)) (node (lf 13282196226605860028456) (lf 7969903271426765963326) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9731940489) (lf 1035940071326973963) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 9371909858729212428340) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 855765298430066708) (lf 1744981) (lf 1744981)) (lf 2007269)) (node (node (lf 48930482233365) (lf 981883680853491736) (lf 48930482233365) (lf 48930482233365)) (node (lf 135252212498582) (lf 9150566962934502342742) (lf 135252212498582) (lf 135252212498582)) (node (lf 16711950553) (lf 7453205266386399789082) (lf 16711950553) (lf 16711950553)) (lf 3227907)) (node (node (lf 2214830097) (lf 7822194192156302082076) (lf 2214830097) (lf 2214830097)) (node (lf 14161584323) (lf 7453151213295266594824) (lf 14161584323) (lf 14161584323)) (node (lf 141302345490649) (lf 855774096133701668) (lf 141302345490649) (lf 141302345490649)) (lf 3309867))) (node (node (node (lf 11342585993) (lf 3506553) (lf 11342585993) (lf 11342585993)) (node (lf 7046766629) (lf 8855355984270085161004) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 7453223273088327909388) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574823) (lf 972888576092667978) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 1080990361923141643) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 9372062981116543303732) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 7010456384819777716246) (lf 1761367) (lf 1761367)) (lf 16712130743)) (node (node (lf 85232590957989897410068490) (lf 1144014369366392856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11511308763640348606488) (lf 8855464095949909688410) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 999920078253867162) (lf 891797395594592282) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326221)) (node (node (lf 11208532131) (lf 9150611967044938924060) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 8191075019440519381000) (lf 15369543875) (lf 15369543875)) (node (lf 15369789603) (lf 909818389563260966) (lf 15369789603) (lf 15369789603)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 7527091329569755938856) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736546106338197510) (lf 909801896888844296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 93465468338218) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 918828892453707908) (lf 123154362794008) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10994520702000933650442) (lf 9150611975841031946284) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14966972615) (lf 7010438369321756573716) (lf 14966972615) (lf 14966972615)) (lf 17114718415)) (node (node (lf 954862087519248530) (lf 837761893560287256) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1080961229026295952) (lf 8855392030659290234956) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804116066455) (lf 7969786155846221561878) (lf 135804116066455) (lf 135804116066455)) (lf 1810621)) (node (node (lf 86322065875085) (lf 1080981565829988376) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 9372063008604333998182) (lf 12684992669) (lf 12684992669)) (node (lf 69825498701855) (lf 7305766425083811184672) (lf 69825498701855) (lf 69825498701855)) (lf 3244315))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (node (lf 88859811120685952419553286) (lf 8265105207707556298792) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14497136836) (lf 7305577262904345001996) (lf 14497136836) (lf 14497136836)) (node (lf 57731273498665) (lf 8191327243009885143088) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 113261375783046) (lf 1116987274648551468) (lf 113261375783046) (lf 113261375783046)) (node (lf 95119232770189) (lf 8412634130898297126964) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 7969714097152671875092) (lf 6107619411) (lf 6107619411)) (lf 140753663541424)) (node (node (lf 18143619768341) (lf 981879282806915096) (lf 18143619768341) (lf 18143619768341)) (node (lf 4228309015) (lf 8855419056655101018196) (lf 4228309015) (lf 4228309015)) (node (lf 66526426865689) (lf 8191264178321450680342) (lf 66526426865689) (lf 66526426865689)) (lf 1153061708849987774)) (node (node (lf 2214846487) (lf 1080990361923141656) (lf 2214846487) (lf 2214846487)) (node (lf 516145) (lf 134703731245130) (lf 516145) (lf 516145)) (node (lf 1144037465621479638) (lf 87967910199328) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227941))) (node (node (node (lf 1122439) (lf 3342703) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 9150395803058917769260) (lf 2751782949) (lf 2751782949)) (node (lf 13893198019) (lf 7453178237092054122508) (lf 13893198019) (lf 13893198019)) (node (lf 15235375275) (lf 972881979022901310) (lf 15235375275) (lf 15235375275))) (node (node (lf 11879456905) (lf 1008923973335646294) (lf 11879456905) (lf 11879456905)) (node (lf 4228243499) (lf 8412724202890844700724) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522401300) (lf 7453376399873705295892) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 8523817079)) (node (node (lf 2214797321) (lf 1080962874132037656) (lf 2214797321) (lf 2214797321)) (node (lf 8120623157) (lf 9150593984532266614870) (lf 8120623157) (lf 8120623157)) (node (lf 1558297154224275530) (lf 720660609754202138) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 123705863938193) (lf 8264952078723155656732) (lf 123705863938193) (lf 123705863938193)) (node (lf 15235342531) (lf 7453160220494521352200) (lf 15235342531) (lf 15235342531)) (node (lf 141302345441441) (lf 909817291662245924) (lf 141302345441441) (lf 141302345441441)) (lf 3244337))) (node (node (node (lf 352267) (lf 3359103) (lf 352267) (lf 352267)) (node (lf 57727649128457) (lf 8265096202707324796972) (lf 57727649128457) (lf 57727649128457)) (node (lf 990904631520952460) (lf 7453340366678639755276) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503521126143398363182) (lf 999910174930747466) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004497941) (lf 756690501989793816) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703017) (lf 9150422830154240180278) (lf 3288703017) (lf 3288703017)) (node (lf 52232641372183) (lf 6125039690877872898070) (lf 52232641372183) (lf 52232641372183)) (lf 16577781975)) (node (node (lf 120409073868947) (lf 1008918473160097816) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814629418) (lf 9150666044325327929434) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 909811794104107034) (lf 15101305051) (lf 15101305051)) (lf 3260687)) (node (node (lf 15235080355) (lf 6641602578033813061672) (lf 15235080355) (lf 15235080355)) (node (lf 14295867589) (lf 7453223270889304653832) (lf 14295867589) (lf 14295867589)) (node (lf 1859779) (lf 8781559997477323096102) (lf 1859779) (lf 1859779)) (lf 3457347))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 88253503491431971867082756) (lf 8855211866882985787432) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15369543813) (lf 7453250292487068925960) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 8781650069469870669862) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121808009) (lf 9150548925446248644652) (lf 97318121808009) (lf 97318121808009)) (node (lf 6376005711) (lf 891789699013197836) (lf 6376005711) (lf 6376005711)) (node (lf 17114734831) (lf 1071975465952804952) (lf 17114734831) (lf 17114734831))) (node (node (lf 83418980732527781374738436) (lf 954848888546885656) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524526761) (lf 9150666024534118629430) (lf 97318524526761) (lf 97318524526761)) (node (lf 122610110881991) (lf 720658409120333846) (lf 122610110881991) (lf 122610110881991)) (lf 8121032793)) (node (node (lf 119859250946194) (lf 963886874261880856) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559963) (lf 8855473106447699329120) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305037) (lf 7453223284083444187168) (lf 15101305037) (lf 15101305037)) (lf 3227925))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 8855256902879259574312) (lf 125906229502117) (lf 125906229502117)) (node (lf 14430036163) (lf 8191327221019652587528) (lf 14430036163) (lf 14430036163)) (node (lf 135805726941351) (lf 7453367408067613327408) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253959) (lf 131948911722503) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 7527091336166825705524) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 62128917192781) (lf 7010456383720266088468) (lf 62128917192781) (lf 62128917192781)) (lf 7584211025)) (node (node (lf 47832447000599) (lf 1026913080728420376) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 9371954907919625748556) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 855766397941694486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884563640382)) (node (node (lf 103914654638221) (lf 1117012562409111576) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823216705591) (lf 1103492969312894996) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424664121374) (lf 855771897110446112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 100617059377319) (lf 9150611973642008690728) (lf 100617059377319) (lf 100617059377319)) (node (lf 14497120392) (lf 666609717644263436) (lf 14497120392) (lf 14497120392)) (node (lf 62129454227497) (lf 7453367415764194721854) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5435957261) (lf 1008906381149601846) (lf 5435957261) (lf 5435957261)) (node (lf 846773498580123812) (lf 8855392017465150701620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916691) (lf 7453232284685629177876) (lf 14295916691) (lf 14295916691)) (lf 2007267)) (node (node (lf 2214797335) (lf 1116987273641295896) (lf 2214797335) (lf 2214797335)) (node (lf 105015642742935) (lf 8855464092651374805076) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043093) (lf 8781623039076013375510) (lf 136903762043093) (lf 136903762043093)) (lf 17249018097)) (node (node (lf 6375596059) (lf 6346436651858344083484) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 7453115184498247565320) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 8781650066171335786528) (lf 53332690018385) (lf 53332690018385)) (lf 3260711))) (node (node (node (lf 79790579942186610048679940) (lf 3539315) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 8855274919476792344620) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388921925) (lf 6493974566855176880140) (lf 44535388921925) (lf 44535388921925)) (node (lf 925797) (lf 7969903275824812474438) (lf 925797) (lf 925797))) (node (node (lf 1812111379) (lf 1026943869403299936) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 8855464075059188760628) (lf 11879702699) (lf 11879702699)) (node (lf 121510599237781) (lf 8191264177221939052564) (lf 121510599237781) (lf 121510599237781)) (lf 8523800631)) (node (node (lf 32437673631771) (lf 954863182198259736) (lf 32437673631771) (lf 32437673631771)) (node (lf 434201) (lf 9150666042126304673878) (lf 434201) (lf 434201)) (node (lf 122610379350219) (lf 7453277323980437848090) (lf 122610379350219) (lf 122610379350219)) (lf 3293449)) (node (node (lf 15033704592) (lf 9371765730346996776988) (lf 15033704592) (lf 15033704592)) (node (lf 46734412128323) (lf 7453178234893030866952) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153045214430691488) (lf 792724800862027814) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3391803)))) (node (node (node (node (lf 286731) (lf 3195211) (lf 286731) (lf 286731)) (node (lf 99517145063587) (lf 7896017203845363302440) (lf 99517145063587) (lf 99517145063587)) (node (lf 125908377182341) (lf 7453340364479616499720) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788124324) (lf 7453367404769078444074) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112710479126669) (lf 94567060045848) (lf 112710479126669) (lf 112710479126669)) (node (lf 96768366002312) (lf 9150566939844758159404) (lf 96768366002312) (lf 96768366002312)) (node (lf 7449731147) (lf 909804097522712588) (lf 7449731147) (lf 7449731147)) (lf 132507192058063)) (node (node (lf 117110136283283) (lf 1035913683047514136) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 8855464078357723643962) (lf 132503030833321) (lf 132503030833321)) (node (lf 135804250415255) (lf 8781370837496880168982) (lf 135804250415255) (lf 135804250415255)) (lf 140754200477940)) (node (node (lf 15944730714125) (lf 1080980466318344216) (lf 15944730714125) (lf 15944730714125)) (node (lf 103366643761306) (lf 9372026976508780085344) (lf 103366643761306) (lf 103366643761306)) (node (lf 14832738461) (lf 7010555469509138186272) (lf 14832738461) (lf 14832738461)) (lf 3211543))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 7822338313941447966760) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503909063) (lf 5903624713299868942348) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846502) (lf 909823887121399856) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 81605370723245044590002182) (lf 1008898684568207400) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288703019) (lf 8412535051706494795828) (lf 3288703019) (lf 3288703019)) (node (lf 101553901350691461298487312) (lf 7969687075554907602964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7584161873)) (node (node (lf 84023517546408279848181766) (lf 1144006672784883736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134153036538020) (lf 9150666036628746534988) (lf 134153036538020) (lf 134153036538020)) (node (lf 66526426882133) (lf 7453367393773962166294) (lf 66526426882133) (lf 66526426882133)) (lf 141304358756543)) (node (node (lf 6936696433977169445004) (lf 1080987063388209176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 140200551866543) (lf 1103492970386636836) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862875) (lf 891800694129475616) (lf 140202833862875) (lf 140202833862875)) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3228009) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 6715425585324827770924) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175256455500821782538) (lf 7231799293808627335180) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13282160193960349040680) (lf 8191246185913173721150) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3288604689) (lf 1116992772206690358) (lf 3288604689) (lf 3288604689)) (node (lf 846773498580074636) (lf 8412679166894570913844) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569923) (lf 792714903646765076) (lf 14698569923) (lf 14698569923)) (lf 1859795)) (node (node (lf 5972893719) (lf 918833285130780696) (lf 5972893719) (lf 5972893719)) (node (lf 104465886920854) (lf 8412697199984778100822) (lf 104465886920854) (lf 104465886920854)) (node (lf 15101272277) (lf 6493974574551758274586) (lf 15101272277) (lf 15101272277)) (lf 3162371)) (node (node (lf 1318945) (lf 8855193845887406506012) (lf 1318945) (lf 1318945)) (node (lf 97322144410151951708749891) (lf 5682263782215928414216) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315920) (lf 7453250307880231714852) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195179))) (node (node (node (lf 9740061028098951421958) (lf 3424633) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 26940786647049) (lf 8265060173910305767468) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436448837) (lf 7969714092754625363980) (lf 5436448837) (lf 5436448837)) (node (lf 827437) (lf 972886378143219782) (lf 827437) (lf 827437))) (node (node (lf 10403094675) (lf 1117015860944044043) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9150620987438333214772) (lf 11745452199) (lf 11745452199)) (node (lf 9002984002601856041108) (lf 972858890352525332) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114800375)) (node (node (lf 85231410240267290920763402) (lf 1035927976698888216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 991273) (lf 8486511200076538052698) (lf 991273) (lf 991273)) (node (lf 122610245001371) (lf 855768598575562778) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 2886000675) (lf 9150593952646429409308) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512599404548) (lf 7305631303900850290696) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504023779) (lf 7453367402570055188518) (lf 15504023779) (lf 15504023779)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 8855247895680004816936) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687883331) (lf 7453367386077380771848) (lf 56630687883331) (lf 56630687883331)) (node (lf 65427989127207) (lf 8191264189316566958122) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 918820095555379332) (lf 100064618266648) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10994466657705893576714) (lf 9150593961442522431532) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 972854492306014220) (lf 13893198023) (lf 13893198023)) (lf 17114718439)) (node (node (lf 117110136283269) (lf 774711497837576216) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961229026328744) (lf 9150666026733141884986) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 135804653068487) (lf 765694407004733462) (lf 135804653068487) (lf 135804653068487)) (lf 2105565)) (node (node (lf 1279038238836817932) (lf 1008923970718318616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685107357) (lf 9372026978707803340900) (lf 12685107357) (lf 12685107357)) (node (lf 53332690034767) (lf 792721502327144480) (lf 53332690034767) (lf 53332690034767)) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3162463) (lf 2483134469) (lf 2483134469)) (node (lf 88858040197222780681601030) (lf 8486457129393218813992) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277897) (lf 6493920523659648335884) (lf 13356277897) (lf 13356277897)) (node (lf 9076870067985174806694) (lf 8781560002974881234992) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 918828891043889196) (lf 1433735) (lf 1433735)) (node (lf 97318390292645) (lf 8855274923874838855732) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 7305631310497920057364) (lf 5839167571) (lf 5839167571)) (lf 17181843694)) (node (node (lf 117657878806662) (lf 918828887084204056) (lf 117657878806662) (lf 117657878806662)) (node (lf 1499191) (lf 8855401042256591503444) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 891795196571336726) (lf 66526426882073) (lf 66526426882073)) (lf 140203773386943)) (node (node (lf 8117414155484147122316) (lf 1080989262411497496) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139650796044462) (lf 1103492972131467326) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699612375) (lf 909815092638990368) (lf 140202699612375) (lf 140202699612375)) (lf 3326241))) (node (node (node (lf 188423) (lf 3244399) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 8412526040109193527340) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 120410282221763) (lf 6125012663782550487052) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040878283) (lf 8191264200311683235902) (lf 16040878283) (lf 16040878283))) (node (node (lf 10805715085) (lf 1008922873824018516) (lf 10805715085) (lf 10805715085)) (node (lf 4228259887) (lf 8265123228703135580212) (lf 4228259887) (lf 4228259887)) (node (lf 1531272257522516036) (lf 7969849205141493235732) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2007253)) (node (node (lf 1677893641) (lf 1008905279020367896) (lf 1677893641) (lf 1677893641)) (node (lf 1107989974220062870) (lf 8412724221582542372950) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1117015867454570708) (lf 720660608143589402) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3252619)) (node (node (lf 6509830173) (lf 8412490002516081475612) (lf 6509830173) (lf 6509830173)) (node (lf 15235326147) (lf 7969660047360073564168) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179297) (lf 909817290051633188) (lf 123710025179297) (lf 123710025179297)) (lf 3326251))) (node (node (node (lf 756683911430455428) (lf 3187075) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112224777) (lf 9150503889449974857772) (lf 57727112224777) (lf 57727112224777)) (node (lf 121509793800333) (lf 7453232280287582666764) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856897103) (lf 111057654382666) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161240211) (lf 1117019159478976523) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 8412553067204515938358) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 7453178242589612261398) (lf 52232775721031) (lf 52232775721031)) (lf 17114783975)) (node (node (lf 102814874558611) (lf 1026922976333217816) (lf 102814874558611) (lf 102814874558611)) (node (lf 1531963) (lf 9150612001129799385178) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 909811792493494298) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162383)) (node (node (lf 11476967587) (lf 9150620974244193681436) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 720650714149552136) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892579) (lf 7969903258232626429990) (lf 1892579) (lf 1892579)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 7822239234749645635624) (lf 99517145063557) (lf 99517145063557)) (node (lf 12027736550504384708614) (lf 7969903241739952013320) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143526599) (lf 972870984980430890) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 125353386082328) (lf 253969) (lf 253969)) (node (lf 11745468587) (lf 9371972904725949218860) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 7453160227091591118868) (lf 16040714439) (lf 16040714439)) (lf 17114718383)) (node (node (lf 954862087049461892) (lf 918826688060915736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1080961228892078224) (lf 8043744298613848326220) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571270) (lf 8191147084731138834454) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140753864720572)) (node (node (lf 121506572230805) (lf 1117010363385823256) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564735) (lf 9372063014101892137072) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 7453340377673756033056) (lf 52232909938767) (lf 52232909938767)) (lf 3277083))) (node (node (node (lf 4630814725) (lf 3375457) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 8486466136592473571368) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760544960648) (lf 7453151215494289850380) (lf 118760544960648) (lf 118760544960648)) (node (lf 66528037642343) (lf 972874283515314224) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 1008905281637974068) (lf 1187857) (lf 1187857)) (node (lf 103915728511141) (lf 8855355988668131672116) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 8191075026037589147668) (lf 6107586627) (lf 6107586627)) (lf 17181843632)) (node (node (lf 13745439023113) (lf 1008900880973791256) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691307031) (lf 8412724220483030745172) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769369) (lf 909809595080851478) (lf 66526963769369) (lf 66526963769369)) (lf 1148553160883421374)) (node (node (lf 4228128799) (lf 1117019159478976536) (lf 4228128799) (lf 4228128799)) (node (lf 516129) (lf 5460866824533992112136) (lf 516129) (lf 516129)) (node (lf 1144037465621479630) (lf 1071944679627030560) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3309861))) (node (node (node (lf 1237127) (lf 3482023) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 6863008545114027376684) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 693631313797922828) (lf 14698537163) (lf 14698537163)) (node (lf 15973761226) (lf 104460584615998) (lf 15973761226) (lf 15973761226))) (node (node (lf 11879587985) (lf 1035945571099918422) (lf 11879587985) (lf 11879587985)) (node (lf 7449468971) (lf 8855446060660679245876) (lf 7449468971) (lf 7449468971)) (node (lf 119311307530437) (lf 891794095449096212) (lf 119311307530437) (lf 119311307530437)) (lf 8121147495)) (node (node (lf 48930482233353) (lf 1116991671687872536) (lf 48930482233353) (lf 48930482233353)) (node (lf 450601) (lf 9150611998930776129622) (lf 450601) (lf 450601)) (node (lf 1558297154224275482) (lf 7453223280784909303834) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178761)) (node (node (lf 10805805200) (lf 8855247889082935050268) (lf 10805805200) (lf 10805805200)) (node (lf 14161633475) (lf 7969669054559328321544) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942040) (lf 8781559996377811468324) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309873))) (node (node (node (lf 614411) (lf 3383707) (lf 614411) (lf 614411)) (node (lf 7046766601) (lf 8412670155297269645356) (lf 7046766601) (lf 7046766601)) (node (lf 120960037978252) (lf 7969849200743446724620) (lf 120960037978252) (lf 120960037978252)) (node (lf 13503584177088541343790) (lf 118754235842640) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 46731190542357) (lf 774704900767711256) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288702993) (lf 9150548930943806783542) (lf 3288702993) (lf 3288702993)) (node (lf 103367511432038939215151174) (lf 6493974572352735019030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577781943)) (node (node (lf 102265051635858) (lf 1026932871938015256) (lf 102265051635858) (lf 102265051635858)) (node (lf 1414164371814629402) (lf 9372026973210245202010) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 8781559990880253329434) (lf 14832853205) (lf 14832853205)) (lf 3293455)) (node (node (lf 15235113123) (lf 6715389554328785485864) (lf 15235113123) (lf 15235113123)) (node (lf 15369609413) (lf 6494001586253917896712) (lf 15369609413) (lf 15369609413)) (node (lf 1859747) (lf 999890383050244134) (lf 1859747) (lf 1859747)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 9150359772062875484200) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 7453277314084833198088) (lf 125908377247941) (lf 125908377247941)) (node (lf 134155788370116) (lf 7453277332776530870314) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 81000834017446539126980612) (lf 126452897726475) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792726454291169416) (lf 9371909854331165917228) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449747535) (lf 909804095912099852) (lf 7449747535) (lf 7449747535)) (node (lf 16175194319) (lf 1071978764487688286) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980840614172431630340) (lf 963856087935844376) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030849709) (lf 9372062982216054931510) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610110881943) (lf 7969714098252183502870) (lf 122610110881943) (lf 122610110881943)) (lf 1693419988264484952)) (node (node (lf 1286173) (lf 1008922871206674456) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 9150621011627589025888) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101304989) (lf 7010510433512864399392) (lf 15101304989) (lf 15101304989)) (lf 3293461))) (node (node (node (lf 873787397950718084) (lf 3490135) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 9150404808059149271080) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503777987) (lf 972852293282758664) (lf 15503777987) (lf 15503777987)) (node (lf 131407143297191) (lf 7453376415266868084784) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 136348502523928) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 7822239241346715402292) (lf 1417261) (lf 1417261)) (node (lf 12396716473473078771788) (lf 7305604288900155785236) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 62129856913489)) (node (node (lf 84022336846697872777953286) (lf 1035920280117379096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187605) (lf 8855464088253328293964) (lf 3557187605) (lf 3557187605)) (node (lf 9076798001593970114710) (lf 7969849206241004863510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884563509310)) (node (node (lf 121506840682637) (lf 1144034160575987736) (lf 121506840682637) (lf 121506840682637)) (node (lf 96114251522628260181950494) (lf 1103492969447112726) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658228184424395685918) (lf 7453367399271520305184) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3539297) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 8855473075661373751336) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 8781316788803793485836) (lf 1663051) (lf 1663051)) (node (lf 66527500738601) (lf 882809987549134910) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731785) (lf 1035927978913873974) (lf 2214731785) (lf 2214731785)) (node (lf 792728653582860428) (lf 9150539922645040398388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698602707) (lf 7453250299084138692628) (lf 14698602707) (lf 14698602707)) (lf 2007251)) (node (node (lf 48930482233367) (lf 1144008871808172056) (lf 48930482233367) (lf 48930482233367)) (node (lf 135802505322663) (lf 9150611997831264501844) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272279) (lf 999881587628425238) (lf 15101272279) (lf 15101272279)) (lf 17249018081)) (node (node (lf 4228112407) (lf 6641584557038233780252) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 630578719991365640) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 1071944679627227168) (lf 53332690018337) (lf 53332690018337)) (lf 3309863))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2751782921) (lf 9371783753541599313964) (lf 2751782921) (lf 2751782921)) (node (lf 5436448843) (lf 7010483400919983849484) (lf 5436448843) (lf 5436448843)) (node (lf 925773) (lf 909835983359918150) (lf 925773) (lf 925773))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 9150611980239078457396) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 8781559987581718446100) (lf 119311307415701) (lf 119311307415701)) (lf 7986798679)) (node (node (lf 50031738724379) (lf 963870381587218456) (lf 50031738724379) (lf 50031738724379)) (node (lf 991285) (lf 9372026971011221946454) (lf 991285) (lf 991285)) (node (lf 122610379350171) (lf 7453340374375221149722) (lf 122610379350171) (lf 122610379350171)) (lf 3326217)) (node (node (lf 1335331) (lf 9371783744745506291740) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 7969687068957837836296) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 7453340380972290916390) (lf 6913040483) (lf 6913040483)) (lf 3440955)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 125905424130211) (lf 8264952085320225423400) (lf 125905424130211) (lf 125905424130211)) (node (lf 8412670172895966150788) (lf 7969849198544423469064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 7453376411968333201450) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 98959536357383) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768365985928) (lf 9371927868729675431980) (lf 96768365985928) (lf 96768365985928)) (node (lf 6375989319) (lf 8781559983183671934988) (lf 6375989319) (lf 6375989319)) (lf 132507192058031)) (node (node (lf 99516339626117) (lf 1080949679992307736) (lf 99516339626117) (lf 99516339626117)) (node (lf 132503030833297) (lf 9150611983537613340730) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 7453223278585886048278) (lf 122609976631495) (lf 122609976631495)) (lf 1153058410315284696)) (node (node (lf 18143888187405) (lf 1117009263874179096) (lf 18143888187405) (lf 18143888187405)) (node (lf 104466155389082) (lf 9372063005305799114848) (lf 104466155389082) (lf 104466155389082)) (node (lf 8265136760400524181660) (lf 7453277327278972731424) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3227927))) (node (node (node (lf 2483101701) (lf 3440987) (lf 2483101701) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 8855355982071061905448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127008023044291) (lf 6051198665889813790732) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071983720075411622) (lf 7969903263730184568880) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 1035920280117379083) (lf 1187975) (lf 1187975)) (node (lf 24741897609229) (lf 8855256909476329340980) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 6125039689778361270292) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7584161841)) (node (node (lf 84023517546408279781031942) (lf 810742494416699416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134153036538004) (lf 8043744303011894837332) (lf 134153036538004) (lf 134153036538004)) (node (lf 48934106603545) (lf 882787995705966614) (lf 48934106603545) (lf 48934106603545)) (lf 140204310388959)) (node (node (lf 8117288054694580748428) (lf 1117015860944044056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 140200551833775) (lf 1103492970520854566) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862871) (lf 909815091028377632) (lf 140202833862871) (lf 140202833862871)) (lf 3211553))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 6715398561535624495238) (lf 7527082324569524437036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12175256455500754599946) (lf 7453160222693544607756) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196222757368004648) (lf 891817186803892286) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5436088337) (lf 1144014369970962486) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 8855401024664405458996) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 7305766418486741418004) (lf 14698569875) (lf 14698569875)) (lf 135256306630866)) (node (node (lf 18143619751945) (lf 954862082686615576) (lf 18143619751945) (lf 18143619751945)) (node (lf 135252682399910) (lf 8486484176279750525014) (lf 135252682399910) (lf 135252682399910)) (node (lf 136904298930389) (lf 7010483408616565243930) (lf 136904298930389) (lf 136904298930389)) (lf 3187075)) (node (node (lf 2214830105) (lf 9150341751067296202780) (lf 2214830105) (lf 2214830105)) (node (lf 13356277955) (lf 5903624711100845686792) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 7453277329477995986980) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244331))) (node (node (node (lf 9731907717) (lf 3449251) (lf 9731907717) (lf 9731907717)) (node (lf 57727649128485) (lf 8412634126500250615852) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 8191075021639542636556) (lf 44535388872717) (lf 44535388872717)) (node (lf 630829) (lf 999907975907491910) (lf 630829) (lf 630829))) (node (node (lf 14161191059) (lf 1035953265466703883) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 9150666023434607001652) (lf 12819226795) (lf 12819226795)) (node (lf 9003002017000365523092) (lf 5903651740395191353366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712130791)) (node (node (lf 85232590831888008332066826) (lf 1080963973643681816) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 991257) (lf 8855446081551400173658) (lf 991257) (lf 991257)) (node (lf 120410684874907) (lf 7453367395972985421850) (lf 120410684874907) (lf 120410684874907)) (lf 3260685)) (node (node (lf 3422871587) (lf 9371954881531346681884) (lf 3422871587) (lf 3422871587)) (node (lf 13758931139) (lf 7453205256490795139080) (lf 13758931139) (lf 13758931139)) (node (lf 1876195) (lf 7453376409769309945894) (lf 1876195) (lf 1876195)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293521) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 9150395800859894513704) (lf 99517413531813) (lf 99517413531813)) (node (lf 56630687948871) (lf 882780299124572168) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273252903) (lf 909820590197129258) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891648401540) (lf 116557292929048) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10994520702001000833034) (lf 9371954890327439704108) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14966972619) (lf 5903633724897170210836) (lf 14966972619) (lf 14966972619)) (lf 16040911055)) (node (node (lf 810733704834072708) (lf 810740295393411096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855234388183685070992) (lf 9372062984415078187066) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122609976533143) (lf 7453277321781414592534) (lf 122609976533143) (lf 122609976533143)) (lf 2105533)) (node (node (lf 88521223397525) (lf 1026938369496236056) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685058221) (lf 9372063007504822370404) (lf 12685058221) (lf 12685058221)) (node (lf 69825498701915) (lf 8781442900588476366880) (lf 69825498701915) (lf 69825498701915)) (lf 3162395))) (node (node (node (lf 4630618117) (lf 3277151) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 9150539916047970631720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564253833) (lf 7010429357724455305228) (lf 14564253833) (lf 14564253833)) (node (lf 62129454243941) (lf 999895880608383024) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695879) (lf 1008900883591462956) (lf 1695879) (lf 1695879)) (node (lf 97318390292621) (lf 9150422829054728552500) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 7453205263087864905748) (lf 6107603027) (lf 6107603027)) (lf 140753663541424)) (node (node (lf 963870385950048390) (lf 954857684640038936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3691405351) (lf 9150548947436481200212) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769429) (lf 909809593470238742) (lf 66526963769429) (lf 66526963769429)) (lf 1153061708850118878)) (node (node (lf 8117414157133615890572) (lf 1117018059967332376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139650796011694) (lf 134703731048522) (lf 139650796011694) (lf 139650796011694)) (node (lf 140202699579599) (lf 8781559994178788212768) (lf 140202699579599) (lf 140202699579599)) (lf 3178789))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 8486313016404165951532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 7010456379322219577356) (lf 13758980291) (lf 13758980291)) (node (lf 16040878251) (lf 909831585313407038) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879456909) (lf 1035944471588290644) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 9150566944242804670516) (lf 7449485359) (lf 7449485359)) (node (lf 1531272257522515988) (lf 855765300040679444) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2007221)) (node (node (lf 48929945329673) (lf 1026919677798285336) (lf 48929945329673) (lf 48929945329673)) (node (lf 450613) (lf 8486511197877514797142) (lf 450613) (lf 450613)) (node (lf 1794139) (lf 7969714100451206758426) (lf 1794139) (lf 1794139)) (lf 3293443)) (node (node (lf 6509830169) (lf 8855211860285916020764) (lf 6509830169) (lf 6509830169)) (node (lf 13624729795) (lf 5903633718300100444168) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490593) (lf 7969903257133114802212) (lf 141302345490593) (lf 141302345490593)) (lf 3178801))) (node (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 3288670217) (lf 9371864818334892130348) (lf 3288670217) (lf 3288670217)) (node (lf 120960038027460) (lf 7453250294686092181516) (lf 120960038027460) (lf 120960038027460)) (node (lf 69826438291535) (lf 1071967769371213898) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 945840594210685075) (lf 1144040758250029158) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 16040583343) (lf 8486340043499488362550) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 7969687076654419230742) (lf 52232775720983) (lf 52232775720983)) (lf 17114783959)) (node (node (lf 120407060603027) (lf 1116994970222805016) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 9371972930014716657754) (lf 34638576050203) (lf 34638576050203)) (node (lf 990912328639266970) (lf 7969903251635556663322) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211535)) (node (node (lf 15235063971) (lf 9150666010240467468316) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311491) (lf 6125057697579801018376) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007363) (lf 8191264187117543702566) (lf 15504007363) (lf 15504007363)) (lf 3522881)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 7896026211044618059816) (lf 125906229469349) (lf 125906229469349)) (node (lf 12027736550504854511622) (lf 8191264170624869285896) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526567) (lf 7453340386469849055280) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385041) (lf 126450682494983) (lf 385041) (lf 385041)) (node (lf 12550774955) (lf 9150666019036560490540) (lf 12550774955) (lf 12550774955)) (node (lf 16040845519) (lf 675621313334919188) (lf 16040845519) (lf 16040845519)) (lf 140203773452495)) (node (node (lf 954862087519248516) (lf 954855485616750616) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3959857203) (lf 8265105227498765598796) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 792716004769005590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 88521223348365) (lf 1144031961552699416) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228341815) (lf 1103492968507588616) (lf 4228341815) (lf 4228341815)) (node (lf 69825364451415) (lf 855771895499833376) (lf 69825364451415) (lf 69825364451415)) (lf 3293467))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196643) (lf 9150548923247225389096) (lf 96218610196643) (lf 96218610196643)) (node (lf 13289160840) (lf 666609716033650700) (lf 13289160840) (lf 13289160840)) (node (lf 62129454243881) (lf 999895881279586352) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1140957193) (lf 1035926877187244043) (lf 1140957193) (lf 1140957193)) (node (lf 97318390243469) (lf 9150503893848021368884) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430150867) (lf 720657311219318804) (lf 14430150867) (lf 14430150867)) (lf 679987)) (node (node (lf 1677910037) (lf 1026915279751708696) (lf 1677910037) (lf 1677910037)) (node (lf 7986405415) (lf 8486511196778003169364) (lf 7986405415) (lf 7986405415)) (node (lf 12691900407449987498008) (lf 82470352060438) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 17249067257)) (node (node (lf 6375612447) (lf 1117024657037197336) (lf 6375612447) (lf 6375612447)) (node (lf 4228259873) (lf 5682227753418909384712) (lf 4228259873) (lf 4228259873)) (node (lf 1144037465621446862) (lf 8191327234213792120864) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3391859) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 7527091331768779194412) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504387) (lf 7969687071156861091852) (lf 14698504387) (lf 14698504387)) (node (lf 15973761194) (lf 8191327250706466537534) (lf 15973761194) (lf 15973761194))) (node (node (lf 792721505079361672) (lf 1035945568885194763) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228243495) (lf 9150593965840568942644) (lf 4228243495) (lf 4228243495)) (node (lf 119311307530389) (lf 891794097059708948) (lf 119311307530389) (lf 119311307530389)) (lf 8121147479)) (node (node (lf 5972959257) (lf 1144013269854748696) (lf 5972959257) (lf 5972959257)) (node (lf 450585) (lf 9371972927815693402198) (lf 450585) (lf 450585)) (node (lf 1558297154224209946) (lf 7453232287984164061210) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211529)) (node (node (lf 123156108116112) (lf 9150395794262824747036) (lf 123156108116112) (lf 123156108116112)) (node (lf 15235375299) (lf 8191029983444245594120) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714764448) (lf 7453250308979743342630) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326257))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 8855392013067104190508) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 855760901994168332) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332299202606) (lf 122052770775120) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 46732801155093) (lf 810733698323546136) (lf 46732801155093) (lf 46732801155093)) (node (lf 7583703085) (lf 9150611981338590085174) (lf 7583703085) (lf 7583703085)) (node (lf 103367511432038939215151126) (lf 7010483406417541988374) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577650871)) (node (node (lf 119857237680274) (lf 1080976068271767576) (lf 119857237680274) (lf 119857237680274)) (node (lf 1414164371814563866) (lf 9372063002007264231514) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 14832853197) (lf 84669375315994) (lf 14832853197) (lf 14832853197)) (lf 3326223)) (node (node (lf 1017906985415508131) (lf 7527046293573482151976) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 13758931077) (lf 7453232278088559411208) (lf 13758931077) (lf 13758931077)) (node (lf 1876069) (lf 8191327237512327004198) (lf 1876069) (lf 1876069)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p35014 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27861d189e0a04f10e423b5025893a02ea811c54703c940862e181e48ef3036c05d477580a602b402987750ef221d4433875d0f1e01940938259066a093a80fc07b1f154076400875c8eb7014c03e875b1ef5406e1e5844ea033001c0324f659eca02b280bc2d91e51203643b880ca02b0b9405d5013867208f2808c053015a1dd443a875d00d2001c7ed500f861e02ea806c7210b513d9e0568f670251402e2a385e488cf119c255500980be0b9c05d4ffd838601e47fe50078b8612a2802c0490135400e2e184aea0030d0479d4fff81ba02ea7fec0e706823e2a7fdc29b002205b27fcc0691fef3e343e74fe7819212247f34f7b8902014c7bd4ff580a6106a7f9c0ad0eea21d440884aa9e633cc40564ff19f1a01a2033c0530012019a3bfc77f01593fbe39083a68b4b17242d24fed8096024a7f5c053028604a27f4c5c91d553f9e13d875580a61d527f2c4fb091e1d6c20f4fe3855a0a527f0c77501593f7e029806c9fbb02b43ba88750eba01a27edcf2b046d3f660a48f3a9f973f2c056485f90f2217c3604fd780a6097401780649e473c8c0364fd58286031c13182d31e753f4e02980669fa3014c01880669f9f17242574fcd8d460c6a79dc0531eda20e43e382350022001c79d4f6d80a61d943c98f6c9ecb3d9411d4fcb8ef61fbe42b87ee9f930a9c1894fc781ce070403d8377068205b47dc8f690f353f1641c87d29f87017428381348eb307143ac480b8fe6202a7e0c4830ef93efe0fa822a8eef1ddc0564eab815a12bc75587749f7b0bac35a4f9f805a014c063818900ce3e7c0814fbb81ae0c4a7dcc0e7024d3ede2c98b829e3b017c78e429380f60a4a3f2c8790fc93ed67b487b09f67215c3e8477390321fcc3b94fb1852a020c7d7c7d310721dc27d6c0d7057e0c4a7d5c0d7057e3e1a3acc75910313ea641c87569f4f0b9c1274f1d85ce3c727d2c87f105b21e44164fa39ed21f3a3bec77d0159209e41388451105207643c881c9f431b8c2cc87269e4303b40c2487d81aa3c8243dc87d10f63c227cfc78310ee1d7a7cec0d900e93e6e546859f15093e6619482049e8b127c2de47bf81a61efa3e6c0ad1e8a1f327cbc8750f953e560f6861904793e4e0568f651e513e4643387c29f1f1ec47c6c8670ec13e2602b82631f113e2e02a80ad1ece04ba3f1c87d0fc53dae3e68f6b06053e2601680648ed721dc3b54f259e4a0c0a7c3c04901253df603d805703da3df414a87c11f0b21dc3e64f659eca1f0a7b0c0571ef91efe01f80928eb7202c3acc0ad0eb61dfa3a7c7bf0f8e1d3c3ac875d10123d82402c77901591d5605687750ef21d3c3aa875d100a3d867b080689f07219c4024f818f7e3df27bfc7c7107220227bec1ed046d3dee1e5841a9ef30a9c23180969eef067c0ee4f75879613ec2104f7380aa00ac05f8f7182923d6a7b7c055019209dc0a480ad0eea1de43a787550eba1e3c7b6c065000a049a7b5c8770fb13d8e7b180ac9ed3219c3c74f678f1e3d9643387789ec71dec76781268fbb1d643ee4f618012106a790c19f1e413d7e43a878a9ebb015401780c702863d6e0328f23815a3c8c3ae4f5990ae1e727abc2ef07693d5623f80ba9e6f3cdc3df4f53830e07727a8c1c1024d3d3e016815500c93d3643a87be9e97016c03a4f4990ee1e62400c87510013d1e05687991e8b21dc3bb4f4385d20ed2798cf310ef93d0607581329e7f1d543b0806c9e7b1e4442b87c49e77049c0328f398f163cde43a875c9e6b21dc3c14f33865200e41024f31846a3cbe3ac87c69e5b0ed417983529e571f1c05687590ef9029605380a51e5307b411a4f2781e20612792c0ad0fae3c8e43a87749e43011c0494f1f80be0bcc78ec1f3049d3c6e02f82f303e6094278cc0b107693c5e36d87251d2f3a5c3834f1589361702789c7410d161ce2788c6d507f616242744f0f83f61b3a786c1d10b9d1afe1be86bf0ab93c2e046847c8323059c0c84f098db61c9a783c6d7065d1c46368854b0e213c163798eea9e071bcc77f4f018da21d143854eff8da21c4277ecec9004d3bee2e784b510823be640f84d69def01241164ef58dca1c9a779c4b709ad1e9e3d3881f90de207a778c6d10dde1c32777c831108a1fa2415c87d10553bb606e83129dd71b443854ee98b0e06ca773c4fd1dcb206c411c87d10453b8e3758533024a13fa770c2ef05493b7e2bf845908ed21b6436886f1081181e36986069dbb1cfc38642b983ea0ae41524edb8a2e143c07b4ed980b6036c14280748a4b0f5c2924ed781d6045a389c7470e253b561c9838c9da7126c28b85b89da3201c767c8570f213b361c8832c9d9702dc0134ec983ee1b3a763c6ed0de216ea762c0d903b93b0e35a86bd05d63b0624f80ba9d7f03bc2684ebd8b0a11e275dc6ef0e213ae61e983d50d9d20d643a88349d6f03ac08c4eb58b0a11f2759c5530e253ac636887128e1f1b44376870e9d5f037418c4ead90023aae43a88109d530bac3504525892a118228fc5250d96147a753c6d7043e1832752c229042a009a751c58d07361c72750c58d0e393a7e0fc82a48d8f1b1c74ec5850e393a6e363810f065d3a663138e8a9d2f21a474ac87d10f53a4e07a817e9d233a445a0852d16b13a46298853716693a3e26184c5004d3a36190839f06f53a2e0fc82ed04ad3a262c984bb0ab5) (ReplayFast.packedGroup 6 0x1ece42b87b28ea321dc3a847ff90ee1ffa3dcc8770f711b0643286c08ff7218c360475790c21b021e6c7fb0799005e3ab80168ea71d4c00b47518ea2005a3a6c74d002d3e7602b90169ea3039c02a8f509f13034c01f8f4a9dbb017c7d34ecd80b63e7275dc6d11db91c4e36887129d371b4475d46098da61822198c6d706613a6602f8e98849f017c127425780be095a129c05f04a5094602f825084ab017c12a44eb8daa13aa09cc05d027104de02e8136826b017409a460d8da61832305c6d30c1513c636a84f089db1b5427644e98daa13a2277c6d509dd0cce36b8332865b1b5c1964e8b87323a6a386c6d10e191f2e36b8ecc8f87017c745478b833e40623c1c2791bf10cbe18181571bf106be3a1871c82af1ac46f9413d80b611fc05d82f71bf6121c6f94133827a06bc6f381330f22387a099ce0903da359c03c8e1f05a63d04668813318f6030c1558033031a3ec2099cf4119a2359c1978c0d005a387c06480e51c1207b403c82d3176a01740998139004200640799019030e1e2c0e28e550a0e146472986cf02ae3e243ae875f10ea21dc3e58783052a040c15382a90bde0c941188dd08f1700b413180c900f20b4c02b878b02ae394c28585071c923fc472a478b819207b403c82d31f121d7443a87cb1fc50cbe7a08cd100f2382470f8bb500ba3fec01f8139203200847ce81a7034a3ca43c5832f038a1f0c72a81590a0e394a794c0d11ca11e2e02e803f1f3a09647fd802102723d0466881ed05a6015c5da832f0f860564729850b1ca239243c58e568f8700fc06a8bb5052e0a9c15480971ba21d8611883fd08ed0a5e12c81ed05a6015c14a87cf10ce1f0c794836106ae07944ae87471d6506be09e81af0ec2414414b903ca09f0a9c1928ff9851a08aa14bcf4105aa01ec14b8ca91abe2f9462d802d03da032413182ab1ff20a5214bc07b1e820b540e18377052e07b414d87cf10ce413a829cbd3031a2f1214bc07b18ea331415580e5031a0a5c7d9816c9e8301747a04761835e1d84828cd651bc240b6703807906ee0b7c0f6902c8ec31d8481e50498bf6009a7f8c48f1fb91d860d7813d1fe21d82816c29b0f9e219c8244f3f81921e660298f3f0f9d1d863cc85a100ba1d847a0902c9e9f0efc5f7476185aa01ec0f6837705361f3c433876100ae03943cf818917de03241318f4ea05b0efc65b4ff1835e04f48168ff0a09f0b54824c7c300ae0ce481c8f28a08703247c4502d83da01ec16a805d0266008400c80e101d640b45d48be519520324131802d203206947fc8295065e0a9c1548d5d046240ee2f786629ff3015c7fc502d81aa3d4c3cf4ff1835e04f45ff8d5f00ba04cc0758cc504ee00b4070837703860324029807b2032061c0b68ff10f35406606a81dc835f04f41dd8d65035e37827fdc05d026506be70382df03da40dc02e8ec50266061c070879e835b06bc38d81ac9fb31214708470b8a961c2a7e5c5171c1d1c2e378870a9f730384075879f1f533ea40c5818918793ea6635818d196d1f4e03d837705361f4c41c87710f3e00140414f87852a1f4c41c87711ea6020a7c0c1871d891e7e03d81c306ee41240b64799877e36223c7c5c91bed167603d87b30f5e215c43b87d10f323fea09ec13d0f1e379c70f8d671c12348c2ce8791878236722cec1ed01ce070403c82d300ae1e4463d82ab052a1f3c43387c3067a16723c8c1ed05a6015c19e82611e521f1442b87c30f22219c09387cf027e0a54668879d854e21f23c7c3bb1aca37847038d1700f2070c1bb80e705be07b414d87cf0fa6219c41c878f0f3e10c40b681cf030e3b146c7478b890640b22d0c3bf1aa516761308f288863070c02b83411f7104f609e90431acd01b6064806c85f7015c03684310eba183c43a8f80827b3ea47ec8de11bbe2ffc6af8d11206a04f20efc07b05360a5c0f582a71f0e372a09ec0e703860324029837700f60b5409e817302da061c2ce8df705f6050c6c480d503bd0bee0e180c900a60ddc03d82d51f721e2c3c8887510ae1d742d087d105f60a5a2d0c05300f63db441c87d320320a6a0efc14b03be37d22cec59d1f1604bc2d087930fe20e9a2cec59f0b3a3f2c1d3413d80a601ec3cd879d10ce215c3c787d11f720a5c0a1813d054e362443e8cc49fb33ea481a82df00ae3f645f28d651ac233d4064826300f607b40e38fd51e523cec6a987c3027a219c65487cf10fa0a9c14a4fd985be015c03c8fd906ee07b414d87cf10ce1f0c81d8f289fb33f6470341df8baa077a826c5d503c1412e03084309fb30b7c0e18d13180a098c7ec50499f660a6a822c4c70aed3ece7d9879c9f533ea48219035208a411e1dd8de08fe320e43f8504583860b7c81c83bb180e345c63c8149017e3cea7ecc0c91fb140e61309038a087379c70f8c0d1a460b4c0648263029241060e0903f867a3cea81ec3bb1c0d1fb616f81c306ee3ca41d387c310ce1fb281dc3bb2073099c603503787760ef46c7503586720cec6884fa99abe359c5f28d6519ea0b7c1318341019205240e38f3a95071664541480f8fe6203a76cc0431db101d602080748f2f21d43cb47c7802e3ea43e3503381c604ec09350318046103a817c021030940b630b8fdaa05707cc1165029885a148a809c2e706351f363e6829a8ef7015c80940ad8ef602b27e3c0571f8d)) (q (ReplayFast.packedGroup 6 0x1df40e281c11b66340c396871d0b0a15fc23a8ed31b4e36a401d83c70ea51cb6396838d076519d623f867520e302ec17b8db68fb3417468142ad842e086c6da83570c6e255a14bc15702660a5c5e982ad0fb139ee17b872b07691f667be8bfb20de2e7c0f682d1052a1f3c7c28f910fb208d4181833520e2069c73d5071a0de01245cf80d503c602542c28e7aa0df012406a82c3034a024a836c73520d70bdc1db4e7b8e3a40cc60d86ab18450a5e73d8296a0d31ac469b4e7b807e035415380970f7e06940d3805b20be11dc1f783fd20c2009c0fb8662977700fc3df81a7034a015c03d8bbb1a7a3ff419a83491f3a3c1c797876100423b2409a85130a22399c73d9067838a4196247877ca0c7185c20f506180423c1c118505f85123e2282ec33d20b73e7479e8f50a0b30bdc05d46af85ee0ec214bc15703da0b4414a8f850fb20c0c01f80d500f61abc5dd8296a0af34e421c8d2c852f3b347628297034a3c1a823cf5f1ea13fde0b68faf866a3ace1ba83b087ab07ac01782951fee01920abc15707a91e0e01a81eb0e27020c7d7829487ab0f046c4432f854e061c3df415785a204cc3898c750556030c0ab904704b203647fa8cc5031a00cc04187691f2e0a540f58dcb00863d2a0abcc7501860aac1688157198a063401980830ee21f74197415798ea055c5ff802b0f06372c06182ab175e0b4482c80af016237cc7598d1101d63d0409a834920ae03ac02681e11d6e12fc2c185411d921b3c27483d5004d3ace01581c102923acc81e8485090e0cd46fb8dfb0e6a0eda82cc02b03ba415e0c380831f2a1db20abc0c305560b4406c8df903ba061c82b8f97052a001c04187710fba055a82bc0c30fae055e0ab8302a0ab3ce403250519fee01a23c1c0c305560b4401a81eb052a1f3c7e28f8d0f761dc41028083030e0d940328ec517fd1c4e3c18712a08f09dc5ff471382661e2c66280d5175e0b4403d9019034a069c3898bff00a60324016815500ca3e340f2871d0bae37cc6fb8759838a121440247139be603443c58cc501aa37e40ab871302b237d421b8def00b237cc09e82d100f607942e185d5095e1d646fb47139bf22ebc80c81a7034a035438e81e50bb61c4c3a48df50e0a26fa81ec0651e723d4281bc6ab090e12aa819c2f70e560eda387c73f0e1d40b63a186f70b5e1cda80dd019034a069c7fe50178e8a3ac27fec0d5071a1c740f2874307651d8606a8761012d3df616882a91c3f00e43c8c1eb06520a5410285a18f761f3a099c1331efa16843c88e1f1aca381c63c81ed1ffa363c0c580c1201b0ac43e94ffd9c3e07b47f38ccb05b60ddc19a829b0f9e3e4411a825920723fd606c80411e953f9e0c68fce8f231e447f34feb831a331c0758fda9fcf40f47044fe381860b4c01a81e9056608d43e0876b1f02020a3c8cf7d05a61684099833503da1e4462d82ab1fc60a523c8c1ed05a61e447f1c7cf1f22098411a4fe19f223e723c8c29b052a0ddc1558c7a8b433df43c885a11c3e40b46b24fb182863d422d0c5a11f613d3e11a8f2f0eca01a2794d0430f16331a2d0cf7d0f2204cc19a8f290b4230346ce82631f3a3cbc3b2815b00d916862d082631e9d16860f682d3066a3e743e08f8505360ddc2d04fdb826a3f5637f834e9e5307b416983351faa30341318f9d0f823cbc7c28765052a0a9c43e8f2919a13f5619a903903da0b4c7ce87c11e5e3e143b2829b052a0ddc1538be510fa32a4794c15520851e467948791206e387a3c8cf291efa04cc19a87911b160efc70447918f2216846b3479184c21e427e7c0e50f3d1e460f682d31f3a1f047c2829b06ee1e42794c03f1efa04cc19a8f291c3e359470382db06ee07b414d87cf1f2208d412c8ecc9e533ca47d8c3bb1c113e9e0688e109f3f3dfc20d4f299efa00fc09983351d9a0eec01f80d303da0b4c12c8f9d0f823e1414a82a7012e118c3e488191e520bfc0f285c3096239427cacf8d00d13df68238de680db014c036477580be1dd23e9c2db0fa53dd602b8fda9ecb015c7b24f7380fa3f9a3adc4890eb51d3e02c874e9ebb06ec7ae4eb380ee3dca3cfc2db0f3d1fb602b87ec90f312147e7487780fa406a43ac493201921be16f8ffc90cf01647ca486589163dd2431c0e51f3d21860dd903290bb06ec7f5485b83763f5242cc4831fe9215e16c8f7c90a71b44759406980a601a2032c05300c901ae029806a82db01e40b6423580ae08d2043c077010d0a6603d8298852b01ec14a416f80f205ba0b9c07902e5107602c841c8837016420d408380ee020a225c07d0895106602c841888430164210441f80b2107a0b8c07902e108e602b8238847b015c11e423780ae08da11dc057047504be02a812e82530154094412b80aa04aa096c0550259049e02a8126889301f4224444d80fa1132042c07701090a6e03d829a889f01f4227470b8da21c2a03ac05d00e9209643788248f4b21e43d2475390ce1d4a426c86710991eee43387ba8f0b219c3c2484590ea3f823a6c8750e991fe643a88528fef1fe43fb47eb8ff21faa3d5c7f90f55210e4228842906321144184821908a20823d4c8450f510f3642e83cc9093217442447f38fe6216a428c7f310a120ee3f9883a90331fcc40c483990722162427c839109d1ef641c87bc906f215c41b482990ae20a23f0c8570fc1) (ReplayFast.packedGroup 6 0x410e23f848701760bdc71a50378c26185c71a90731c4d40ce23f848701760bdc70c46c18fd61b02810c2f70d413fe6084820d004d01b61e0806c99cf11fc670848720b2339a7f0c48518461cd460f4faf866a0ec27c3c6630bde17f4118406d82ae098403642ad879e412a052c2a7012d01b60ab81ed05a20294064806d055a31ac155802b052a1f3c7c6877100c90ab603680a502ae04cc15680b1019207b41688f871f5e3f847fc82ab0056414414a4ff980ae01ec0b081491912313c7a080eb066a3f0c7ce8c8b0eb33e443ac4faf83da0b445d582ab1f5e3e5c14a4faf8eba032401580689f0f03240f682d11f0e3f7c3ae8f4d1f2e08d414a833505563d0483b4f8785a22eb43ae86af83da1aba5d6c0c9208601940158c3c855b01b40528157055a03240f6805705a201ec7c38bad02c205246448c4f1e8203ac19a81351f863e742858c8b1e5e419c6414bad83da3e1c0649077175a3d02156c06d014a055c0f68f87187a0ab419a8f9d1e5e1d945d59042855b01b41564f8781920b4403d82ab00563e1a5d5c15518790ab609981e517560772036c0a50192055c168806d055a1dc603d8155196e015c0b081491b62340c0758ffb026a3f0c19a850b1b663e746d481c51e5e4192156c06d014a03240ab81ed05a204cc15680b11fbe1d74357cf4d1f2e12b611a8faf05350ab60648bad055a36140248771054e025c23181ed1b5e03241688fdf0eba1d9c7cb8819053612b41ba86af1b6d2eb619a8bad1f393ece279860f20952eee0b68fb3053501b60528157026603540368f7702aa03545d281611776338c660906f2032069c0f285db0e392eb679787651fbd12b6064903680db12b45d68f2f0eca01b25d6c04901aa1dc41538093030e21f483781ed05a208d419a905d00c601b43af8f35175a3274072802d1e7f0d5c0814bad9ff600847838ff88ee307b41688f3f052912b615681ed05a22eb43c58cc120861d747a68235066a40640d281a70cc240cc38e42ad81920b4415483d4814b055c0f682d1026602942568771055a31aa3b8c77101a2030c643477183da0b443b882ad17891dc67f080d903da0b443b882ab191a1ac483a87c10f923e1440c885105360dd41b781e50ca2170c30984af191e121417b8c8b0e6a0ed27f0c1ed05a2321c156c2ab055912b60528157026612b45f78fe101a236ba7f0cdb501a600fc02d81ed05a236bc35882c3054e1efc04b84631cc639dc68180eb1ff60cd47ce87c9103212ac23f848720e139de02b807b03820cf40a68f9d1b623cbc21b877d090636a2731c58d196e05648138db0977707b416882a9055920a67f087ce895b02940ab84ad01a2306c068905f0ee20a9c43e9057105112c673a86170c26398c8398e76895b035409980a502ae12c43c58bd31efa2fec024906f2032069c3b882a7012e04fc0ac8bdb183a01742318b9f00ae0b4403d8c1b17760cd47ce87c91e5e20648348c230d56121c81084aca0d30bdc05d847f093e1df40e28c1e97773fec09c80f320c21434367860508ed12c6099815720be1dc4153803f01aa025c231887d05a23ff40908bbb20ae1ac41af8f9d0f92206481084b0a0af1efc0d3887d20de035401f8ce102b207947398f070a8e1d8401081349ffb07b402b807b10523ff4072813f02b234f482b8d39007610dc6988617078e414e3e38f609ffb015c03d8c9d03820cf40a68f9d19c63cbc21b877d0906336a5dbc61709063dd2414cce1027e34da3b8c1ed05a20ab614a87cf1f220d7c11a40a5814a034406182ad190d1cb630b82fd878e106a156c0a501a236bc15680d118350ab617e813302ae417c0f682d1052a1f3c7c88235066a034405e81dd034e0ab229fd05d1a6d105e37b8736855b41bc5db8ffc814b055c0f682d1026602941568c6b05560a543e78fc51f221dc411a8335082e41747a08d02882f31ac7d4872d196d0ab60f6805705a201ec1568bc50556215c14a860f0f9e3f147b48f910ee208d419a853f1e822f6c0e080e702521df4279841708fe306482583c5079e005c01b8c148a7f2f14829872d17a50ab616880d920d20ab41559077191a03ac83a81350f8a13cc41481e50b86151c64487050a7d0ab60f682d1052a0b0c3e78f91046a0cd47a082aca0d3036476290790556323483481e50b0e06d438b839910a61af44df836712b541d606c805b20e941e60f682d1052a1f3c7c88f6b066a08d283bd05d189d41d67b086130c2e323c641907385ee4092834c6b1190d3dae0f28bab8b0e06d41ca86af0cc11cb60198082855b41748348d3c814b055c09980a50f162eac5f782ad0f7e06a40d58475871a1c7473d8660855b3e240f682d1054e215c14a82c30f9e3e4411a82ad08ea06a41624475858a1c6c1cb80d3008e025408f829787f611da052c15703da04cc14b8bef01a600fc05282c3054e1efc04b858d03621c5c1cc84748ceb0ff430344758d7a256c33183670d921c344df42c385a23dac14a40a5807e034c16187bf012e16340d8839505fe016c0f6805705a201ec42b82950cea1f3c7e2877d1f2202940e283351b660ecc39a8660858732dc7be8d8503da00fc069805b00ae0b4403d82a70586215c14a87cf1f8a3e4411a867508ea1df404a81c5038206c46d98d030b0e16047698da90c2e36d223ac33501ca034c02d8bab0cea))) (q (q (ReplayFast.packedGroup 6 0x31e40c582d903da38cc7608e270c2e3d847ba87c10922123c7c28e351c620a6c17b873506ea0ed2760c437086a38b47178e250b9611bc01b81d9010a1dac3d74dcf9bc206e402d81ed00f20b640698f7c82af01b46f0815709a709a4719415780da134c0ab8bb398f203147164761855e1e420abc4d3014201b47038de11aca417468b80d90266016c0f682d9176600fc3c5901902ae332c0c381a5034e0cd41a480e51e0e3e743e087c91e6a3e144058475052a373c15387611c6600847649037026a144c279841f1c4d134e0368e071bc2359482e8d17026607b403c82d91d8231e47f88f7f015207147188e3320360cd47ce87c10f923cbc3b58f351f0a202c428829b02ca05a42698ccb01d604d4279851720c6389a269c0570066005c0828085078a134c23183e51c4a10e421a840f1c5e389c2ff87050c2e193a80dce3301b2016c6f081390a32141c28b837b206e38bc77f86330e0a26f27f8c0410086332c6e78fcb831a1e0a7d3c483090a389c28b8e309eff036402d81ed00f20b647bece33206e07bc7ba4ec180da381c6f08d6520ba345c06c813303da01e416c8057176600fc3c590191996061c0d281a701ca055c19a83491f3a3c1c3e08f2f1e6a3e1414a82a703de1df40e28e3108ea373c3b080211d92144409a4475807207c6194810283df410c71641579766406a036c13302ae015c169806d1ac201e413081ef03e23014064815b02c205240aa8d8b1c26344c663878b01d631dc09a8fc30056142c70a8e0f038a3fc2159c75d00d107c61308d6100f20b4c0f88d8b019a06e40a8815f028a331c7098d1301d604d47fd8fc30a160cd470a8e0f091e3ca47b241f19f4e03641308d6105a607c415980a9038a070470a8d1308ea385c70886b103ca170c2ea84af1c2620540ac8f91198e08ec07586171f9604d2159cc7701b209846b0807905a6015c1598d1308ea385c7608e0f086a3844706846f0d6240cc7f94ec19ac201e430b8f7f1ec911d606c83351e8204e466381592046384a159c07905a6015c0a68e130872383470b84371c22383c237907483e3036413082d3007e1e2c23a8cc702b2384c21b8e171c22383c819861703e208ea0f7c06d03de0f046c541ef80da3e9c0ab806d1ac207bc1598c771efa02a40e28ec11c29416611b904f802a106a810c49f20413b061308c05005601943ae8f4d10020b4c8208d131d82006409a8ffb09e6145c19a8e0f046a005420c4ec184c2301401580650ebe3cd43b5875d1e9a200416990411a263b0411a81e7002a00440f48dcd209e331c075813509e6145c20c8e0ea09f3014015818d0206413c0414fe3831a3e1e042866f01053df602b82d300f20984602802b00ca1d74422847f1e9a41046898ec10476183c7be81350046412c7078f7f890638427becf7d1fb238527bec5171c1e3ca630b8e169d83301401580650ebe3cd419a8ffb1e820384663818d1e7d0ace03681571ac207bc1598132975b0b4c30986a90cf518561e6875685670b4c1308c052082344c02e80d50566071470a837b1c323ca43c590190eba1d7c66381871e9a3cd4072802d02060d5c5d6823a86f70bdc76042ff80f2015c01480470092012c0328cc71b9a38343af80e503d20ca479a87b90ea2041c1f382088567035416982612082344c02e807900ae0e74794878b20321d743af8cc7030e1e5c4228f3501ca00b40b7816d08fe040c08284b701760c9c17b837b1c321fa4249905883df04cc0ab806d04c2358416980d903de31dc1598615015207140e08e151a260bfc7a080eb066a04d427985171c1e3dac11d8f799efe107a17fcd6118ee036413082d3198e03940c680331c2e3de419a8f6b04761f043e4876b1e6a2144041810305fe0d9c3284f799c2e03645d88ffb027203cc28385190d9e384c77f8f6b0e0a17d44de42b3805201040218cc71b9a03940c682b30652020c08187850ed91c4e2fa86308c2b036403681ef0266055c1308d6100f20b4c70886150e263d0419a8f6b20663d927b5c6c11c2d1c4e03c82d300ae344c19e8f511d9e40cc056461581b2098430a81dd03ca161c0da839b07323e1a360c05b0c26185c70c90731c1d18566b08c77198e063406c8dcd058e0acc7f188fd066a3daa0f7c0d90266055c03682611ac22ec4169803f08ea07bc0549019034a069c70b838d1c2207c411d871d0c2639ec70c41f19e9a1f5c3e488190d620c0c7bc84aa83df1e2c66380e501b201e402b839d0e2608d411d800703e207bc7be87771e6a3d2480c81871c2e05bc0b681050c2a0dec25b86c09efb016c23f80bb05ee38645d6c6131c2d1c4e06c8f2f0efa40cc708447597620cd480d406d82ae0b4c0f6847505560a543e78f9100da09841af8f9c80db055c0f682d308ea0aac14a87cf1f223e34061807f00da09847ce83c1066a0cf46a98cf51e8232a45d6803317ca3e043894475878201b462d8d5302ae04cc3c5826119523df46ae906f175240640d38474a0f3172c7ef8f8f9f1e076283ac6b109063fca810c735204141c619e8f508f070abc3c1471385561c4a0abcd5f02ae377a833c5cb03b1417e01680c7037201e416c80650eba417c05886aea087410c24180611c4d417e06582d900ae01943ae86af108a02d482150599062156a819d0330906018470750579d9208b2828c4fb025d) (ReplayFast.packedGroup 6 0x1ec02b8ec5181a0ddc0e1829b0f9e3e147b48777086211fc5ed87b580ba02ea3c7d0711a4516960e181b91b3904ce0c387bf01262fbc023818917a5040e3da806c800301b46ef8001020631d46af8bff026602fc01585a50ebe1dac15880828b4b02fc0158fd28267061c0c58d89020f03740ee410380022ffc036810704b2040c17482711f5a372a081ce070b4a041c12c806d00022ffc6ef8d5f175e1e3c0cf8cc5005a040c6f38e250265040e07281df0f3e1e040f381eb0206372c1928e308b4b041c036800117fe061c2d2478f80022ffc083806d0b4b3eac099c2711b95041e03680d700022ffc0298d5f00f2377c5d781071b1206e4063813303e2379c17485a5005e00b46e58cc51f560afc0d581a90e3a37cc18c86b31fbe37ec3ae82dd090e21122d2c0c70372014c03c80650eba1d8c7c68f5f0f2e1ecc0ec85a51a22039c7fb8fb08b4b017405d847f100a0b746fd837b0f1e37ca14cc5890e3907c60ef875d00ca0014003879e83bf0ddc16d87971f2e38b4008829a8267031c0dc80d7030e06247d58cc51b96011c0f5802f01260194153875d07aa3e5c41a82cf01560b6c16e82991bce37ec1ba8167076a1c7c39a8df70b4a37ca083c06d01ae00045ff8ddf1abe2ebc09981df1bce0ba47128dcb005e07c404f8107033e33143c882a70f3b0a2c1894107805e07ac029806b0eba041c7cb8cc50f3a0a52712c2e901ae3eac83782bf034e0c6438e87411c4907c6032875f1e6a07740cf8cc501ca07c20efcbff03be067c66280e5005a38b4713879a9c63012415f822a9c5b0ddc0e1816c826701b406b8f52820f1d7c3dc8f350eba01e407283290e9a08141048107054e0f9c09941df97fe3eac6e5802f01ae0b6c1bb81df0f9e389e7c6806a8267024c0258dec800301b400081331db2372a712c38d0769381e6c483bd1bcd37867d687b585d61982099c2731bf100060368ddf026600043da4d8f857a198c0fb85ef1e0e08ba3dacd8918ea03046af818b03723b646e581eb006a0abc6fc80830eda1dbc3dd87b3040e07643018ded08721ed2000c06d1abe04cc0008d889acb0ba425347b59be6172c6fa4789852a3e147aa8776800300042d0c0cf1be504f60f582950b42081a000c0db1db2372c6ef83bd1bce04f40f58df90f1233140dc800105ba37ec6658187035606a476c8dcb03d6036c01f813d00b62ebc1bd8df71be617240ec87af0f6a3e1440c84a908c6025c15382990e3a0dd473d4ccb807e036c76c87bf012a0b0463cc8a5052f162414b48a5865a047a3c5c6a10bea198a000c0db007e3b646e58ddf077a379c09e81eb1f1237e43c48cc505d206e403c80010f7e025c0c381a90f1634440758135065a047444fc543097e3c423c5c1b900f2015407380ad17763b3c1ba8faf1ea100060f582a7061a0a543e78f850f761ddc00088a5040e18dc33185f5113d1e2601f80e5031200e419484750f0e1e243de8819040a08241538603012e37b423184391bea37cc06785cb0951055e1e38418826701b46ef8d5f0266055c3c58c748ec300cc3b04c078d0e02ea3c5c2e901b63b640ee81e51b96061c2e1878b176703146f9478b855e00d40f587830106029c05582dd0eda1da46fd8f690f763e5c41a820505320ca41ba8cc507620ed419a871f0e6a3d446fb8d110b4e03ac269c4f30269055e17481571abd129e1428fac866f0ba406d81eb00721e4415387bf0632061c0d281a717761c741ba87410769055e02d80db017611fc01f8ed903ba07946e58187033e170c0f58cc51be60394194803908ea1e1c3c487bd1032081415380970632118c35184a68267377c6af806d1bce04cc63a81571b960cbe14281ef80863b320abc1c306ee0b6c03c81eb006a0abc14d87cf1f0a1eec1038df90c0637b421a8def1be6016406284830eed04ce6ef8d5f1bce01b476c8dcb026633140cf8ec4826707ac16d80e500721e7c197879080db04cc0368de11aca381c02b82d900f2055c0f78c072072056c0b0814902aa363c7178d1719961e2c7a080eb18f20cd47e18135017e3e74718850b1e5e07148328e2683df37842698de103de0cdc7be8d8e866f0cdc5d941ef9bc2381c0f6807905b207bc6c781b902a2057c0a28ccb1c5e345c0758fc3026a38c42858e331c4e185c2478f7483df378406c8ec11a2e07bc7d38e271bc238b402d807905b238940e28e3106f638cc71a86170d4e40667b08ff18cf63f063f987c89c4b016c0f682d91c493e9e03c82d900ae10dc717815919963d040758335026a3e7428b8f2f1c6207143be4ec180f20b6402b81c1029a0cf47178f9d086e3cbc7168fc11c4d38967608e32866f034c02d8e0703da01e416c80570f16332c07281591c5e10e421b8e251c66389c1e3803b206e414a0abc06d1aca381c6f0813302ae301c81c905d1a2e0cdc6c780c7037201e416c80571fbe1d747a688451f3a0cd4716905f1f4e332c7bfc0eb026d0cde19b8e069b9f3d347b04337866e032c716433f805a01aa19bd05d1a2e01740f6807905b2015c7ef875d0ebe3d343b58f351f3a3d8419a833f066e3d0466580e5005a1d342f58dcf18f20634082808509720f943ab83cd0c2e38ca6e7c0d5206e38ca0abc06d1bc2134c03681571b1e381c0998dcf1efb033c7164ec1a06e3dd26e7cde11aca363c0dc80791b9e)) (q (ReplayFast.packedGroup 6 0x35e43c48f9d1ec20cd430983b70e6a35f260ccd5d00b63b140f281871c621d0c3c18c5b034a02ec70385b106921eb634d873689471f4c06d82d903da19e405481c91af2128c3c4c2e90f821f247c287f305360a541ba82a7076a0c6438f87350d4619f46be467981b63d52251c33d1f39078e17481e30166036c06b80dd178a2fbc60d818b09462f6c3c481b905b21abc25687ad090e120c24281d91846306460f85c30a2e1cd42df44a383720ba416c81ed00f6015c0738bbb06ea0ec41da83351ea23b3c05684871fc1078e25187890946078c5f781b919162f6c02e8ed283c7128c3c484a31842128c76081c5183e02a416c82e919162f6c0f6805d00f6015c0f186a306320a9c14a88571f8a184c8348c2283c70b6435788112036078c718871f0e6a308c30986791f823d8280dc5c3095e306a760c2e90946322c5ed805d1d813df65cf82e905b2389405d8bfb08fe096c25681c5183e0dec24d8c231832186442b8f61054e1f2418c87f30d4619ea645d05d0f1309a461044a385d20b64645903309463df43c1901b0f1206e46da478984b20b6402d81ed00f6015c3c48312a0370ba46c7901b1b09363e02d8285008601d405d8d8f062e1a1c3304f7d80fe0ba416c81ed030e062c7d4804101d601d412c8285022e36141928035055e1abc3db8204894740cc1748f7d2072096416c81ed094641c281cc2691a7940de2f78606a06b41746874db584d236d2819c07f05d20b6476281e5030e38c42c38783206609647fa8313073606d2819ced900b60ba405d847f0b6212b40e28dd89b6f41c464e4c8b991636dc8068c8b1b6e31ac80dc1b91ea93f2634286609b6f016c17482d903da01ec02b80bb08fe36dc12c8ff703721df47e28fc9052936de02d82e9017611fc16c8f55037207146d9837b093636dc6d78da90c323d843e487f30cf61a9c6da500d84d232327fbcd651fab096c6c24fb984b6343a7bece271eab016c769c2e91d8302ec23f84ac9c4f06e40e08d029917016c1748ec51db207947138c731c62096c05d847f0b6212b40e28c8a9c630ed41ca838c9c4f079476281871db2016c17482d903da067c0d28f890176096423f86af0f0212b40e28e07066a3e741c687c1076a3e142d8829b19ca05a423a8dd89c0f0e341d844ad85b207b403d8057100a1df47c88fc509592ebe23a89c58d5e1e022cec2e905b207b40e080e717760dd41d8833520b63d4412c84a38f1a0c4c7c282b1854e0a520efc05b00f6381a0b8c00105b207b403d805700da05c406d80d701ba2f946068bef178a169460d8377031616745dd829b03be07640028f850ed21ddc251808482e3000403681711ace2f9415887e1877a354a158c2d90562061c1b98c5b0f063b646ae4373830e00fc0cf8ca90672271467a8ecd1db209646ae8f9d1af60ca43e087c51e6a1f8423a837301c21c1409a81e50a8e35da4e2c339033e32a40e389c485630b640f6867718b63b646ae82af0561271607181270f263cbc7ce87d384d235ea33bc2d903da3eac3df8d5d054e0ac612d8295067220a20b8c00103da01b40b886770fa20ac48068c0c85630b643c1807f0fa6374414280431efa01d40d68ec105b21e0c6e88d8f056227123e9c2d90f063b641de8d848fa301fc16c81ed030e062c7d48bef1b3a01041bb829b0f9e3da43dd84311a063ee403a8ed9022e09646c28325006a0abc102467785b207b403d80571ea62ebc606837703863f9c3e98fc705362f4c1538bdb0f9e1f447c28f411f221fbc3bb8335047a0e9c7ce867704b2308c1758312975f0b643c18baf065e37425d7c2d903da0ddc3cf8fe71f8e0a6c07087cf1f2216547fd8ed9066a33047ce82591fe9165664e8ff504b2129e81a8f9c82e3000416c81ed00f6015c0368baf1c4e16942538c0d17de0ddc7e3859d05362f6c0ec87d11f0a01742e18f590eee05c423f85570b2a307c76980bb18320bac2488c22894f129c63d83bd18d5129e000806d2036129c3c2c0eb0f091ebe7978f550ef91e1609a8fd51ff5129e2d28e312036367416c81ed00f6015c66880e51fee396417584a7052a0a9c18982851ba2394423a87811e6a1e5c42287af02de1214241903303b1129e3e7878508ea129c6e84ff78b4a38c466880e52036367401f82d903da01ec02b9037052a0a9c04b84631b9e3fdc18e4dcf85b209641428dcea06f1f447c28f590f661ddc0b781d909261244819c5570b8639547698e48a03738c47becf7d1a453fde3518e51090e3fca718c2d903da0ddc3cf8fc7053603943e78f911f4e38c47d8c3bd196d3e9e1de8d029c4f2ebc00081ed1c4e30345e2879f01ca3ddc5e94e27975e000416c81ed1f4e31ec1bb879f1f8e0a6c07080e5189e1f3c7fd8c3d00ea3e4419a8e269f4f016c5d7800105b201ec02b806d007e040c762819f1be6334471a80bb08fe20140e28e55093e19826e7cdd11cae11d43098dcf0f013df682e8ec184d2395a71ac0e50f0a11d46e882851d9937ce16c81ed06ee0a6c3e78f911be63b32713c2591f392ebe0008103175e389c719cc0d077a2fba713c2d903da389c63d8fa906ee0a6c3e78f691f2210c46278e319be601d2713c05b0b4a061c16c81ed00f6015c703c7bf0f130a9c3c44dfb83da0b6414a8df78f9e3e446f9c2591bcf0ce47ce4baf8206061c00082d903da) (q (ReplayFast.packedGroup 6 0x36740678e508f0f07b43cf80e51f611d7e65b80c118790bee00081ed00da00b405e809f09461ba417d8ed90eae1b04072879f04b637423abc74d19a231ec3b08dd08e9b07b417f42fb83da00fc6f98bb519a2039471a87cf052a0a9c3df81a7034a3b346e782fa8dd330347e78bd28947061c2518f531f523eac36081891fa91b0612d8cc08cf309647d584b904b62fea25cc03f1d9910c60f685eb097207b47d587bf054e0a543e78f690f1e10c47dc44b998f612e462745eb83da30345ed84b986ee10c47d1829a8947128c081c1ed05fe040a251cf81082707b460682ff86ee0ce40d5c829053504160f682a7052a1f3c7c88f9d06721e446e8410399a206246ce402d800201b408281030356099c17f802d18ee00ac032875f0ed63e1a1eac6910e6d081e17480dd0f3900b617f802d198e099c1748d6101ae081c0cf8d8b1fbe06e403c80570eba1d8c7c68f5f0f6641c40ec8d1300ba1ed423f880505c238641bd8e110b92385217fcd61030e081c63b818b020e362a103c02d198e099c6b080d705fe3eac0498dcd054e07a40178fd70eba1d7c7af87b920e2081468983251dad00b61338d61005a01943af876b040e0f547c38c7687ab3584133802d00ca1d7c79a820702e237343ae8f5f20e2344c7c682e900f22ec402b80d71f560afc71287b51b1611fc0dc880505c20c6471886911c31081e133802d00ca1d7c3dc8187031a31dc06b82ff1f56024c6e682a703d23e620d5c103020a3584000806d1c2e382416f82672082344c1038cc7035631dc01580650ebe1dac7c38feb1e8106ae16f8267067205b46e682bf10fa06aa103c2df04ce0ce48208d13038601e402b802d00ca1d743af8f4d108a1dac11d847f0c26386417582071fc631da103c05d01ae02ea0b6c1e91fae3cdc11a4103820a00040368103079a0ba460280db1ac205b463b820706260f542098ed90595104e38b839b072e271c1b38663139e0f96364870c87ab06340c58cc71fea362a103c2e901b60a146e68e1703d200d41038d1307aa331c0758ffb066a3dac11c87c10f921dac42883e501060a9c18c86a30c9a194430187051c1a10e470943e5830e062c7628d8a87ab00d40f480db065206340b887870f7a213c1028209054e180c18c8e0d0d4610e421a8e131c1e1c1430b8650840f0a146e6803503d2385c06d833d20e21e343c987950f723cbc40c8235047202ac30b8e0f1c2210d4706860308de081c25582a70d460c620b6cc051aca0ba406d8d611c2e05b40dc81c11b16104c689416d980a35946e681e905d2036c1ea87b508fe0f940b68cc701d604d47fd84f308520cd47b58e0f08eb3de411c416d88fe07a4174807900ae039401c832908ea1e043c38797108a1ef40b682e1040a0dd470c82a7076a1a4418c44138f6a37340ee81e5033e06947188cc706661b0470386f90e8616c419487370d3e25621f2c03f030e1efc76282c11b16062466380eb065a045a1eacc051c2e35946e681e905d2036c02d8d13067a41c43c98f2f046a08e417086171c3240947074103820a000408183cd84d2385a081c1051c1201b46028d610002040c1e68ed91b990f3619c81c305be036c02d807900ae07a43d7823483570ef46c5417181ca11d2082c00100da05c40d5810486f3126c82541f19bb22ee471241e3a06a2e9c71241ab84ce0b640d5875d03da3e5c14d83751e9a3e7419a82e9076106ae1338fde82d3097412c826b1f5a376a082c171020a00040b48d6704ce316c01580650eba3d346f341699ace1f846b382d903da099c19c8f9d0f823cbc7c28765052a0194153802d10fa32a2082c17100020b6403d805700da041406b80dd0b4a05a463d8d9d1ca200ac0c5826720ba104c83c80651a463344729875d01d63f0c42284851ca905a616c81ed06ee0a6c1338798820b05c40008267020905966398fe7198104160b8800105b207b403d805700da07c40d581c303c631ec01580650eba1d7c7a68f970ed63cd47ce8f6105360cd4374837902ca05a47a080850e9a33442f5810509720f943ab83cd0c2e395a0f1c1c3176a16940e280a905b207b403d805703c621f466880e5005a01943ae875f1e9a3e5c3fc874d1e6a3e747b0829b052a17ac374837902ca041425c885f10fe11d46e88fab20de19a40d38ef50cfa0bee30a8e58835701b4000817103e20b640f6807b00ae06ac3cc829b06ee0de463d802b00ca1d743af8f4d108a1dac79a8f9d1ec20cd437482fb1e82334217dc79707a906ae036800102e207c416c84a3176a078c17d8d9d082633440238093035606a47ef875d1e9a3d8430a8e590c26395a30ac2eb063212f6359871c88270394016818900ca1d743af8f4d1e6a3cfc7ce42fb80ba0b640f6807b00ae21f466880e5005a01943ae8f4d108a1d347b0847f078a104c05d8e4905d60bec72c851709263952251c2d903da0ddc3cc829a87ab03940c6874d02de021408285eb082612f41f2861483e30b640f684a31a460ddc0f8829b030e1f3c7c68fd700ca343c01583d489470b6482043d59f56313a0f1c2a7057e0f546e84171800201b40b881e317ca1f4c06d805b05d20b640f686790152128c189831b054e1a8c14a87cf0faa3e443f98f9d066a0edc38f867d01761a446be44a3894633d433c80a901b60ba416c81ed050a35ec60c8d53037e) (ReplayFast.packedGroup 6 0x1e1c0a88d9c827b01b406e802d000207c409e8be5173e07740f281a30342104c174867d835e38c2209c2d906d6104a09ec02d05b201b476c8ff504b219f46ae8d7b02e2316c01a82af027a215c30186171ade10d46b8467d80da3fd412c80011db2037401682d9020e061c0cf81a30342128c15e82e91c6207943a1867d0f06375436086791a1d1b060e0814d095a375c24285d51bb119f65d1871c89473fd412c80f905b207b41bb879f0536039c25142bd85b231ec6e88e57006a0abc09e88570c06185c72284351c9107c603680dd005a0b640f680010b4207c45f28bd3027e05645ed8c1d00ba041c0c386e905d23df40f28bc50b0e17543c181b5183e2fec15e81c5090a0c4c12c84ac83e301b4000802d01ba0b6476c81f1195208166ae81590072096c6bb87910ec210e4153820518b507c60368ed900b600b406e810703e205941748e3103ca1d0c2c381b507363abc35a8691017507c60368001005a041c0c380dd05b23e240d381a504b23ff408282e91c621ed4703834903ca1d0c23f85b10e6e12b434881c5063207c46728677854e387a082c06d00023e2412c803f1db2037401682d903da0bfc072879f1ba200e40ac81051ca6409c04b416585b21d5c360816518f63f2c6e8416583da096c0b245a181ba0b6460d8ce11db2375401c825b02b21e443b08e73054e321c21c82058f7e00fc0d38477012d00b6000802d17fe08140ad8d8887b30f6c1ec86ce840b00040168bff02c237d40a48d1100da055466280eb026a0374811413390161062016c133005a16846c4402d826601b40168cc502e20812016c13300da000476c8dcb03d6357c03d80e5005a08165d98c74826701b40008ed9026601041028d8902be05146fa8d1101d604d42a1811d0c2b04642cec399065912e603d82db06ee1f32102c06d0002036c09980411e96096476c8dcb03d605c463a8035055e07740c380830eda1eec1b2820482e3036c0208170826701b40008ed91b96331401c8d5f01ca07ac03d802d18ea0abc0c680830eda1eec194836b040900b676c8dcb00723e2412c832902b237e46fa8439086e37b46f7860300b2005e1e382090f7a005a000c02d0266000460280cb1c210b0679b8236800304cc01680011b16033c7084001826600b40008c77018a38420e9cf9f046d000601680bd00da00fc0008171858221f40cf82bf18f20252000c06d000200b409983cd1ac2027c66381d305d235946e681e91d8a061c0d281710f023d3411a83351c0d074e7048339198e3b140c381d31b9a07a40b882351e9a1e020e9c2851bc104ce0168133019635d40168133017e032c0e98c868863099c7ce433f84ce1d320e9c02d0266032c06380bd03a63ddc6d741d3805a04cc000806d03a6099c06580c71b5e0ba404f86af0eba0cfc5d28e25198200bc03541d382660004133802d0266032c04f81d300010bfe0f682ff19a1074e0f682ff1ca104ce016800100da04cc5f281d3065f316c0628d7483a702f40e98f7706e5074e0e98d67013e02f4654832f06e7354c0678d74865f2ea46b28d5d00720ba412d8791054e1efc18c81a7034a38c430a81e38e821ad20e9c1e303a6316c0608d531fea3b646ae82af1bf5078e04f8ca903a6316c0608d530fa61d841978d5c83a702f43f083730ced04ce016800100da074c09984310972078c12c8ff50b39078e2ca82e9017a07740f281a31c621d0c0f1867981d604d42f5c547094f16bc2ee4431826610c405e8f7705f510c602381ed013e02f416084a7086203ac03a8135050a3fec19a8f9d065a14fe3e0811d1f0a12fc2a182951e220292253c25b04d235946ed4431817a3ddc21842c1858206a43df41338266129c25ccbc5018a306a253c2e9013e02f425c8fa90ebe167429f8d8f0bd603042538c728bd731ac3b08d848b3b36d4060900c8b2b165406080cf190d165663580c51b5d14fe83b80c10fb112e617481ed0142027c05e84b91d8a3b640f28e310b0e1c7c0da839b072a3abc18983b10d46096419a8f9d0f821f247c287f3052a19f429f8c8f055e377229fc6910f6912e617481ed013e02f40f1825906260a9c14a87cf1ed236dc25c80c5031a167469b44b9a0e2313a0f1d077018a14fa099c09f017a04cc5e981e305f72fbc0678c1a83c72e7c1748e2517f6096c35787811ea605c2099c09f017a078c0998ff7019e096c6b28dd4826702f404f81e30266033c17d82e9013e33846b28dd5094f27140b8413385d232dc6b280e51b0a00e43c882a702662eba218c7d9019e14fa17dc189019e33820f1c1e304b212e20f1c1dd030e16740d282e91c62016c05d81ed0d5e1e040f18e0703ca0cd41a485b10e860ac67ce87370f821a447c282b10631078e0f181711939074e21881d305f600040168e330f1207b404f80bd06ee3f1c14d87cf1f22379c12c80751f4d10c60e982fb00da0004016809f0862129c3c285ea894f027c2538c7b018a3942253cff504b203e40f683771f8e0a6c251c7cf1f2216547ce83351e8110c60cf8ec50945074e000802d017a01b47a987d10862074c635443180da0004016809f05f6061c7d5843117f6096c2094431813e02f47a98133054e1e240f682950f9e3e447a987d1030e10c46fd8074886310c425344a38cf2104a17dc001005a027c05e806d09460bec3c7c7870f13))))) (q (q (q (ReplayFast.packedGroup 6 0x17d432e41718b0e06da0b2c031083604f680e8fd2822f03c47fd41058b66131c2b8410381e205f2072c56b1d2502fe35386110cf501b619d81268073178c38a85de806b131c2bd85ab0ae100b63828650805705f40c080f50ae1005e15481eb058500060368001005a377c00b8c050056056c6c5402b802e30141338161029205547098d13198e03ac09a8fc309e6142c70a8e0f091e00d463b802b017e01a43ae88011e52107a01ac0dd1eed005e76c8dcd03d2005c6c5815f028a054412d8e131a26331c0758fc31c2a385c21c84371fb23834707803d0c06185c1e3841b100620243dc8f2f04120d6411c40179db237340f48d6100f2015c7088035018a31dc1e68171002e331a01aced91b9a07a406d80571ac2384412d8039198e05c463b80351c2e03940818d1301d63d0409a8335020a38241748ec503ca068c71887430bd5041603c805705be070c798410380f2015c073833d029a384c21c84371c1a383c30b83c70f8e08e2072c0db00b611fc2438e1900eb0bac05d40399db2373403c801781ca056401c83291c2610e47068ed91b9a385c21b8603002e383a016c001022e02f401680c7019602fc03a8dae814b0b640f68377068206aa03acc871eee0cfa016c117020a0dcc0828117005a0004036813d014a0bec2ca804701d602f416c81ed1db201d466582591ff604d419a8f9d0b3a14fa052c05d0b2a02f416c81ed02ca3b647c4803f04b2040c174819f0d5e1edc0d080cf03e2398c05241a199c205446d7419f85d216547c482591db202f416c81ed0f7e0a9c35788570f6e12c406781f082070b64081878e820b045c0368105033e2f940b8832e833f045c05e806d000200b408281a103ca0ba40ee8e310e86068c33c813c820b045c05e802d05b20004036810517ca32a476c8204820b045c05e802d000201b409e85a1018a041417481dd03ca38c42c38743033e2e7c5e281a50e39067e05e82e905b207b476c819f187a31cc0ac80390652096c64486af08721edc64082090c0632320cfc1e505d20774718874305b207b47c481a50f6a096470385b1066a0d241584105822e01b4000802d0b42031416c84131db20414639825b0ead0416000802d08263b140c381a7020904f608b8001027a033c0a28d36827b045c01681ed00ae01ec036813d033e2fbc2ca8d031db23e240738d8504b20cf421b84391f3a36a46d387c1078e00f43a8419f857a045c04e80bd005a0b640f6800100da068417481dd030e067c71882ff040d0af600082bd1a0604fc65b42bd822e027405e802d05b207b4000806d0b42031415e82e9066e07742518e30866f2f6c64e8ba7189e3b640728f891a1e096419b44a383ba061c17fc0e717760dd41d886f906a50af62098ed9057a348c687825b0d810af615e813f18790af616c8f8904b204fc17f413d822e000409e82bd1a0605346d842bd817a07740cf8207029a39cc0628c88840f34dc0628c4e8343104c76c81071fea061c0cf825909460af209ec13d19c604fc69c413d82b2053464e41178002045c09e81a102b6354a0d0c13d022e00b40d0800083bf17f482441a185b2099c0ad877082d3187431186ce827b045c016800100da04f46ba815519522ea406e81691ace0ba40ee81e50346068433e416981ba0b6402b807b03ca099c0b083391f3a35dc79785d51af212140e5877c827b01b4000802d022e05a406e806303be0ba40ee81e5033e068c0d08e310e86052409e80eb026a16bc2ee85410566047402682cb040d0ace36b871c827b099c0b08d390baa04f469d81c50959077e06e82d900ae01ec0f282b31ca2099c0b081491ca6348c2ea81df1e810ace13386c083bf0cd472a87591f3905a606e82d903be0ba40ee81e51c62161c0b48bab036a00ac1cd831304b21abc159433f82aa33820b4c33f05d21ed423f85b102d207140aa8ce482d30ba40b484ac867f05240aa8c9c83bf0b6419f815519a104f669b84851a75045e0168001027a045c5f28bef02ca06e416c805700f6306c0af8145183a2f6c0758fc31ff6307c19a84850efa3cbc1b58f9c82cb2fbc0a88bd2822f01b406d802d05b207b403d800102ca01047a58259022e354c6ba8d7b02be05146bb8cf5086e03ac6b88fc30c2e120c6bc81bf1ee9045e0368001005a045c06d816500b6169417481df0372071471380bb1b6603ac09a85b71c61077e0208f4b04b20b640f6807b0dd219dc0ef8145086e34f469b8bb71a611ba616c805700f603ac3da8ffb08fe0cd47c945a582ca036c0208f4b04b20b640f6807b0b4a1b046ce8e511cae057c7298437176e3922360c2d90e99077e33b814502be34e208bc0db02ca01047a582591db2332c0ef82e90d8203ac08b81191ff604d43e583490a8612fc1da832d0e2e1c6c1cb84e9063210d435a87350a391b0616c86770d82051462787831a1d1b0633b81450316313a33bc2d91b5e39dc68141df81b601047a582591db20b640f682bd06ee37dc14d41659db2036c16c86c103be05940d682e9007e3e2412c86e902a2398c04b86771b091ba602d8cb719ce06e425646c19aa6054465441df9db2036c16c816505d2077c7d486c10f0633040a88d848d8330f40a88c6a83bf0b640f680571f121efc12c82a7052a1f3c3dd81f10372077a0f8cd851e6632da0b2c2d902ca3e2412c82ff0206) (ReplayFast.packedGroup 6 0x19f447a802b11f201e403e855f105e207c3ec88d9096e0dfc47787e10e8a23cc2f7860707fa17aa3f0c67d11ea1c2c77588df0d9214ac30387b787c613521bfc37f0b1a1eda3ecc3370b161f463e3837f11dd1f1e200876989d21696366860686ff19b433288b911e616943e843378352238c294867d11ea00ac47c807900fa0dfc47485490a9e228c46f88d90dc612d42cf8337105e20c4412888309fe1c9c0908125073a2324379835086ff00ac47c852900f201f42cb855f105a20fc2e781d7114506a63e388f30352199447743018b9e152c2cc88de835319f447a85810ed21b4438e830101f20dfc0d488d086ff19f447a874711d200ac47c807900f60e841bf87e70fd6207c4428fa111be17bc37887d90a52151430388d907c6136a3ecc67d1dfe23d233bc4c11e2106a60bc87690f8e23cc180807900fa01dc0d4867718b51f5617783b68fa7130427447c78ed216043e8476987360e5445c866d0cde23bc46984590b6640ec3b4857585e20ae2180c5810cfa23d436883010f8e23ca180c5810cfa23d4368802b11f2221c03c807d00ee01ec38e87470cd215d447488b9036a06dc0bc8177039a23441d0837f0fd61f9444287f51f420f0c46f82f906021bc426382cd059222bc10c8ec9053a009c1da845f18f515d633488b9012217aa0d4c581033606a42ba47d18cfa23d43e7c6d10f8d15d633e88f50da21f1c015807900fa01ec3e784590aee15d46b086cd0cba0bc424f86a08f9f17ac47947cd8d963baa2d2c373073616943f447c78e8a1c723dec6c90c111eee3788eea8f6f19ac46947b38afa1304275403588b200d23d7c5991f420ef42e747a382f20e323cfc09108f91e761f190368f3308941994797843e0cc23c8c6ff0a4d1e3e37f83508f131004276c4bf09d91e1e3a4871c8f0b1d242f24783897e13aa3c0c3fd206d1dc62a684e88edb0a7c76a47698cda23bc3b0c5ef0cb91d7e1ca817907151d662bf84590ae11d462c087508eaf0744451475182f215ca3a6c8d30cd623bc399c5ef0dd3100430346c38e2e1ad22afc5970abd1b0677c882e8d5f1ffc409402b80561cfc47a867d86de228a2efc11109dd15862f985f1004d12ce37b84ad8bde1b3a251c08d08f10e062608570805700ac46984ad0cce23ca015c4ad11e600ac41987eb070223a42c286690cca22e44778373070b1b4c38e437380f201ec1c9839709450c1e183900e805701e403e8373096600ac2b088e2805700ac1c088e90cfa0dcc36587370d221a4c258888700f201f403b807b099a131c267904b11be0e142f082fb18c2316427d813518910e1626786cb0e6e1a44349873b0ade0e140be83870bc20bec63b437386e622ac015838111d219f42588887070a1cdc36186ae870b1a4c34881db0bc10dce1c088e9096219f42f081cd0bbe0e141b9873a8bbf00ac1c088e90cfa1b0c3428736870b0e741c088e9096219f42ef88e30ae601e403b807b0e3a064c1c287a311a21f8c1bf41db83b602ea29fc3950a7e0e7c46846af8dda23d41c088e909621c741cc88bf0df20d6c464467d80f201f42c885ad0b5e238c46f84bb0ac500ae479838111d212c42ef88e3005617aa33cc21f065900ae479838111d216b43348665117223bc36984590e3a15d41cd8393005519de22c85eb8cce234a2efc38111d212c403c807d066e157c2b088d90b2212ec46f85410bb912c603c807d0af6160c33b4381870212c43f488310b4a01e403e858b0b0219da258c5df11de0e041b9807900f617ac455858d11a6199c33788f3117217bc34287390cbe0e7414f84b08bd70e0403c807d079a1e8c41585eb11e6199c469857f0b1219de471833711b117ae1b9807900f617ac1ce837f11a20eac46483610e1a23d22f5c3730bc71a1439c45df870201e403e866b11a615fc2c6858911c622ac46c833710661eac1e6438186e601e403d85df115617ac468838111de199447986850e720e741bf87e90f520f321c0c5eb11a2177c455807900f61b4c38e85e311720e5c45f831f079a0e043f187a28bc70dcc03c807d00f619bc33488d311e617bc342865d0e6e178c39c45eb86e617ac47786d30e3a0e4c45c866911e617bc342865f07061ce22f5c6650cda23cc45c868507260a7c38e86c50cbd177e2ef88d1072a1c7436286d311de199433688f311721a1414f865e8bbf0dcc03c807d00ee01ec2ef88ef0cd6199433688d311e622e4342839b01221cdc39c871d1746178e2c8839d08b20dfc47187e91062157a2efc5df11b201e403e807b0da61c741cc839b117e22e418f866f0cd20e0446988f30fd217bc34288310cba0cdc22c88e28bbf0dcc36a871d07360e5445c866f0cda19a446988ef11e6101c2f786850c161ce432f82ef057116ce2f786088b4b1ea42d0c3cd1155165614f83888a7f01e403d839509630dfc46844ad8d0a1ad2251c8d1117e0c7c1c044138e660e2a1e6c07900ee0cfa1b9c6ed11ea1be41b088c8867f07540c94337896e1582197c2ef070e0ee2194c6f70e790bfe02b88091f063cbc402800d046d0bee06a80ba857b006411542b18e3611da12dc57f0aed081e1bb83a6840b0f2c0f8c41b0357407403441a78936143c072856b03b616e20d2c05509f62194768812e810700cc02a80c1010621847af87688107063c04141a18062032413d8068833f)) (q (ReplayFast.packedGroup 6 0xb7c800462f8c661b2431748c7837630a244bc8971aa206346344897831e062462c47bb9ebe049a3a7c6db0e45174622c865c89b30e84784435b86862f3c5de818b17990d0e1a18bc1031a2f8a1a1c18f03122efa05bccc70a96235c1a18149068602bc46b81e5198e14a41ad806100b6174405b814f0aa210fc44b83e319521bac25a8ba909b102de06580b700c2017c02e8d091a16340467d85bf04d6120c30b874f03e21eec11b41f1802a001c0f845d186b60d0c06580af11ae079405b806100be01742e88d091a16340467d85bf04d6120c30b874f04761eee17082df1a1a1cd467f4343816e017402d834311ba2f7a1a1c0af11ae0794663852900c2017c02d8ba3066a049446d8ca90aa210fc3dd8bf517d22fb41f188f70c2e0d041a188c7192e2faa5d1c0af03ca02dc02d8ba311ba2fca5d1c8d70ba333042e848dd91ee3aec2df48d7991e330405a83b7198e02dc02f805d0a9616fc454889507462e8a463c8c711ae237425a81251939332e25a84d4998f018402d844282cb0f1c0b24c97a0da18ca47bc0b70de2325a3ddc0af00b6075c0f28bf286b70d6c77f835b0f761bb437986ef016a017c02e8eb10e8a0edc66888c711ee2e8a3ddc0b700c201743dd873f0b7e16f437884c70a451eee05b8eeb0f76325e37685be97af05345eb4bcb828a2f2a5cfcbd7027e2f3a473c15b02aa052464b4713847a3cf4097435b998e154464780b70a9616fc2948cc10e26332c05b85bf00ba016c46388e711ae23745cf84b5039a0d6a668c0b7016a018402f860f0d4233447018df10c223812668ccd11cde184c7384cd18c2e18647434ccb80c2017c73f8e690c2e37f247bc3a311ed1c4e030805f0dde1c4a663ccc1112a226c64788a90a520e8c77a8cc59106210c2e64cc180be017437983528a9f0e6c2a745d183ae23121adc5d106b63b8a654c1d711b532961cc8ea091ab160438e4897912e075c46a4c9d89fe3b9426a4c8f8dda3aea646c22506591ee62f6863086b7208c41e420983d2200c40487b91e5e213c104823906b6193a645c2831e96006c12740678ec6201c03384189913196432d862a990f0b4c7ba4c81829240fa63ec74f046d31ee0f48c7985c208da63bcf9510290f563a083d498eb24441b388fe98e71a5c635c5f50c5531861e8846098bb1be439c456b8ad6061262dc093012e315e1ca8ea098a315640b94c4d83960b8c7f74c498382039c0974c23899230861ef86ce983f15b42924c1d85b208f260cc0f30a2604da606c1c7025d23d647a867a98170dac1b28a16980b0dbc4b74c03873606cc790817097ff25b431c896a97f71a2c37a873697df1b743834be5897e2f6e37f86ce97a71b6c38345758bde40ec2ba865c9777116423d4bb98bda181a14ec5ef053a197a5dbc6ff0a392ed638a845308f12ece2cb855a97630e6c04882c8975f0fcc202802697570064818404b8096026a160c2c100d12ea640d882309fd2e9e37a8f12974b2e94628846518992e96234846b1a5d2e8e694833d1bd52e7e0928d0902b62f7a410c5531dd515262a487ba8ff71fec41084d4938f163423c47258ce21c924e2c6fb205123e62c185410f0523d641c877c855f31fc1578dd291b312d429784d6840b122410248d391a62362479ccd5031a31f2469c8d31966063463348d991b2353a477c5970ab923a66b48da1031631f2471c18f0312317246fc6850d752366652818f18ad234e0c4818b186d23460c68c6c91930bb40fc8250917f3ce409348b985ce07cc13f8250915f07f436748ab8baa16fa451c619083d221e16f81cb100921f62e285a690f70e1c0be48658dc21c9242bc2e5056a20ce0fa82a49057008c3638e8f023120a64148c0b04ce3792414c27904c209dc60147f590f621a23f5c425004d1fa62348465187104f609e84188fcf31040a58c288fc73e942ae47e181aa30fa0d5c4830356107a3ecc46901091f4631382568f8f032c24087568f530bbc05d47a581c6039c615475780aa3d9a3a6c051004d1b1e2fb867d8dfa1b3a14ac2d103d60aa414a45eb8922184420d45a181e204da2b1c3991e0d157e1c382ef07610c761c38ee0862b0c7405883148a9f163404881b68a8b12d429584d686ff12d41bf453f8b323e84258c5cf079b210c441437f8a563e8426b881f11010dce1d18ef4866f160c38e43018b0613a20d4c6f3032b1d143864193898e15ca08fc0ed02f9046e08f8019023500ae33e88f50056064c3a3830111d1064e01587a900ee06a44558079032607344188195060223a425885e486031ea418041958f5201dc0d488ab00f2065419b83cd11d10cde0d488ab0cfa23d42a788d901fa228a015c33711b219f447a802b06e61d1447986650cce23bc3c088d286e719f475888f4860306a42d0402b835222ac33e88f500f201dc294802b11d2152445188df01fa12d40ca87a709ad00ae0d488ab079a06a445587570f56211c294867d11ea00ac18088f8866f06a4455867d11ea00ac47c807900ee0cdc294854f0a8a23a446f88a30b32074478681930f4a20fa19bc7e9066e23a43e885890e990cde33e88f50e8e160c3e388ef0cda19ac45c88d306e61b1c78841a986fe23a42c3867d11ea1d1c19b81a911c61b4401588f900f201f43858eeb11be1bcc25d859f0e3a23242b18eef0a7d0dfe19b81a911c6) (q (ReplayFast.packedGroup 6 0x1702410c6f30e8e20825aac9a90a6a2d527f5c5311fd53bde0fa8ef69fd714f44cb4b3386de26e23fbc7f70a622cca7f3c6b11e493f8e1b289ae9fc31bec3678ca98bee32a27eccec1004d3c8629d8922904f1b8c092837309ff209c27f4ad786de24ba558cf21156126964d28ad68f07150c3c14fd7841a08740134fd58dfa09242fb84270c613f3e26486c69f970dbc4d44fc78e823f0634586b49f7b0c4435c4fb98a7614b44ca47e38dc612ec2cf87e30e4d12c625887269f6316343e74ae993720d945744b518b2e16645a84a838b2e2a0a4c9c5970b32264a7d6c36506ae0d8c48c4ad995b215da7d4cf9508753e9e1b289b495a70e545694fa380c240927cfc02509a13e6635e8ed9087d3e561ec904a9f271484291849b0b793e3e05985be9f0f13247524f81899237da704c87f1c113de626486ce905f165c25b8537103e20bc44088ef1e12058c1ce8d22903f207c7bc84d69efb043c11483329ef303e47834e098dc616647044f778b32372a327c84f0c9d1f561c687d507153dae202860a8e231bc4388470b8e8a1c2a7b3c6910d693d8621684429eab17b430541b18dfa10b431840d5836206d406a80969ea71b4c2f6867c91df12dc4774f3f8442183279ec36106da282279ac363125535c67908d7088a3114423b4ad9892e16fa558c95d06be2ac2569c1131e0d2b265648ad90b262b4a564c5990b2e2b22799c36f12a93cc679889550a6a2b2a798c53d0a622542575c6490c822baa3e3c07d0f8d3ca61ca838a9e430d9c1ab836512e13c760d881b501aa079278ac35706c6289a789c0b90b713c361d583509a7712fc69d4f0b8de6154477f4efb88022ee277cc6d318ad3b961ab836512d13b8e1d5838a87130eac1c44e038a56380a76bc47d0f7e10fa708c73f1c21177e2cb85de9dab1d142a88eb09da70e8c7d04ec585ce1ada4d2c36513493b0637e8ebb8bf21b3a750c04701ae024a74fc7010d9d3a5e2cf859716b53a4e1b789588c6b1b34365863482ff05fc076838c8c6b092c31a4e878b3e2d52107c5f3041e182273bc5f304261822739c6fb0d9d39c6023847c9cd31b4437986ce9cc716347854e099c121c8a72cc36f12bd395e1868d609cab09246ed4e5381aa024a728c5850bb9392633886b89917036c6454e45909e202271ac5990e4538ce18886bc9c4f0f943034e259f7a1af270fc6fd06a538663788f009c2f0c4405d4e1586220c2405d4e1383aa073c4aa4d75811235d2708c6ed0e6d30861ee8c209c1f1c6c0c94e0d8de61c323fbc52d0a6e2d523d5c7450d691c963a28ef087871c9435a40958092025219fc607045d01fe3d587f703aa0e4c76a838902c60e7419f83c300fe0be41644e098ce21ad2703cbaf0c0d1cee1d586f90e75381618686bc9c07166477d4dfd87d2332a6fdc43b008a110a50bca1706ba2ac20bfc17f071937e617b86ba9bef1bdc3674df583aa073c4d44df38216009a5a6c365136d21b62e7886d0e0d177e2cc8b4c8813162420485de9be30d944e14def8992009a6f6c2490c5d37961d58de49bd70dbc4ab4de58df21cf26f0c30d0511377e37a86349bbb0f443034ddb8dfa0d3a6ecc6fb0c55375e1fe8bb89bab0ff43064dd1843618226e7c3511b9b03c40bf4db78bda36da6e5c6e10ce61c8a6dbc6ef0c5536d67a5843c965f165c2cc8b2e976712dc5d94db3804e36c626586ce9b4f1d2435a4b578b3e2d5a3c8c4cb02621e426cec0d11fe5363e38a86bc9b171d242f04d8997a61c1c36f8ad29b0b154c2ee4d7d8816089c3054d7b87fa182a6bcc6c90c0d35de0eb88fe996332c41dd8cb2930b14c44c24d7587fe11f26b8c95d06c22522601c587180535be10e8ff88973070c25c4d6981d641826b3c0cb19c9019e06580669903099c640488780ae221a43ec48510f906ae06581aa834b07240d2420785b6081a05fc491017d1d6e065875a99170b9c6454c51838a3142605c36f18152eee2bf8bba97cb1b545f248a38922228a6b2c2e91ffd01b60e3806c9ac31d2435e4879819e21e243ac48910ed219e0e5887490c70b74433414f829e218a3b8c5830ee11e7e2c6879e8fa30bd43e8486180aa2182429c74710a50ae617782b88a931d1c2a44bfb8e822fea6afc2ed1d3d357630c8c7c9aaf127c6a9c2f10175354625285cc9a77150c2744d3987220e22698c1f304a507c60f882389a5f032463e4d2387220e2a689c27f1e3931f60f88c7c983b07b460e4d118e861cea5f4c36f06ce252a479c8f31ad123465f488d11aad2f564738bdd027e2f52687c58309d5340e37386df0dc62e6a67dc6fd0bda18aa67ac28501b60c6a673c50f1e2915ae07a856a99cb172c2574ce383d20b7c11a4cd180823ada663c1f5045932a62fc8026994b1b6c74b8722993b00f430183ec991b0e5c6464c978bf6115c32e4c7981ba07740f283130636161c1cd878687bf01741a58f0f0d9e0f7c0134c6983e6095a5a1c52f0a6614d45a14c5f8c3231e262cc56d02fd0ae61c182b898370cd42af4bed89a21b3a5f4c18f0312317a5f1c7410e392f3e0e484fb02512f362bf847890b70d0442d483b8b4620ec3ca4bc783da3dd25e0c2d91ec105b612e816c977f306c2358bc697533e3c7eb4ba390d6207426d48f7900e3e0c7678805001604a246ec5ed0c11236e36686c90a45235e36b8ca48c67) (ReplayFast.packedGroup 6 0x10c19f50c392aa25442cc895ea0cf033c83350c183f20bb412750bf993a42f602180b11e95404e06d9012a17703c409a507d81b207927fcc49507ae412a428c61318f61f24428864c8413185c104841a9ddf0bfc20d8a71801e00547ba49ef83ae07544834913922627bc0e789b09227075c0ea891294d719a433d4a5f89261a02413c45904b516c617a825486b30d6453a85b11ff1191624084aa8c7f014411843598b62293c31f870d0de6297c1ac89348c7f1d1c536874514e61c546478a770e2229ac31f8a690aa23a6c77f8a710d9618dc274840114dd18fe2cc86e314e614ac777881d199619941f1903714dd16c631f8a5f0c8a16c453a8c8f14ee0f9453788270e8a1d1c5398a6d0c6e0e8c5388e9b0a9614a449a8a6b03ae14fa413c5b114ea323c53b863f14be1c3475886f10a5229ac429855114da24d45348599096a209a1f2c21f065a1c5c1f286088b6318fc2d84ff7a0fa0ec245ac391066519164ff863f06ba297a31fcff714ea1bcc0ca870d14e61c5c19688b513fe191431f8a70916b3fdc53a86f30e1a1c5c1968f07009a065453988b50cf229bc31b8a711faa09247eb8d6906a542e610f88dc8c8b1bf44ff864514e606547fb8a748c8b1bf445a86490c8a29d453782150e1a1c5c5dc8f531e0e03bc5d750b78226158a85ac5810f9d2a5624b846094f729ec49e8537126d2a165408a950a72251253dc53d0a7629ea53cca7915091b1e36b86c6a16717d431650b18e3613aa857c45f0ae142b63138440a15701448204eef907e21fc2e686a70e451576777855c9a5f0b4c6974fdd80a63f7284ec0d1060612ac40c87dea0a308ac8488ee0993b0a040f9824e98b3119464e4431867a10c2475c48309f2055a472c489079610620fec2a503fa1972467c0f118b123160e49050918717bc6e848bd8bde197a45bc6850cbd03260648068915b1d8c7e944138d9605e43a88395082503a607480e309ad22a625a84fc913322a42cc88989137230c2cc88ce816b226c475909d115a02d4057805f00b60a3414588b70632085c45e48b780be4274456805b05160a3418688b7118a19b447248c591364274456821f118942a63648352a14f02d402f805d0f960d341a986f90769231647588bd86ce22f244dc89b19820d7c46250a589f6019a851c74118b9428640e8cca8b2b0e4c2ca509f853e34e284ec36d06ba23ac66088c4a137189c77c5099845e425e1169095872e3c1a6c2c5851b09081e0e18206827b04ec09e505f8b02417a50bc091142d3df61cc8f7ca1271d1435e509187223c1a3e9c57d0fa5423e075813490570094415420984e608227b1c0551ec52ea60638ba891ef015447b485d8672338a09ec1bb2071019e0a180671d9e21740098005027942362e683cd0e4d422e0e78190a1130e5c10b832ca10f181c1078bae8f4f0e5c38e4191896e03f426b87a7032142161758ffea10707542e747f58fea2f4a77ac5971de9420609888daa0ff04c41a9507d86121a3c35c507b8d9603da205c40b1e7d41e618486890d7141de069809687f317c41fc86069433286471083c11b4104162c08104956335c45585075848a0ed2834c3b5069d403e36d900e9d2f1894367496187422582082c10501752dc637e8630823b013c08e4b2f9d2e2cbc5b84f798be61822681c02702ea0e2a605c6ff1ef11e8e68187a2922f302c1b38916a0cb1a2482d86baa0c70e546f850618d06197a6d8c6fb1b6140be81782a494bb0e8c1d08a5ca0bf0e640848177036941762638bdaa08702e4821505b85ca0bac32f505385ca0a9248dc3a11235412678c82e90625410e0598312857b008415e504187a2009a81fc1290016211281cc0e3025140d61ee8460a06704d41a94f878da62f6c3698e591f0d403e681900e9e2b0e6478a50318f1e40a61798250962f2c5c1cf8b06a01b17bc3b0866303ea2a5a7edc36d06de24b27d6cfdb06993c5678a8ea49e7b0d4c79ac0f30d9d3c560848f06952f198c34482a4951f0424013450d8a1a140c3674a87952e2a3c2c98a869df30bd41284b5385ea095a597c59916a5265659789949cb31bfc6d84df18b0e1e1a6eec1850369364e04889c6967337c41b38e5894330eec1de8d9292f30e7c4bc49a186ca28624cacb310b3e2ce24c9c9931342167c4ca4d7d934e164c4cf4c0ba01a302c79a491798160db448b4a27944e0d741af892a944f25c41b58a2697fb0dbc1b0836d12312bee1d183a115f520a6414827d04f209a45fe4a099f5a28241af8916980703bc36746e58db61b925d8c0b303c9285e2c6847a897307b425c41db83b602ec0458c028f471b745b146b39e7a1aca109c39b053e1e8c2f7829f0cbe198c24c82131bba1182359cf15142d084e2f7829f0cc6197c1cd80910b1a3be46be8bb108ae0b2c17586b30436084c18d80af01ba009c0ba81b29e7b0d9c79e50278a6a263253cca790a5a14ec49c4a7994f214d449b4a8595022a142978944a0472064255501b9ff6148a6b8c70306de35c2807c6e116c14036605895c9ffb02c41db4df19be22bca7fcc367149d0f0e36d887f07853fde1b789349c2f10b42a384408b630d8452f43ad97f61a2c5d385b10d720eb470b4ff38dfa18b2611cfd706592bf62648c2307c12b1e1b28ac68aa7154c3c244ff8dc613fc39146e58dc61b9457e4fef8166)))) (q (q (ReplayFast.packedGroup 6 0x44d43ed885514d60c0a89ac61909223e0c7c8841b002a317a868c0d105c2098c65d4f37819a06fc708456b890630fa2b3cf370936016c5d082ef0f520e1c06c856b185a06ec61485171e4e040c2d08567069206dc86450198c2609945e087c90fe62eb65d69011890e30fa7f8c335076d3846354861304ca0b4c47a800d1fe208da47ac2d300ae23d242dc8390cf50666354861301520b4c61f80bf1876018424a885b1c2230dc0cc87a91e6f40646194e118396070c621856d1855216e354852508c612ac5d68839102d066661f80bf18760be435482d31742066461581c1038a30a462185170ad23fe409c87518bea19f20ccc6130ce202a4119856d0ade310c0e481bf185230b4078819910f630cc5e087c910321fcc257859b0cfd066606c81990ea23c641468f071c22245a30ecc3f0c1e0b4c160806305f22e848088483090e121461d8c47188601840528c2d01be0dec61b885b0c3a30a2160c003001a0b02052c60f093601843138c31188a0b4c1328699017630fc06c8bbd1612029461e4b0980fa120480840a5988a03645de8627186209943078ba1161230dc30e8c29014a0d0461c90d11e6e068230ec42d0c3a306409a8ce781e619f2584c42d17421cd47f7856902d1188e7ef8bbc814b189c6188c4500c2421461a82650c3a188c6148ba11612307c32c8ce701492c263138c3100c231148428c3505a618743118ba108c630fc06886b119ce30dc0e38b0899cf1cd4367856919cd2c260309085186a31143138c3104ca10cc24b8ba1186e2c246158c1f226a1a6480080bb01b22ef2584cc3700c2421461a8c450c4e30c413284331742058c89b91350d061964619838f06ee2c2289bd001086a2ef289ac61d07a20fec2168c190cfa03cc2b484d0983330640b4500198521f9c80051338e3e16fa898cc45017f09e405f512f877e30da05fc6ab05ae034405f83030c22120c897885514d544be35582d701a202fc1818611109a1f5e336864c8c7f0a0481540bf85ae1f5c3fc80be82cb30d416b86ab090609640688c45225e18fc3ee8303054e0eec0b28c368c7f20243b285eb001201a20b2ccbb18620bcc0f98611109e20e432686510cfe17fc1b7871f02ca0ed461c90910c7d44be031828ea25b0f04616512b84d23112894c6a7187d0e0e1c1839b1dc106de1cd808b036d449e37c87410756178a482c905121214dc488512580e21112890c32d1e0e2f5e0268118967b0dbc4d94ae395c60d944d94b11a2420d941b78abe960724fc580c66f12f929de336866b14ed2bde29d853d16792bd6589839f1605299e580839f162129861d183a115e914261d183a115ed140628485010d9d297652e8a61073e299a542c50f0a2a3c3a4bcc97912c10956542825492c325844b94b17962e2fc40a48d06962f05845eb4afb95f62c5a542cc69051d29ee53d8a8494a3146c36749d38dfe14824e8d12514a2274c07f89d094a303ec07e8a50a24b24dc47e8101125d448e2c68476a24326041b3894c88d74484670846b187d44862378465187931de0658c770c89447e0a1812ca18f1274863511d8da61b5c0f9822ea18f426c3138025209542ce0dd84f9025933962418ce4995b0144207481388ca1914225c813101a112a322c4650c892f2e34680ba973f232445c82ca93971a0c85948e78eae23dc00984188d83272c473455b896e1b042ad49cb83ae073c4e548e79246075447d456591ce2f2c5cf447188e2159486344d7896a14b426b48d191a232b22d2c4010b4a1dc20d7c587035d446e2008d3a9a9b1c0c48b4ca7826a0d42632cc65031a3532631c18d18c5225e44b8ca6a2331c5c3865117985e180c61c51158b7e15ec2bb41d983160762889cf830835438e37a85f521c5444638d871707fa11f43068fab0d793aee37a8eba882f16d420b50ef8f96424402690eea21f19b44a2510d935e12944c050fda1fa26da885c5470b561772884c36f06ce255a883c6391375441679c812aa20715b42dc510181c604aa87fc1e904ba08e287ec665137d43ee332895aa1f3407403547fd90021ff22dbc257050d0f562db83d493172cfc29e898a935714dc29d89aaa1ef14dc29d89aca1eb1a4c35b50f3a10a1ad26bec66b146126c617a80ba9327264c6be89b0a1e317d432f50ef853e0a8c116497b927a02044bd50ed8bea43ae34a865ea1d3300c01350e78daa0d4c79e8be50269439608f825aa1c71a543154ee787d23b9a870c22511b9437e72c8026a10b127c84250dd893e125c0cf50db8dea1a5431650d98a9a103a6a3c1c1038a351a83bc1c103720714684403f807e41da2a0c8f90b06150402784e89dcf332c25a8ee6a0c317d483050d781da03bc2b950d58b1613ba869c683033d388e4888361120131560c7818918a92d867118da496932d844de852f1691434616f823a9c470f041de8e22a19f0ef47274d6380f601e46b14d5d850207cc1a282f3049d32ee2488d5c827b13e409e4cb5837a033c3bf4caf8b1213c2653cca71875328e6518c30995b3104656818b1975329e65a818b194d328e651818b195d343e0178d0ea19b09ec7ef50cb805e3f4a5eec14502b6057c5ee50c9915e0a92863c49718c143164578ee099e706f46794d0f84da01921bec54d1a1d0c86190837c979705440e688e71795029661b8c29185630c40528c32867f) (ReplayFast.packedGroup 6 0x9cc61d8475187d194e02d80d905e602ec61f849d188e1a9c24d8c4308fe2e7c61a827901a241cc38285c5095e20544268653005a183c3278435222d2e7e02d80d905e602ec24a849d0506404c77686c3033e2e7a865c3bb186941ce21b8c40a007185c3098c3b20e6311a7a7c0d1187d3c961df8c2c9b3b071c02a83410e2620147c58f91002208f2389c00b001a1c4a6b3c2f30fb630c260cc6ab1b391f7e0dd81bd04bb30a41a28c36835701ec3138c3b00b2311405e80b3016206ac5de80d90ef230fc6168c3509061ac416882a904de3c9418181bf0fbe310c40c8fc319ca31020d5cc45017a00bc13a80690eba1d940d587dd186a0b44154830304031ac461f41ab987e06ac24184871876189c62341ab81ba30b461f80bd1ebe2004017860f00f62e841008c3b03562164279801304ba029c16d82dd186e311c30f86250b4230a40a184fb024e310c19a906c8b430d1479a813684bb014c7ae8845185206e40de8c2b186e0d142d0420181ba30b461f802f0bd6183c100875d0eca1d9c7a6884f103209746188627188e311413a86a70c9a359c88b8a858866310212ec1eb05b2097411b450181b62ef40178c3f017a2e840558481090612142438c3d1876310c62385171ff23064313833504e23d3c618412d81b62ef401780dd185a30fc05e80b10376050c8ac8c31025a1204241915b187a30ec12882571ff2096419a84f300ca3ce488f412d817a036c5de80dd185a45646188143037600bc03d80b301622e845428c3b0a02094412b8259066a01947ae875d05b63d7c61b812d068e13cc7ca4a8581ba30b406d8bbd028606ec03d8053187e02f4059806709f6432c2798c430eba1d9c7c68845103244f416e8c37188e408439a86a3200616fa280c0bd01b62ef461f80dd185a456461881fb004a050c0dd805301662e84825850109e62a1462090cb1886172c3ae8f8d1ebe20d489e812d0b4e30dc19a871f1ff9456e5d084810906121461e8c3b18862a147fc515983760b64640515782863ace7fd8c2885270b441548eb3052545563088c44990f13cc27d8c86a2a707240e28c29022e30aa812c2f31742008481286cf1cb21bec12b502581c2008409084f305e6017c364861f04a2095c12c8335204a04ac3ca8ecf10161d8c8a88c3b0caa239461e5151893a02ec8a180bd0c454096614814d028a05246208c2d177a074c06c90250a4d453e4008f5f229e0cd41a28c29029204b28a7ce990f8630ec307841e98930cd41a28c49185145366208eff02c21c14495503f988a1ac417c81cd01be01cc21b8c410b96057c13c903ea297145c6214fe9890a3fa28a4c7350cb2451e88a85c0a28b3204618514381b630d48a182791889450e06c8c2d187e036c61a8073086e311462086b1028e172c81fc9291ac2248a408c81510223da481f5141996a07c23bcc05b0ef144de19a8345226e30a2793c3ab119f0ef461b4171919e15b40b883951e4d407613e841b203a3f7a89ec07b05b62012052c0a10152120c2408485090e30ec61e8c43188e3fe484280a518691d3675c874ca273017c5d08d0f00ca30bc01481f30062009c75c8c3883a7016c06c8439187210dc61d8c3f078e120c622820908e230d424f80bb059e0bc417a8c33186207b430b826503a53f0e0dd81b9185230ac7b3c50721753b0e7e18c409c8b106c65ac617188931660178204858f07e40f982c7187e120c02c8c45041231646164c87826e30a262cc1f903e60b1c06d9009187e0b9c619807b00be404c35182cb0e2e0e4c7618f6718860ed443c8c3710320b6c65a4b49890e311a501c1fb03f230cc10080db186a0b1c1548435188a182c88b826f140526c606c80db0d5f30b41e08c348c9f07cc14082508c97196461e4603877630da23ac3c7090611c41048603186a034435884750c2e30c417a864b093230f432286af18b1192e06c805b017517ae065806888eb391420d420988e201d4620843918720f1c06c84831db230bc88b803d04e6082461882831e960cc400d8ef90c1e3d5420d8a11124a20241b4864e88e301d4620843918720f1c62380bf0d4e30d476c8475185d01d603a847088eb09cc89c4471882214a421d407581b2016c0228475001e00541e58c3d08e201d424c85eb0c2e26c461845eb81b2016c241841f09e613e427a8c2918863b3485d87b5210a0dec12c8c2b05ea30d461b81c3186203446434471808a11d41e58c3d0a52120c2088c47017e184461a87050bd6107c27984f909ea30a462181391d9a04d42388f03050603cc275862f169117ae353861101b22024427802d04b23d2a23ac475188e18442f586a71012213c016870504b209a4139864b186230bc2ff885d83e6426223ac0d9090601d420d84190c2e13e427a8c311852310c17a849f0f6901d606c805b10123cbc23a8075227a30d203ac0d900b601d223acf83102a20247978807106e036424180b9093e310c27a85c5227e30d476c8f4b185e09641418c310c2e21740f48475046e30dc19a80a7076e1c7c43e513f81a21ac4257513d81760b3c17882f5186630c40f6861704ca08da89dcc41087230e289cc611222e17ac722ce450c9944de0a28f50a26b0f2c1e48c3b086a30e27bac0570efe3dd44078015089d2f1e24a862e94d701ec5e3485584ca31123edc2610d56034417086190922)) (q (ReplayFast.packedGroup 6 0x41540934ed19852008c31390730996409216dc44d00462e8417182db188e30cc31386570ec33964839423186ea3a5c19a844d014e03841a28c2904622ef40088c2d028a049c3c68f490ec2127424d8c4718860b746288c331d830e1c6154761859e007c8a180ba846330fc0538e97089a0d14614833501c205240938ecf0ec6424422382cf003e00841188c47213609648a842318032008433882dd0ec230cc14f91910462458a74bc447089a0b3c01082570fa2067a722c12f1da223923cdc61f1d2d113661882d918660b7c61b8ec1070e008c00f80191c8a0b8462380211742195c2268c430f36132c6d9851901ed1e6e39a9149099e1702226cc3105b230cc1708c470cb230f416f8c371d820e1c615837505a630d41678e450ef22ef400f8d65185a30fc05580e10ab231443cd87a11f1a203c227844d00120f2c3f48c3b086645f46204ec198620b4c61a82cf1c8a1de45de82df186e007c6b28c2d187e0b6461982e1188e02ac04f80231742195c1d88f571cb21cd47608695188603cc8398c29214a30ea722cc3105be30dc1678f27076a0b846238499187a127461d83cb093e310c16c8c3305be30dc05580e106ea0e1c6158c510f363e0c7224f2785c21a6c6234ec18e62195c36748cf82c23102225c487187a11ac8c383c90895166e30982e104d608dc3e488190fe6166a31ac6351d8116868b4812680270bd40178259019631148cb806920121d7406e8311061620047af8835185a056c2d08c292336004c8ca812d0d4230cc6af8f270f85168661688cf05ea2e841a2906d1ffa310c38f8731090a06fc2e485a709e616840fd861f04ad466e61681bb00da049c61b8335076246667fe9091191e2ac28c9c1c71f1a0154065913d18661d7440081210016004c42282df05aa30c461a9193177a465446488b904b230bc622919720120ef406e8c2ca32f12742338c3aa32b183c31388591875464e0fc8044a23f071c02a80cb0286463c8c8875d1f1a20047af911f024e13cc0058013231a311c8638c3b0906216489e860f119230ca8c8c0cb1fa5463e0e380550196000c0048005005e049c61787951ed222e4405860f10b230ec3138c47231b121c17188048193098c064518b9876455461d83c70906106c7c188150ff221e2889cc3918760f1c24180590196125c8c58c47231a30b421f805b01b61de4804901505d230c46198c370c3206f4889913ca31b30ec24180cb002203745de900918621864170916ea317125c1758779087d055e4058c390196461461d848319ca0f1c0ab86a30d56106c27a8c470c1e310c810912ea30b172c8c28c43090a462689f8c44a30b172c622913f090e46146235187819630f423584810951461603083bf186e40fc1bd5183893a46061758778a2ff032c6188c3b03d2317c3e48819002230b43fc8ce4a2fb031c0ae8fd2a2f70a0c3175179988a119c61748f791ee10628bbc48722ed45d616782d722e945de0dd80550196172c3538811095d45d63bc8c34a2e7051c62050719fbe1d747af90708197032c067916ca2e309ac622516f84ce31f2396c439188a1cb461c462d8bea1964316516d985a00445de516b80221aba8b4cecf0ec63f7a8b3c149177945960a28c2ca2c700bc61751618f2a202c20f515f84f230d28aed15d18890c5e18b8c34a2bb09f45de515b8f2a202c89d5159829230a289dc4fb083d44c63ae8f5f00d944b619d8c36a22f0efc61a501980c202ec3d482f305d230cc61890191869166e170826b08fe126c24a867f188630fc61e80cb1612166c25750f98c2243e420f50cb8c4e41ce24e904a83570b7462382d1186a06ac0965013868a30a40a4901c83e309ac30b81f084e7125c621404581b60a0c17382511e96311402180451eaa01140219117185e30a40088c2d050605141398924975b30b45cfc345119d21f61388c2e8c9b03743da4467890600bc2f5876710321d9442780cb08ce311c3538611095619ac3264467890600bc2f587671032032c24c8c3d0d5a119a428cc29109b0d14301484b80be1b3c75c80f31d1e13423fcc6a71889194e1418651a26230d2238c0112259097e1e5841a84130cec61441d38e22287a008c0111742074c61a828305ce31e20e9c0110ca6180a03ac87d187d004603a8c41002210dc61d401180ea31040e98c43087230e4238825f04b230c462280d90c2e0f1c247841b10123e0c7978815178230cc178801118521ed424c8c3f187a082461a80d10d621912008cc3104be0964622861700ea310421c8c39078e074c621848f0836202479788071d9e0cf411c8011118901d661f8471188a036402d80751876127405d847105ee0bac8658c3688e311c421c8c41188a10d48094471988a30c4623861304be096423a847118822e7c1428c350e0a194442587f9175911c66228437187e11c461d4475a252311212fcc31188a03644268c4708ea30d476c8f4b185e011412f91172252214223ac47518763114354826503de10d45cfcc2f222e2142426cc31109a30d423a8c3b093a036402d80bb05ee180a23acc4504ca11d45cf8c4088eb31140f78c3f086e30bc23a8c3a909b31141758c3f041230ec24e87788ca7213406c86531e95404e61d8b9f80ea30fa329c259050230bc6228653187630fc23ac47500ea44ea426cc45008a30e40218c2f0ca6) (q (ReplayFast.packedGroup 6 0x146436744898ec2007c1e480bb017a08c461880f11856027c2448eef037230b40088c7d17791cc602b8079038a3d9405683351eb20ee41ba8c508917007c1e480bb017a01d461b82311862015c0788c2b00f203cc04f802317421c7c39887350d9e310c0e28655187a122c2ac80ad0efe20dc40785a909e61dee2fa844f20e60f2c61d4761879208c46188629188914663988349076d0f262d0847f046230c40788c2b013e0f240e281b9188630b424f849b0022311c61d8bbd0c3245ba1e4c47f016608c4618805701e230ac03c809f0efa20143bf8f2f10723e0c40784b9188e0f2424a8c3b0c32146400a8c5f04b2215461a8fcd0cf5146623f841a879303c46158079013e11fc1188c3100ae1dfc40784b9187a311c23f8079013e015c3bf880f100a3e347c183c90ab2310c24d8c3b0c32097a1e4c47f089e0f2c1e48c3b187210d42198bbd188a233c1358fde897311fc24e849f093230ec6218519187901d61188c3100ae03c46158079013e070c03a85a1097211fc24e849f09321dfc61d8c43187a203c28cc55910ed12e603a85a101e230ac0e18231186201e4079809f174212e430781691876311431487611866146432c8c43187a123c2ac8f748ec3027c0f6837717821cbe3e086539f0a0a6a314c26504d630d43bc8bbc8a33195c32c86950d9e1bec88a8518897301d42d080f1185608c461880f300461d5425c8761187912e601180750c52194c61d85a101e230ac03c809f038608c4618805701e61d543bf880f0796015c5d0844f0aae146436786570971146639785190b8118a603a85a101e230ac03c809f038608c46188057004603cc3aa877f101e18a47ac80e11742310c3bd8c3d0ab231441bb8c330cae1b3c22783cb1876146c839477b98561d8602b8659097312e4619475597421d54621848f091630ec61e90730caa29423aac6530d0315ac61d46538a2e41ca314c0750b4203c461581c3046230c402b807901e6027c5d080ad06f2310c61f8483090230ec61e851702d23fe21bcc485187d01d62d08c4701e230ac0e182311862015c03c809f0c52194c3be80ad100a3cbc41b8f8306f213cc03a8c3b0c32108400a877a80eb13cc0788c2b0386145c2858c4318821c8403a437981e230ac03c809f038608c461880570ca61df441c837918861a04357c61318891a06390809f14bd0de61188c3100ae03c46158079013e070c32988051f061df4797802306f230ec30c8339047b413c11e465381e2124c248848d188630ec61e8edb1ff118a662382311862015c07886290df61bd4808860f188e30ac0e18079013e1df405688391eb21a043908c4321ba070c07085c10aae0e840b9462981e62e84226c5f50d9d08c65d08231068a30dc226824907760ef461a8c79185911362d0802104a209642268c3b01e230ac1188345186e070c03c809f187e120c1dd8c3511720a0c6178bbd005e3f722bcc49104b2194c5de91550ea911360788c2b04620d1461b80f317420d2c3678131004618848398ff92096311c61e849b187e310c2bc873d0ff215643908b7d134e06a41b78b7e846303cc0108ba104ae08c461d82db8c4218a43674231974203cc01082570f36311c12780f11856027c208823105b62ef42d0844d038a310c24b8c3d187e1d840b245a1819630fa226cba10f360b6c5de8c470922096430780790ea90b6e208801122f61aba118cba101e6008412b879b188e093c1188bbd0ca630fa118c01f017602f45d080f30042095c3cd8c470922093c12c860f01e230ac03c809f0eaa007c05d81b9185a1f847ff8164813f00845d082cf089a0b6c62385a104ae027c61480f30f35027e167801f05b6311c010844d0b42095c34b80bb0d2a093c1188c3b014e038404f8073177a05245e78129188613cc27c85bf188217548cd4c59918a049c0978c4309e613e42df8c410baa459204fc2cf05b6311c010844d0b42095c34b824f04b21a543078231187602ac04f802300321e54767880b0ec6106c89d841f00120f2c1e38c4309e613e40348c3d187217042df8c41177a15a42b6882721b2327446e45a185b6311c1188c3b089a02ac0708ba1066a1684307861f0d2a1a5c3cd8e5901e6133c61485c11886456c46245a1866a0b6c623844d014e027c16780e10042094412c8c59186a0b5461b83451852168474bc471177916860a485a098b322e41418c2f177a004c61f42db846230ec22680ab013e0b3c010867105c60b5c61b8c3505b630f41e58761068a30a40cf825105062ef462281490c2240723b0cc3b04ae093c689860f04b245ec6178c5917790b6e1718c3704621134167802105b6095c87183b685b70b74619865b05ae30d41718c370ce208c4226809f059e00845d08335068a0d1c3678c2901ea30ac3158251117209641418c2f177a00bc0a4903c846311345d08231187a159462382e305b630da2b2c02300421f4431386550ec10b6e167801f046230f424a80bb089a008416e82d7186630d416d824f0616466415242db85ae30d461f8231187a125400f8d6505ba30cc32d9175089a02ac053809f01c22e8419a8345068e1b3c6148565099e049c29287950ff2118c8114231889a029c04f82cf01c200842238e97066a0b6c61b8345046230a47688c4705ba0b5c6198c3510ae30bc0cf8251008a09645de8149005e) (ReplayFast.packedGroup 6 0x44ec8368c428027168403a8c29038201e404e8c3b013e008461f82071dba344c2bc8283185e311c0098bbc840f01e403a8c290382027c05085a100aa027461d8c3f090602b476780e1066a312489b88c509f230b46218c4101ba06862ea81e48193027461d8075185201e40e080e1013e3e2c27c8c4109f6310c02a87771e9238b40c383bf209a30b2050cc37013a30ec2b58075013a058c05085a10c1e30a40e080791876015404f80e10efa1dfc05687f110163b3c0cc88c51886127c20d83cb187a032438f8c588193081c32c8c32814341ec31586cd01ed027603a8c2900aa02845d080c9013a30c40ab8c2b0382027c03c85a10efa20e46228627188e183c894867a82af03d416d412f80ea0cf4614409d80ea30a419e809c8143027403a8c29187e120461e812f0141032661f80230192412c03a8c29013e007c0d08c430a0a08245de87e702ae02a40dd81c7185a30dc6b2832918690dde01880cb18ee12ac61e8463183d0ca65de80cb188a4334358827b0eca1d9c3ee8819060619bc25541578046032482581a11886141403a8209177a1f9c06584f31852027c070812902ae1f1c7678c3d0ec604bc7ef91711861082601180c9209606846218505188213cc03a8c29013e03840088377185a31140dd91770252311c3ca91831032461461a41a18196008c064904b099613cc03a8c2900aa027c0708591039212140ab8bbd002210dc1bb8c2d188a310429080390eae204443c85c70de200ac31e88ec82af008c064904b09e601d4614809f01c2055c09483290ead055e03a915881e30e1c61940c9813a0cd403a8c29004202e412b80a1867a30c204ec0751852015404f80e1013a11fc24d8495093a310c61e8c3f188e072403e80cb0efe3e2c40c84f7188210cc61c8c450d4e191204ec075013a3b3c3b18157177a028461880c9186a05a43f3843301e230e20b4cf4f219a3112097cba1090e159462340c9974204bc80881a1187d02860ab8bbd013a3b3c3b187931e5e027c05280c9186a02840974157813a1e5440c8011086a10dc6168c3f1882055c61a812f23062d22064c09f22e2001e0038068814b098c0648007800e08d204ec0751852008c5d080a5186e0f2404e80a9039206ec0e0812f188630b46158c35002203d45de82091862098c244904b08ea05a43f0816b82d6311a244c0751852038427985050fce04aa23ac12f186a027c0118ba12096183c0b4823b188e1f2435588190fe612bc33f85c32265082604e82f304110f2603a8c2901c2049c1bb9166814b01d4614809f01c2008c00f81c7181a049c279904b0c1e0ddc5de87e7028610cc6168c39187e31140528031019604bc1c78c3518621ac413d86271fba1ae4458824911950e3e13582c11ec90dde008843722e630b2097c0751852015404f80e100460ddc17382e905ca30c461b8c33038e01ec09785a110090dde03a8c29013e038400f80bb0ef202f406e8bbd185a050c0dd81271ec60ca676780031159082600f80bb00ea30a4070802300422e840e481bb0382310c6168c2b0022069c5de82db04a2412c12c84f30a0a1f9c8828fde8343120462385651879066603a8208825f3da47c8812f1f663072078c1a1188901d603a8199188e0bac61a82f51862098417b8c3705e230cc6f380750332311c17a8c3101e230ac17b8c3705e230cc1bb81ed013e1cba0ccc075033230d417482e505ce30dc6198c3107921f04194860f06723072194c3c90f8201d40cc8c3505ce30c41748c3705ca30cc1948c3b0672218a194c075033230d41738c3101e230ac1748c3705ca30cc1bb838f0ce202e4011904b1db60ca46218c450e42184c58943c981e230ac03a8199186a0ba461b82e518660ddc1738c3103da027c329419980ea0664618823185e6180a0ccd01103323d3c7088c44833301d405c80b101e230ac04f801f013a07140dc81c3188630b461b837b002235941798c47177a30d4618826302d632ec61d416ba032311203ac01f046230c41e480bb017a1d840b58c4700ea30f423a8c2d0c9a30d424481991889122600f83c9017611d461687e102d6311c3268c350d56121c05e8231186203c46158079091223d223ac16b188e404423a448982d6311c11886af186111d60788c2b037208c4618816b188e1abc1188c3100ae03c46158079013e007c1e480bb017a1df441c816b188e11d433d407582d6311c3b0801f079202ec05e8231186203c4615809f091a01d461d8619091230b40dc8eee891302f41dbc01119762ef203ac075079203cc0118ba1076e412c37a844c876f01d438f816b188e123400f83c9017602f41188c3100ae03c46158079013e13cc76d8c43038a156405688370b5101d60b58c47091a007c1e480bb017a01d461b82311862015c0788c2b00f2027c07083b7187612240988edb0772310c1ba81c51e8e3142244c3b7187605ac623848d088e1d8400f83c9017602f403a8c37046230c40788c2b01e6027c07080232096183c398914718850ede0b58c47046230c430c848882d71d8400f83c9017602f403a8c37046230c402b80f1185601e4079809f00462e8424587f9187a21dc28c87550d9e195c1db8c33066a04c40f68f9d0f823e447c2880d100a0a6c0b5877a8a3301d428c8c3690ef2e840798075186e1fe461e860f02d2122461d47f98caa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30ec03a8c2909f2310427980c91886027c0708013188e081c1dc91651ec504be04e8c3b00ea30a427980ad18620d040098c47040e32d403a8c29013e01544028f911f0602b4618809d047a30ea009c12f015a30c404e8c3b00ea30a402a809f0c32004c4028f831f2208f2009c09d187602b461886190ce2032462180131856007c03d807d005630cc61e84970ada02ec7f7865b1bbd04be0568c310192310c0098c2b013a30ec05c812f00f601f46198c3d05e215b462385c10cb618646ef802a825f04bc61a80b1015a30c403a8c2900aa027c00c88051f2205cc62382f118663e7412c82631e962ef20b9c09d1876027c30c8855047504be0568c31013a30ec03a8c2900aa027c17582e5188e30cc30c807b1e563072056c0ad05ce30d41798c371e4a02b41768c3300f6027c1738c351e9e01d4614805505e630dc0e3877f101e02e40648c43002630ac04e8c3b025e13cc27c8c410baa06642dc8c3d0aae21d2097c011177a02b41738c351e9e01d461482f3186e071c1768c3300f602c40648c43013e03843ab812383421f9a056c0c91886004c61580f500ea30a404f80e1003e00845d085a1015a048c623879b040e127c12b80bb066a3e2c0e38c370e6a409423a8fee824702b461f85a1013a30ec03a8c2901c200840b98bbd00ce30b4091860f083e201c4058ecf0ece04bc1278335029204aa097c07518520964092c1491fbd048e0b98bbd013a30ec00f802104a209640b288b922f23ffa056cc3f0192310c2d080131856027461d80751852027c01084f309f231040978123015a311c0b98bbd028630b42ea8199187a01f43ad85790c1e0942056c075185204bc09181250192310c2d08013185603d404e8c3b00aa027c070802117421e6c103849f04ae02b47678c590e6a1be41a8412f987e16840098c2b01ea01d4614809f01c200845d0812f177a004461681bb02e6311c3cd820704ae0cd47b14173813a30ec03a8021188a011405f8c34825f027461d8075185213e462084f3187e032462185a1013e03840108173025e06ec0e38c2d186e0f24059842088eb05ec1da44218192068462143c989e6027461d8075185213e462083b9188e007c7ff86508773127c39a88aa8333125c88141738192310c0098c2b004601f40018c3d1fa6125c2b684610ece16e42318819200d04be02a8f630efe1dd419a880b0012095c30788588193004c61580f5013a30ec03a8c2900422e8427d80c9186204bc1798173066a095c127879b04b2311c0cc8f4f186a344c1418c2f188a2ef4017814921f106660098c2b025e05cc19a8021019230c41798257174203d43cd855f186601ec623824f00ea30a40e4809d1876027c1e44173819230c409782f300ea30a40e4809d187613ec0098c2b01ea027c0708021174223143ca880b0b423e2c03d807d001e30cc61e84210c1e095c32d83470d9d04be2d08c37013a30ec070807518520664462879510163da40648c31039213ec02a809f00423e2c89e800f18661084176860f040e095c62383510f1e1be439088e0819304bc04e8c3b0192311c30c80751852072427d809f01c216843898f8a8193032461a80751852072404e8c3b09f6004c615809f01c20bac2d082071f1605cc19a8341185a30dc06e83b102ea07720b9c5a100ea30a40e4809d187613ec04f80e105fd032603a8c290392027461d84fb013e03847a780c9177a00446168173188e081c17fc1450ead08263968c40840f01ec03e864b186505ce7a780751852072404e8c3b09f6027c30c8855014103267a780751852027c0e48c8081430bfc53884208027027461d80751852015404f80790382122c61a80c91e9e183c0098fe51885004e04e8c3b0ad6081c6238013186e1cd42458c3508ea007c7a78489017601d461481c100f2058c02a809f01c21ddc7a480a1066a0ee41ba817301ee155c2658fee8143122c61a8f4f0411004e2458c35002630c403a8c2906820282245c207188e004c61880751852070404f82eb0b4212243bc8c81177912261038c4700ea30a40e08079013a30ec02a809f08fe126424f877f187a310c40583cb09f61062064c0751852004c618833d013a30ec2b58c35014230dc7a78207188e01d461481c100f2027461d809f01c23e2c27984fb09f2310c620849f20421cd42df85d30d7902867a78207188e004c61880751852070403c809d1876015404f80a10eee21bc064880d09e613ec27c8c331886310425c8659187a0f2c22785570b72175479244759e9e081c6238013186201d4614809d18760bdc1788c3718660d042b580c8840f168403a8c29002630c419e809d1876124403a8c290382027c03c80550efe202c3be8f2f002630c430c823c8027168405080751852004c17682f305ce30cc61b8c3506760322009c207188e01e403a8c290382027c009809d1876008412883c98af230fa103c07900ea30a40e0809f00aa058c00980a1015a3b3c83d809d1876038401082f504ae0cd44628c43093e316439a835081430274340401382c6027461d8075003e008405082f30b42004c61a8207049e0cd407b84cf0996082423f8491091e02ec6238c4306531cd47f7420980ea30a40e08079013e03847b18f6f028a45b2103cc3f049202842d0860f00ea30a40e08079013a30ec02a809f090615e43bf8c471016) (ReplayFast.packedGroup 6 0x172c257844b102e12543ee9009186a09bc154830282e330fc0b88c41047230ec62280bf186a1a9c0658011185a10e461c806723163e0c621881522260a0a0b8c273005608e461d8c450d4e032c2488059002230b4672881510323e0c20d841f079613cc27a84f9187a310c6148171092e45d43bf4273847230ec62280bf186a036c35380cb092219c40088c2d0c5e402414d8c390872310467288151f06106c20f83cb09ea09cc61e429b847230ec338862f188a02fc61a80db20121a9c0658011185a019c8c58f831886205424b82838c8a30f211cc239085608e46228c3f0d4e0044616849b188617241418b85086e00e2141c6710472311461f86a705060044616849b188617246d386710d6a1d141b68b8685070044616849b188630fc2e480570856291c6d38a408473311411c915f0472036c804912b186108e611c8c3108e230d406d900884730044616823918860a6c61b91170472310c0088c2d037e124c8ba805b01b640541418c328537124c6228011185a3cdc61a82e90ef108e66229175002230b411c80a9037a06e461b8c2b2252159a11cd16b22ea016c06d90150ef230cc1748c3706722f043e287ef0f822034009829b0fda08e41d3429b97821f047c281ed07420a6a141c5a114d508e66158375030a155c2b68c3d091a44d422740578b4211c461a8285185e0a0c61881e901b609646228011185a016c00983b70ef211fc02b80a705c20b7c16c8c3f188e30dc619918305fa127c8018c3b187a310c1e585c90836201c40488371e5e08e419a8c870b4e168c38f8559065e30aa02bcc4508e230d41db877908fe0a0c6188259002230b402b8c472306127c61d8c430c2e06fc7774057988a11c461a83b70ef211fc1418c3100ae0a146178259002230b43098c7b1f220f2440281bf18863f0c24d8c3f22fe31021e4cc451862184c338807d00562f1c61e43b788e230d41418c3104b231140088c2d059e0bac17482e5188e30dc6198613037a4044535430b85ee44ba17fc2d30906185c89f88151f063e4482c40c9890606ec0a384f90192003c47340c9828e032217ec499230105c661681bf0372310c615849702e2440a176c011185a004c2e485cb1d86310a064c1bb09f223da033c48305f9001e61d8c3105a6032c23f87db188e126424f8c3d1886001c65a8eee800f004c0df81c9185a30a40088067177a2394404880b1e5e1d9c06480068413311c24c8c3d093e310c03e8059019611fc0f981f9185e30cc16882090efa3f1414a420984ba454a00bcc350d623d3c10481f303f230bc619826f002d082624a8c3d0936310c24e8c471e9e004c12b825104b209741048e9684bb07240e5825c8413014c03e82d708fe30647ee87e900520f3c765416980c6310c24280cb117230bc0178207093a12546238c3d188a09d4353806918ee1d9c61c8819095e171454240638936081c1048c410936017c0298c3505fe412c28b8c290fce05a47c682ed0176018c62242ed81960bcc17682f5186e30cc62381c700f6463217fc0cb004a0f141e783d7187230f424082ff04b23be462386ab10250bfe1e78c3900620f5c61e8c77047b1ac46224209893610cc2828c391ff200c461e8c45040e30d413d86b118ed081e804812d81ba30b40ad88b9185e004c10387c3186604b47594207988a03746168207173e30a2103c0bd117230bc13a8fdf0eba3d7c06e8c2d066a04b47a88c3318560ef446481f9186e0c2c18e4063986a09ec0318529016202bc0098ba104aa0eec61b8347229a0a3c120874d0889068601780bd22fa01a4616826d01ba30d20b9c01309e613e46148345026d04be13182d31e9e004c7c68f911fbe02943f380c9866a3fea056c2631e9e187204fcc29038e400204ec1611fbd019e00984d2808b004c09a8ffb09e6145c19a8c430e42313443387ed06ea155c033402d85ce093c0168c3b04a20f1c022407584fa3112022c60f188a30fc0658483202500b6173824f068a30a412886fd066a183c02f80131742426c1ec82db188e3114022901122522ef4013814904fa30fc01480cb232240f43b287671856213c40c802d095631042318433187211ac24a856f08c1019e0c28c2a80ab1f5c1814013813a30ec2b58c3f025e311c10385a1002601d4614809f01c2015461681bb05fd015604e8c3b015a30c400f812f188e03246219085186a01540088bbd196a34ba02ac12f188e02b461880c91886007c02a8c2d002242145de8263186901560978c47040e168400980ad1862027461d80751852015404f80e10376019c3ab8805177a051c7c18208825f1684009809d187601d4614801902e630d461f81a104b204bc6168067177a08ee06d8f4a825f068412c812f02e630d400980ad1862027c04e8c3b0c32037418d88a30d46216c40441a1813a30ec0568c310c32168400980751852027c05081bb076e30b20b9c09d187602b461886190b42004c03a8c29013e215405081bb185a00445de90d1187d04be00980ad1862027461d80751852027c2d0812f188e18646ce8c3705d230d46b38c3e825f004c0568c3100ea30a404f80e105ee0bc461b8c33038e0d0480f40138b42027461d8075185213e462084f3015a30c40648c43013e004c0dd81c7185a30dc00883b9177a311c1338cba802701d461480ad18620cf40978c37013a)) (q (ReplayFast.packedGroup 6 0x30b461f80bd000e2ef4029802b11163e747c68c33013e028461b81bd05be46344228c470902192a050c1690022005406e8c2d070e42440d689170a921b0204fc09d1862005c7a68061066a3e7461988350022005406e8c2d187e05a427980bd000e2ef442b8c2f03d205b46718501014e0b8461b8c471e321cd438f8c430b92169a04ec0610022005406e8bac80eb140c221406180263fea00bc011002a03746168169017a001c5de801317421d740308c31025a1bec03a8c410a063c3c04e8edd22ae005a04ec011002a03746168061173e30c203ac1690022001c5de801500c230c409686fb0eba037461680bd015e004c5d0815d03423f440b840618eba001c5de82670057004400a80dd185a02f40038bbd02b63f7a00ac169002a30ec28b8c430a1631040038bbd186a00ac618812f102a30fc24285c52311005661a802b18620b4c0038bbd04c605a427980610eba20047a68cb5046e005420e406180263fec0038bbd186a00ac618826302d213cc00880bd066a01846218507013901861698007177a098c008848f00c206fc61687e10bd6029400481330f91018600880bd014100ae61a8013109a3fea00bc2591fbd00460098075187600ac008849b188607246148135005601d461d80110936310c0e4809f185100460158007177a032c61481c90376310c616812300ea30ec0038bbd002e30c401580cb1852071c61b80610f5230cc008875d1e9a10c2065c0cb02d3004c09a4011800e2ef400880171862098c7a78fde813b027462040cb819630dc01580751876018404f8c290392310c1bd816a813f30fc04f80751876005c6188011000e2ef428585171882310c2e2812f102a4622065c02b00ea30ec0e381cb04e500ae0b48c33013e01d461d80610022005c61882d3000e2ef41318f4f00a6032c402807d187a125405d82f1188e00ac30782c08057005c61886af005505a604f8011002e30c41698007177a3d3c029807b100a032e0038bbd0022005c6188263187e3e3405f8c3900ea30ec219812e817f00c42f540ad837630b204fcc3f06f2310c008801718620b4c7a78007177a098c06580ad013e30dc03a8c3b00c2121c1bd8c46815b02fc03a8c3b0a0a30fc0038bbd015201d461d8011002e30c42408c3d015a3fe2065c0751876004c09a8517017f0de462140a1996a028203acc3f0022005c61882d3000e2ef41318f4f090632d463e405da05642541174017802e08c40084017987e017c00882f9000e2ef4622827b0176017400b8c3b017e311c104849f0932095c6218c3d066a097442884fb1c8a2394002820480bb311402e842b18750176307847f000e2ef400886b1017e311c24f8499188630f47bd8f83102a44fc43c85c303ca30b2008cc3500223112022d157185900460038bbd0022183c0f881690022184c30b8c4718760bac7d140118022001c5de804500ba30a40a488a0808b004402f805d1c3e004402f8007177a30c402e8c2902920cf444a4011800e2ef413e8011188e001c5de80cb038a30c431782e100ea405405d8c330b420ba45e08c370f8a1fbc41b80451852071c1a09011071d07160659009085630ec61f8007177a004c5d081c5185e344c0f986fd0e9a30e40338031040b202c3b385ea8197001c5de80cb02d330c410388b9185e071461d8169187d08067878250838b001c5de8467187d032e0088c47000e2ef41708075202a02ec61985a105d22f0461b87c51e9a1fbc41b875d019630ec2488c7c8197001c5de8fdf00d200c40228c3908661f9a03ac2e1000e2ef423f85a118fa30ec24d8495187e310c61e86a71612166c0e281cb03da30ac61b8c33070e215c0f48c2e8023001c5de82eb187e02ec065847f093a126424f8c3b187a310c7bd807d10123e0c797807503e208140178c2f117230c434d801083e3001c5de826b04ea30c445c8c2e80eb30fc0038bbd093230f424e8c3b1ef6202c3b388091e5e3e0c03e849f188611fc06582eb0d3e0044618862503e201d403441f1800e2ef40098ba1006200bc0b8cc39185e015e0f9874c8023001c5de888703e23fc461b400780b605c46238007136211c461a82eb1796015a003c239187631140088c2d04de30c430b8007016202cc05e80db0c5230d461f82ff05a6120c17688c71ddd001e11c8c3b188a09bc618861702e2311c0088c2d00b608040038c3505d60bf461f80bb187a120c24f83cb1886106c7568878800f30c411c8c4500b6099414180bb000e30fa141c171188e00441858c2c840331143518057040230d202bc171188e015c175831a84df08e461d8171188e015c6228011185a016c17a85b111923be432787df186630bc13780bb187e0b1c14186a30d620c5a141c011185a05c46238c3f093e310c065807b047230ec02c80571fd20b448218c3484df01ec11c8c3b00b2311405e80db186a30fc16882a904de120c7f3423982e2311c8c18c35047230fc008903f185909ce8a58c28847305c4623849d00b602ec0088c2d02e2311c17b8c372306445a0b8cc4500b6004c0b886130c2230c461d8c3f0196121c3538239185e010c0f98027078a0f3c1eb8c39102630f211ccc4502e2184461d86131862183c02b82390162280c1284239988a015c0b8860f0c2230ec61f86a7090e032c3098c31119230cc16e8011185a10d421b8c391882) (q (ReplayFast.packedGroup 6 0x440578007177a004c5d0812d006230dc0148c3303560b746178c4703e609fc312800a805300c461b802b186200540068c29000e2ef40028c2d0286004405e801303f200b4615903d005200bc617827f056a4142018c011187e00ac6188015001a30a40038bbd000a30b40a180030156029c05e82e3231e311c032875d23261eea016c38710f60c740c28581036d00ae00a800d1852001c5de8005185a050c00180a7002202f4058801305a60b8416f82d9186a30fc6238c3718660cf47b68f2f005630ac1c3887b10ae061c6178ba921fe17243078c43076a1a14810402b801a30a40088015000e2ef40028c2d028602f48384015800e4572002c0030022001c5de80dd186a0b4c16a8c31186e00ac002826d002a30ba015c0030022037461a82d5186e0b4461982d7188e0b4c61880ab014e00346148007177a00ac61d802d0eba453c279817309f631041dc8c42805b00440038bbd001a30a405e81248057000c16a8c3705a230cc16b8c4705a630c405580a7001a30a400880bd0166001c5de80131742189c74c83471f2a05242799139229e1d7200bc0df0021000e00180a9001a30a400880bd000e2ef461f91450ad630ec0038bbd090a121c6218c470c4e018a00ac011016207cc12c82510dfa02bc0038bbd00262e843a68277187200b461a4003802202bc0038bbd00262e8400a80171862000c12c8005068e09dc1388c35185e07cc005c057005a30e2002c259000e2ef478f887c800700346148007177a05240068c29000a02b4002809d0eba20047cb800d1852072462181c11856005400b8c31000600ac61a801300160d1c0188c3b008a30bc14a8c3303f221ec18e83830599011600887e1001a30a405880af000e2ef40098ba103e6015c61c8067078e23ac30784191882094427981650772311a018c0110fc2003461481c9188607046158007177a2e8403181a705b5002e00887e1000a02743b2884f0fba1d747cb800d185207046158015002e30c4001802b186a02f4058855f1866002c6178c690c1e31143588054801707ac1494005802a005c6188003005630d40068c29002202f40038bbd00a63d6c0148005006200bc7b18c39185e0cd40364003801a30a400880bd0162001c5de807b00f2028c001800b186630ac03283870eba3d7c7d78126802f0034614912b002e30bc0f480450eba3d3419e8234808b005c6178007177a00bc8958068802f001c5de800d185205240228c35225600540068c29002202c40038bbd00c2005c0e081c9037630ac6218c2d0fc202743ae87671e9a206404f8c3b21a2311c8368735066a0ed47ce80f0813f00440068c29037630b43f081c918860704615912b016602bc0038bbd00262e840d3809f187208f41bb409f80a20f3c01381e71d9208dc28a860f0559027600880bd000e188a00bd12b002e0042030c00d1852004405e8007177a01ec03c80a3186630ac60d8f3a808b00346148011017a001c5de80dd185a06ec640402b801a30a400880dd185a06ec00bc0bd000e2ef40298f22802b00346148011017a001c5de8c37038e005c61a80dd185a050c00a8c3122e218ca00ac00d1852001c5de8011002e30d406e8c2d0286005461b80bd1a2630bc017802b1eba019400591308057001c5de8d13185e00bc008800d185203746168143187e071c05e805304b24304619913d1f1a464200bc015000e2ef400b826d04c6011461781f31861005e00880bd000e2ef4029800d185230dc0e38017100a3e44422875d005630c41a080a4805700540068c29186e071c0038bbd00a6004405e8017108a1d740158c3900c200a40178c2f00db07cc00880b1015e001c5de801304ae183c0139041079e30f461d8f73188901860068c29186e071c0038bbd00a6004405e80171ee100ae0038bbd006200aa00bc015186e00346148011015e001c5de801300f601f4001800b186630f400b8c2f03ea42ac61c804500561d747af814900d9011600880b1000e2ef412c8263049e30c2015c011017a001c5de8013017e01943f08044802f30dc0038bbd001a30a40a48007177a002c0068c29038e004405e833b0139005661b80151862005c0158c39002601ec61981f900fa30f400880af215630bc03c8c2b0016000c19a800d1852071c05e8007177a018461a80df013a1f9c04f875d1ebe303427984331876231462185d50331027e0038bbd04da01a600880bd00d102760938f391a1d01860068c290022001c5de80dd025a30b4124814304e2222a015c0170016000c19a800d1852071c00880bd000e2ef40158c3501ba30b40a188bf1fa500ae00b800b001a30a40e3801100561f84792402b866a00346148007177a00ac7af8149024d00ae0038bbd0eba09dc05f4017987e003461481c7000e2ef419a80171ede30d200bc011000e2ef40068c29066a03740968c2d0492447a00ac00d04660d32006c011000e2ef400a80dd185a056c05080171e9a00440b480bd000e2ef45d08061066a1bfc04e8c31005609647ce8c33001a0b8462386570d9e45042898c3a801b027461880171e9a018419a802b04b23e746198011002a027c0b486ff0142037461680bd000e2ef40298235001a21141a781b91d8100ae04e8c31000e2ef4133802a814330fc0b48483090a452c61d402b813a30c40308335002e3d34008801501ba) (ReplayFast.packedGroup 6 0x34ac24d8d1f1a2a121c06786ab00b206f403d8eaa817b02f4715855d877e393a05ec0bd077e155e71c80c91c7902f672e80c91cc101de21a82811fea36b46dd848308723704021911d03e6016c76c825d1e963e246ca8335016202f4638864f00ee1bf43a680e101d603b40778d0b1ab61e6c27c81c11b8e0b5c7c5453f8a7e152614081f3008601722a0c4f91c8914fe67d85ed086a181a29cc3c11c8514762718ebe8a331d0c2ee451586ce0e0a282c9bf06ca2bba0a5ce9117162d942958b4a8253052c8b48128838f14140e081bb038e353a282c5050372070c67f450599e633ba281c7c30cbd14060a4813f17a113d664d815517b10e4e1c9829f0591134e1de839d0776319465844bb8a5a409a02fc05f004e094412784cf1ea512e624c8ef918c2133c3cd44b7a182232437e8c88873f133c07b421984320e7c4f344af95c2167c565449d9d0e2e0a14cc6d50531126e6a185cb1a7d124e02d804121d1123e54d8665153d0406053890f0202256a246c983133e3b9c4dc448b890e3062244ce1b19220aac71c448597362e7431b8b9688ff1b3c78380ef0e9911de3a485850d7a11e406b847088eb1d0446f4227844e39dc5d7447188f23fb423b446b88d62ca43378a9a88d719b43358a7486b319b4335835888cf1be42d68d1088a31b842cb87268323074429c8190889f240c335890a8897199456241e78742079a224c0270bfa2f92218c59703cd0ba61da82e91bf1089e1138606885f1b3409880f6882f2fa420b44218d32067a113c561044e1832190ce771c0d0bce0b384b70aba0c820f3c16703cd0aa603082f3055108661cf89e08417082c10c8026883b07742f2441986de253a20bcab706ca25da204cfe315bd0f1638c83c4873f0e841cf89e4880f3a5443243f987f236443548dbc87f31ac43538d9687ab31d41ea836f13bd0f561b28c7487970f24332838087930f24494836514290f261b1836b12b50e56081878e871f1bfc7964373898e1c6c38c8717071d0a0e1418372871f16d420b8395071d0f1616d8352877325f4332897e876f26b40ea890e874f1c5c35e43958caa15c21c7c4c71bed0e0e1b7895a87030e04508836512490e061b5836312ad064e283810303250de65308a6686ef3e9c57243758d0a105a1a3c37506ce0d1a1bacdeb15cd0d1e4db836515cd05f60be8576868312ec2cf84fc867b1b943758b0685ff2cbc5bf40c183720302132c26505fd0cee247913a8193033c0644339828e42ca19bc6e31c690cbe3a085e281571bec055431d85763bda18bc0430c7d0c2e2fa90da8613150c3c443038e3e403a16ac70305a90be63a38d8485db15f41c042e38dee0f52170c4bf0a810b7e1ca8d0285bb00646b442d98dae2f6a16ac6db0f450b4e5fe8a26858f161480542c18afe114215ac83b20710ab632e8663093a354a0ecc04d1df9030606081d884a7094c1288335059e3d8a0dbc3870162061481780ed036d0aa6365835285371d2472842958b324232149c40707f2181c36685f321aa10246f94283879a420a13dc25111723de213ac445055a110a139c1d70a72173a137c6f91dc60eac6e7426d885a1bec25f851c82471b54091426b8656046a131c6fb0a45097614090be820b041422e80ba847b1a540cf42398df240ca11bc3952169011e22c90e5099e04640278047177508d6331865d05e21a82118d0f30d79086e2c484e88413148c075901a84030d441a982f30401081e2da84c70eb10816295853e83eb14ac6fe41f187423e820f7c1df0cc507ae125835282a7054c83341e993a62edc09887ea83cf3c240e5c87f0fca20b435f41c5982e11a460a41ab974a34b20d3c01b004204620d0c0b103b906660878109195105ce15a8043050a215c8488fbe82e3013402481b482df03bc6f7416d8d8e3f620b5c4cf099a3a920b4c68f07690596337866b151105765978b8e8287009415282f1192d04ce30884fc825f008400c822c825b18b483041258e923a72091c749066d03fe08788b481f7434c8308525191103c63a0830921e9037e843820f0ac22ebc79f40cb8d12301a05fc5ed1ed502be34186b50e2a11f2056c32d0f1e088c0988026815717dc217862a81530e5c3cc40a7814e03f407f89dc814f27a407d8ac4813f2d0c04f853b0a7a2cc2052c9ab1315028e24b80ba81430a040f7409f96862d6c5a18539166d027604e8e7f0d5238da04ec6a70d5638fa042c59316cd01b65a7859916d901a65b78b5116f9019603289af131e14ac4ce406580ca3ee44c340658a6e2612031c0631a1205245f9406382b605145ef40618d960d4202ac05f00ad014e5ee8b16808b0e5c084879880631b5c3d3402f87f632ba016c6c90dd100ae76c86bc8053006408480d4802f0a7c331401588b2198a009c0af1cc642ac23c40118e2a11da006c6c9069d002e10d88dc801325841d18978800f121406284690ab205bc3d08f59101e1dbc22480090109001635084990cc5000e0068c29001644b40058335005630c400a800d1852001c5de8005185a050c0018011017a02c400980171a2630bc01781ab00ca30cc3ae81f91ebe00b43d2919a802f001c0028016801700ac618800d1852001c5de8005185a050c0018011017a004c0058c3505a20b546198c37188a07e4866802d0eba411c615400b805630c4001800d1852)))) (q (q (ReplayFast.packedGroup 6 0xc88e81f300b6003c313861f08760cfc3cd8e8f000e0cac601816f02323ba42aa403388de34da007c25d00860a047a580b10c9e1bf4635825d00860a047a580b10c9e1bf4001911d03e618842138493000f2ee442e40038502010c88e81f300b610d421c800f01423b6412e8f4b1f1202c432786fd00ae00cc00180eb180603b42f6861f205608bc35c82a70212043474d8bab08c601dc02e800719ee35146998d1b00f206e416b8059091501761fc8cfd1a02343424182d704f24272003c3c11a42312c67886a703161c144fb40038066097402182811e9602c432786fd001e447402d81f3086a015c0708eb9014210e4001805d1d3621741a8860519f6020c02f8e59019a0ca400382b901a1001e21c803908023e2476c800700560e9c1c68e7a800f06b403e86c104f234740df800680fb33f403e8d06800f312c68e8d1719e2001c64c403380860a047a580b10c9e032401985ed10b900ce02182811e9602c432784350872003c02d825d0dfa03240018121223a015c07083351f12028431586cf1cb2033426280f5099e0d4419480c1017a00ca060c121037641dc0e48d58806710e40218f4b065200e474d8f89035a183c76c8435006603040698e291c5e069471d40d3813e2412019c8d10066225a060c4390d623a6c7c481ad1db203041d380d19e0e245a060c279139900ce06080328193097402182811e9602c432786fd223a016c02b85f5180500ce01984f9028e391465b40c1828200ca05ec4810906336c6418e651b52063c0a98fb510c1028e2e087430e7101f6358814a8067030409340078312001a001c435087200cc00180430502028476c8f8900ba01dc07181ad04ba1bf419a911d00b63a6c02b80f70d9a18ac066807d1aaa36e46d58daf0382150203ec13b11c6244403dc36d11f501de68c83c11a090176021828104ba1bf488e81f300b6015c0798f5300b9000e05082811f1206b412e83351db207cc021805b195632e46668003031601dc64f8d5d077e334a03bc1b919ba33a409080e709f2051c722890719c2098c2659040806707cc02d8281008601dc11786050066447403d808304a23be414e407b850210e46988e9b0d6501de84a8033862e10d4140804304ba3d2c058864f19f607cc1408ef90c3e1894021911d00b61b3c07a8056801f01dc0078d3f0502010c7668dbb1aba0ef472e400f801e152403d82f5193a07cc1408ef90c3e183c31280c9017a10d400780770146120c021911d00b60fcc1fe807d175e396402f80831096328469e8d1f19f2097c06888030ed600cc62982bb007d00ce019818d0fb101f603d82f5193a07cc1408ef90c3e032405e843500ee028c021911d00b62ebc6738baf07e63be430f860f05ea120c02c8d3d1a3e345472c805f010601f412f80d105a233e47c188051a8e070c24f85c10e6a34aa03dc00f0502010c0f9807b04b902f60078281019a02f486090f11a6102f6007828103e6010c03dc0bd119201ea066c04300b607cc8208281223a12e41fe85488193003c45c817320c20b9c67a40a38502010c69a8ecd1aba433c6d6407784ba003c21c84350502010c88e81f300b60cd403b8ceb1cfa39ac0a084f9220242643ca83fd1016239473a9041096e12e445e4077801e0a040f9804300ee232477c807b917a426203bc0770872016c307824d00f6120c06687951016032419d841f09f2370474180d90145033619a8077001e10e40508cbf1b82038c0a084f9025501ee05e861f049a01dc0078439086a0a04021911d03e6016c6d68e6d19be036484c83f307fa01ec331849900be1182041cbaf01ea19f203dc1410dfa048432c8baf0cfa399c1a880f509020dec6b98d471cde13dc2ac85c5056901de0078439086a0a040dd807700f60cd404188c90c1e02f406688610f2a3da440587b101a639b40a98187031e321415d87be81a7183c32c80c8819b33b466f84830672030627c916081073b64041864f050210d421c807700f602f430f86fd008644740f9805b01820c5c1fe874d0972198a060c281086a10e403b807b0106193c37e800f0086152487080c11e95032624185648183034c16487171dd6245a05ec00f0a7d020e14090bc80f707cc689824f1e3e0b3c24d807b077e398203dc0c90ab901de0dd800f087210d414081f319d639f4735813b01c613e403b90c11a26093c70d8e39059e0bd403d80cd0eae12447404077850210d473584391cfa13e40078ceb027a1e5440588e51cea010c19a8ed91e963e240588c910c9e020c37e8c890911003e21c843500ee02f42438121037a05140078e7d1cd613e40768d7f01de0a040f980431e963e240588c910c9e062c1318f53120e0424117400f837a03b40708077090e06ec05e8335087210d414081271ed21ec40078e6d1ae6172c0608f891909003e07081bb066a049c3ca880b019e03bc0768281008644740f9848304a6183c20f841b09f2003c2af879b1d0a3b6416b8e3c84a723246b18252837b02f40de85568acb107c12f84f91cf1157e0dd848301923d8c0738d828aaf010c1408f4a8937155c71541bd8502010c88e81f300b602c40de874c890f02f424d84871db2347a24dc3c100ed121e1408043223a016c075834b00ad06f637e864e817b01dc1408439086a07cc8608d13049e3c7c7a082cf05ea02f46a48d3f1a6a) (ReplayFast.packedGroup 6 0x14fc37e84870d9a1b142fb861f0d861ae42ac832d1e0e098c09781d88a0f02ac2b084870a0e3f1c2df45078dfa10b45b88353085a04c42838dfb064502ae2b0870301561554243853f0ab21504125823b0ae21a0c249c6d70dfa121c31586c30d72109c83088570666300c2498027009e11122c1cc031e0d01be36b831300de009c1168c03066515c6877906080df1b5c00d801900de15c42224579826a098c075812f066515c618b804f066508ee310861f088637ec11d86b8891304bc26843a9875202ea055c6fd07ba121c2b885590d061b5c37e842d049609343c880ab004e02ec03786c3091115c6243853f0ae210b45fd86fd0c5e1a3c83445718dfa0f7421687911a9a1b5c1c88fcf0af2092c01385710f363a2c8904579885a1e443178b710d1e0c8c05d806f087e014402788b48ae310b42fa8dd88ac3121c34185608ad7300c8904569803a0a722b3c3552176348a2b2c4431bf63d2a2b0cda7090d157e1a9813501d63c1a2aec6cd0bee13ac27bc11509ed156629f8d4c8a4f1b3431085268893051c2b1429b8c3e41747a242318e920a6c11884488aaf1c5435b45498d9a144c5b84541890e1bf44e5442b8d1a10ac317453f890e148637e82491395146636b84f986a617d409d44878a32121c321864709f1079e2cf81e68a330dbc1b384870c86256c844866d1285060e076818289b3167c26c44fb8cda296227cc36f125112a612484a905150d062cf86df1d2a208c3a78611068113de086802689930dbc485418d8af6063225cc36f132d12de1d5875e895f04c415a44a98952092437e8073069e0d4c1d787b4895310ac34f8dec893f03ac4684487890e192424f836f1249127e243863d22121b5c59e86fd0bea126e124848b092b3cf4819449187421664258448b849206c2244c32d00aa10fa243c36f13691206185847f9abe43b2234c16f1ce51196264831a88c703b408c43a588ae00420e5c3a51dea165c0b381ca88931d2420fc5850bc9106e22f865c87f3161401843ed8d2e1a6405d43dd8d2e31cc24a819e845f1cec1d58f05045e3d9c69143c789be1f32050c7410d0a0284197439397f60e4c5d34157862e0cc2050c0a102ad0efe14f807e876312fc18d43ad8dea0c8c36743939e260ec21c3c39709de0ccc26284c30446084401341dd8dea1a5439e412b81660772019c033029204ac5df846508de2f121bdcc270292350a0e1c39b03850cfe1448779051503360d38332816b02d40664079816a01e219dc0b51aad003e05a800e80af02d402b4007816a001a03bc0b500ed0ce605a844883b302d40ec4335816a11fa105c0b50415089e05a8226855b02d41564321816a0c82082c0b5020908c605a8230852702d41494329816a38520f7c0b503dd05ae05a816a815b02d4056416f816a05ba191c0b519510c6e05a8fe0833302d40cc41e9816a07a20b6c0b502d9032e05a80ca862f02d43a64307816a42aa17dc0b50ac10b7e05a8db281bf02d406f42d7816a0b7a168c0b520810b3e05a8f14859b02d47c342b9816a0eb20edc0b503b50ad605a8fd6854f02d45d7429d816a20aa140c0b50f51098e05a830684bf02d417d425d816a35ba129c0b51d4902ee05a80ba804f02d4013424f816a3a3a068c6d701a108be3768f0c843717ec7c041fd9dc6077e85d8350839312d4296881e838b1b5c1cc871c8387024416541c1872e0cb20dec717065906ee124830a81430bbc0fe80a12189055e7e48157116d06e634281e2804300847cf41b7a1c6149411e40a18d9640d405087ac811302d4413817b0eb211641c381ef0cc20dec0448bcc835b02d400390af004d06ae36781a5816a077a0c6c5ad0a31062605a8c22830f15fc38e4173816a08347eb85fb001d055e2fd8a9482a716d4290414b87ea086a0a3c0b5021e2a3a0a0c0dd05ca0c6a09ec24b1fe504ee79a8134825707145e1412797c2056c68540f7829205145fa40e38646217a070c21f0b6502de1cd8091059902d605a80b701c20dbc1b583651166230484490a71176087c33688f081c302d405b88a706da0d9c44488912112429c446821f0cda227206cc749006102de05b836106de225205bc8cd06be229a05accc1191e214c38880b5016e226c1af889881a709845fc40d187220492066c00705460e32064c4471d11030620085511dd61c543b440bd8be607cc304401f8046007c2b18d6f0659028e56484af15a9019e38d8f06806f11bc01b83c700ce1ff41f640a18ad2125c81a409f8cca19ac59640878f1a1ffc1f64083890211a42548773010d01f62a6858309e101e674784ee80ef302c86f4065813e019202fc05f09f613dc725405f9c9a13e472f405d830203da02dc0a30b71003e3678007899e13340134003801e097402182811e9602c43278003223a07cc02d800701d6423c7e78026801f097402182811e9602c432786fd1f123b64001800f06a2323c78c8bb9072640aa02cc3dd0d8d015e2138157004d00ce5d281ab0066313a007c00f04ba010c1408f4b0162193c37e800303e6016c1a88059067e015c195800680b317b465480ed10b9015e02182811e960974058864f0dfa02cc0508003223a07cc02d86cf000e03d4747849302de046421384cd07ba067421d862b036e061419485550712362c3c5400f84ba010c1408f4b0162193c37e8f890142)) (q (ReplayFast.packedGroup 6 0x26e037800d0da6353404d80d7873237c204dc06f013600346d38d610e92389418985ef01b616cc6a682cd04da14a481b83f3042a08a41c3907307c619d482186710b4a035c2bd8c61152e01bc0068d610e92389413d85a51fb6424407c80eb069a0e741e1881d09b60db41b7891e81af0b5481b83e30b661d24712827b0626036c06b8eed0bc20e142c88fef072209ac824900d0ada0efc46988971fb61c8c43f881d04d20d0c0aa827d123509a665184db04d2185c51a409b80de00346b087491c4a0c4c06d8eed1a9a1b4c5dc86fd11ba17b420283f3042a094c007809b1fde178438d85828137151c7b0400d80de1ccc38184310aaa026c006806f0bde16cc136845d80e60a1406586b88887032c32f443180de003416fc0df0046006410786ff0da617bc16f40a5826202921c7c35320ea0d42052c38f0f1d026e037800d00f71b4c37e85ed09350036037807b01361ba42f984011a9a1834114800c8137353403785b3206e0fcc167870300de01ec6a685b30bde0b342aa8215206e0a9c1128229014a1e040f0809b088610c41df44439a9a01bc2d982250e0601ec2f782cd0aaa110c22e9091090d11766a6806f0b6601ec2f7821508ee0d32221cd4d00de16cc11482250e061e0404d807b0bde08541668555206e0a9c076845d0b7607843818555014a0efc2b08c931b02062c6df426d84ea110c059826c88bb11740158f4b0e2a3e3c86b445d84ea110c059845d0559121e2d9900d1e323fe42b2447791923be432f444f816609d2218d0bb093d0efe1b788fb0c822432006c00d04e50e1e15382fb0c0d0d060988272863b1b4c10042c1a0e61ad215bc13104010a6e1288ef91d8902960528641056e0a6c29e891e856f14dc790429b967e190451941e7957219bc529407b80de2ee446e83f31a9a0b3c37e870300de1e045dc88dd1a9a0fcc12990e105363bec02581e70aaa01940f085ed0dfa1b4c7a98c0301e603d45ea88d100f50a6e21a80030f71025604a82c8801b0bec07590911e0e1c5c14d82e900190a6e77c86c284e71b2405e423184a617c416640bd86a60d4405e902883d70b042df41e78bda1bf43698f531cb201542a4835280df121c0dc829b03ce01bc2c384870e92071488441e78536121c03781eb1cae08c40f3836f1605079e23b845916664424068836f1216265c4d181e712e908c61b7806f090e07ac72b829b0a8e08c45814081921625f4040893e84bb000c22041e39ff23b5a037c48700de07ac099c7410265072619486bc8267078c35e8691065101be14d8fcb05362ccc037829b04ba04cc03782b7053609cc7f5836f132e242c2cc9083107a211c1a081c91346116414b427380de04cc5f2829b03d60d9c6f587cb2122087408681a4839325f4227866f077e24fa099c06f056e1b7414d813309720724264825d86ce42dc6f541c98a6216640ea84b106de0722099c06f053604cc2c5878302264422099c06f053607ac0f08705099207541b38deb2112150c44f836f12ea24fc4be83a1010236846368f19013101be14d8fcb05362ccc14d838705360adc03787f704ba12e4099910884bb12e42cc84b504ba13248848399103e2104440827303e225d212ec1d506de08140e4c3a112e904ce25a85990dba42441c880f903921514440881b066e208c099406f85363f2c14d8b33063a0a6c0f5836700de442436b87cb21220874106825d085717ec03b406f80de0e1e1b7898880df0dbc0f5806f090e255c36b87cb072220bc10e820d2242268c03b86ff02f604c41c683530cae22e435c431d85360c741b4caf7135214dc4c4431d85363f2c15b829b16661b740f58367063a0dbc4ab85630b3a043c106825d02de17ec16c431d86de0d9c4ba895712160e840ea84310962268c2c886ff063a1e3c83a8352863b04c40818e0f22410ade14d806f16790a761b38e92853718e40f5806f06ce3a4c844836f0cda2502136cff9055907ae03781eb00de09b2131c2630d7909b631c864706de249a0f5c36f03d508ee012801d045907ae4928641136505a624e8b6a827b093c36740fb93260da405140af816616f2055c6830d6901be2ac80ab090e01bc05780fb022a043419181130daa1a2c14e813d09ed03ee08a810d06461bf4260816901f610b42a1843a815f01bc2ac80ab0dfa121c2fa84c103d61a2c05741eb8daa05a42168dd911f20a6c5b841698b7617043468da680df1564055848700de045408683230d0604f42a0412d827607aa07dc6fd022a043419184c107f603ea037c06f090e2fec2ac90911e8605a435c406f81561b5437e806f047604b426f86ce825b1bf405585590a7e121c1368589052e0fec23e8387025a41846af831d116909b637e80ab0476130407d84868477156405585f90bee13dc2438ddb0c3e02be3618f0680df1564055853f0dfa121c136823b0982418434190d3139603ec36186b9027a016412683fb015e0adc037423b8ab202ac29f86fd090e17e411d855d08560d5438a871b0af21af2260c6d509821b3a2b0c36f1325019e03384ee8a831b54127867c8a0f000c21f4493a14221fa16dc42709a20b6a055c6fd07ba158438185410aaa141c12580ab0a7e1bf4243823b122e1b5c2b884930d16431c2dd8dfb001d150621680ab0ac214fc37e84870a8218ac3458d4d0dae41742de45418a0e) (q (ReplayFast.packedGroup 6 0xfd41d282988bef2a5c32e417d804615f422f817c8be700242ef45eb86de0d7c4f145e3876607840048da5076e19942a445df8b76264c72f45b7863216da2eacd8d0d62367a2e4cd2b028a36920c8c6690cca24fc5318a7d15122a440c889d486b70d6c1cf45c79286275c5328a7f152606445454341868218f43218b908b8b2d7c7db8b7680d305a403443ed87da18ba2dec2a50acd0bce5a58b0513ee2dec1798b148b73115c33145b18a860fc421284408b5b0fdc258457395b215ca12ec4271d72097431845278e2a1efc21c847c88cb149c232422b845619a4333866514dd08ae1158a990cde2c9a115c66b0cda29ca0b4c16900da18dc2ef822a80db01b45bc859316c505a62d4863702d116a60368b888b4f01a4031899b138226341bf89ac8b4b27dc5a58b7b162a26fc0c88b8a8b4719a43368b9285ff109c1ed8e9e82bb2cbc0ae82ff0b262da22d0c5350a7a2c7a0e5c93111fa24cc49e893b0396251a1cfc6690cda26d21adc6690cda27c45c08b0d168a06445b941c58b3a084422441a3a122068c0e242fb8dae018429182fa82530d6c133839e81cf039c09444739e5206740e242c988e6196c164459f8bea11966d88465004d166e4c98e8286f7423c1bd458b854634e22c1c5ed078515e66e081451a8515c64c985708aeb3e6c55045718b763a0a123c3ed048e067c22d80ba8adb331c2b24567800a197a178c2f1054915960d2865e84ef013c0304261809a3b2436781d90be208b2093c12704c2099c6044127980209dc6f140f781ee049a2afc023003a046229fc8a5066509c637e855e810b09dc13882671b9101a6042806883a3270c5c781d113f101a65ac8b8d0b3e01a2042cb51010a01a2291c32d1e0e013475b4487885a1bec291832d1e0e132c5eb42fb8c420d4a0e1c53f0665054e08387848283131c37b81528223121c5608531158503662bd80d8816f02dc0a081c28217044408582fa82031e7c1688d92814f0404053898c8ac31d0446b455d843e37522acc2e704ad035e36b80d68a83384c2a045278d92149a117c73f045d007e1cc801e867b1b7c19e451d87a614721bac74106e901d62f88074815b0e5c0564013811a004a0b6c6d702d900a61cc8028859f0b3c2ce45499bea242c0eb89ea8a8335dc4ed453f809e229229dc3ef1d6914b675c850b809e103a09ec6f50279142626284c3056a0cc2276c37d0ee1136e3368a7a827b0c8c09e44c98bee3e0218dc4c7063512ee37e824906a61b5c0988fcf056912e627b82b506650df620183f109ee093c1be42e5898613da121c24305120a2c0ff82e500e60c6224fcfeb16a90d065ca86391731082625f854306821bec216871b04123c1a24ed107136902fe11480be81cb0394367449b89762cd429d899a890f14dc2968aca8833150c276440589ee3c1a1d8c63907610fde2ef8168854334e415080ba87e7084419643b18a122bd21d7c31100e6095612a828c873f328c62a8c631a950e1e10a838680db01b42cb8b56870700341b0836f17fd078e44f858907f6078c14b411f823e3c1a1a0c6fb085a150c25f82090f050cd61b08972864316741068448863b0de43368a5c86170cb4783812f17ad0ae65d382b91fed025604a82c484f70d8460242738daa0ec2115cb770b262d7a0ddd0b11e0d01be1b0836f12d5015e0f98250801b00340378057037606e42d9821f070505ae059831881e70bac146407587ee181a02bc05700ea003437c806f0da60cd42f785b3206e1b3c112821507e60ff418b816b08ee03cc1aa80db1dc2089e45e903b036f1a6c23040db8df20eac1c883891192159a030cc030231015e13d80db00de08ac006806104e6089c2f686071cee1be4369823d21c60c2c1838057068a300c6eb839f036d08ae13d80db044e09cc11581f306160032139c27b01b6089c037805117710186030827b01b5026e079835080c301bc36985ed0cfa026c030832081370034113809b00de1b4c37c82bd04e5089e13d822701b70d9c06d406181e6018213dc1b9001909ce02a834e80eb01bc16f836700de0ebc03a80db04e608c41a082cc84e701bc13d840504e604c417d860884e70ebc03782730c11036e575841880eb0ebc00686f900de1d04171838501761af406d807500de00341c283af0e821af417180bb01b61be418e43af801a1be403786d30e0617b42168e590f72092c1538f55059a245a05ec071051501d620280bd0da604c417d8df70a2601d218ec607088a10fc366850b06390e161d78693214501ee12784e8801b01ec006863d00de0e142d9821f0bde37441b3866914ad00360379037070a16cc10f85ef1ba200341b38a5907fa10c63378abc80f701bc03d838487070d9c1c1863d1d250f7687b8b410a7a2632110c20f0442009a1c2c00d066a10c40068385066b01bc6a688dd045208541c386fd1bae237410a86d30bda08a4007860707ba300c19a8c61212215d2218c6490c820dc44dd4419942618f450a440d9e0e1c6c03c438586de0e121e1c6c90d9a1b4c1dfd08f04010e16493863d12510d0e2aa844486271114285843e84f71834037426d8aaa09d2113c8dd00dd026e5dc806e808b17b42068540801b01bc00685a50136089c00c826d008a08940548397114909b6006809b1cae353204dc00d013609a66b083110196369a0aac3670831) (ReplayFast.packedGroup 6 0x25e037801d21221b5c3a5906b01170e2c0ce871c803b01bc190808b00de0bac7de801d0046009464b85fb0cba159422f9089012e414c2ab830485d7022c64b82ea8387172470581c3055e24d2175c08b0bf60bac32e43419992334c5e88cc3199e434466c4305830a07940d942eb87a23a9c10bd0890455027e276809f1725070e63f8e5d08de391a045c06f064201bc04582eb004a0f6c3e881c30bee085c6f041c381160f6c21381c285d70f5c190408b80de0c84037808b05d60fbc89142f3864217ec0a1c1430b710bae037808b08ae0c8216ec235017216f2162c0b101661a82045d08900de0b14045832d041a0c84165c5fb0bed0b161968255843e08aa0b5c2eb0631056e609815b1b4903ce0b582f501e505ae350816b04a9022e16e821700de196424c82cb058a022c18280ba85bb01bc19083d1216e1b5c2ce821f18420b7421d83d10aaa1c247cc822a85bb1b5c32a806f064230842ce821f07a20b7421d86fb07a20bcc21f807301950bce29484990ce21a8475480b103ca0d041bc82f3023e16c21a0c3b316c20ace159800885bb0f4416e406d80da16a219aca870cda17120b2cef309ae059458e42f18a72371a0bec17d0cd619b453442dd8de22bf2147cba30e0d070e1eb8423046905f653e866f1631052e14785590515052633182f10cb904de0be84b880df052c1b4806e819b0e7c4a18665127d01be0378853211219e406683dd02960334004806f02921d2405586bd1b4e19c43438137065a0a1413a8529023e0cd209bc54705ba070c892853e819b0524037814b019a087c0a5806f029203341a081370e920ecc36b878701561af46d382850d0e09d42ec83b706f203da1a0c14b00de052406682dd8a8e08743a486d70c1e1af4092840f04f70a1422240cd819a070c29f8071087e0a2c3e88da682930cb410f81490679099687e8361077105260a5806f07660cb413d821f063a052209bc2dd026d052610f85c30dae08ac2c2871d0a4605243df82850006149c75a843504ca29e42d18669093509967308e211bd2396c1328e4a82930edc2ed814884f7052c196821f076601bc36b8523063a09ea179c341090909ee2a381490f7e08ac2c280351d6a1c7421a851f0b22175c2e4861d0d5a09ec17943839d6a08aa0e5c1a11d5e0a3a037c14b065a085c10f821d00de1c4421481cb212203e408c846301de0e2c1ce82ad0706405c0ca85290db21174044849d8cda2c0222ec66d0a9226a42d689b88707087c10b8711212203e41ce839f055b0e0c4a341cb9e0e0cb40a5842900de087c10b820d093a0ab41cf8047039510a6196821d02961894783842900de0cb410b820d0296117424ec1950e8a1b2483282a50cbe072634381c888bb087c10b845c891f078450c445d87661c447bf81e1063a1174243c5bb0c311176023822a885301bc196821d02961bbc36b85f5091d0f764a2866d136d0cd619a89c2870724dc49e837f127101be037814b06d30cb410e8624823f0e0c78b406f80de0cb422e814b065a085c10f806f07660da41ee80090c0612742c8821d03c2121c08f842900ca113c04986108853087410f8428893b136c17f448782960cb410f821d07ba00241b4806f0a52155417f859108533c1c214811885ff0bfc4b889c312220a0c4d742ff87060bfa214c42920f20952214c3110652032c21484a1087e114c5d543dd876601bc0f0832d042e087c159845d076f1494309436980de0cb410b820d20c241e4152406f865a08740a5862500dd0cf631c83b8830f0da433283dc80df0cb410f806f0c06061c10cc5e3043226f431b89be8433190c24e418782960cb410f806f0c0600241d9874b03c21b5c10c85d5090e01942ef8da11cc2061c1db8643067917560a5832d0bea087436b85550df6123e0308f0684330cb410f82170a4901be1968217043e052c31e82850766078410c82b30b92123c2a4806f0baa2e4a247c36f0cda123a320c35f160908663df83b303c2045c66882188c7f019450c463d87660cb410f821703c2052c31f863d0a4a03dc1bc86128c7f148c029463d865a0874106814b0aaa1b5c2cf463986c216c62d1848e84330864269c8d30bd508660f084d3043113b6333866516510ec6216843e85ff1fd419a42b386de2bea0a5c32d041a08740a58161849e13b20a5c32d02960acc106821d202e0bfc783800300e60ec4127816087630cb4159820d1e0e043425c83f1084a10ea1bcc37907622bea17fcf070dae13dc12783f10b620bfc2204633834a1a0c74f462f9b860f0471f408183c215240408c6e85673c1c19685430aa2083426f82b300e610dc00183ec8567150c27384df065a154410684f70dae0bfc21f41619e2213dc1f887d309d21c54758810d07da06940b0414b85660cb410e821f042e083478384f7049e052c11543ed8dae13dc2fd83ed1d3d0ace78384e50aa21d2c159462d83aa26ba314cf1104550cf64df89af133a270c886833d0529189684884630fa9149616e8ffa877325bc332896a855b0ee4333866b1369058629282ac829305846938149181d05860a6816117b1188e42b828c8c4317042f0461f981e056c6d0461d9a4a05146cf46198b9201a469481451b45184e309815b028a2f62309ccff02922faa308c8e91c45183e01181191e0d180e4db836112d517f61c1846a874b))))) (q (q (q (ReplayFast.packedGroup 6 0x3b6c634834104ca056408b40e7860e069416e407380de017400e87170e360e64002800900da0e5c19881a7029a072c2f2405d8012007438b871b073200140368853072e0e4436b80e100ba0cac106821d0b3e04e2036c0730872107202ec01d00120174002833101c217d41cb839907221c6c38b86d7009e157c0d381190b3e103c07780470292114c17582a50cbe1e6c19f405d800a00741cb83f106fa17e4106806c8013001400e839707221c5c02e8ef10e1a3ac436484390011025e38b8eb10aa23bc41cc832b034e053202ec06f003a0e441d9839707320384159805d012e09940f080e7022e1efc30f40e794f6061c2d1409780ba038403780050872039c2aa405d803a0e441cc80f300de0384159800507660cac027855f034e103c023813f029a017403285de80bb0014079801d065601bc1cc81a7029a0e44070855f009e103c023811901de03ac1cb809700e610d446d805c812f025c3648f92829b10e40a5413f803a0e64037839101c2157c002804f081e011c08c80eb06560e5c07982b303c20ecc3098073087210d402e88db090d03ce00e800500de03cc1cc81e107220ecc1cb86d701c204fc0a6820d043a0a042cf83d10aaa01942078cd51b4211640a885de829b0074002806f01e60384198813f8bea0e441cc86d7009e157c0d38469081e155403281f881e70e5c1c880e1063901be002801d072e0fec200822a80db0cc412184f6800b001400e87170e1a1b241cc83971de23a9c1c8871b0632002202fc05f02a2051464d405f996604fc67f405d83fe0cc40d3816a801303cc32f8d5f0c460a2a002c009003a3a9c1cb8399029a00741c883971d4e0014195831d00f2007438b871b07220e641cb8ea700120014195831d006611042ee84250a2e143c2d5805d056900ce2a38078800b0cc4004801d1d4e0e5c1cc814d003a00cc1cc805f003a00cc004839707320e4438d854d022a043418087d306c21b34261806d046a001403784608307151c4e2411799aa04fc2f58d27022e23ca019c01d072e3a9c0048399006605363df83828067007400480331d4e0e5c1c88e1702730c7403cc1390766067419e40338bea0e5c1cc83910dae0cac121803300f201c40398119047e07fc077879b051101e62fa8247051500ce08a8160801300cc00e8ea707220e5c1cc871b00120bd40c180790f7e0acc19881e107660a140e38103091e064c0af814d19fd071e0f088d3046e17ac30840798306007438d800905ea3a9c1c883b3072e0e6418e807903c201940e34079803a0e441cc8ea70066060c0f0807900a6064e10c860280f300741cb871b00120bd41c88ea70732045c03c86cd032508de2f58904838f187c13241938456209c0c8407983061b5c7fd84cb00f21b3a0c8c35b0322171a0c1c01d0e36002417a8555003a3a9c38d800905ea0e5c1cc831901cf00741c88399072e0acc1d9871b04ca06740c9836f03221692004c01d07320e5c753871b06320022063c01b02950026004801d065600cc1cc805e80f3146c21e405f834e052a004c079003a0cac0198391072e0e6438d8d3b022a13a43e981e11efe1b34261824f03060024039823f03fe0a24865843a80130ecc0e385bb04b2014c0368009046e264c8258da31a5235ac60880c700be039a03cc01d065600cc753839707321c6c03c833486c3069404b4335834e052c18cc7bf08fa08aa0ffc23f0cbe357c14440798dae150c08a810d09be1c040d54033806600741c883b307321c6c36b807909e20cc4106821d0b3e07fc14281e10c7d07fe03c8444831f063c7114079803a00cc38d86d703fe083410e80790b3e1552123cd5f0cbe189c21f41ff866200ce00e832b072e0e641c8871b0dae17d412181ff00f6111403981e1047e01c42348065006508fe82d831880f7045403d41ff803a0e5c19585f504861b5c0ff823f00e211a42aa423f87621552104cc21004d07fe00e8397065617d41218209022a093c27b8427087e01cc12383ec812f16f482d80970a060a1a037c65f1abe01bc14340058caa025c32c8005047e07fa182c11709a50bd628484ee85d7068431042818bea1084419866284ab2bfc1af89b6846f0ecc2f941f9876607847bf80471b42349c0a285de80df3a8423e406d817202cc2b3831903f20a1a00ec6d700de00742c3878700d9068e2bc814d02be342a0cec50109e901b6037832100de167410f908900d905ae0b58b530511025e162816b0b6e0bd4143406d84560fbc22b912280670ecc50c401d803a1f2c0378321212217ec019806d0cba0874084856508b63ef414082a0811705e42c084cd08be15da036c01d00de0c848448033192e09543e5403380de007419090890bf642447a080f90f96087410f8ad30dae19c404b871101161a0c34487451f62405c0ca82370f9e0ebc23981a318b61b2c36c8ec7033a0e741c6865900da00cc21c833505d500ce29483e1082210dc0198063091a2642019c99300662c845928593164501b6036843905d6264c1fb835901ed01b629483e1086e01b4175c063042f1274156406d80da264c4ca8033042e3bcc46c8b1c842f101c40d408b80de007484887cb043e1b5c17582c520d60e2c150808b03362ed410b42eb812e01bc00e83210bf61f2c36b86ef084e3ae42838630812f025c3418689075e032a13dc27b0d79) (ReplayFast.packedGroup 6 0x174045857080bb207407c81e12242118c6e080ef104e15243368096807f00140a4814f020a053401f889f009f0bcc019832b014900fe002803f216e078a01fc14f000a0524082814d001a1c0c36b8033065604942aa806505e6011c29181e10b76068c2cd40339e0e0e9c3618311019500160a4821d041a053c082814d02ae00f401990b7049e00141c89091024604340b2817f041a13dc2fd86d7006a00fc146804f1b1e13a2027c5fb086e0f8432c86b8807f0a1401f871509ca09ea01fc4bd087e3fe432e4005829a00cc85b8149041a053c10e824f02ae00f4082800d000a3584146803f0656043409b803500ba13a42ab8671009e127c336866b0b4224d202ec5291c92013a01fc24f081a10e40dd4005820a00cc0a6814902ae00f410e820d06220a1442b803f021a159401a8004807f01747834033829a053c0a48157007a00cc84880f905aa04140068703007e35842aa80650e0e38f4435881d0186022c03740c383c20f046e0403f841a1b5c142803f0a162eac18385fb0abe1974831868704d900fe14284450aaa1d2406b8da71f32157c839403d843a083436b86ff00ee0d4c2fd84ae806704140a4820d043a00cc0ab814d001a1c0c0bc86a304b235840b5803d00ca00fc0619079106505e61428445007b15543a4803d1b4d055e0a4821d041a053c082814d001a1b5c13f800302f242dc1278157072242440918405021a07842fd8be50d9e0d2c07b81650b76264c31741658afa05440d686870b7d055e0a4820d029e08740bc824f029a003408286d702ae01dc2fd854309ee06ea0abcd5f000609fc10e820d1ac2059485b81e1049e1b5c08681ef02ae0f7c2dd817d8c5e03dc4c941798292000c13f814d043a0834082800d0e061b5c0bc8391212205f403b81a5030f03b41c686570d7105f66b0855500ca113c71e83bb078239846e08bb1075105e6082814904fe0e9c36b8149043a0534106814f02f201dc2fd8321014b02948904179820a0524106821d0066000c13f870302d735841a14165874e3c1a0afc3a90715030e7008c951c3a38f406181ed05560b0a019cbab0066103a0adc59d065a0cc436b86c3034e1bfc38d815b0caa01dc13b8e7082b71c6c38b84791d421af20a4c32d0e2e04140e486c280e316740a4404f80e232941fb866d009d01c653b807082b338cc2384143834a050c0134157804e117c0f74151834a106c013414f83720412078c0f110650536062810480f7043408a86d7004e3ae403d4149869e0cc43e58f430291022e04583208297199424d414986a63344143413f834a009c610865d0cc61a741524139804e0fd461082b0822f1b3c8738241049d041e36e86df06de2662082c36f019903ce1c8826f1dc605ec89040e78bce186a050c7410d0a1bdc1ba80a0818f1d0434280a181421cda062c1b9000102d62fd86f50d2a0f64315409980260a8204bc93b1de624da049c41302f202d4367408387220e9427b40798b1a1164251810480e7073c0eb89ec80e32cac3378a9c80df05940be406b834a1302027c3f7150619ac536404b812214ea01ac3f109ed00764db8b4716ea2c3c84589f2801318b4488400580d610fa000c005003a0e5c1cc871b0e2e00043cb80090d7a1b0c188847109320ca2004c009006a2eac00e8035000200141c883970662083415a8033860e0b2a004c009000a3b5400e871b00021e0c3808399006601bc0f08035072e012c1c883b30dae142436784eb0a521b0c32a804f05fe1644176899280df00741c882b2806f1b5c0ab403580020024002801d072e0e641c8871b0e2e00dc01a870b06621c5c361803d80d63e6201bc6bd08fa0c443df8fab018e024a01ac0051d4e0004004801d072e0e641c8871b0e2e00f401a803700bf054c6b0403787660c740f085fd006d013e182805e806f398466b8c7f1b4a05640c74035803a0e641c88397001200040028ea7006a1c5c12c80371b4e151c027806b9ff241cc01283db0bed00de1928037086e013e7cc8330806f1554279831d0a5217f401b403d9c66026201bc1e10766391c66b8da51826056c01d814f00d60bfc6b6875d037e040c7af90391a5500d6000801d0e360bd2000c01d065616cc00e83990002013c1cb8717000a0cac71980090e3600d42af81a7081e052c35e847105fa1b0a01ac01d0732000402783970e2e00147198093012e00241c883b30e36139c1fd803303c20acc2fe8da518fe398472e815f0b9625ec4844001803a0cac004800507220ecc1cb83990e361b5c3068035034e00dc2e188531ac2369c0a581531d42322c82980710a8e3ad4231870100c21954000831d0bfa391c6e98e5d18fe382c01e80c5055e020a01bc01d073200d40d3832b000a03e40048391072e052c668803680db1174156403782961efc38b81e10c1a0ecc38d806d0e16405c21b8e2508fa095c152831d0386085c0f0861d06b207842a48d9918ce361c6cd8617006d01b63df83b30566078438d87171c4a11f415285fd0385017606586c2806b007408a8005021a002438d86d70d863b5469d87010d0e3e5421d84df0c6500ce6b0854d02a5002600e871701560016037805d003a1c5c38d8399000a00240368853072e0e4407080730656083410e831d0066039c5d580790e2e1c6c20e82c50bba0c741d982c7006a41bc0d081070302)) (q (ReplayFast.packedGroup 6 0x100c84b40b58f363be2059c445014b000436b8f4b01663ea204fc6d700161be4256406fa12a002c37c80010dae01bc1c880db07563b8c2fa80e503b901be00586f90dae357c03786cd092901be6af86f9218a432436788af06aa1a74037865b0206317438a8576807b00f44958a3f0a66290a04ec0010615025e00090ee81070e6436b82110446160404188d4812705c406a40298b0205dc014408b8d3a1a6c05d4083835a1ca40a8407380e62c6c3378a7e80e719a43338a6880e312fc36b84b280db1f4c01a87b280d30844202406382522442008c011140a19bc517403d807a14f42988920807b28ec29a8922803f331c00f4025825e15b200fc1a501490046334866713fd002e0008a27000b2ff4000c01100160e4400082491c3e3c1c0758fd5031100060008c8f0002001400f800b07221b5c00884c90dea17d46018188800b0044000800b07221b5c00f80050332043c04986d70022000437a801f000a066436781090226134400886d70169001684480e1000a004400080250bea1a542e8846a804b007c00880010dea1b5c012855f1d7e1132012c6d70022002c1c88001003e0454086813d004a062200fd0910017007c01e800b00221bec1248e1f026212ec02384a900e1011e08a8272807b0044005801f09760cc200fc03d0001002e008800b1de21bbc38b873f0002092470f8f0701d640ca005c0110016007c01e80010492387c09a90bb04e2133c38d8572807b42242408010803f004436b801f00021bf400e401f80221b5c37a801d000a002c00883930116038405c401d849213e2005c01100161bf412485188017002c00880010e860fe400282b9217216c2005c01100020ae4002801d0016027a00ec01109020002008c01d00221bc477f801d0a96004600e86d7007a1f2c848801f0de6004419081091d720f6408b40118022007400f81a9007a08bc03686f3212203e43e5821d07220f9403186d701864484291806108c6078413f800301de0d441c68827073a195c2dd85a7008e02740344047932605a407b4011803e00f40089090807b018c023803c80d316ec17880691c820f046e24011803a1bcc03186d7021a045481982411c1a3bfc2738010807b007401e810480db214c00e403d991e007200fc01d191e000200ec6d7003a0e44036832d041a08740398077007a007c0d2403d803a01b41c8832d043a083436b807300ee3c1c33c908900c60014041803d08c609fc1c686570d7216c2039c01d072201b47838063012e01cc1908c9708ae1a1c4e3819b011a057a039c06d012e018c00e80d121120e44196820d1e0e020c0328005224e087433c81190a4607842aa846301de209c2dd815d1a8236fc2a48145221d01b60628096809f22d407f8109028e162c151872b0ac90076031801d008f0e648448563065a043c084820d028500ce003845504b6066c4e3401d826e000400e80f1012e4224031804f02b500760788097026e422403180050dae00cc00e821f0656049403280f9008e07842aa806c803b03c404b85b3026e0cb438d8717006603e48448063000a011c00e81e10aaa0194036c5bb02ba36fc0e883bd00e60c0c036401d803a03e435e815902a6111c294866d0aea2a342ad8a80806700cc04b40f1a11203c20a6d08f06a50526610847a826f06e404b40f183c6018a04bd089012d02e63328254802308240084097800a16c42ae80638dae018c04b87cb21222b4c190820d043e087408480b901e20004379852d07b210ac08bc6f30a0e40ca078cc8f01730014078809780c60e6400280970002422433c822b035211aa04bc06307321b5c05c874111aa422404b859c817300140708c8f013d02061cc86d7035d018e05c814900021f2c10e86d7041a020403b86ff00c6422410f8391007a05cc13f817b071a195c32d90450aae08aa040c149000202e43e5821d041a018c00386d70102045c379817302f6383438a8572810302e43e5821f21120014429846a80c7018c38880b90102000403187cb041a42441c8821d0dae01dc2fd8405043e142c0bf8657007a09fc00181370b1e1c7435c874a826f151c222408181721f2c1069091043a018c0b79089072205fc10f86d7043637dc2028657205a163c5f1822a80c7052405c83910f96045c848820d043a422409b800110a616ec37981a901f2401410f8523018607841a8800304fe0e742d3817d00d2018c33280808293323c08b41378dae043412781a50d9e39a43768000822f001405c80f1a11203c43e5410580021bcc7068f030e2e154408240f1843e11aa061c00100e20d4c19585228173030c00080f1017238343798717020b148c1c740f18186000484480e1000a1b5c078810d022a069408b86f308d503c60618001211203840028f070e2e383423540d7848209142de40c3991e02e6002908901c211aa052c565036e198a00ecb5d136e00742978b46812f031c07886c9116d022e32089be80b70a9477080b90d3a016a037c2a51dc2195c05c805b80b61cf2002d0890009017675c8bec800b038408280051f8e1484000403f9e320d3a002c149041a001401f90910106041401f90910722052410e820d029a1b5c02e8077007a069413f818680bb1c0c0a78105000a00fc0689091029208740a6800d05aa1554032870710d601741bd908f20fa15e202ed0910722) (q (ReplayFast.packedGroup 6 0x1b5c0238109021e06641d6805d004213441ec8031045a08e400190ad19f5010e8158238804b061478e4023810200ba00fc031001600bc1cc86f900021b5c00f83ab1dc60e2406d82a302ea232410d831706aa0b5c0218312803f002c017803100460e6437c80010dae011c084810f003e163438e8025042202440e283170291009637c902b004a1cac1a7401f805e011c08781130212002c018802301021be436b852d003e020c018800b0df201bc2638056803f00c400f8211005e011c08781130212002c0118081034a014200fc00b005e00c40118047021e0424000823b003d016e36b858d0732020437c800100b6153c0488ddd036a03d40f286cf1cc603741648d9280b716340978ddd011a0124045802480af00c400586f90aaa0292028c00b0df21b5c03b8555013e02ca023c563005d008e04083990df21b5c7be8225042a17bc09f800f0d9e0b34011810901ea016c78e858d044d00c62ce802e800f001c0b6402f8062002c1c88ee3005e01440768057008e03ca02bc39107123b8c1d586f900021b5c46483551b9a41742da86571bc90146848803180621b5c005802f00a2092c02b80610446167a030c1c100af014423f803080a300bc00586f9000200c4028805703e63c6c77c8c5d0e2e018404e80670abe02b2033c0010062015c0f9800b1e363be462e87171e0d0186118813106a1015e005805100621be40008331034e40a477c81bd0e7101460008031119200bc00586f917ca12fc0fd80b504a240a405882e70e721c5438b805100ae227c04a4057801600bc5f281fb0002015c81581150f05015e005802f17ca17c427b805680a3002c37c802f17ca07ec25f80b5000240a439c87170e2a0ccc2a1807a8063002c37c805100c21d04033832b06a6148c14c803080cf002c017806105c60e1402886f900021b5c10d80bb0172069c23a830f1f76414c0508fc9065a1c6c23e8d7506a604c4168406180a200bc00586f900c20e5c033804d06a604c429181a517c9019e0e0806180a200bc00586f900021b5c030832b06a604c429184bf04c10186017806106e60cb2030c00b005e01ac02886d70436018405c819100ce0cb205cc10d022a0ce2035c051005e002c37c806b06560d4c2a1852280e314341a9406b8002014401780610a86151c0c8837306150186017800b0df21b5c03880c480a342540dc8051005e02e4030806b045606443a185af1ca101ae1b98f0680c302e4198800b005e018403581408173014401780b9018e151c1038190818f08ac05cc331001602e401740618462018416640b98df20d4c035c1310461019e38d8717094d014684a805080c306042174051805e002c5f28001066207dc02b822d00a2106202bc309005f002c37c802f07560e440fe402f8016015c1c2802f000201840d380d11f8e0942030c02f00161b5c033856900c2092c27b4067805e1b5c00586f900ae04541c2800100c2094478784df0171018600586f9005e04348194031822a04343a086d700d60694063803109c21b3a02bc02f00161be436b805700ce038402685f500c1034600580d1005d03860e080e108fe019a070c00b00ce00bc06ad08f1c3d034637c814c818b17bc13b860c80cf002c0178057034e1be40008067205201a6847835080cf00bc000800b0df21b5c03380ef01d60802033c2390015015e36b800b005e03142b48057072e01a403340c5805e002c37c80010dae034406283be81a300bc00586f900021b5c26f83be80cf070402bc6d7001600bc02b85690df2019c366812d09ed019e02b802f022a043436b83ac80af015c033802f0c52031608a800b0df202e627180b280af002c017810d0dae015c2b48253005e002c02b8f5309c63d5202bc02f022a043400586f900d600bc086800b0df21b5c02b86cf0986094c01786d700161be402b86cf0a3a182a02bc00b00ae00ba033c02f022a043436b84df00ce3aec09e4067801600bc26f806704561be408a806f021a1b5c19682391e1e04e2037c0010dae415a033c00b0dae1be401784df0d9e015e00083c2805f002c037802f07220e22017d095005e1d047e0800b00ce1b3401783850df2000436b8056805f019c366806f21d602e406280670d9a01bc01780d1002a0642068c06700021b340628d7b042a002c37c86d708ee125205cc0670d9a01bc87580b881873af412f841e817302e40c680c500ce000401780d100161be436b86cd0276030c6bd402f817200bc062c06f21da425403386cd00161be400086d7018a08ac1c2805780ae0cc2052c4450086029202bc05709290346198823b091102e605c806f21d902e6005806f00ce1b3419880d10aaa131437c80010cbe1a7405c40d1a12a0314198800b0df2000409780d108ce3c6c81940d186620314000812f0476019c2a684d0818b019c198800b0df21b5c366813b0187085436680010dae12541548250813f2eac02e406780ce027c36b800b0df200041988ec9212a08b40218051088902e602b903280cf1b5c00586f90002019c2aa87430172030c78780b506621ce4001834520523c1c1e2843e81870cc404f909500161be4000812f206502d600086d7016902e603385550e86027c00586f900021b5c05c83f907fe415c19840b980ce002c37c86d71d72027c656833080cf019c00586f90dae0cc4764809f0002) (ReplayFast.packedGroup 6 0x2de05b836306d6257a05bc9a1125902ce493836514250216379801d0bfe3c2c0ca80850e1a1c4438b809f061502c604f8089066202be09780ada0663c6c653409f8b3a158c0878109205640ca042c01d010902761b58363125d023e047836b06c62552047c92306ca283a044c1a700d301a4814814c810b17fc1e54081810a034c5fb407987fe023c5dd406f8b760574741401d80de323c037871100de214c040806f0352000400e8f030a520274332807901060d940eb8acf040a0e741d080890b2a2ad204ec09d0bce19944e0895b135a266c37084b5015e207442f83270a89027633289ba81070d9456e408180de06a40008f030aa202041b2844a810319944c6407986ca2bc200ec6f30da20072037c01f00de02f40008e570cda02e2037c01f01820204037807901060eac37f801f0bfe0272041c001167202dc06284090cda19ac05c8b110eda16540418163073a26942288fa511dd01e600f8001018e17fc03c86f90756027604e832f0b6101e600f8001167219ac588866d01721db42ca808302c60e743f189a480df007c0378001037202ea037c01f018202040378001018a2ce43708417016e102405d80ad20f201e44d285970cda02e418686b90ce21c8c43f882d11de2ecc0b384471b260f5203cc4c700f2209c1da839480df00040628b39082e02dc2f38409018e01942aa85990cd62c4403783e31dbe16ec3008e8280df12d404f84d5063e206c74a806e8103020400080b0810302f40dc8080815b00040564081803e000406380c108122ce43358b11052e0fec04084471ff2269421d8e890a5220c441688830165031e5688365133903164de836515d9030629080bd8002007c05dc6650a0902e64a2836514b502de563898e816b124c19b40b3907e1eba057c83f10fe1eba04fc4b50dce1fea04ec3ab0b2900563ac85d1002a3e3c19d406f95e62b7c56881f1156d019e30a83308097430c4aa8d511299007e0258001003e0dbc1b6866d1229012e00f836706de19b4497401f803e019c057806f013a0e5c1968211212a013400086d70dfe012c890852300da387c1fc807705f611942e99080813b019c037801f072e0cb41089095009a1b5c04f8125015e052c0338013001a2f4c4348e9510d6207403780af072e0cb484a804d01f20004890846301de1db4413809d0cca2c2c59d84d9166902be00f806701530e5c1968211212a01340b040978dfa097200fc067072e0cb41089095009a007c084810100dd007e0338397065a084484a804d00021b5c0378057023203bc3a8806d003d015e108839700ae1012037c06f00cf02bc0338703122e025c1248fd5091642a40988323041602f204bc043001a0a7405981550a6e2fbc4388849012e1b7403386ff0e06245c006830d01522ce435c86711e2e039c1ce8233069d02ce38180670163227c056406780ce02be38189171cae025a033c0670dfa1c0c48b82491396025a033c00d01221c0c48b85ff00ce155404b830d1c0a38f43a086b9167219c41dd811e80cf0a74006809117de21a474a81070e06245c04b830d00ce38143a086b9167219c4391808101f502b63358b1081530b8c3a08262814b0e5c091404b80961122050c059033d01b637f8397065a084484a855f0a4602b478d8352806b150c03684bf065a0134202803503d210940578db4813f0424080401f8e060194006801317a621ac40e85552242148c0f0801f0fea0e741a6825105ce286200fc0f90b22007c4ca809d9de6135c1b68a3881330d9c6c440578b12015c1fa8457057611ea04bc6650a2902561b3811081230d9c798408d81220e6c2c6854f036603b408e4005800a35c203dc39100f5020633b854d0101022e06586ba8113199427d408388b2005c2ca86cd0111020622c889f07f607ac176407ba122025c0bf405d86de0172030c4bf05b217ec030406f8cd60004035c36f06da2472033c66b0e062c42030c0b911f1016e1778442808f1d2402340578bf616e2016c02d0181014621682da809f1b8c14a40478af6442a021c3671e6500c6366810b21a900be36682008053040c1004023804610c452c40258cce19a453640238cce19a45274021940219bc516401f8afe435a009c703001600047ed400b801600bc00f801307323b8c0ba84b707561be42c58695047a077439c8059092e2a5438a8099009d004e01780290b1a158400f839900161be400086d7004202440098109021e0eb401280b7004606cc18d8184804b042436b8211028e0c5c02c8a16804702442c680b703661e7c6c9856f0a39004e014802f00420244005858d00460e6419980a90a9e08440f2801320be016a010c02f0016007c36b80210992015a010c01f001600bc37c8021008e04240878007049640ca010c02f0052007c00086d7004a0424089810f075a00840188dd70459009601780290b1a008c1cc80010666010c0978024808700a46eb801e805300bc00f802900861b5c26481c4808700a4011801f001600bc37c80310422010c2aa8047033201440a3405d86da2492028c6d704b9010e85b802e805300bc0288029008600bc00f86d70636043c2b14043805e002c0288029003e000402e8031008e043c021405d9ea61334167405180161b5c00f8051099200bc02bc0470332051c12581b080a3002c37c802f216e008c2aa801f0002)))) (q (q (ReplayFast.packedGroup 6 0x8a00dc0091186006c4298023800e0d1a00fc09b0d9d006e00488c3000e0d1c0218009000e38347858f03003e0ddc39f85290072006c0e684a5004a02343cf401b800e1c0c00f802900820ddc5748599009e006c1ce80228087002446180072212007c0148549008200e46478346808314a42998f03136d00e6003802915d21b8c00f859906ee12c42e7839d107a3a547bb80239caa2b8a004c00900461c0c0208009000e1e04884402386ce2b5a004c023001200de4108916806302cc1b180c48047008c13480088047002441080368013002448b8023008600e2011c0310266008a018c04705be00240188b38809320743ce84d4806300e40238023009214840068031012a026443488731d2a210c3d7878103cd00c61b782d508021ba404890c3006215044364023808e01243c0802280930d9c01c40478072001c8844039801200e452d800715ce40dc1fe866f157d00e60048039017240dc1fe80418cde2c4201cc00700122d3201bc5050cd202e201ac20f081601d401340338092394a00dc5cd079a372a004cc8f001206a401940098352002400d86f31c1a1c5c38a80df0da217bc2d987810d9e300c07a80928037001c0d4801a80532b341b28996804b25f41b28aba80131bcc3688029001217b477f88dd1772009415e805500e21252012c6f3177223742f686d104921ee479e83cf04410026004803500521e040124035810626b2004c00900670f24334809d0195007605e836301810026388803700523834107871703c21bcc368801d073a002408d803501be0064019891313de0dfc3c08072806f1c4401486f30da217bc06b8494806700cc2f7800e806716ec0198cbc806b274433480a6801317bc004403393260d9405140099e0600243034029800e006a00fcadb06ca26a200ec1df0715006e066836514aa19a457240178b06182a004c6f30da2137436740078012036c04286d7003a17fc00d8007002e007c7e781c4803f158c0cc810f0212167437e800b0dae08ec663822d2056387c1a786fd03b2143428985110c6a0bdc71881970071005e003801b0012036c07f9095072e0cb4111821102de02a42918182800f006c37e800901b61b5c00e85ff0bea1254126824b003e158c084810f013e051c00380590142005c34b81da803f006c06d86d70dfa17d424a824b0012007c07f9095072e15aa00fc6d70bea1b3c12784c5022a00dc03e401b81b6006c00485870732007402b401b80661bfc00480db003a17fc03080670616036c00480330dfe019c2ff801d010a002c03080f3008e01ec3a4805b003e04bc13580290036014c1a78f192092022a014c74910ba00a200fc01f003a021405d820301b6002c19881a700a600d41a7804120920202033c6d711f2043425f82e103550186030806c80b70074042801f01b6002401986651492016c052806c80b70074042801f01f500ce004808501b61b5c00e801f00660e64078812500de35f202bc0850dae007c3c380f080a71d2414d40338066002406d8085001600742ff80ff072e0cb410880690d9211dc079812301b2148c03d834d1e32016c1da4035803e007404280bb0406036c005806701d60d3478c90491e960202019c0db010a007400f909501ed00a61748fac8013036c00480ff072e0cb411186d70422167c06d80ff072e0cb41088223212a00240b786ff0dae0074014806d021206aa014c0db01fe0e5c1968211212a0024042800b003a00d2004c02901b603fc1cb832d0422088c84a80f9010a002c36b801d003e035400180330aaa0194080800904fa09e460482bf1792014c0a38199012d014e0f0852308c62fc40298be703162442004c085003e036c07f9095072e0cb4108802900661554032800b0446002408480e48013078429181a300123702019d0b701cd00a607f802901b6425407c80850016007400f8103006642dc0804033820628fc52180dd01c201fc01e402981b603fc1cb832d0422088c84a80f901e60214005801d003e015c2aa8065020200a4019806f8cd60412019c147001600cc0374029803a036c84a80f9072e0cb410880690d921b2c111852308c61db400f8085003a036c005810100ca15543358105010a036c00586d7003a007c23b8029069a16ec0ae8f191bfe3d2c1338c2480af007406d80ff072e0cb4042801f216e041c00580571486292c4e7807f147d041e005803d00af19ac02b810586d62602081c63b020502ee05d8a0682070dac4de41019486292c51b80d1147d03fe042801d003e03de07b80fb8cda281a07bc66d01770dac4a2403d8d82290c52580bb007a28fc2488a2a81e7021400e801f01e31994076ca4906d626fa073c6d70ad213da072c00700dd03864e7863b13e90376525863b173501fe14f859500fe0e744428fa08053116400a882721a61b2401440db810a007448b40cb922a0d944fd40b1816242541cb83f300d1031e0658363018d032e0658a0a81a30dfc1de8e02810b03443798085072e3c2c00e9095065a084438880db00d1034e3798711072e0cb484a86d101a5036e3798711072e0cb41088223212a1b442fa84951806003c16d80550a0d034e0cc81c50d9e12541e984270a0d0346379801d0bfe06541e540cb86ca247a063c36b129d03161b58958817b02f450640c186d6254205ec365124102ee37086e31479) (ReplayFast.packedGroup 6 0x2c007801312b5002e011895f00161c44011400f801e257c01180150017214c005400f92be005c011894d005a15444ab8853001e007c00c400f8e160022005c94f12aa1c7c4a890c3001e12d401080090e8a002c4ab801109aa207470440118e8a1a8c25a86e31126223c1f383eb07d21eac7048671103a0cdc00884ff0a8a220444180e9104a210c45485cf0906033c25588151ed21d4c43085e901c5002e4a88e09103a332c1f18bb900161832011c00512b900864ad802121f61e044ab4021929e2544007871f12aa2534025883f103a07d4665879d12ad00664a88955000a25747d0887f103a07d44a785510032405c4ad401f800a257478086f30746252200cc0050026257200ac0050e162572009c02d0cca255a006c35f000f0034001800700263b94555836b00022882009c0070032004c00f800306ca0dac00a866d1499005600180010cda27f2009c01500020dac009401f8012001c0018025001200840038533003e16640eb85cf107a3a5419b86710f55008600f85990dc6001c299800303ae0d94258839d07421994557909f15f1007e0048007191e009a00cc003003e001c0048c8f004e008c03a82cf0526075c1b2836b154e282401a820f003200a4102802080530e741d082d71545009e001836506d62acc0008a288047001c011800306ca0dac55280011435008e00381d70012001c0018023004b0d941b587111552000450f4023803e001c29986e30b3212c4001836506d60e843378023000232344fe40239546084c526401f8012323c00380030e660d9400f8aa713b22acc07e80d100431c44554401f800e0dac6478003000228744e48a2901fa03440e9401580060d9455640078012001c2a88003000e405c4b78665005a25aa003c003001a25a44b2800512e21b44647871112e6259c2cc800712d619ac336866512c624c44b79093032a1d14055830d0d961b24751896d123200540f089010c7616ec0ea8dc2800f166425a852b000e1734024883e800f17fc295801f016a0f8c2368bb9000e25b200fc6710d4a1eac4b7401d991e24b2006c8530013003400440178012214c004800312920654376895f0de2254480b85290d921d14368895521863b4c141887f11fe1f944168c5712963a3414880170cc603244a9400b8d7a3b643038f9907b6002a00bc01708b201e40f7401782ee133c4134013924a000c1af8a22802316646628336801f14bc2958954801b000400182d2800b000c002400b858210fa004c0031561001e25a86e10b3214ac19b80b509fe21fc4408883103a2094421854509fa173c01d8861082a021a001c00b0006002400385ed059a1822005c009000e000c007800b00020134006400f8012000c003800100160cb42ce871b2236069c00e860c801b085401382cc8017000436b8331042a08a40138076800f000c0048001000e1c44011400380160024008800d0bda035430480030dfa17b436b824b017e003c7a98c0305ca1474028843e8017003437e80091e0e1c5c386800b001200441988215212200342f686fd0dae12541268bb9054e0ed400f40118012004400686fd0002027c00380d3004500460038009001a1bf436b80110026005c1cb912101de1d4200bc001004644641854013801a002406a824b01cd004600380090002008c00686fd005d00360048001001a16742b18109015a009410a82a71af10036004800100523234018800b002203e40098229002e00ac00682d5070e04342c1806b0c0e0f8c010866f14f1008614780208057005c00480290062323400080bb007a19bc082402186da008200bc029002200241fe80010b06181a009c011001200a400980010f7a0222009c0010802005a008c02b00123c1c38d80290062004c02f8f070e361c5c1988c8d000200dc00883fd0065004603580110cce19bc1b88942806f02ec33480ec80673ad401985e4802700ac0048f070e361c5c0148331042a4244018800b191a000429480371ac2444414d8da71f563b648248e250ce20d3477690bb0bc2164401c800d194a004a01cc0bb007200f63378a30806f00dc3648331042a32340008607062a1b241fe8439002211dc41440378bde00da01cc36b00c500ae0048f070e2e00a41988229042a4244018800b191a000401c855500ca00fc01e8041053600ac414904304e90106032855503c20c540208043069a049c78c8f4a80873c6c50c4041862a01942aa81e10692286201fc3310452424400080370c0a11147a58003007d00f60f086c1007a00346e0403780020cc405686d7006d00e61988229042a100420640318052002401880010de600b40444037892a3c6c00f40318de60024017d1191e0d00a600480258002001c00d802380ba29141b589b68037000436b86f30162006c034810d015a40cc19681fb0e2e0f1c367401b80020cc484a80ae8013002400d8036803b008c1534009803600240d48916801300240128e77004a006c48b808f0de600a45dc83e3191e3bfc05b8529008a031c3888433003a36dc33880b48053006c04783c9122e1bcc01286d300621c44016801d018e323c25a852b016e166433984ff016a04841f1802f0c0d009e36986cd0be21bfc15b8026804704c48188022804b006c00383808037006c16f8007068e1c4400d40238dfe41fa00dc01b1186002200dc01b0352)) (q (ReplayFast.packedGroup 3 0x247c001870b1242006c48c801d0006249400983a312461b04102400f8022000c3328924801300140078003124a405c3328010800b001449540038012214c00b80090022248c00c80030e16248200cc733123e00244918017002238643a289211dd61c3c25a852b0d9224b47048607103a1eda00bc6670f022472009c013002b19ac48e40138e3e1d1c279801305f2068409588ab0b82116406140138b0a154a001c0030022004c6478a2906be24b2009c0030aa21b8c2cc85290e8a382440e801319960f8c71340138a5228741d184b103ae247a008c92906be000c512400f8aa20022005c00b000a323c4ae400b8046) (q (ReplayFast.packedGroup 1 0x60008009000e0d7c001400986ba001a002c357000d000e007800500061d1446b80088007000c00a89248013003c004872500090026002800f0012) (ReplayFast.packedGroup 0 0x400680050015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35014 : (runProg 6 (evenMask 217) (s35014,get4 s35014 0) p35014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h79 h89 h96 h100 h104 h116 h117
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z5063,Z864,Z864⟩,⟨(R u100 Z1752 100),Z6814,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u54 Z2572 54),(R Z7628 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z267,Z3883,Z267,Z267⟩,⟨Z999,Z5275,Z999,Z999⟩,⟨(R u7 Z1981 7),Z7010,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2851 u53 53),(R (R Z7848 u104 104) u116 116),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨Z459,(R Z4736 u76 76),Z459,Z459⟩,⟨(R u32 Z1200 32),Z5498,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2217,Z7195,Z2217,Z2217⟩,Z3069⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z4857 u76 76),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5840,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2384 126),Z7392,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z5095,Z906,Z906⟩,⟨Z1791,(R Z6872 u116 116),Z1791,Z1791⟩,⟨Z2655,Z7701,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z306 7),(R Z4030 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1064 117),Z5312,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2024 u104 104),(R Z7051 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z2876⟩,⟨⟨Z493,(R Z4759 u76 76),Z493,Z493⟩,⟨(R u57 Z1248 57),Z5724,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,Z7247,Z2238,Z2238⟩,Z3231⟩,⟨⟨Z690,(R Z4876 u76 76),Z690,Z690⟩,⟨(R u32 Z1557 32),Z6030,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,Z7457,Z2415,Z2415⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z945,Z5173,Z945,Z945⟩,⟨(R (R u100 Z1868 100) u116 116),Z6897,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2675,Z7731,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z336 7),Z4306,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1116,Z5373,Z1116,Z1116⟩,⟨(R u121 Z2115 121),Z7089,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z550,(R Z4779 u76 76),Z550,Z550⟩,⟨Z1358,Z5771,Z1358,Z1358⟩,⟨Z2269,Z7287,Z2269,Z2269⟩,(R u126 Z3292 126)⟩,⟨⟨(R u7 Z716 7),(R Z4902 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6716,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R Z2453 u79 79),(R Z7484 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z975 28),Z5221,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1919 u69 69),Z6929,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7792 u116 116),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z387,Z4619,Z387,Z387⟩,⟨(R u7 Z1148 7),Z5402,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2169,(R Z7158 u104 104),Z2169,Z2169⟩,(R u57 Z3029 57)⟩,⟨⟨(R u28 Z566 28),(R Z4799 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5809,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7337,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3353⟩,⟨⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z4952,(R (R (R Z807 u76 76) u79 79) u96 96),(R (R (R Z807 u76 76) u79 79) u96 96)⟩,⟨Z1706,(R Z6762 u116 116),Z1706,Z1706⟩,⟨(R Z2504 u104 104),Z7582,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3649,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z888,Z5073,Z888,Z888⟩,⟨Z1756,Z6835,Z1756,Z1756⟩,⟨(R (R Z2608 u116 116) u118 118),Z7654,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z286,(R Z3978 u76 76),Z286,Z286⟩,⟨(R (R Z1018 u92 92) u116 116),Z5286,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u7 Z1990 7),Z7023,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u117 Z2855 117)⟩,⟨⟨Z472,(R Z4744 u76 76),Z472,Z472⟩,⟨Z1215,Z5539,Z1215,Z1215⟩,⟨Z2223,Z7199,Z2223,Z2223⟩,Z3103⟩,⟨⟨Z653,(R Z4862 u76 76),Z653,Z653⟩,⟨(R (R Z1495 u89 89) u125 125),Z5846,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u126 Z2391 126),Z7417,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3420⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨Z910,Z5101,Z910,Z910⟩,⟨(R u100 Z1796 100),Z6884,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2659,Z7714,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),(R Z4046 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,Z5318,Z1077,Z1077⟩,⟨(R Z2052 u36 36),Z7062,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2885⟩,⟨⟨Z515,(R Z4765 u76 76),Z515,Z515⟩,⟨(R u28 Z1302 28),Z5741,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2242,Z7262,Z2242,Z2242⟩,Z3245⟩,⟨⟨Z695,(R Z4883 u76 76),Z695,Z695⟩,⟨Z1590,Z6270,Z1590,Z1590⟩,⟨Z2427,Z7468,Z2427,Z2427⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z952,Z5190,Z952,Z952⟩,⟨Z1893,Z6901,Z1893,Z1893⟩,⟨Z2684,Z7776,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z340 7),Z4351,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u118 118),Z5382,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u121 Z2123 121),Z7119,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u28 Z554 28),(R Z4784 u76 76),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1386,Z5781,Z1386,Z1386⟩,⟨Z2274,(R Z7292 u116 116),Z2274,Z2274⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z723 7),Z4906,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),Z6727,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z7490,Z2463,Z2463⟩,Z3506⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3858,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z979 28),Z5258,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1928,Z6939,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z7824 u104 104),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4655,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1163 71),Z5407,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2183,(R Z7163 u104 104),Z2183,Z2183⟩,(R u57 Z3033 57)⟩,⟨⟨Z611,(R Z4806 u76 76),Z611,Z611⟩,⟨(R u28 Z1410 28),Z5816,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2332,Z7366,Z2332,Z2332⟩,Z3372⟩,⟨⟨(R u1 Z814 1),Z5018,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z6780,Z1729,Z1729⟩,⟨(R u57 Z2516 57),Z7601,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,Z5082,Z895,Z895⟩,⟨Z1765,Z6853,Z1765,Z1765⟩,⟨Z2619,(R Z7673 u104 104),Z2619,Z2619⟩⟩,⟨⟨Z293,(R Z3986 u76 76),Z293,Z293⟩,⟨Z1023,Z5292,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R (R Z7029 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2859⟩,⟨⟨Z484,(R Z4749 u76 76),Z484,Z484⟩,⟨Z1227,Z5576,Z1227,Z1227⟩,⟨Z2228,Z7221,Z2228,Z2228⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4867 u76 76),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u126 Z1533 126),Z5856,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2401,(R Z7439 u104 104),Z2401,Z2401⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z5146,Z915,Z915⟩,⟨Z1817,Z6888,Z1817,Z1817⟩,⟨(R Z2663 u116 116),Z7720,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4179,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u54 Z1086 54),Z5325,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2056 u36 36),Z7071,(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z2897⟩,⟨⟨Z535,(R Z4769 u76 76),Z535,Z535⟩,⟨(R (R Z1338 u89 89) u92 92),Z5754,(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,⟨Z2248,Z7272,Z2248,Z2248⟩,Z3255⟩,⟨⟨Z701,(R Z4888 u76 76),Z701,Z701⟩,⟨(R (R Z1600 u79 79) u96 96),Z6470,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2435,Z7475,Z2435,Z2435⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z966,Z5198,Z966,Z966⟩,⟨Z1899,(R Z6912 u104 104),Z1899,Z1899⟩,⟨(R Z2691 u36 36),(R Z7782 u104 104),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z344 7),Z4403,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z5388,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2131,Z7139,Z2131,Z2131⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u28 Z558 28),(R Z4790 u76 76),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5793,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R u100 Z2282 100),Z7300,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3319⟩,⟨⟨Z771,Z4921,Z771,Z771⟩,⟨(R u65 Z1692 65),Z6739,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2479 u64 64),Z7533,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3522⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3862,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u28 Z984 28),Z5263,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1955,(R Z6944 u116 116),Z1955,Z1955⟩,⟨Z2825,Z7831,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z5416,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2188,Z7177,Z2188,Z2188⟩,(R u121 Z3047 121)⟩,⟨⟨Z623,(R Z4811 u76 76),Z623,Z623⟩,⟨(R u28 Z1414 28),Z5821,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2342 u125 125),Z7377,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3378⟩,⟨⟨(R u1 Z827 1),Z5044,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1740 100),Z6789,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2541 121),Z7615,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z902,Z5087,Z902,Z902⟩,⟨(R Z1787 u36 36),Z6863,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z7677,Z2632,Z2632⟩⟩,⟨⟨(R Z297 u69 69),(R Z4014 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1048 u53 53),Z5300,(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨(R u71 Z2019 71),Z7042,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z488 u76 76),(R Z4753 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1232 u96 96),Z5711,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2234,(R Z7243 u104 104),Z2234,Z2234⟩,(R u126 Z3206 126)⟩,⟨⟨Z681,(R Z4871 u76 76),Z681,Z681⟩,⟨(R u126 Z1545 126),Z5867,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2407,Z7453,Z2407,Z2407⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,Z5157,Z941,Z941⟩,⟨(R u100 Z1859 100),Z6893,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2668,(R (R Z7725 u104 104) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z332 71),Z4235,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1107,Z5364,Z1107,Z1107⟩,⟨(R u57 Z2091 57),(R Z7077 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4775 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R u28 Z1346 28),Z5761,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2255,Z7279,Z2255,Z2255⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z707 7),(R Z4893 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u79 79),Z6662,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R Z2449 u79 79),(R Z7479 u104 104),(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z970,Z5205,Z970,Z970⟩,⟨(R u117 Z1905 117),Z6925,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2761 117),Z7786,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4571,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1141 7),Z5396,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2160 u58 58),Z7144,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3018⟩,⟨⟨(R u28 Z562 28),(R Z4794 u76 76),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1397 28),Z5799,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2310,Z7304,Z2310,Z2310⟩,Z3326⟩,⟨⟨Z780,Z4937,Z780,Z780⟩,⟨(R u65 Z1700 65),Z6755,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2493,Z7554,Z2493,Z2493⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z988 28),Z5268,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6986,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z2847 u53 53),(R Z7838 u116 116),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨Z440,Z4707,Z440,Z440⟩,⟨Z1182,Z5428,Z1182,Z1182⟩,⟨Z2198,(R Z7186 u116 116),Z2198,Z2198⟩,(R u121 Z3057 121)⟩,⟨⟨Z635,(R Z4825 u76 76),Z635,Z635⟩,⟨Z1464,Z5831,Z1464,Z1464⟩,⟨(R Z2347 u125 125),Z7385,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3385⟩,⟨⟨(R u65 Z849 65),Z5056,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1746,Z6795,Z1746,Z1746⟩,⟨(R u121 Z2548 121),(R Z7621 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z877,Z5067,Z877,Z877⟩,⟨(R u100 Z1753 100),(R Z6816 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2576,(R Z7630 u116 116),Z2576,Z2576⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨Z1002,Z5277,Z1002,Z1002⟩,⟨(R u7 Z1984 7),Z7016,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2852 117),(R Z7849 u116 116),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z461,(R Z4740 u76 76),Z461,Z461⟩,⟨Z1205,Z5502,Z1205,Z1205⟩,⟨Z2219,Z7196,Z2219,Z2219⟩,Z3071⟩,⟨⟨(R Z650 u69 69),(R Z4858 u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1475,Z5842,Z1475,Z1475⟩,⟨(R u126 Z2386 126),(R Z7393 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5096,Z907,Z907⟩,⟨(R u100 Z1792 100),Z6873,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2656,(R Z7703 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z308 7),(R Z4031 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1067 117),Z5313,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,Z7055,Z2032,Z2032⟩,Z2878⟩,⟨⟨Z500,(R Z4761 u76 76),Z500,Z500⟩,⟨(R u57 Z1250 57),Z5731,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2239,Z7259,Z2239,Z2239⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z691,(R Z4877 u76 76),Z691,Z691⟩,⟨(R u32 Z1560 32),Z6078,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2423,Z7458,Z2423,Z2423⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z947,Z5176,Z947,Z947⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z6898,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2677,(R Z7732 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z337 7),Z4334,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1119,Z5375,Z1119,Z1119⟩,⟨(R u121 Z2117 121),Z7098,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2949 121)⟩,⟨⟨Z551,(R Z4781 u76 76),Z551,Z551⟩,⟨Z1361,Z5772,Z1361,Z1361⟩,⟨(R u100 Z2270 100),(R Z7288 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u7 Z719 7),(R Z4903 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6723,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2454,(R Z7486 u116 116),Z2454,Z2454⟩,Z3501⟩⟩,⟨⟨⟨Z141,Z3840,Z141,Z141⟩,⟨Z976,Z5229,Z976,Z976⟩,⟨Z1924,Z6933,Z1924,Z1924⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7818 u104 104),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4631,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),Z5403,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2171,Z7159,Z2171,Z2171⟩,(R u57 Z3030 57)⟩,⟨⟨Z599,(R Z4802 u76 76),Z599,Z599⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5810,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2321 u61 61),(R Z7341 u116 116),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3355⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z4964,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1712,Z6764,Z1712,Z1712⟩,⟨(R Z2505 u104 104),Z7584,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z891,Z5078,Z891,Z891⟩,⟨Z1757,(R Z6837 u116 116),Z1757,Z1757⟩,⟨(R Z2611 u118 118),(R Z7658 u116 116),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z287,(R Z3979 u76 76),Z287,Z287⟩,⟨(R (R Z1020 u92 92) u116 116),Z5289,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u7 Z1992 7),Z7024,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2856⟩,⟨⟨Z473,(R Z4745 u76 76),Z473,Z473⟩,⟨Z1220,Z5548,Z1220,Z1220⟩,⟨Z2224,(R Z7200 u116 116),Z2224,Z2224⟩,(R Z3118 u116 116)⟩,⟨⟨Z654,(R Z4863 u76 76),Z654,Z654⟩,⟨(R (R Z1496 u89 89) u125 125),Z5850,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u126 Z2393 126),Z7428,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z911,Z5113,Z911,Z911⟩,⟨(R u100 Z1797 100),Z6885,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2660 u116 116),(R Z7716 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4103,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,Z5320,Z1079,Z1079⟩,⟨(R Z2053 u36 36),(R Z7063 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2888⟩,⟨⟨Z517,(R Z4766 u76 76),Z517,Z517⟩,⟨Z1331,Z5742,Z1331,Z1331⟩,⟨Z2243,(R Z7263 u116 116),Z2243,Z2243⟩,Z3246⟩,⟨⟨Z696,(R Z4884 u76 76),Z696,Z696⟩,⟨Z1592,Z6326,Z1592,Z1592⟩,⟨Z2428,(R Z7469 u104 104),Z2428,Z2428⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z5192,Z958,Z958⟩,⟨(R Z1894 u53 53),Z6906,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2687 u36 36),Z7778,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),Z4359,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1127 u118 118),Z5383,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2125 121),Z7122,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z555,(R Z4785 u76 76),Z555,Z555⟩,⟨Z1387,Z5786,Z1387,Z1387⟩,⟨(R u100 Z2276 100),Z7294,(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R Z3315 u96 96)⟩,⟨⟨(R u7 Z725 7),Z4914,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),Z6731,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z7495,Z2472,Z2472⟩,Z3517⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3859,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z980,Z5259,Z980,Z980⟩,⟨Z1931,Z6940,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2789 54) 62),(R (R Z7825 u104 104) u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4666,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),Z5409,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2185,(R (R Z7165 u104 104) u116 116),Z2185,Z2185⟩,(R u57 Z3034 57)⟩,⟨⟨Z615,(R Z4807 u76 76),Z615,Z615⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5817,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2334,Z7367,Z2334,Z2334⟩,Z3373⟩,⟨⟨(R u1 Z817 1),Z5036,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,Z6784,Z1732,Z1732⟩,⟨(R u57 Z2521 57),Z7602,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z5083,Z897,Z897⟩,⟨Z1777,(R Z6854 u116 116),Z1777,Z1777⟩,⟨Z2620,Z7674,Z2620,Z2620⟩⟩,⟨⟨(R Z294 u69 69),(R Z3987 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1044,Z5295,Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z7031,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2860⟩,⟨⟨Z485,(R Z4750 u76 76),Z485,Z485⟩,⟨(R Z1229 u96 96),Z5580,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2230,Z7232,Z2230,Z2230⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4868 u76 76),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 Z1535 126),Z5860,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2402,Z7440,Z2402,Z2402⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5150,Z917,Z917⟩,⟨(R u100 Z1846 100),Z6889,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2664 u116 116),(R Z7721 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4182,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5326,Z1088,Z1088⟩,⟨Z2083,Z7073,Z2083,Z2083⟩,Z2913⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4770 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R Z1340 u92 92),Z5755,(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2249,Z7274,Z2249,Z2249⟩,Z3256⟩,⟨⟨Z702,(R Z4889 u76 76),Z702,Z702⟩,⟨(R (R Z1602 u79 79) u96 96),Z6510,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2438,Z7476,Z2438,Z2438⟩,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z967,Z5199,Z967,Z967⟩,⟨(R u117 Z1900 117),(R Z6915 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2692 u36 36),Z7783,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨(R u71 Z361 71),Z4535,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z5389,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z7140 u104 104),Z2136,Z2136⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z559,(R Z4791 u76 76),Z559,Z559⟩,⟨(R (R Z1391 u89 89) u92 92),Z5794,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R u100 Z2285 100),Z7301,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3321⟩,⟨⟨(R u32 Z772 32),Z4927,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1694 65),Z6742,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2486,(R Z7537 u116 116),Z2486,Z2486⟩,Z3524⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3863,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z985 28),Z5265,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1957,Z6953,Z1957,Z1957⟩,⟨Z2830,(R Z7833 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),Z4699,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5417,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,Z7179,Z2189,Z2189⟩,(R u121 Z3048 121)⟩,⟨⟨Z625,(R Z4812 u76 76),Z625,Z625⟩,⟨(R u28 Z1418 28),Z5825,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2344 u125 125),(R Z7381 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3380⟩,⟨⟨(R u65 Z840 65),Z5045,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1741 100),Z6790,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2542 121),(R Z7618 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z903,Z5091,Z903,Z903⟩,⟨(R Z1788 u36 36),(R Z6869 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2635,(R (R Z7680 u104 104) u116 116),Z2635,Z2635⟩⟩,⟨⟨(R Z298 u69 69),(R Z4022 u76 76),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1049 u53 53),Z5301,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2021 71),Z7044,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u117 Z2865 117)⟩,⟨⟨(R Z489 u76 76),(R Z4754 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1233 u96 96),Z5714,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2235,Z7244,Z2235,Z2235⟩,(R u126 Z3209 126)⟩,⟨⟨Z683,(R Z4873 u76 76),Z683,Z683⟩,⟨(R u126 Z1546 126),Z5868,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2411,Z7454,Z2411,Z2411⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z942,Z5158,Z942,Z942⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6894,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2670,Z7727,Z2670,Z2670⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4246,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1108,Z5367,Z1108,Z1108⟩,⟨(R u57 Z2095 57),Z7078,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z2928 u104 104) u118 118)⟩,⟨⟨Z547,(R Z4776 u76 76),Z547,Z547⟩,⟨(R u28 Z1347 28),Z5765,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2258,Z7280,Z2258,Z2258⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z710 7),(R Z4895 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z6666 u116 116),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R Z2450 u79 79),(R (R Z7481 u104 104) u116 116),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z5206,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u117 Z1909 117),Z6926,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2764 117),(R Z7787 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z366 71),Z4594,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1143 7),Z5397,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7152,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u28 Z563 28),(R Z4796 u76 76),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1398 28),Z5800,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7305 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3328⟩,⟨⟨Z799,Z4945,Z799,Z799⟩,⟨(R u65 Z1701 65),Z6758,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2499,(R Z7555 u116 116),Z2499,Z2499⟩,Z3547⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z989,Z5270,Z989,Z989⟩,⟨(R Z1975 u118 118),Z7003,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2848 u53 53),(R Z7840 u116 116),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z452,(R Z4733 u76 76),Z452,Z452⟩,⟨(R u32 Z1193 32),Z5429,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2207,Z7189,Z2207,Z2207⟩,(R u121 Z3058 121)⟩,⟨⟨Z644,(R Z4852 u76 76),Z644,Z644⟩,⟨(R (R Z1469 u30 30) u61 61),Z5835,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z7386 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3386⟩,⟨⟨(R u65 Z853 65),Z5057,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1749 100),Z6800,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z5070,Z885,Z885⟩,⟨(R u100 Z1754 100),Z6823,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2596,Z7631,Z2596,Z2596⟩⟩,⟨⟨Z269,Z3886,Z269,Z269⟩,⟨Z1008,Z5283,Z1008,Z1008⟩,⟨(R u7 Z1986 7),(R Z7020 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2853 117),(R Z7851 u116 116),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z462,(R Z4741 u76 76),Z462,Z462⟩,⟨Z1209,Z5506,Z1209,Z1209⟩,⟨Z2220,(R Z7197 u104 104),Z2220,Z2220⟩,(R u28 Z3091 28)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z4859 u76 76),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1476,Z5844,Z1476,Z1476⟩,⟨(R u126 Z2388 126),Z7405,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z5099,Z908,Z908⟩,⟨(R u100 Z1793 100),Z6878,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2657,Z7706,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z311 7),(R Z4037 u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R Z1070 u69 69),Z5316,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2044,Z7059,Z2044,Z2044⟩,(R u54 Z2881 54)⟩,⟨⟨Z503,(R Z4762 u76 76),Z503,Z503⟩,⟨Z1288,Z5737,Z1288,Z1288⟩,⟨Z2240,(R Z7260 u104 104),Z2240,Z2240⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z692,(R Z4881 u76 76),Z692,Z692⟩,⟨Z1566,Z6146,Z1566,Z1566⟩,⟨Z2425,(R Z7459 u116 116),Z2425,Z2425⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z948,Z5181,Z948,Z948⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6899 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2679,Z7770,Z2679,Z2679⟩⟩,⟨⟨(R u7 Z338 7),Z4342,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1124 u118 118),Z5379,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2119 121),Z7101,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u28 Z552 28),(R Z4782 u76 76),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1384,Z5776,Z1384,Z1384⟩,⟨Z2271,Z7289,Z2271,Z2271⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z720 7),Z4904,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z6725,Z1659,Z1659⟩,⟨Z2459,Z7487,Z2459,Z2459⟩,Z3503⟩⟩,⟨⟨⟨Z162,Z3841,Z162,Z162⟩,⟨Z977,Z5232,Z977,Z977⟩,⟨Z1925,Z6935,Z1925,Z1925⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7819,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4650,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z5405,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2175,Z7160,Z2175,Z2175⟩,(R u57 Z3031 57)⟩,⟨⟨Z602,(R Z4803 u76 76),Z602,Z602⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5814,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2323,Z7347,Z2323,Z2323⟩,Z3357⟩,⟨⟨(R (R (R Z809 u76 76) u79 79) u96 96),Z4965,(R (R (R Z809 u76 76) u79 79) u96 96),(R (R (R Z809 u76 76) u79 79) u96 96)⟩,⟨Z1717,Z6773,Z1717,Z1717⟩,⟨(R Z2506 u104 104),(R Z7586 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3663,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z892,Z5079,Z892,Z892⟩,⟨Z1758,Z6850,Z1758,Z1758⟩,⟨(R (R Z2612 u116 116) u118 118),Z7661,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z288,(R Z3982 u76 76),Z288,Z288⟩,⟨(R (R Z1021 u92 92) u116 116),Z5290,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u7 Z1993 7),(R Z7025 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2857⟩,⟨⟨Z476,(R Z4746 u76 76),Z476,Z476⟩,⟨Z1221,Z5574,Z1221,Z1221⟩,⟨Z2225,Z7201,Z2225,Z2225⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z657,(R Z4865 u76 76),Z657,Z657⟩,⟨(R (R Z1498 u89 89) u125 125),Z5851,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u126 Z2394 126),Z7435,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z913,Z5138,Z913,Z913⟩,⟨(R u100 Z1799 100),Z6886,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2661 u116 116),(R Z7718 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4162,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u54 Z1080 54),Z5321,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2054,Z7064,Z2054,Z2054⟩,(R u54 Z2890 54)⟩,⟨⟨Z518,(R Z4767 u76 76),Z518,Z518⟩,⟨(R (R Z1336 u89 89) u92 92),Z5750,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,⟨Z2245,Z7266,Z2245,Z2245⟩,Z3247⟩,⟨⟨Z699,(R Z4886 u76 76),Z699,Z699⟩,⟨Z1594,Z6378,Z1594,Z1594⟩,⟨Z2430,(R Z7472 u116 116),Z2430,Z2430⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,Z5193,Z961,Z961⟩,⟨(R Z1895 u53 53),Z6909,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2689 u36 36),Z7779,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z342 7),Z4362,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u118 118),Z5384,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2126 121),(R Z7123 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u28 Z556 28),(R Z4788 u76 76),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5790,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R u100 Z2279 100),Z7296,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3317⟩,⟨⟨Z758,Z4918,Z758,Z758⟩,⟨Z1680,Z6732,Z1680,Z1680⟩,⟨(R (R Z2475 u46 46) u64 64),Z7506,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3860,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z982,Z5261,Z982,Z982⟩,⟨(R u54 Z1936 54),Z6942,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7828 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4667,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5410,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2186,(R Z7168 u116 116),Z2186,Z2186⟩,(R u121 Z3045 121)⟩,⟨⟨Z620,(R Z4808 u76 76),Z620,Z620⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5818,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2336,(R Z7368 u116 116),Z2336,Z2336⟩,Z3375⟩,⟨⟨(R u1 Z823 1),Z5040,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u36 36),Z6786,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2535 121),Z7606,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z5085,Z899,Z899⟩,⟨Z1779,Z6857,Z1779,Z1779⟩,⟨Z2622,Z7675,Z2622,Z2622⟩⟩,⟨⟨(R Z295 u69 69),(R Z3990 u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1046 u53 53),Z5296,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2016 71),(R Z7032 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u117 Z2862 117)⟩,⟨⟨Z486,(R Z4751 u76 76),Z486,Z486⟩,⟨(R Z1230 u96 96),Z5584,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2232,(R Z7236 u116 116),Z2232,Z2232⟩,(R u126 Z3202 126)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4869 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1536 126),Z5861,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2403,(R Z7442 u116 116),Z2403,Z2403⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z938,Z5152,Z938,Z938⟩,⟨(R u100 Z1848 100),Z6890,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2665,Z7722,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z4210,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1103,Z5337,Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z7075,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z2925 u104 104) u116 116) u118 118)⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4773 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1341,Z5758,Z1341,Z1341⟩,⟨Z2252,(R Z7276 u116 116),Z2252,Z2252⟩,Z3257⟩,⟨⟨Z703,(R Z4891 u76 76),Z703,Z703⟩,⟨(R (R Z1603 u79 79) u96 96),Z6578,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2439,(R Z7477 u116 116),Z2439,Z2439⟩,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z968,Z5202,Z968,Z968⟩,⟨Z1902,Z6919,Z1902,Z1902⟩,⟨(R u117 Z2757 117),Z7784,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4562,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1137 7),Z5390,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7141,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u28 Z560 28),(R Z4792 u76 76),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1393 u89 89),Z5796,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2291 u76 76),(R Z7302 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3322⟩,⟨⟨(R u32 Z774 32),Z4931,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1695 65),Z6744,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2487,(R Z7552 u104 104),Z2487,Z2487⟩,Z3525⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3866,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z986,Z5266,Z986,Z986⟩,⟨Z1968,Z6965,Z1968,Z1968⟩,⟨Z2831,(R (R Z7835 u104 104) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z431 65),Z4703,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5425,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,Z7182,Z2194,Z2194⟩,(R u121 Z3055 121)⟩,⟨⟨Z631,(R Z4820 u76 76),Z631,Z631⟩,⟨Z1447,Z5826,Z1447,Z1447⟩,⟨(R Z2345 u125 125),(R Z7383 u104 104),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3382⟩,⟨⟨(R u65 Z843 65),Z5049,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z6791 u116 116),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7619,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,Z5092,Z904,Z904⟩,⟨(R Z1789 u36 36),Z6870,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2651,(R Z7683 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),(R Z4026 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1053 117),Z5302,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2022 71),Z7047,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u117 Z2866 117)⟩,⟨⟨(R Z490 u76 76),(R Z4757 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1234 u96 96),Z5717,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2236,Z7245,Z2236,Z2236⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z685,(R Z4874 u76 76),Z685,Z685⟩,⟨Z1553,Z5872,Z1553,Z1553⟩,⟨Z2412,Z7455,Z2412,Z2412⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,Z5160,Z943,Z943⟩,⟨(R (R u100 Z1866 100) u104 104),Z6895,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2671,(R Z7728 u116 116),Z2671,Z2671⟩⟩,⟨⟨Z334,Z4286,Z334,Z334⟩,⟨Z1113,Z5370,Z1113,Z1113⟩,⟨(R u57 Z2100 57),Z7079,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z2930 u104 104) u116 116) u118 118)⟩,⟨⟨Z548,(R Z4777 u76 76),Z548,Z548⟩,⟨(R u28 Z1349 28),Z5768,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2261,(R Z7281 u116 116),Z2261,Z2261⟩,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z713 7),(R Z4896 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6713,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R Z2451 u79 79),(R Z7482 u104 104),(R Z2451 u79 79),(R Z2451 u79 79)⟩,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3830,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z5208,Z973,Z973⟩,⟨(R u117 Z1911 117),(R Z6927 u104 104),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7789 u104 104) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4602,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1145 7),Z5400,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2164,(R Z7153 u104 104),Z2164,Z2164⟩,(R u57 Z3020 57)⟩,⟨⟨Z564,(R Z4797 u76 76),Z564,Z564⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5805,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7314,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3351⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4949,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R u65 Z1703 65),Z6760,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u104 104),Z7556,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z990 28),Z5271,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z1976 u104 104) u118 118),Z7005,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2849 u53 53),(R (R Z7844 u104 104) u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨Z453,(R Z4734 u76 76),Z453,Z453⟩,⟨(R u32 Z1196 32),Z5479,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2210,Z7191,Z2210,Z2210⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z4853 u76 76),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5836,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z7387,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3388⟩,⟨⟨(R u65 Z856 65),Z5058,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1750 100),Z6807,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7624 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z887,Z5071,Z887,Z887⟩,⟨Z1755,Z6833,Z1755,Z1755⟩,⟨(R (R Z2607 u116 116) u118 118),Z7637,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z270,Z3955,Z270,Z270⟩,⟨(R Z1017 u92 92),Z5284,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1987 7),(R Z7022 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2854 117),(R Z7852 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z464,(R Z4742 u76 76),Z464,Z464⟩,⟨Z1212,Z5508,Z1212,Z1212⟩,⟨Z2222,Z7198,Z2222,Z2222⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z652,(R Z4861 u76 76),Z652,Z652⟩,⟨Z1487,Z5845,Z1487,Z1487⟩,⟨(R u126 Z2390 126),Z7414,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3418⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3722,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z5100,Z909,Z909⟩,⟨(R u100 Z1794 100),(R Z6879 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2658,Z7712,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z4042 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1076,Z5317,Z1076,Z1076⟩,⟨(R Z2051 u36 36),Z7061,(R Z2051 u36 36),(R Z2051 u36 36)⟩,Z2884⟩,⟨⟨Z514,(R Z4763 u76 76),Z514,Z514⟩,⟨(R u28 Z1291 28),Z5740,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2241,Z7261,Z2241,Z2241⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z693,(R Z4882 u76 76),Z693,Z693⟩,⟨Z1579,Z6210,Z1579,Z1579⟩,⟨Z2426,Z7462,Z2426,Z2426⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3764,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,Z5184,Z950,Z950⟩,⟨Z1871,Z6900,Z1871,Z1871⟩,⟨Z2681,(R Z7774 u116 116),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z339 7),Z4350,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1125 u118 118),Z5380,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2121 121),Z7112,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2952 121)⟩,⟨⟨Z553,(R Z4783 u76 76),Z553,Z553⟩,⟨Z1385,Z5777,Z1385,Z1385⟩,⟨(R u100 Z2273 100),(R Z7290 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z722 7),Z4905,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z6726 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,(R Z7488 u116 116),Z2461,Z2461⟩,Z3505⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3854,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z978 28),Z5234,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u54 Z1927 54),Z6937,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2786 54) 62),(R Z7821 u116 116),(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4654,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5406,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z7162,Z2177,Z2177⟩,(R u57 Z3032 57)⟩,⟨⟨Z609,(R Z4804 u76 76),Z609,Z609⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5815,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2325,Z7364,Z2325,Z2325⟩,Z3359⟩,⟨⟨Z811,Z4978,Z811,Z811⟩,⟨Z1720,Z6775,Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z7599,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z894,Z5081,Z894,Z894⟩,⟨Z1763,Z6852,Z1763,Z1763⟩,⟨Z2613,Z7667,Z2613,Z2613⟩⟩,⟨⟨Z291,(R Z3985 u76 76),Z291,Z291⟩,⟨(R (R Z1022 u92 92) u116 116),Z5291,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1995 7),Z7026,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2858⟩,⟨⟨Z483,(R Z4748 u76 76),Z483,Z483⟩,⟨Z1224,Z5575,Z1224,Z1224⟩,⟨Z2226,Z7209,Z2226,Z2226⟩,(R Z3120 u92 92)⟩,⟨⟨Z663,(R Z4866 u76 76),Z663,Z663⟩,⟨(R (R Z1499 u89 89) u125 125),Z5852,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2396,Z7438,Z2396,Z2396⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z914,Z5145,Z914,Z914⟩,⟨Z1805,Z6887,Z1805,Z1805⟩,⟨(R Z2662 u116 116),Z7719,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4171,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1082,Z5324,Z1082,Z1082⟩,⟨(R Z2055 u36 36),Z7069,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u54 Z2891 54)⟩,⟨⟨Z519,(R Z4768 u76 76),Z519,Z519⟩,⟨(R (R Z1337 u89 89) u92 92),Z5753,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,⟨Z2246,(R Z7267 u104 104),Z2246,Z2246⟩,Z3254⟩,⟨⟨Z700,(R Z4887 u76 76),Z700,Z700⟩,⟨Z1597,Z6426,Z1597,Z1597⟩,⟨Z2433,(R Z7474 u104 104),Z2433,Z2433⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z964,Z5197,Z964,Z964⟩,⟨(R Z1897 u53 53),Z6911,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2690 u36 36),(R Z7780 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z343 7),Z4366,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z5387,Z1129,Z1129⟩,⟨(R u121 Z2128 121),Z7138,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨⟨Z557,(R Z4789 u76 76),Z557,Z557⟩,⟨(R (R Z1389 u89 89) u92 92),Z5791,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2280,Z7298,Z2280,Z2280⟩,Z3318⟩,⟨⟨(R u32 Z770 32),Z4919,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u65 Z1689 65),Z6733,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7516,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3521⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3861,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z983,Z5262,Z983,Z983⟩,⟨Z1937,Z6943,Z1937,Z1937⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7830 u116 116),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4675,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5415,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2187,Z7173,Z2187,Z2187⟩,(R u121 Z3046 121)⟩,⟨⟨Z621,(R Z4810 u76 76),Z621,Z621⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5820,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2339,Z7371,Z2339,Z2339⟩,Z3376⟩,⟨⟨(R u1 Z825 1),Z5041,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1739 100),Z6787,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7612,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3694,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z5086,Z901,Z901⟩,⟨Z1782,(R Z6858 u104 104),Z1782,Z1782⟩,⟨Z2623,(R Z7676 u116 116),Z2623,Z2623⟩⟩,⟨⟨(R Z296 u69 69),(R Z4010 u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1047 u53 53),Z5297,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2018 71),Z7038,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R Z487 u76 76),(R Z4752 u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1231,Z5586,Z1231,Z1231⟩,⟨Z2233,Z7242,Z2233,Z2233⟩,(R u126 Z3203 126)⟩,⟨⟨Z679,(R Z4870 u76 76),Z679,Z679⟩,⟨(R u126 Z1544 126),Z5862,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2404,Z7443,Z2404,Z2404⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5155,Z940,Z940⟩,⟨(R u100 Z1853 100),Z6892,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2667,(R Z7724 u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z329 71),Z4226,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1105,Z5338,Z1105,Z1105⟩,⟨(R u57 Z2089 57),Z7076,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨(R Z543 u76 76),(R Z4774 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u28 Z1343 28),Z5759,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2254,(R Z7278 u104 104),Z2254,Z2254⟩,(R Z3258 u125 125)⟩,⟨⟨Z704,(R Z4892 u76 76),Z704,Z704⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6654 u104 104),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2444,Z7478,Z2444,Z2444⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z5203,Z969,Z969⟩,⟨(R u117 Z1903 117),Z6923,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2758 117),(R Z7785 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4570,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z5395,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7143 u116 116),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z561,(R Z4793 u76 76),Z561,Z561⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5797,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2295,Z7303,Z2295,Z2295⟩,Z3325⟩,⟨⟨(R u32 Z777 32),Z4934,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u65 Z1698 65),Z6749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2490,Z7553,Z2490,Z2490⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z987 28),Z5267,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6976,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2842,(R Z7836 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R Z436 u89 89),Z4706,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u71 Z1175 71),Z5426,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,Z7184,Z2196,Z2196⟩,(R u121 Z3056 121)⟩,⟨⟨Z632,(R Z4824 u76 76),Z632,Z632⟩,⟨Z1461,Z5827,Z1461,Z1461⟩,⟨(R Z2346 u125 125),Z7384,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3384⟩,⟨⟨(R u65 Z847 65),Z5054,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1744,Z6793,Z1744,Z1744⟩,⟨(R u121 Z2547 121),Z7620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z5093,Z905,Z905⟩,⟨(R Z1790 u36 36),Z6871,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2652,Z7699,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z305 7),(R Z4029 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1058 117),Z5310,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u71 Z2023 71),(R Z7048 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2868⟩,⟨⟨(R Z492 u76 76),(R Z4758 u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u57 Z1242 57),Z5718,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,(R Z7246 u116 116),Z2237,Z2237⟩,Z3211⟩,⟨⟨Z689,(R Z4875 u76 76),Z689,Z689⟩,⟨(R u32 Z1554 32),Z6006,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2413,(R Z7456 u104 104),Z2413,Z2413⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z944,Z5163,Z944,Z944⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6896 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2673,(R Z7730 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u7 Z335 7),Z4295,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1114,Z5371,Z1114,Z1114⟩,⟨(R u121 Z2112 121),(R Z7080 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z549 28),(R Z4778 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1350 28),Z5769,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2267 u36 36),(R (R Z7285 u104 104) u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u7 Z714 7),(R Z4901 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 Z1614 32),Z6715,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2452 u79 79),Z7483,(R Z2452 u79 79),(R Z2452 u79 79)⟩,Z3498⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z974,Z5211,Z974,Z974⟩,⟨(R u117 Z1914 117),Z6928,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7791,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z386 u104 104),Z4603,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1146 7),Z5401,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2166,(R Z7156 u116 116),Z2166,Z2166⟩,(R u57 Z3021 57)⟩,⟨⟨(R u28 Z565 28),(R Z4798 u76 76),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5806,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7326,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3352⟩,⟨⟨(R (R Z806 u76 76) u79 79),Z4950,(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨(R u65 Z1704 65),Z6761,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2502 u104 104),Z7572,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3551⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,⟨Z997,Z5274,Z997,Z997⟩,⟨Z1977,(R Z7007 u116 116),Z1977,Z1977⟩,⟨Z2850,(R (R Z7846 u104 104) u116 116),Z2850,Z2850⟩⟩,⟨⟨Z456,(R Z4735 u76 76),Z456,Z456⟩,⟨(R u32 Z1197 32),Z5497,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2212,Z7193,Z2212,Z2212⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4856 u76 76),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5837,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 Z2382 126),(R (R Z7390 u104 104) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3390⟩,⟨⟨(R Z859 u89 89),Z5062,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u100 Z1751 100),Z6812,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2560,Z7627,Z2560,Z2560⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35014 ok35014)
