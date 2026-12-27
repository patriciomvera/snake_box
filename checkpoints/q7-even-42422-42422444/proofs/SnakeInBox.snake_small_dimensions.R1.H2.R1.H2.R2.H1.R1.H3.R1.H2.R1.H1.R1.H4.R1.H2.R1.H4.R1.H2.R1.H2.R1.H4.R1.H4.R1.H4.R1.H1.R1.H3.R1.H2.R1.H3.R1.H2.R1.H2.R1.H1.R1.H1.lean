import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s36503 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 7969930296323065118788) (lf 155653)) (node (lf 55528894308389) (lf 94562832351276) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217785703672605851654) (lf 9150611998930776129622) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040039) (lf 6124994647185017716744) (lf 2040039) (lf 2040039))) (node (node (lf 9195012228) (lf 119856096297024) (lf 9195012228) (lf 9195012228)) (node (lf 1351104630041640972) (lf 8412724202890844700724) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 1130507969470382092) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 8191291192222633558024) (lf 2056439) (lf 2056439))) (node (node (lf 14026940553) (lf 85770363207708) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 128649974513722) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232641372183) (lf 1103483074781839396) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 693636810684973078) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 8456241192) (lf 50031738724379) (lf 50031738724379)) (node (lf 16644513972) (lf 119855223881792) (lf 16644513972) (lf 16644513972)) (node (lf 69825364451407) (lf 1103500668310323256) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211583) (lf 7231952430489609371686) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 1026919682631049348) (lf 8412670155297269645356) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1663051) (lf 1117015861346893920) (lf 1663051) (lf 1663051)) (node (lf 9224444022773874507946) (lf 7231862342004387381256) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 81000834017446539126980612) (lf 125353386082376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1026920777309962294) (lf 3288719403) (lf 3288719403)) (node (lf 101553310987325458780586000) (lf 1103483073708097556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 6493992581253686394892) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 954857684640038952) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 1026938369496236090) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 1130496976098770982) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293463) (lf 7969822184643240591382) (lf 3293463) (lf 3293463))) (node (node (lf 156132597514260) (lf 1008922871206674472) (lf 156132597514260) (lf 156132597514260)) (node (lf 96114251522628260181950494) (lf 1035940071326974024) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025179345) (lf 1103496271069052996) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408201) (lf 7010555475006696325162) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 126450682626059) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 7896026217641687826484) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634004080183119200394) (lf 1130488177992351752) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503516619794991923246) (lf 8781415865796572561416) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 647179) (lf 119855223881735) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 981884780365283382) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 1130500273559961622) (lf 5839151171) (lf 5839151171)) (node (lf 1693419988264353848) (lf 7010555458514021908492) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 954848892909928580) (lf 1035926877187244072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 119852807815232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 1130534359494672422) (lf 8120967257) (lf 8120967257)) (node (lf 3309863) (lf 828746998529589274) (lf 3309863) (lf 3309863))) (node (node (lf 1564831) (lf 1035951066443415592) (lf 1564831) (lf 1564831)) (node (lf 5570650179) (lf 126452293746760) (lf 5570650179) (lf 5570650179)) (node (lf 15772475619) (lf 1103500669518282826) (lf 15772475619) (lf 15772475619)) (node (lf 3375445) (lf 7969930285327948841008) (lf 3375445) (lf 3375445)))) (node (node (node (lf 188423) (lf 1053941275965161483) (lf 188423) (lf 188423)) (node (lf 90068884532267570048622602) (lf 1053941275965259828) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323589) (lf 1103492968507588616) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941681) (lf 7674701293364533772296) (lf 1941681) (lf 1941681))) (node (node (lf 1695903) (lf 7527046286976412385308) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 963870384271835190) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 1103483074110750746) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1040449) (lf 7674593213570546450452) (lf 1040449) (lf 1040449))) (node (node (lf 1543675913) (lf 4832313384) (lf 1543675913) (lf 1543675913)) (node (lf 8120639543) (lf 1035944469373550656) (lf 8120639543) (lf 8120639543)) (node (lf 1558295504352788506) (lf 1130514568956166192) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 7969822192339821985828) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 810742499382820908) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 9150548947436481200212) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 6493884492663606050824) (lf 15369543845) (lf 15369543845)) (node (lf 3342687) (lf 7969930289725995352120) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 972891874627551302) (lf 548875)) (node (lf 99517413499043) (lf 1008900880973955116) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933166964805) (lf 1053959969005453398) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076801099) (lf 7231799291609604079624) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 106507) (lf 126452897726528) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8634112153373526245428) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 1103496267310956556) (lf 14966989007) (lf 14966989007)) (node (lf 2056419) (lf 6051207673089068548108) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 954848891365916700) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 119852807815226) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110882003) (lf 1103489671851704356) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260685) (lf 738672806958759958) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 119852807815208) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1414164371814629418) (lf 1117015860944044096) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 105785658223678075989245982) (lf 1130534360702631992) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3350935) (lf 7969822193439333613606) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 85770362912779) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 8486484153190006341676) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 58829979607107) (lf 1053967665586847844) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 8191093033839028895752) (lf 15906726061) (lf 15906726061))) (node (node (lf 112711552966797) (lf 8456306699) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 100064014319670) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632368042000) (lf 134700107087892) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523800663) (lf 7453223273088327909388) (lf 8523800663) (lf 8523800663))) (node (node (lf 3557007381) (lf 1035922479140667432) (lf 3557007381) (lf 3557007381)) (node (lf 105015777091763) (lf 1035947767908483130) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973401685) (lf 1130504672680280102) (lf 5973401685) (lf 5973401685)) (node (lf 3277083) (lf 882787995034877974) (lf 3277083) (lf 3277083))) (node (node (lf 86322065875085) (lf 981902372551442472) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819218590) (lf 1053958868151468104) (lf 12819218590) (lf 12819218590)) (node (lf 123709958062288) (lf 1103503967650562116) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195211) (lf 936842186350706730) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9463472261) (lf 810742494416699403) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 98960341942324) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 1130494775062216712) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 7674638242969750470664) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187979) (lf 1117019160485757030) (lf 1187979) (lf 1187979)) (node (lf 8781505959783715651750) (lf 100064014434358) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1103489670912180246) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 7969849200743446724620) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1237015) (lf 100059853537320) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 128649974579264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930391) (lf 1130507971483648042) (lf 136904298930391) (lf 136904298930391)) (node (lf 3457321) (lf 6789149506826970382372) (lf 3457321) (lf 3457321))) (node (node (lf 14966579355) (lf 125352782102568) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 8265096220299510841420) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 1103500669920936016) (lf 15772442787) (lf 15772442787)) (node (lf 3490133) (lf 7969849224932702535736) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 112159514787898) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 98964502806580) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 936861435992506508) (lf 1103500665089097736) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 7674728314962298044424) (lf 974947) (lf 974947))) (node (node (lf 1140957193) (lf 819740897981153308) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 9150611981338590085174) (lf 12148170899) (lf 12148170899)) (node (lf 119311307415701) (lf 137999044624410) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 7231952420594004721684) (lf 3162371) (lf 3162371))) (node (node (lf 5972877321) (lf 136347495383080) (lf 5972877321) (lf 5972877321)) (node (lf 3825639465) (lf 981902372551442496) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868826) (lf 1130522265537675312) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3391797) (lf 7969876235535350530084) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 7896026213243641315372) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 8412724220483030745172) (lf 117111747289221) (lf 117111747289221)) (node (lf 56631493189671) (lf 7674476113383164837896) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 882809985267433534) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 1071975465952673862) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 1116987273641459756) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166964745) (lf 1026940570264436826) (lf 48933166964745) (lf 48933166964745)) (node (lf 1630361895557480490) (lf 7231817306008113594376) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1155211) (lf 136347495432203) (lf 1155211) (lf 1155211)) (node (lf 130304007577741) (lf 1116991672091082804) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040845519) (lf 1130525561656688652) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 6125012663782550487052) (lf 1859763) (lf 1859763))) (node (node (lf 3422773267) (lf 8634112140179386712092) (lf 3422773267) (lf 3422773267)) (node (lf 34638441930791) (lf 8456306746) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804250415255) (lf 1103492970386636836) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211535) (lf 7969741119849947774998) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 136347495497768) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 1117018059967332416) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708973774) (lf 1130514569895690302) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195205) (lf 855775193363628070) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 9150593961442522431532) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385788735498) (lf 1117019159881777254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906676941) (lf 7231871349203642138632) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046286980976582794) (lf 981902375571374166) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 963870381587300406) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 1130517865612050452) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 6789149493632830849036) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 819754091852234792) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091735) (lf 1117018059967332410) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 137999849930790) (lf 8120901719) (lf 8120901719)) (node (lf 3473693) (lf 936831191234428950) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 1117010363385823272) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 1117010363385823304) (lf 4362592305) (lf 4362592305)) (node (lf 6778806339) (lf 134704133701702) (lf 6778806339) (lf 6778806339)) (node (lf 3391821) (lf 7969822198936891752496) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 94567060275244) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 98960878862388) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535388872717) (lf 1103483072902791176) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 828737102924939272) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695889) (lf 136348502573176) (lf 1695889) (lf 1695889)) (node (lf 35737416572945) (lf 918834387998048310) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569923) (lf 1130514567211335702) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 972854491232124940) (lf 2007277) (lf 2007277))) (node (node (lf 84023517546408279781031942) (lf 963870381587218472) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772813353) (lf 981896874993221696) (lf 31339772813353) (lf 31339772813353)) (node (lf 136354476007638) (lf 1130517867088445482) (lf 136354476007638) (lf 136354476007638)) (node (lf 3309867) (lf 7010528450110397169700) (lf 3309867) (lf 3309867))) (node (node (lf 15100797085) (lf 128651317035048) (lf 15100797085) (lf 15100797085)) (node (lf 55530236715075) (lf 9150548943038434689100) (lf 55530236715075) (lf 55530236715075)) (node (lf 195719848542244) (lf 1103512764549021776) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424599) (lf 7674728341350577111096) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2751602697) (lf 128652189450298) (lf 2751602697) (lf 2751602697)) (node (lf 1053937981793255562) (lf 954862085505450036) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1695823) (lf 1130534357481406472) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 909801896486158344) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 85766202408988) (lf 5435957257) (lf 5435957257)) (node (lf 31339638579237) (lf 1116992771602710582) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098995421161226388) (lf 1130525562596212762) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 882786895523250196) (lf 3227907) (lf 3227907))) (node (node (lf 5973155861) (lf 116553870213160) (lf 5973155861) (lf 5973155861)) (node (lf 66524816023593) (lf 1053959967663112256) (lf 66524816023593) (lf 66524816023593)) (node (lf 1826911) (lf 1103486374658949176) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 8781623046772594769956) (lf 3522869) (lf 3522869))) (node (node (lf 12013854883) (lf 94562295431212) (lf 12013854883) (lf 12013854883)) (node (lf 954875284410613892) (lf 9150611997831264501844) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012121219110) (lf 7010429355525432049672) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359079) (lf 972881979022819390) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (node (lf 1026919682631049378) (lf 8043699245025388494892) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 1117012562812010586) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 6272631650169745866760) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155085) (lf 8456241163) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907596) (lf 954863182198292534) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53331750412361) (lf 1130493676355878932) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 693631313126834188) (lf 2007269) (lf 2007269))) (node (node (lf 12013707411) (lf 819749693805658152) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680279) (lf 112158642372666) (lf 34638307680279) (lf 34638307680279)) (node (lf 999917878962176150) (lf 1103503965503078436) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326223) (lf 7969786155846221561878) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 1026932871938015272) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 69823216705591) (lf 126452293746752) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926440472734) (lf 1130525565012131902) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227975) (lf 7674728331454972461094) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 9060286504) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1035922480751755308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410282221763) (lf 1103463281693196296) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324327) (lf 6494019600652427411464) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385041) (lf 117656200593419) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 1035927976698970166) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1130493676490096662) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 765688907164893196) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670533) (lf 963869282075574312) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 128651317035066) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1103500667102363686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227941) (lf 6272631660065350516762) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 1053962166686400552) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1117015860944044104) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 134705073340486) (lf 15504023779) (lf 15504023779)) (node (lf 3211601) (lf 7674728336952530599984) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 94566456066059) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 981883680853590068) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1103489669972656136) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958097) (lf 8191183105831576469512) (lf 1958097) (lf 1958097))) (node (node (lf 1302663) (lf 85765799608348) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 954863185017077814) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522516036) (lf 1130493676758532122) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523604031) (lf 738671707447132180) (lf 8523604031) (lf 8523604031))) (node (node (lf 963857191810515078) (lf 1053942375476805672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362543159) (lf 963886874261880896) (lf 4362543159) (lf 4362543159)) (node (lf 52232909840411) (lf 1130507971886301232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 792723699068698660) (lf 3457325) (lf 3457325))) (node (node (lf 15033680028) (lf 7822230229749414133804) (lf 15033680028) (lf 15033680028)) (node (lf 55530236715013) (lf 8486529206778466173004) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369789637) (lf 1130534363252768862) (lf 15369789637) (lf 15369789637)) (node (lf 3440987) (lf 936849882932101176) (lf 3440987) (lf 3440987)))) (node (node (node (lf 79791760605864921497911300) (lf 9060286528) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 963869284760207412) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1130494775330652172) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1071931485487415304) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 981870486714056732) (lf 11879456909) (lf 11879456909)) (node (lf 11363446580124630417428) (lf 119852807749690) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 52232775720983) (lf 1103475378200330276) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 999880487445512212) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 125351036977192) (lf 1269787) (lf 1269787)) (node (lf 12416630964) (lf 1026940568519524416) (lf 12416630964) (lf 12416630964)) (node (lf 69825498701911) (lf 138001057890360) (lf 69825498701911) (lf 69825498701911)) (node (lf 3473719) (lf 7231916401692590342182) (lf 3473719) (lf 3473719))) (node (node (lf 1351717) (lf 1035922479140782124) (lf 1351717) (lf 1351717)) (node (lf 1026937276964839556) (lf 8634058128869695373398) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040911015) (lf 7969660047360073564168) (lf 16040911015) (lf 16040911015)) (node (lf 3359083) (lf 936856480001867844) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 8191291225207982391364) (lf 286725)) (node (lf 55528894341157) (lf 918828887084367916) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1026938371241181270) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040037) (lf 6493929528659879837704) (lf 2040037) (lf 2040037))) (node (node (lf 9664798854) (lf 123151745286155) (lf 9664798854) (lf 9664798854)) (node (lf 97318390292645) (lf 1008905281033994292) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 1130511268005314572) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8781587002582412951560) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 1116978477548503068) (lf 1450129) (lf 1450129)) (node (lf 101716973625493) (lf 136347495432250) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1130504672546062372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 6125057705276382412822) (lf 3178765) (lf 3178765))) (node (node (lf 50031738740763) (lf 112155286896680) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 1026943867054456896) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451359) (lf 1130522266074546232) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244351) (lf 828753595599355942) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 9150539918246993887276) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 8634112179761805312100) (lf 50032947060803) (lf 50032947060803)) (node (lf 1941739) (lf 738665110377365512) (lf 1941739) (lf 1941739))) (node (node (lf 81000834017453136398098442) (lf 126452897726536) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 1035927976698921014) (lf 3288719399) (lf 3288719399)) (node (lf 12396576851988690042896) (lf 1130504671472320532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 6789140486433576091660) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 963864884028997672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 1053959967663112250) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777753) (lf 1103478676869480486) (lf 1777753) (lf 1777753)) (node (lf 3408153) (lf 7231979443291280621590) (lf 3408153) (lf 3408153))) (node (node (lf 156132597514252) (lf 1026937269984591912) (lf 156132597514252) (lf 156132597514252)) (node (lf 105015575691422) (lf 963886874261880904) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321433) (lf 1130517868833275972) (lf 15101321433) (lf 15101321433)) (node (lf 3457353) (lf 7969786166841337839658) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 136348770959400) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 8043600170231632674868) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478226456714) (lf 1103472077786349576) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13503584176538449985582) (lf 6789194527430081380360) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 385055) (lf 119855828156506) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 1026920777310076982) (lf 12819226791) (lf 12819226791)) (node (lf 14430150867) (lf 1103483073842315286) (lf 14430150867) (lf 14430150867)) (node (lf 16712130777) (lf 7674638245168773726220) (lf 16712130777) (lf 16712130777))) (node (node (lf 954862087519248530) (lf 1116991671687872552) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 9076653869361651925158) (lf 123151745351744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 1130500274902138922) (lf 8120901705) (lf 8120901705)) (node (lf 3326247) (lf 7674674281662374150170) (lf 3326247) (lf 3326247))) (node (node (lf 1826975) (lf 1053965465221333032) (lf 1826975) (lf 1826975)) (node (lf 6644392003) (lf 1117021358502264904) (lf 6644392003) (lf 6644392003)) (node (lf 15504007363) (lf 1130522267282505802) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 7231979461982978293816) (lf 3391829) (lf 3391829)))) (node (node (node (lf 319495) (lf 100064618348598) (lf 319495) (lf 319495)) (node (lf 90068884532267569981440010) (lf 1116991671687970868) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724033677) (lf 1130514566271811592) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906513073) (lf 7969849198544423469064) (lf 15906513073) (lf 15906513073))) (node (node (lf 1695919) (lf 810733699129049116) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 981884782781349942) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 1130504671874973722) (lf 119311307530437) (lf 119311307530437)) (node (lf 991329) (lf 7231889370199221420052) (lf 991329) (lf 991329))) (node (node (lf 3825393685) (lf 119852807700520) (lf 3825393685) (lf 3825393685)) (node (lf 35737953542185) (lf 1053958868151468096) (lf 35737953542185) (lf 35737953542185)) (node (lf 122610245066955) (lf 1103496269726875696) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309873) (lf 7969849213937586257956) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 819749694074175532) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311491) (lf 963886876946251860) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 6789032397843495747592) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3514795) (lf 8191291218610912624696) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 999913472794427462) (lf 286739)) (node (lf 125905692565667) (lf 1026915279751872556) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 1117010363788755030) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 675614715594063880) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 221195) (lf 126450682822667) (lf 221195) (lf 221195)) (node (lf 130303739125925) (lf 1035926878798266420) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040730831) (lf 1130517865075179532) (lf 16040730831) (lf 16040730831)) (node (lf 2056403) (lf 6272568601973985820684) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 963856090620674076) (lf 1543675923) (lf 1543675923)) (node (lf 1098977826827436180) (lf 126450682888250) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1130511269615927332) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293453) (lf 6494001593950499291158) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897477251082) (lf 123151745351720) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1414164371814629402) (lf 123153758814272) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 1130511271360757822) (lf 123710025195735) (lf 123710025195735)) (node (lf 3408193) (lf 8191183122324250886182) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 94560953106443) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 8634058105779951190060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99739700883462732043010058) (lf 1117018060370149476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941733) (lf 6494001586253917896712) (lf 1941733) (lf 1941733))) (node (node (lf 6346382602072256233604) (lf 963882479503720524) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 100060390490166) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 137998641971220) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 7674584201973245181964) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704491029) (lf 1053936877918584872) (lf 5704491029) (lf 5704491029)) (node (lf 101717107957927) (lf 1053962166686400570) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510288983) (lf 1130507971215212582) (lf 6510288983) (lf 6510288983)) (node (lf 3293467) (lf 7674728322658879438870) (lf 3293467) (lf 3293467))) (node (node (lf 10537312397) (lf 1008923970718318632) (lf 10537312397) (lf 10537312397)) (node (lf 105015575691422) (lf 1117009263874179144) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859683) (lf 1130525565414785092) (lf 1859683) (lf 1859683)) (node (lf 3244363) (lf 972870983906541610) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10000343173) (lf 94561892663303) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 1053941275965210676) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388921925) (lf 1130496974085505032) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 7969786148149640167432) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187975) (lf 126452897923174) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 7822338321638029361206) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 1130511268676403222) (lf 14698602707) (lf 14698602707)) (node (lf 2056427) (lf 882782497476739084) (lf 2056427) (lf 2056427))) (node (node (lf 5838659603) (lf 100060390408232) (lf 5838659603) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 136347495497792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930389) (lf 1130511270018580522) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522857) (lf 747687702794911780) (lf 3522857) (lf 3522857))) (node (node (lf 12819095703) (lf 1117019159478976552) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8486457149184428113996) (lf 14161633475) (lf 14161633475)) (node (lf 8634112179769926238370) (lf 1130522267685158992) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539285) (lf 8781505964177399201848) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1368199) (lf 119855827861562) (lf 1368199) (lf 1368199)) (node (lf 8633859947400709554314) (lf 7896161325630509187124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697804) (lf 1130522262853320712) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974931) (lf 7969876220142187741192) (lf 974931) (lf 974931))) (node (node (lf 3288473613) (lf 819740898383806492) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1026920779055136822) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070630109380) (lf 1130514567479771162) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3187075) (lf 828743699994705940) (lf 3187075) (lf 3187075))) (node (node (lf 5973155863) (lf 8456192040) (lf 5973155863) (lf 5973155863)) (node (lf 66524279119913) (lf 1008923970718318656) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126021967331803290) (lf 1103503966308384816) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424565) (lf 936838887815823396) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 8043600165833586163756) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 9150593983432754987092) (lf 125907840311429) (lf 125907840311429)) (node (lf 65428391780423) (lf 5534689829625983565832) (lf 65428391780423) (lf 65428391780423)) (node (lf 3457381) (lf 7674728344649111994430) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 8191291228506517274698) (lf 1106053)) (node (lf 125905692565637) (lf 94566456229932) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 8634112174264247173210) (lf 48933703852101) (lf 48933703852101)) (node (lf 130307900137643) (lf 693629114103578632) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1269899) (lf 136348770959424) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 100059853570102) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065200842) (lf 1130534357749841932) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 5570256915) (lf 1053928083168247836) (lf 5570256915) (lf 5570256915)) (node (lf 34638441930775) (lf 981896874993221690) (lf 34638441930775) (lf 34638441930775)) (node (lf 122609976631447) (lf 1130514568150859812) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244303) (lf 6494019608349008805910) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 8456306728) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823350956091) (lf 125352782102592) (lf 69823350956091) (lf 69823350956091)) (node (lf 8265145767599913156766) (lf 1103496270666399806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3227973) (lf 7674701309857208188966) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 9060220968) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1008900882987483180) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813212455107) (lf 1117021358905032810) (lf 113813212455107) (lf 113813212455107)) (node (lf 15906676909) (lf 747672309632122888) (lf 15906676909) (lf 15906676909))) (node (node (lf 7527046286980775231620) (lf 1008923973335646294) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 981884780365217846) (lf 7449600047) (lf 7449600047)) (node (lf 15101206673) (lf 1130525562193559572) (lf 15101206673) (lf 15101206673)) (node (lf 16712130791) (lf 6789167508031340363788) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 98960341893160) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 125352782102586) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130514568285077542) (lf 53332287332425) (lf 53332287332425)) (node (lf 3490077) (lf 972859988790263830) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 117656200593448) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047669808) (lf 117656200593480) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7181492323) (lf 138002668585030) (lf 7181492323) (lf 7181492323)) (node (lf 3490125) (lf 8781478938181588418608) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074117765) (lf 918828887084204043) (lf 11074117765) (lf 11074117765)) (node (lf 10920724719606218145828) (lf 918833285130879028) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1495239061920104516) (lf 1130504670667014152) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1076488969238724782) (lf 7453313342881852227592) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1302667) (lf 136347898544139) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 7896161326730020814902) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1130517865746268182) (lf 14698569875) (lf 14698569875)) (node (lf 16779215084) (lf 6493929535256949604372) (lf 16779215084) (lf 16779215084))) (node (node (lf 118209782145171) (lf 981884780365135912) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 1026932871938015296) (lf 3825655861) (lf 3825655861)) (node (lf 136354476007636) (lf 1130522265135022122) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326251) (lf 7969759141945038684196) (lf 3326251) (lf 3326251))) (node (node (lf 15100780689) (lf 136347898544168) (lf 15100780689) (lf 15100780689)) (node (lf 46734412161093) (lf 963882478899740748) (lf 46734412161093) (lf 46734412161093)) (node (lf 1603336999258325028) (lf 1130534362313244752) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 7969876246530466807864) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4899086345) (lf 136348770959418) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 8043744285419708792884) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1130485979237498892) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 936823494653034504) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 85770363158556) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 4832362554) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098997070629994644) (lf 1130534358689366042) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3252619) (lf 7674728321559367811092) (lf 3252619) (lf 3252619))) (node (node (lf 5973155849) (lf 117653516058664) (lf 5973155849) (lf 5973155849)) (node (lf 8120705081) (lf 1117010363385823296) (lf 8120705081) (lf 8120705081)) (node (lf 53332690034775) (lf 1130507972423172152) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 6789167522324991524902) (lf 3359031) (lf 3359031))) (node (node (lf 15235080355) (lf 94562832302124) (lf 15235080355) (lf 15235080355)) (node (lf 1026932878448541828) (lf 1026937271729553492) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13208400238163494748198) (lf 7231790284410349322248) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408231) (lf 7969930293024530235454) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 8486421102795223040044) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12101460469257547055112) (lf 1026943868799320160) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9224444023324234498250) (lf 6493992579054663139336) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 42334217805837) (lf 9329164352) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 963870381587251254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750395977) (lf 1130494775867523092) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007253) (lf 7453178237092054122508) (lf 2007253) (lf 2007253))) (node (node (lf 14161191059) (lf 94561892663336) (lf 14161191059) (lf 14161191059)) (node (lf 30239992635415) (lf 1117009263874179130) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061571222) (lf 1130525563267301412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3211543) (lf 7010591492808599076886) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 1117004865827602472) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 96111964126363120197550110) (lf 1117021358502264896) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1004422578034032798) (lf 1130534361105285182) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260743) (lf 936839987327451174) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4630585349) (lf 117656804573224) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1053936879261270060) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129206375243971) (lf 1130484879457419272) (lf 129206375243971) (lf 129206375243971)) (node (lf 61030076833871) (lf 7231889363602151653384) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647185) (lf 1035947770123173978) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1053942375476887606) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1103473178237517846) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 7674611223571009454092) (lf 16577781943) (lf 16577781943))) (node (node (lf 117110136348821) (lf 981883680853491752) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 136347898544186) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 1130522264866586662) (lf 5973385289) (lf 5973385289)) (node (lf 3162407) (lf 7453223280784909303834) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 1117012562409111592) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 123153758814280) (lf 5033746499) (lf 5033746499)) (node (lf 15772459235) (lf 138003608223814) (lf 15772459235) (lf 15772459235)) (node (lf 3244369) (lf 7969876242132420296752) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 954862086377865268) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1008905279020466228) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 1130511267736879112) (lf 130305886871749) (lf 130305886871749)) (node (lf 1958065) (lf 8781478916191355863048) (lf 1958065) (lf 1958065))) (node (node (lf 1433735) (lf 954848888546983964) (lf 1433735) (lf 1433735)) (node (lf 11879686289) (lf 8265105215404137693238) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522515988) (lf 1130494776270176282) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 69826438225983) (lf 7674584206371291693076) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 963870385950048390) (lf 1116992771199516712) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023607) (lf 981901273039798336) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 1130511270421233712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3506477) (lf 7969786163542802956324) (lf 3506477) (lf 3506477))) (node (node (lf 15033680016) (lf 7896017206044386557996) (lf 15033680016) (lf 15033680016)) (node (lf 55531042086981) (lf 9150611993433217990732) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 5682227753418909384712) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277151) (lf 972878680487936056) (lf 3277151) (lf 3277151)))) (node (node (node (lf 79174032212100) (lf 4832362507) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055082509) (lf 8412697181293080428596) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1130496974353940492) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 7674755336560062316552) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1008892084880932892) (lf 14026940557) (lf 14026940557)) (node (lf 1387139475112755220) (lf 123151745286202) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106488855) (lf 1130496975964553252) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 7969930269934786052116) (lf 3178761) (lf 3178761))) (node (node (lf 32437673631771) (lf 126450682822696) (lf 32437673631771) (lf 32437673631771)) (node (lf 136351858475188) (lf 1035947767908483136) (lf 136351858475188) (lf 136351858475188)) (node (lf 69825498701855) (lf 1130514569493037112) (lf 69825498701855) (lf 69825498701855)) (node (lf 3359035) (lf 792724798580326438) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275619) (lf 1053936877918699564) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 9150566962934502342742) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3391851) (lf 972885277557702724) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3342703) (lf 936859778536783942) (lf 548869)) (node (lf 88253503491431971867082756) (lf 954857684640202796) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821735768159698950) (lf 1035945570495938646) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16644882660) (lf 6789077433839769534472) (lf 16644882660) (lf 16644882660))) (node (node (lf 9664798852) (lf 125353386082368) (lf 9664798852) (lf 9664798852)) (node (lf 97318390292621) (lf 9150611980239078457396) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 137998105100300) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 8191327221019652587528) (lf 2023635) (lf 2023635))) (node (node (lf 1712273) (lf 8043735265026314502172) (lf 1712273) (lf 1712273)) (node (lf 1098979476296319140) (lf 8456241210) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151126) (lf 1103486373316771876) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 6272631657866327261206) (lf 3195149) (lf 3195149))) (node (node (lf 50031738707987) (lf 116553870278696) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1035951066443415616) (lf 34638576050203) (lf 34638576050203)) (node (lf 105784551419033653416149022) (lf 1130525564609478712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277119) (lf 7453313359374526644262) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204363) (lf 117656804573195) (lf 1204363) (lf 1204363)) (node (lf 56627600613411) (lf 8412679162496524402732) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979623499) (lf 1035953267077333092) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 7674584199774221926408) (lf 15906726117) (lf 15906726117))) (node (node (lf 95118293082253) (lf 136348502523976) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 1053942375476838454) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502292496) (lf 1130507970007253012) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 7010501415318493364236) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 981879282806915112) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1117010363385823290) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 1130500274633703462) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522841) (lf 855766397270605846) (lf 3522841) (lf 3522841))) (node (node (lf 10537361557) (lf 1117009263874179112) (lf 10537361557) (lf 10537361557)) (node (lf 12819284142) (lf 1008922871206674504) (lf 12819284142) (lf 12819284142)) (node (lf 15101321425) (lf 1103500669115629636) (lf 15101321425) (lf 15101321425)) (node (lf 3490121) (lf 7969849217236121141290) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 9060728872) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 8412535051706494795828) (lf 31339370061863) (lf 31339370061863)) (node (lf 8634058123378647646346) (lf 1130493675550572552) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13503584176538181550126) (lf 7231916385199915925512) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 647199) (lf 119856096591962) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 1035927976699035702) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1130504671606538262) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 7969786150348663422988) (lf 16712130745) (lf 16712130745))) (node (node (lf 954862087049461892) (lf 98964502642728) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 125351037042752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 1103483075184492586) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375401) (lf 7674728324857902694426) (lf 3375401) (lf 3375401))) (node (node (lf 10671579287) (lf 123153758814248) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 128651317035080) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 1130525565817438282) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 855785088968278072) (lf 3424597) (lf 3424597)))) (node (node (node (lf 581639) (lf 100059853537291) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 98964502741044) (lf 129204361732267) (lf 129204361732267)) (node (lf 130305886822541) (lf 1103496267042521096) (lf 130305886822541) (lf 130305886822541)) (node (lf 1712305) (lf 882780298453483528) (lf 1712305) (lf 1712305))) (node (node (lf 7600842271574581133446) (lf 8043591149838238384156) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 1008906380545622070) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 1130507970409906202) (lf 119311307530389) (lf 119311307530389)) (node (lf 991297) (lf 7969786154746709934100) (lf 991297) (lf 991297))) (node (node (lf 5972877333) (lf 126450682773544) (lf 5972877333) (lf 5972877333)) (node (lf 4362543157) (lf 1117009263874179136) (lf 4362543157) (lf 4362543157)) (node (lf 122610245001371) (lf 1130517867491098672) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 882795691616272420) (lf 3326257) (lf 3326257))) (node (node (lf 2886000675) (lf 819749694476828716) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182403) (lf 9150566961834990714964) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7231754255613330292744) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 8191327247407931654200) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 1071971067906097222) (lf 548883)) (node (lf 125906229436579) (lf 1035922479140831276) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933703852103) (lf 9150593986731289870426) (lf 48933703852103) (lf 48933703852103)) (node (lf 1630363545429098570) (lf 7674521149379438624776) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 352267) (lf 128652189450304) (lf 352267) (lf 352267)) (node (lf 130303739125901) (lf 9150639001836842729524) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966972619) (lf 1103500665357533196) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 6493929530858903093260) (lf 2056371) (lf 2056371))) (node (node (lf 1812111379) (lf 8634058096983858167836) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296204436) (lf 128649974579258) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 135804653084887) (lf 134701180829732) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326221) (lf 6789149499130388987926) (lf 3326221) (lf 3326221))) (node (node (lf 85232590957989897410068490) (lf 125351037042728) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414162721943142426) (lf 1035953265466703936) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 134702925660222) (lf 123710025162959) (lf 123710025162959)) (node (lf 3547567) (lf 8781478932684030279718) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 98959536488459) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 981879285223211052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291179273090748661770) (lf 9150639029324633423974) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941709) (lf 6789149491433807593480) (lf 1941709) (lf 1941709))) (node (node (lf 7526974222789667537028) (lf 1026932871938015243) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 918834384642506806) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 1130514567077117972) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 7969732107153134878732) (lf 7986798679) (lf 7986798679))) (node (node (lf 5704687637) (lf 1116987273641295912) (lf 5704687637) (lf 5704687637)) (node (lf 101717107957911) (lf 119855223881786) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882121) (lf 1130511269750145062) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326235) (lf 7969876227838769135638) (lf 3326235) (lf 3326235))) (node (node (lf 86321998758028) (lf 1026938369496236072) (lf 86321998758028) (lf 86321998758028)) (node (lf 105015575691422) (lf 116556688949320) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130534361507938372) (lf 6913040483) (lf 6913040483)) (node (lf 3293515) (lf 7010591507102250238000) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074084997) (lf 94567328596012) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 1116991671687921716) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 1103478674856214536) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911055) (lf 7010591485112017682440) (lf 16040911055) (lf 16040911055))) (node (node (lf 1302673) (lf 126452293746699) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 8043699250522946633782) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134467) (lf 134700241305622) (lf 14430134467) (lf 14430134467)) (node (lf 2056411) (lf 7674728317161321299980) (lf 2056411) (lf 2056411))) (node (node (lf 5838725143) (lf 918834384642424872) (lf 5838725143) (lf 5838725143)) (node (lf 1515577) (lf 8456306752) (lf 1515577) (lf 1515577)) (node (lf 123159866687700) (lf 138000118366250) (lf 123159866687700) (lf 123159866687700)) (node (lf 3195179) (lf 7969741127546529169444) (lf 3195179) (lf 3195179))) (node (node (lf 14966579351) (lf 126452293746728) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 9150539935839179931724) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1103503968455868496) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 882806686732550200) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122313) (lf 119856096297018) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438154) (lf 8043735278220454035508) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062962225558880396) (lf 1103503963624030216) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974899) (lf 8191237149027105013768) (lf 974899) (lf 974899))) (node (node (lf 5435957261) (lf 7822239228152575868956) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1035927978309894198) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109332) (lf 1130517866014703642) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195139) (lf 7674674278363839266836) (lf 3195139) (lf 3195139))) (node (node (lf 3825377289) (lf 4832362536) (lf 3825377289) (lf 3825377289)) (node (lf 8120639541) (lf 1026938369496236096) (lf 8120639541) (lf 8120639541)) (node (lf 1126020317460381850) (lf 1130525564072607792) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473717) (lf 972867685371658276) (lf 3473717) (lf 3473717))) (node (node (lf 15235063971) (lf 8412535047308448284716) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1008922873220038740) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 6124985639985762959368) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506533) (lf 7969876249829001691198) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 8191327260602071187536) (lf 1138821)) (node (lf 125906229436549) (lf 954857684640268332) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120437257) (lf 1035947769519194202) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 7674539163777948139528) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1400971) (lf 8456241159) (lf 1400971) (lf 1400971)) (node (lf 792728653582860428) (lf 100060390441014) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 1130485979774369812) (lf 1712209) (lf 1712209)) (node (lf 9224480056518695862450) (lf 6493947545257412608012) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10134659219) (lf 1116978477951549468) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1035940071326974010) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804653068439) (lf 1103496268921569316) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260687) (lf 765694404723032086) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 954875276826345512) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823350956087) (lf 1053968763756265536) (lf 69823350956087) (lf 69823350956087)) (node (lf 1008928926708973726) (lf 1130517868430622782) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162439) (lf 7969849215037097885734) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 4295294987) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 9150611975841031946284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410416455883) (lf 1103458883646619656) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906480301) (lf 7674593206973476683784) (lf 15906480301) (lf 15906480301))) (node (node (lf 139275) (lf 1035945571099918422) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 1008906378532094006) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1130534358286712852) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130775) (lf 7010528436916257636364) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283283) (lf 98960878764072) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669463) (lf 1053968763756265530) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769429) (lf 1103496269055787046) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178789) (lf 999881586957139990) (lf 3178789) (lf 3178789))) (node (node (lf 6375596059) (lf 1026940568519524392) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1117012562409111624) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 134704670638150) (lf 6913024067) (lf 6913024067)) (node (lf 3539277) (lf 7969849220534656024624) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221601413) (lf 1026915279751708683) (lf 13221601413) (lf 13221601413)) (node (lf 10920724715757726105608) (lf 954862082686713908) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1495237412451287052) (lf 1103486371437723656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1958125) (lf 7674674271766769500168) (lf 1958125) (lf 1958125))) (node (node (lf 1433739) (lf 136348771008632) (lf 1433739) (lf 1433739)) (node (lf 11215841098488869093392) (lf 8412670160794827784246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1744981) (lf 1130525562327777302) (lf 1744981) (lf 1744981)) (node (lf 8523735135) (lf 7010438369321756573716) (lf 8523735135) (lf 8523735135))) (node (node (lf 118209782210711) (lf 1026920777309929512) (lf 118209782210711) (lf 118209782210711)) (node (lf 66524279136309) (lf 1117004865827602496) (lf 66524279136309) (lf 66524279136309)) (node (lf 1794139) (lf 1130525563669954602) (lf 1794139) (lf 1794139)) (node (lf 3375405) (lf 6789194542823244169252) (lf 3375405) (lf 3375405))) (node (node (lf 10604478608) (lf 6715425585324827770924) (lf 10604478608) (lf 10604478608)) (node (lf 55530505183301) (lf 981896877409255500) (lf 55530505183301) (lf 55530505183301)) (node (lf 1603336999258325028) (lf 1103503968992739416) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 8191237175415384080440) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40134926016521) (lf 9060728890) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055131685) (lf 8412679166894570913844) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1130488178260787212) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 972852292208869384) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9731940489) (lf 954848888547180572) (lf 9731940489) (lf 9731940489)) (node (lf 1387139475112869924) (lf 116553870213178) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1761367) (lf 1103473179177041956) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 936830091722801172) (lf 3293443) (lf 3293443))) (node (node (lf 1261056277933637652) (lf 119852807749672) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120639529) (lf 117656200593472) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034767) (lf 1103489673193881656) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408183) (lf 7969759143044550311974) (lf 3408183) (lf 3408183))) (node (node (lf 12013887651) (lf 918828887084318764) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 1035944470984310868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911075) (lf 666607516339306504) (lf 16040911075) (lf 16040911075)) (node (lf 3457383) (lf 8781623061066245931070) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 1026919682161262724) (lf 8633995055385167888428) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12101460473106039095304) (lf 1035951068054077536) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9224444023324234498218) (lf 6789140484234552836104) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 80999653353768227677749252) (lf 117656804573256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 981884780365168694) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750363153) (lf 1130496974890811412) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007221) (lf 6125057699778824273932) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 94562295316520) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 116556688949306) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068054) (lf 1103512761596231716) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227927) (lf 828744799506333718) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 112158642372648) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 128651317035072) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 134703328313412) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 7969930279830390702118) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409392645) (lf 123154362794024) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 1116987274044571692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314784459) (lf 1103464381204840456) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324303) (lf 765686708141637640) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 253963) (lf 1035947767908483083) (lf 253963) (lf 253963)) (node (lf 11745452199) (lf 1116992771199598646) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 1130494776001740822) (lf 5704933395) (lf 5704933395)) (node (lf 16577650871) (lf 7969759128750899150860) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136283269) (lf 1008905279020367912) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 116553870278720) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 1103503965637296166) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 6789149501329412243482) (lf 3211559) (lf 3211559))) (node (node (lf 1302683) (lf 119855223881768) (lf 1302683) (lf 1302683)) (node (lf 5570617411) (lf 1117018059967332424) (lf 5570617411) (lf 5570617411)) (node (lf 15369789635) (lf 138004682096710) (lf 15369789635) (lf 15369789635)) (node (lf 3293521) (lf 936845484885590064) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1105927) (lf 1026919677798285323) (lf 1105927) (lf 1105927)) (node (lf 90067113590792198824411146) (lf 1026919677798383668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 134699301781512) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 7231979435594699227144) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695879) (lf 963856087935942684) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 8634040096878999814198) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544182333624451366932) (lf 1130496975293464602) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1040505) (lf 7969732111551181389844) (lf 1040505) (lf 1040505))) (node (node (lf 963870386419851398) (lf 100064014286888) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3825655849) (lf 1008922871206674496) (lf 3825655849) (lf 3825655849)) (node (lf 1558297154224275530) (lf 134701986136112) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3522861) (lf 7010591500505180471332) (lf 3522861) (lf 3522861))) (node (node (lf 15033663632) (lf 8264952087519248678956) (lf 15033663632) (lf 15033663632)) (node (lf 97926090784102505085681668) (lf 1117004866230616140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 6051162634893771505672) (lf 15906676933) (lf 15906676933)) (node (lf 3293535) (lf 999900278654812216) (lf 3293535) (lf 3293535)))) (node (node (node (lf 79174032212100) (lf 116557292929088) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510458404) (lf 8486484157588052852788) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1130500272888872972) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 7969903241739952013320) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 1026906483658850332) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 125351036977210) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641470535) (lf 1103478676735262756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 8191291198819703324692) (lf 3227913) (lf 3227913))) (node (node (lf 50029859676187) (lf 128649974513704) (lf 50029859676187) (lf 50029859676187)) (node (lf 136351858475188) (lf 1053962166686400576) (lf 136351858475188) (lf 136351858475188)) (node (lf 52232909938767) (lf 1103496270263746616) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391803) (lf 7969786164642314584102) (lf 3391803) (lf 3391803))) (node (node (lf 29140078370853) (lf 1116987273641410604) (lf 29140078370853) (lf 29140078370853)) (node (lf 56630687883331) (lf 981902374967394390) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892581) (lf 8781316786604770230280) (lf 1892581) (lf 1892581)) (node (lf 3441003) (lf 999906875724578884) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286731) (lf 3482023) (lf 999910174259494982) (lf 286731)) (node (lf 88255274378863047984037892) (lf 981879282807078956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 9150639020528540401750) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 7010438362724686807048) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 125351036977163) (lf 1138699) (lf 1138699)) (node (lf 130304007577771) (lf 1026919679543509044) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 1130514566540247052) (lf 14027448523) (lf 14027448523)) (node (lf 2023603) (lf 8781623031379431981064) (lf 2023603) (lf 2023603))) (node (node (lf 14027202705) (lf 8634031075386093895708) (lf 14027202705) (lf 14027202705)) (node (lf 1098979476296319124) (lf 116553870278714) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 103367511432038939215052822) (lf 1130507971080994852) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244301) (lf 6493992586751244533782) (lf 3244301) (lf 3244301))) (node (node (lf 85231410240267290920763402) (lf 117653516124200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 1053965465221333056) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 1103512762938409016) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309887) (lf 7674674288259443916838) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335435) (lf 85766202163211) (lf 1335435) (lf 1335435)) (node (lf 56628540153895) (lf 963864886713696300) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 9150639028225121796196) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 7969732104954111623176) (lf 15906726093) (lf 15906726093))) (node (node (lf 112711552868493) (lf 9060728904) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 1116992771199549494) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502259728) (lf 1103489670777962516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523800679) (lf 738667309400621068) (lf 8523800679) (lf 8523800679))) (node (node (lf 3556941843) (lf 1008900880973791272) (lf 3556941843) (lf 3556941843)) (node (lf 93696104703966975552176150) (lf 117656200593466) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 66526426882133) (lf 1103483074916057126) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 7969849206241004863510) (lf 3195163) (lf 3195163))) (node (node (lf 10537361549) (lf 116556688949288) (lf 10537361549) (lf 10537361549)) (node (lf 12819284126) (lf 1035944469373550664) (lf 12819284126) (lf 12819284126)) (node (lf 15101272273) (lf 1130522266879852612) (lf 15101272273) (lf 15101272273)) (node (lf 3162443) (lf 882798990151155754) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630814725) (lf 8456044555) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 819754096684089396) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058124478159274122) (lf 1103473177297993736) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943847) (lf 792708305905909768) (lf 16040943847) (lf 16040943847))) (node (node (lf 81605370723245044590002182) (lf 123153758814219) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1053942375476953142) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1130507970141470742) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 7969822179145682452492) (lf 16711884985) (lf 16711884985))) (node (node (lf 954862087519248516) (lf 100059450884136) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076626847213796245654) (lf 126450682888256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136903762043093) (lf 1130504672948715562) (lf 136903762043093) (lf 136903762043093)) (node (lf 3408169) (lf 6494001601647080685604) (lf 3408169) (lf 3408169))) (node (node (lf 12819095707) (lf 1117018059967332392) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 136347898544200) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 1130534361910591562) (lf 15772442819) (lf 15772442819)) (node (lf 3473749) (lf 7674701319752812838968) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 100064618414134) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 1116991671688036404) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963875027697860) (lf 1130517864806744072) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 130857723101360) (lf 7453367386077380771848) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1187857) (lf 810733703289798684) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 8634103147273783115830) (lf 12148170915) (lf 12148170915)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 794689) (lf 7010591491709087449108) (lf 794689) (lf 794689))) (node (node (lf 3825393673) (lf 128649974464552) (lf 3825393673) (lf 3825393673)) (node (lf 66524816023605) (lf 116556688949312) (lf 66524816023605) (lf 66524816023605)) (node (lf 1126021967331868874) (lf 1103500667773452336) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375413) (lf 7674728330355460833316) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 7822239236948668891180) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 981901275455766612) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808365639) (lf 630578719320277000) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391845) (lf 8781623057767711047736) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548899) (lf 3252619) (lf 999917870841004102) (lf 548899)) (node (lf 99517413499013) (lf 1053936877918748716) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 1008926171754922074) (lf 44535120453641) (lf 44535120453641)) (node (lf 1630363545429098538) (lf 6789095448238279049224) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 614411) (lf 136348502523968) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 1053941277307781172) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1130522263121756172) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 675616914617319436) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 981870489130188828) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 136347495497786) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 137999715713060) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 747680006213517334) (lf 3162383) (lf 3162383))) (node (node (lf 87421711769747) (lf 128649974579240) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 1053967664244621376) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 138001460543550) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178821) (lf 7231979452087373643814) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 98965375057960) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 8412724198492798189612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385855918090) (lf 1053968765098475622) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941677) (lf 7010510420318724866056) (lf 1941677) (lf 1941677))) (node (node (lf 7527046280383705464964) (lf 1053954470104891403) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 954863182198341686) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 1103496267847827476) (lf 15101206733) (lf 15101206733)) (node (lf 7986798647) (lf 8781388846397831544844) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 94566456066088) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091751) (lf 123153758814266) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 134701315047462) (lf 5973401673) (lf 5973401673)) (node (lf 3440925) (lf 909809593067552790) (lf 3440925) (lf 3440925))) (node (node (lf 1302559) (lf 1035945568885194792) (lf 1302559) (lf 1302559)) (node (lf 35738356228145) (lf 1008923970718318664) (lf 35738356228145) (lf 35738356228145)) (node (lf 7181475939) (lf 138002265882694) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 828759093157494832) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221568645) (lf 94562295316491) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 98964502691892) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 1130500272620437512) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911023) (lf 7231952413996934955016) (lf 16040911023) (lf 16040911023))) (node (node (lf 1433745) (lf 1117021359777448042) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 8412634131997808754742) (lf 26941055115281) (lf 26941055115281)) (node (lf 14430134419) (lf 137998776188950) (lf 14430134419) (lf 14430134419)) (node (lf 2056429) (lf 936825693676290060) (lf 2056429) (lf 2056429))) (node (node (lf 5838921751) (lf 954863182198259752) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 954875276826345536) (lf 35737953558581) (lf 35737953558581)) (node (lf 136354006221012) (lf 1130514568553513002) (lf 136354006221012) (lf 136354006221012)) (node (lf 3244331) (lf 6789167521225479897124) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 1117021358502264872) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 954875279644983372) (lf 1613893) (lf 1613893)) (node (lf 195719848542276) (lf 1130525566220091472) (lf 195719848542276) (lf 195719848542276)) (node (lf 3408215) (lf 7453367412465659838520) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2751537157) (lf 126452897726522) (lf 2751537157) (lf 2751537157)) (node (lf 1053936882281627786) (lf 8412670159695316156468) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1062963875027648652) (lf 1130525561388253192) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811091) (lf 8781532959386884407304) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 819740902544556060) (lf 3288473609) (lf 3288473609)) (node (lf 1482805) (lf 1053942376819408950) (lf 1482805) (lf 1482805)) (node (lf 9002984002601856041108) (lf 1130522264061280282) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3219847) (lf 7969849205141493235732) (lf 3219847) (lf 3219847))) (node (node (lf 5972860937) (lf 112155286831144) (lf 5972860937) (lf 5972860937)) (node (lf 4362543145) (lf 1035945568885194816) (lf 4362543145) (lf 4362543145)) (node (lf 9224371956382669815962) (lf 1130534360165761072) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3506485) (lf 7969930278730879074340) (lf 3506485) (lf 3506485))) (node (node (lf 11476983971) (lf 819749698637578284) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839618) (lf 8486529211176512684116) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219142) (lf 6789068426640514777096) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3539301) (lf 936853181466984510) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 94566456295468) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933166948361) (lf 1053962168028708954) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 6125057697579801018376) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1663115) (lf 9060728896) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907620) (lf 918834384642457654) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535523156041) (lf 1130488178797658132) (lf 44535523156041) (lf 44535523156041)) (node (lf 2040053) (lf 7231817308207136849932) (lf 2040053) (lf 2040053))) (node (node (lf 10403094675) (lf 810742494416699432) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1053954470104891450) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108007568621101266) (lf 1130517866685792292) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3293455) (lf 792716002487304214) (lf 3293455) (lf 3293455))) (node (node (lf 981871590655615114) (lf 981896874993221672) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 34638576148527) (lf 1117019159478976576) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 1130522266477199422) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211591) (lf 882796791127900198) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 9328656424) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1026915281496997932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509478091) (lf 1130480481410842632) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 7969741112153366380552) (lf 1957999) (lf 1957999))) (node (node (lf 253969) (lf 1035945568885194763) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 1026920777310011446) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1130488178931875862) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 7231889365801174908940) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516339626117) (lf 954862082686615592) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 126452293746746) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 1130517866820010022) (lf 6510288981) (lf 6510288981)) (node (lf 3195173) (lf 1071939182068809750) (lf 3195173) (lf 3195173))) (node (node (lf 4228112407) (lf 1035947767908483112) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 119855223881800) (lf 4765294659) (lf 4765294659)) (node (lf 6913024035) (lf 138003205521478) (lf 6913024035) (lf 6913024035)) (node (lf 3178833) (lf 882802288686039088) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 11074183301) (lf 11074183301)) (node (lf 10920724719606218129416) (lf 963869282075672628) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 114912724082885) (lf 1130507969201946632) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040960177) (lf 7969822176946659196936) (lf 16040960177) (lf 16040960177))) (node (node (lf 1695883) (lf 810733698323644444) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 8634031089679745056822) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48933972254741) (lf 1130534358420930582) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523735103) (lf 7674521155976508391444) (lf 8523735103) (lf 8523735103))) (node (node (lf 819742003734659206) (lf 1035927976698888232) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35737953558569) (lf 112158642372672) (lf 35737953558569) (lf 35737953558569)) (node (lf 52232909905947) (lf 1130534359763107882) (lf 52232909905947) (lf 52232909905947)) (node (lf 3440941) (lf 7010555471708161441828) (lf 3440941) (lf 3440941))) (node (node (lf 123155906789520) (lf 810742495222071340) (lf 123155906789520) (lf 123155906789520)) (node (lf 55531042054213) (lf 8412724216084984234060) (lf 55531042054213) (lf 55531042054213)) (node (lf 195719848296484) (lf 1130534362850115672) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391835) (lf 909828284765225016) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899282953) (lf 9329164346) (lf 4899282953) (lf 4899282953)) (node (lf 26941055131661) (lf 9150548929844295155764) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1130493675819008012) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 999873890375745544) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 963856087936139292) (lf 1187981) (lf 1187981)) (node (lf 1387139475112869908) (lf 117653516058682) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 52232775721031) (lf 1130494776941264932) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 972858889278636052) (lf 3318163) (lf 3318163))) (node (node (lf 1261056277933621256) (lf 123151745286184) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 136901614297269) (lf 1008926169741606976) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825498701915) (lf 134702523007032) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424567) (lf 6789194543922755797030) (lf 3424567) (lf 3424567))) (node (node (lf 15235113123) (lf 981879282807029804) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 1117009264277127252) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007335) (lf 7674512142180183867400) (lf 15504007335) (lf 15504007335)) (node (lf 3506535) (lf 909834881834991684) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 918828890439909420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101460473106039078920) (lf 1053965466563592288) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9224435015574619766954) (lf 7010501413119470108680) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 81000833945388945089052676) (lf 123154362794056) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1008906378532044854) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292552) (lf 1130500273425743892) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523817079) (lf 6272631652368769122316) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 94562832187432) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 981902372551442490) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101206) (lf 1130534359360454692) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3277079) (lf 7674674279463350894614) (lf 3277079) (lf 3277079))) (node (node (lf 15944730714125) (lf 981901273039798312) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 136347898544192) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510338129) (lf 138001863196740) (lf 6510338129) (lf 6510338129)) (node (lf 3342663) (lf 6789194546121779052586) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483134469) (lf 125351036780555) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 819754092523339828) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 1130485978969063432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 69826438291535) (lf 7969759126551875895304) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 385035) (lf 1053962168901124186) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 100064014368822) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1130496975025029142) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 6789194529629104635916) (lf 2039929) (lf 2039929))) (node (node (lf 810733704834072708) (lf 1026919677798285352) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505322647) (lf 117653516124224) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510288969) (lf 1130525563401519142) (lf 6510288969) (lf 6510288969)) (node (lf 3227943) (lf 7231952423892539605018) (lf 3227943) (lf 3227943))) (node (node (lf 1302679) (lf 1026943867054456872) (lf 1302679) (lf 1302679)) (node (lf 6644359235) (lf 125352782102600) (lf 6644359235) (lf 6644359235)) (node (lf 15369789603) (lf 1130517869235929162) (lf 15369789603) (lf 15369789603)) (node (lf 3342673) (lf 972874282441424944) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 1053941277911760948) (lf 73735) (lf 73735)) (node (lf 90068884478223274941366282) (lf 1035926877187342388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 137997836664840) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941713) (lf 855758700689211400) (lf 1941713) (lf 1941713))) (node (node (lf 1433759) (lf 1116978477548240924) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 9150548930943806783542) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 1130500273828397082) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1040481) (lf 6789149498030877360148) (lf 1040481) (lf 1040481))) (node (node (lf 7896026205551422750854) (lf 4295442472) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 66524279136297) (lf 1026937269984591936) (lf 66524279136297) (lf 66524279136297)) (node (lf 1558297154224275482) (lf 138000521019440) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 828752496087728164) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 97926681079912863791333380) (lf 8265105231896812109908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 6272523563778688778248) (lf 15906676901) (lf 15906676901)) (node (lf 3318163) (lf 7674755362948341383224) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79174032212100) (lf 117656804573248) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279510458380) (lf 981883683269722164) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1103483073171226636) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 7969930263337716285448) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 1116978477548437532) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 126450682822714) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317907527) (lf 1130500274499485732) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293449) (lf 8191327227616722354196) (lf 3293449) (lf 3293449))) (node (node (lf 50029725442067) (lf 136347495432232) (lf 50029725442067) (lf 50029725442067)) (node (lf 16644513974) (lf 1117012562409111616) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451415) (lf 1130517868027969592) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440955) (lf 7010591501604692099110) (lf 3440955) (lf 3440955))) (node (node (lf 55528357437477) (lf 94566456180780) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 9150593984532266614870) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999717) (lf 6051207670890045292552) (lf 16711999717) (lf 16711999717)) (node (lf 3457387) (lf 1071964470836248644) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p36503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x459e07083aca2cb1b3436580970886321422c8db2a2c72e6c8b0c6dd1739457e04786cd21ee337406387110e261bbc37987270e3a06240a8855909ea166c6aa50e9a16e039c07780eb189643a463d4761a16e071c8418117193a432c0ce82a721ca31ec01e809d0ec21c128aec74d0ec31d8416a515b84ea31da8accd330bda36ba8abd1150141455640f8704a137426c16a51539a6e42d463c5151861e42828a7ccdb0bda33a285cc5d10cea42e43f246d58daa305a8a6c0530155452e39e9149903e1d32885d10b0e7d451e6998c63225603bc82651458e1e2074381514380aa02ba8a0c0eb04f60b5203ec07d227f012402581aca27b00d437b807904561bec00786eb0f2a100285ac487216944ee23f84831b5d440e3cf86f9818e1be438c46f78e761d0437586f70df61e7488151398de644de38980c6a26b031c38787130dd61bcc37d87992207440c03c5133901e1e62898c28904d944be03180651a6144b60ef8270a257079411550b581221b3436590b4a25306ac0ea5127877614042025125a1060afc0158270a2470afc13851218906357a88fc60b07761564218509f8126427a88ec6cd08f212146a890291aa9446e084810f2186337288cc0fd2175445e026902ea22b1c143b0c81f0ec1444e36786cd22114446025807aa21f012c81b510d8e3a442e40787128ec71bdc3b15109a052199a883d10519e206e465b5105836206d466a5103800a1002880c2a7213a01840328ccea1ff182c66850fd8116023466e50fb81e603bc63350f9858642f287bccdd036232fa87ac0910356425a879c50102a143c6161806b065e08d2394c8010e51439e0e080e49a17342c622840b1a1d437e12d896b0c7225926c4c6cb125624bc31c8928874f1b3c36583a721be02446c490e70586433c14b81ef04e143be2f28404a1d70cbc1d250e79b12347c86f90c71a82439c12190eaa1cf36241d386cf21ce06bc867829721db0afc1d450e7a1ce433c6b750eb98e243a6024902ea1cf362468f8d4103c2437c04883a70d9e1b2c1658297057e09c400c802b218633cc04590e721c603cc0778dd3204a31c2873c2bf0d96437c04882710042431c238909501ca073c6ec50e38546018c06387130de60e9439f830f045136260e08d88a1331b3484c909d1ba6425411050e185860d1a6c4c3a521be438463890c703aa06ac65a90e31b1205841988cd6a1cb069c86550e383aa06ac0b68cb4a1c3437c0298067218e01ea86fc3a721bb433c86dc6cf0d960a6414e8095057e428a863c0cd019e0ea285fc29d214707a413843a7a16e355c1d390cf1ade09dc64980f7216e355c8678d6f074e09dc649809104ea347c02990a3218e362405581ab196a014c0b690bea1b31bac3db84a2a05b1124366845d08b236f46d68dd300ca11d41db840721aa376424685970b36167427a902ca1af20743ca50d588ea01940da80c70e1e1c4c37586f30f6e1e64250857307fd434e39390d1903e1c42867c1c1219b0ae41d450b3a1661c5a865c6cd2193024c0cb50c78d1a1a04034806b068e424a851d0a32179431606682dc81eb03d403d50c3838e420a851d0a30749430608a8156a147033c06a90b71aae0e9c15c8d6f04ea347c13b8c9300a602ac1988cd700a606ac85150bf80f631c2851d0a3196942f60e083a8874f07041d490af019e036c16182b91a820e9c6b750bb809a01ea85cc823101142de36590a7812a429a85ac4590885411604b9044a16708a4858c6f70e8142be49786e1123942b6024807a8ff720843fd50ab8662055a854c741018e1bdc38b509f8d9a427a853c2bf04d908868148dd88433086400c8220a14b0cc41d250a382c240dc63850a183ca08a284fc11d03354276169909b818e1d7c40e870ea13303cc169875f0dd61c3c06384751b79425e02880aaa12b12046de509381b2036c1d65091a11a347a847c0cd019e0eb2846c1e70469422e2748144a11301ac16181e7046d421e00d802f042d42160279024a1071b34840c09303350e9e123808318e10e961d380df074941fe36582c70ca603841d4506fa0de1dea83ec69b0a8e1b2283dc1f103e61a520d0c181034141e6409876990421da283ac69d20e941de35683fb0a0541d61728306a0e7412401850718d2e130c2a3813b09d91dce4118772a0df208c3b3506d8976136a192c14f06491f1640a87c4a0d70414072506980ae086a3eac8230fa9419e08182dca0cb19dc36950638a0641863e087cd90461f3282fc12905ed1dae39788150ed5417625f855e8b9700ac01685caa0b707dc160826aa0b3053c2825057857a09aa82ac52520a712e426c5051802e00b41f8504f822a04fa826c2d520971cec40e875e8f3703f403e471f8f36200438f504983d607b434a5047812e1b2c6379045891a111a821c6c70aa5410607e903f837e075281ec49101c940ee0e18592a07311cc252503781fa40ba81ac5552052408a0eec115028107660ee80cd03b140ce3658b38a063019c07f807ea05f019c03f502d87fe1284815c7950a3f20743db45198a3e1a1428c502398c615646374595812e0f1481145918b2a03842c8502983861694813c4890b2d4096033810100f9408e22b8487087d408610a820d0061407e0f782688fcf20843f3501d8d1619f480dc6350da5406626384c90061405e0f782bd0479) (ReplayFast.packedGroup 6 0x2068d7836919c6241c0408c40920f0bbc1c0816f23650bce35591af14960bcc67180811882090c66d833302c232da040c1250cf21b2c3458067236a241c278804f010146d603381ad227e03d2525c679024a1a340fc830b0d561b2c5258a8f14c2217c1c9838119ca0cc465b816523671b1c67751a380ce468a8d8c1ef057a09c2483c129025a241a42fcce30d96217c0b68c41234703f4041519d8ea200443ef86f4a323335436d8cd6a0df0adc11a4c2d8eda309e4038748984701dc5e24aefa21e3102544c069022a22360df81568faf0adc84646ab8d562bbc8d1477b849a3362355c6cb0d562a943eb877b074a0de46b947d78d5619e434683a5235633943eb8ca523620c2a3ebc6cb10e24642355c6cb233a2aec8ce86cb05c61aac0fc83a50fae0d34446906f14c122363eb91ab060646ca3ebc77b1ae51dfe0e090cf0cf21a3487190c321ca0c1c015801721b6085a043c0871a491aae8ce86790d1a1aac18586cb074a22348c88ce48d571aac3bdc35d235d1dde41087d68d5746d435582e3235e1b2c36e8a8907161dec3bf8823102a1d9c3bb82f5064608041138c23184e17f46164c238d9618043018c22951346d436e86cb151a1aac17191af0d960e2c3bf88150eee0c8c1138601151146d68ce86cb173946ce65291b1a36205840268c56a3231b348c8519da33a0e948d7836f1ae646ac0a48ce50d021b2c345837f236615c40a786e11812146c2a486e7183d46ce04986cd1b3207240cd8017022e32948d8c161206e315a8cec6cb233946be36591a913a146b638b80c6a357339484f8cc6a3531b844be51a7996e438c64a4cc5998a427c67147c390421f0a8d2c2e105ed466e170838aa22303fc888503384e23522577c6cb15de466c81951a38d962bbc58051a180c61b2c8508229225a33728cfccdb19ca1a3434086cb196e0d2c18e8aa515df1b2c577839107322e72577c6cb15de0e4c55d519d8dc22bba8cdc395154946663679197895e199a8cac2e105e9464e04986cb04de09b401580df210546460de81170335463e0de90e4a31b2e748c0c6e51865427e0e2909ea2ff024c36681170352066288dc0f721e902f651583a7017a24bc8bf911a9a0733743058cea817b43e48c090f9017a34a411f82471a061bbc6295181848a092c1288cf70dde3122811d023188136166c282451a7d45d616383a88b07060c2c18cf0a2371b7449650f380c235546a6911b037243ca8b4c3bb002102f616580bd1456021a8adc1cb06620eb2871c1172185425e06680d3212d42ae03481cb2155413616382a300c61b2c0f290e308e2194c2f2904d225543de1818216817b02f4515c2c7217902f605d81af017a019c51590831b13005c3cd4a2b835e40dc89f80fd03a91d86170906e817b02ec05e81af0546018c85b86cd0d961d84515892b13f628ec12391770306160c6258c4103ca420c12f802b002e00b408481170e9e086c8238c3b101e178463186f118b60ee402280108ec302ec05e80b7074e42dc85290bd01aa038c6c490f71896091c3b04d8984461a24340860b22b6091c2fd8d88a2b706bc36686cb187e318c0d88447188200b484140bb859602ea88ec25f21d3031c868874ca06b1b9450946f3a2ea456c63d46ef809a40da375c0670202020a168c063054e031c38986f30e7e0b4205dc08701760e9a31fc095057e1b2c13881df21c50b468bd90a0817745a485282a70d9a1b2c0e090bd019e035407182bf074a0754187819d017643a486d80a921ca110c31f86eb01de43ec6258c41206a182c5be82d113711bae87e91808c7f43f46758cd118c6043c07786ee81771b3405d80c108f211fc2428483223a317c31f86eb0e06462c6df90291b89462e36686cb088645942248035013d43a61d2830f217a0afc07180d500c60a9c36686cb21d2111c8b5802d218643f406387130de61cfc8c382471896317c8c4c1e50bda08ba8c3c063214208b42f68d4ca1d30e9418790bd057e018c15390e918c6353c0778247011a031c88590a0a2bf203c39f50e9833a0e9418790bd057e038c0e090a500c60a9c047918721ca43a4305915f230346041238c3f1882043c377515f8d9a1b2c07790fb188240d44dc82cf14551bbe03186cd018e46048868711048e13d43778c410b361c9c8118188a1d332fc88d90e922bd461e047819d0382018c1539183018e1c4438986ef0de61d3439f9187197e446c8af81a52309461e0478063054e0794850860b048e097c13b8c36a30b32fc64e81611895460e07780eb186d460687e8063018e1c4c379873f214232fc88d915f1a9d45fe3008d88a2ef08fc1238c44a2eb09ec13b8cfaa2d3019c0e080fd03aa01ec89f80172105449640786fc8c7f018c15386cb0e1e1cec063848318be091c895863b0c7e2742043d0a521f2021c8ba86cf0d9a32f48b481b922ed021e36580870116023466d8d21038e44928bac0e701de31240339174a2d343e465e9169074e45e415386cf0d9a070485e80cf01c60e94187910d09ea166c0ed8d3f09f234ec2d38666a2fb182c699517b861e0e928bcc4831a6145de8848d3ea21b0184063910d02a145d607780eb189242b463c51698212043c8b4517381e6031a837c2f520de0e2a8b8c8230ef545be08285a703b545b61e2846ea2d703bc07590fb216a30da8b4d0c319b5)) (q (ReplayFast.packedGroup 6 0xeca8efc0e101a61b3436584471b1e0ed4280848108091e2e07080df0d960f0e2f286531b360f062f68d8e8767022c0d7805f0e2e1bd439580c7031203bc0ce91df076600443c583c1078647e6410880b0ce92536819810f035e017c4a682290e821f7c39081510a02363a4a6c0e101be034c36686cf0d960a8c15482b11ab235246cd8271228a00bc640865d088e36542358d91089a25328fbc0df217947d685e8d988aeb478c0a481bd0d1a1a041c7831d069615d48e581c323e247d28a6c08b055e037c069805f0d960e140c08d5504e209b48a281df04e6324411480e9006a02748a68740a3eb25748f9c393128d47c604582af035e033406f805f048e090c6b68d1b05ba2bbc483865b04e619946aa8c911bb2373c0f2838501d211e4874825ca3df07941c291ed84e609728f5c59d094d472e0e18cf08aeb0c748e582af02921a0434585710aea47ac1c9857f0a422a6a8f5c1bd23d6140467451eb8ae20524340868b0a422b822bad1cb035e022c08791e90726060447781d115ca15cc2ba910d00e62b228f4c10f011606bc55485810afe44340398a94a3c705240de80e101be034c366868d0d021b2c3458cdb217a070c1a58d2b1a7e478c8f385591a66111c6988521005e14041388d21070a2a6c1ca8b26a3cf1b348e58391072a2cb28f1c1c31a7e037c0a490bd1a561a34340834b037a336c07080d30d9a1b2c8f18d2104e200bc2238d330ab247963668ab317020e6457c51e3838634fc06f8149217a34ac0de8cdb0d9a1a043458385160a2be42bf852115ed478607080df0d96180432951df819a034c0198035007632048ef8d8aa067037c06986cb03be079481951df88c602b28eec4f50b3a16428edc5e50ca547666ab8aef1a3d475e15582a11ab143be1598d569a170384069805f00da1b343658d13088e343c1da83c50a02342c1ff4cfb9846423467d423d81c2037c06c80d30d9a1b2c6c884471b1e00bc1da850121de08f2846c0df01b24232848c30f01be036484851d5881610028e9c5e5046d474607080df0d96473e2fc8652a39b121484a510ba21608b28e5c6cd15c60e4c54e51c9818e0e7c38a88010f09471e5778d4901c2037c06986cd0d9e1b2c483865b0cca366c3058d91088645b422351c5818e1c3c40e875f05ad470e13982dca383451463951bf8902333a8decd59063a3302868c011018e434437651bb8e2e09748dcc7df0ea146de8678d48a1471b2c67f8d43012a428a3c3c1e50f0e0e6c1cf83850db6196c67947878d961e0c3c3880f0fbe1cfc38b822f018e179424290950576194a8d7d1af19e52bbe0f48aeea36720743db84a6a3631e641ff51af870a355a8cfc161193d1e4e4078792a31b0ad4690479f8f121e7a8a2c0910d960a141365079a0f24652878d145018d434e38880c6a1870e1406390d3030d32666a183851ab1308e04a877c95df1b2c04a828304dd2a3e0f390f094770584651477fa24a1c1a3b0c6e31775157e25f85730abd1d260e390cc8cf3023412e4197832e19e4355806f0e9228ec84f80930d1a1a0436786cb037a420c872801f21ba0d2c3be8299056e08dc30086dd15dd19e60cb806f012606f484190e5005644420cbc06f213e308c33c8cb901261b340de8197034a326233cc74900de024c35586790d9a1a3436587611476085c3bf81bd032e0694183837715dd28ee84f868d0d0200ac0f390c306951dfe36e87488ec3024c3668017037a066a3a4c06f01261aac33c86cd0d1a1b2c0de8197034a1d24547830706ee46323a4c06f037a420c01590e50d962ce4611909f012646bc355868d0d020bbc8cf8a3b22221d243bf83448e930b8434686810d9e0d343b082f5071e1db41a5880704461df43a482990596094a8cfc1bd2106005c01580930d9a065c0d2909f04e6085c65c8c9982c23262611d1af03f201bc04986790d9a1a3436581bd032e420c87281a500560c2c61181fd222228ec3708a0ea2231b3c365829d0536325e15a827098471b2c5e1ca8f0dc22982577c6e117351df636591b0810320843be406f8102325c577806f19be1aac8d78251048e338c66d8333196e44448d7806f19be094467186cb0d8e308c36586dd00ee2f0a888c16919dd01be0408c9700de292e033911080df31040408c970d5646bc52591b3219e01bc8cf868d0d020d0c66d824319b20c0c3638380a33f1aac8d786cb0666338c5b8c36f169101be8d78a4b219e01bc0388ce52366020464b919f056e040c16e827316e2076c0ea859d0b4e168c0ce81ab19da33c463a8477094e022404e91b58f7e1e243864b71996e1a04365868b038633c467485210a022dc45918393181146ce03b91ae9497433c6778081192e1aac8d786790d1a1a043458ce514960d0c66d919f04860abc08a8cd90606015c0a2813f09d606742f08219043a09cc147828303be31d466e90fd01d200d412f809d0ea245363ef870a94971aac0b9816919c60ccc65b485f81e2217a483c0f9051e0b7242fc66519d91be604880f9051e4532179d0cf19bd020609286790d1a0204179830710bd0bce1798cd90df21bbc62046f985e6336435591af00be04940b0807700e205bc65b8cef066206fc1998ce519b60abc1238cdf0206076c0ea85a30b4e06b46788ced01220a3c02981bb08ee0b7405782b50892128c87e86f90f7d) (q (ReplayFast.packedGroup 6 0x6fc8fe80cd0d9e0264901c29b05b94806274854ca3ff1a2c34085211aae32fc2ba8d54a3fb1a3434081e70fae08dc1a283030c020e028fdd09115260ecc0de80e101be036406986cd0d9647042239095078a339a8fbc4e90aa547c62248442a3db112425051e9997e31cc65c909703c647b28f1c0e1019a034c36686cb088602b464385591921477e1d98c23152643bc848823d037a43f40d780cd01be036402c805118f6472c64151d5878a111a8e8c6650479472e02f80c70e26203c3cc8711103e1d3420583b70802179411b81df2387470c12e51c9803208da8e3ccd519663244087819f030d471634585710d0214843668b2d164e15642808cd0a3830ecc61181bd237f065c8a6cd0319e544d66438c930ab210c63058430a20306bc0df81c3197e355428086db0ab21622877c2ab21dd4256389880f0f320ed4017805f0816474c20050919526120c24081c31bb142362238d4e8ef7070c0e08d98847b0ecc11e877b21f235623bdc23d0ef6357a67dc60b0dae2ce2214c2ab070a0034007818d0852098a3bdc1bd047a337c1d98c231a860e148e8877b1add217e01782348ef71a0434581bf038633042908d6d0aeb140436d8b26847b0ecc8e8823c8737017c89a423d837a0ecc61190fd00be1b3436590f9132e0e6c0e18ce51b3635246cc81bf198e043c2ba823c8737217c1d98c2321f2265c848914d03860ecc87c8c23132e217c84881bd21fa06bc02f80c70e1e1c5440e88010ebe1e143bd86db239635541c2839b061e42348df8d1a8ef706f41d98c2321fa43e44cb81af00be031c38a88010f0a06fc42f839d0ef632fc1c28cb68ef706f41d98c2321fa43e44cb81af00be031c38a88010f0a217c1cf830f073a1c3c40e875f037e4244367877b19f64234126829705a61bcc0b0911b19391dee0de83b3184643f40d78385032e096c846877b220142460de83b3184643f40d7805f1aae46bc0e18dd9212a031c3878715103a20043af8785073642448dfc24d04ea0b4a42fc05f037a0ecc87c8c23132e0ec442f514d890a45328d0c27513fd453624181c31b75217e61190fd0d9a1b2c0e18ce51b3635246cc81bf198e043c11e860b0ab21b8460b423d835e217c0638713101e1e6411e830f1b1e44ee280910ca23b44ec6de847b1b8d42a66cc81cd198d426638780c6999742d46c84a93a3a20eca4cbd1d7054a35221d9c1bf0765253687e8cdd03ca1b524a3c65b19bd219620784a690bf12046c7478b8f160ac41598d2a8f1735041578d9a8f0f19946a843c38d9a35246a786db0ab230521e0c5ed23a90ece0e183b3037a06bc06f80d300be1b2c65b8cbd19aa022c1e091bf078632fc13881e91972090c3c38cd705621e2c36a80ef01d24704660478b8bda333a3c3c3b3037a32dc0e18cd501a6038436580df078632fc1388cbd03d232e412191bf0782022c0d7805f0ca617943c386d5055e42f466346d5a15208aa1e1c3b3038633548df8cbd078206f465b808b035e038406f805f0d960aa41e18cd70ca6179436a822b0e821f7c38b80c70f0f03bc0788cc10cba334a36ac2470cb633021e1c3b3197a0aa40e18cd5237e06f465b86cd0d960f0c66885758ab2182c36a43c3878206f465b808b035e0384069805f0d9a1b2c2218447199e1124016801b076a0f142f68ccb0076102c20087950f2e1e6440e881f101e1e3c376871307ba004406384d5021a03a464a8c73035605021e0c0df01a61b2c0ef81e504e232fa1d9c68d0d0205248f183b307820e3c1a583c30ae91e0e0d787410e7e1f7c40787210f0605441cf857f23c915d618e878710be0abc0e1878b1ada47948a68a928787478c1d983c1063a05243468681071e0d2c3c3885f055e017c07785750786070c6ec808b055e21946aa8385128d21960d780e101be034c36686cb04e209b40178273088e427423f8dc48787017c157831d0f0e03bc2ba885f011606f40d780df01a60f0c43286db090a4722432c6cb213246bc139826c8aeb038406f86cb0ca617942ba822c90bf0abc0de81af01be034c8e591a10e761cfc40e880f0ebe1e0c1cf86db19e6196c66f80ef05ad1e1e18e82af037a06bc070805f048e090c4a691cb19be3364577885f10ca1e1c66e494d863a0abc0e191f10f170f0c8f28abf030215dc47581d115690f0e36691e915390f068f181bd01be070c8fa91f719ca022c1e0824704860f0a1e0c1bd23ee33948f1903302921a34340834b01be070c8fa83b300be25341e08d9b0cb646f4077878a878306f4672808b206605240d780df00be1b3436582b1090a265c8de83c104561d043ef87170f3a031c8ef80e91b2232042ac914516fa412e3058d48932f0ac402f80ef23891e2e15180e101be1b2c32985e5045615d682582d6876706f406f857503860ecc85e8ce48767022c2ba91e301be47d41d98247048642f41e1c1af019a037c02f90331ab2341c16e8aef120e196c8e382731a9232046cd82a901d2121488e43b381be05242ba91f523c6038406986cd0d1a1a0436786cb23ee0d2c4a683b305460aa415891bd1a92366c1389145005e320432e84471b2a11ac6c8844d0ab2265a1d9d033011606bc07080df00be1b2c1d98d9501e211dc0638713101e1cfc1e1822a8767253418a8321063640cc087805f0f1608ac3a087df0f3a477c6c8847d0ab2) (ReplayFast.packedGroup 6 0x9c407281e923bd474e034801d01721b3436786cb211a0aac8ff8559036a022c02f86cb1b7e03c423b80c70e1e1c4c40e880f0f6e1e648e992078ca617946d791f588ee03c402f840f094e15cc20151d3811615646df80f1036a017c23b80c70e26203c3cc8711103e1d34393870f103a1edc03480b901ae03446d7840f21aa097484b8187021200348e8c3ff22d313d40ac50d580be077c00781e50802474c6995097833a1b3c1399097015602c402a8466a12f36fc23b86cf08d6321c04d8b190aee1282846c559036a022c0c291d5212e35320c2cdbf08ee15d46d7401d83060614846801d01b60b1c8b48d98803b47d4365838522d23554010801d04e142ce01180e4a11b1964846808b0d9a1b3c36591d1012e123c221844708920ed41e2846f013242cc14f82c7199643546c750b38d9e1b2c8e880970d9a123c2218447078a11bc01190b2a40b09d405e51d1a11a15645158d90a11b156436686cb070a4744010801d0046036c06e82712119478e8678d6ca2d3022c05c86cf0d960e146aa80950efa0b0413691d504e234fc6e281df03d20abc68d803922d2373c24591e2a2d3017c0788473018e1c4440f86ed22d236ea8ffc097091e110c22391fd81ca0f1407b846e9af736fc23b8d7aa16702e48f44d7b8172017c6c88dbf058e456c07883ad1af60c3c19d8d330552079412490b3018d47ee25880e4a3d303dc07251d18ab20e148e88d4d23aa36ba8f1c0e50cba477e07d829ca3ab025436582c104e200bc366848f088d47461c281830cb2425e2408559011602e436686cf0d9615d404b848f0886111c224802f076a0f14237909701ee470407282c11aa115d602f86cb1a9e36fc04a877d058203c42ba51c181164356078840f21a9425e365829f054a039413880f91a8515d6138840f1a6607a41578d130767031c1218039047b1c4c8928078817306f411e80ef01d203c405c8cdf18ea33b485a865d238102e605c8575047a1b340398b08817307041d9823d01de03c405c83851b2a308c3328c9881730ecc11e80ef01e202e458f8c231aae07046a481c31aaa1b6c2ba86cd00e62eda58fcd5f0cba36ca2bac0b901c208f407780e901e245942ba8dbf152719946b045758ab208f407881c31b9e03bc3328d6c8173070c0e081bf047a03c407483b318461b3434086cb0d16148454980b92122425c1c28b2b163e2cb48e2860b0db61f5c2ba8cd4a38b37642808cd6a12f1a2c34085210d9a1b2c6cc8cc71b3636546408501216a425c5fc50918d161a0429086cd1a9232fc6aa8d570a021b6c5fe40b995261a2c0e18681037e14840e0823d01e203a407783b31846217c8488ccb070a15d43eb8559017235b22bad1010aea467664890b51b9d440664990b51ba51f5e6e38dc50db6471205cc3b3184608f407480f10386217c0e08ccb070a06fc848810f152602e40de90fd01be0eec2ac8dd91922182c3eb89071a35332e6cc8d95190215646655091a23e31cc85a8cd290bf355463d8d510ab242d46a747d780be00e40f1919d04c508f60de87d719d21f5c11e81bd0766308c87e81af00be217c0df81c10386440484880c70e22207c39391d0a397335c8e58d9aa3a3333c6a68d8f2397043c8e3c38503191c6638c80c690bf1f5c11e81bd0766308c87e81af01c2037c06c80d300be07040e18d8f22024244063871510021e14549885ea3231b6c1d0830f047617943224cfb870a1b2c67d511f99aa1564668485f984635341c286cd0d9636f46dd85590db636bc1d08447061e217a880d1010556363a880cc231a991bc640786f0a15343bc8805091a12247346dd50918cba36ec23b8db28faf06f41d98c2321fa06bc02f8a9321221f5c6798cdd23f60ab406350978c1636423ebd0a90fae2a4c1d98c230d9a1a04365868b0382070c3bd8d491b36425c66385210a023644305855917f144066a482ad1b3542a63eb9091152606f41d98c2321fa06bc02f8149039642a46a48d9b055a031c388881f0f52425c88f8d90a12f06f41d98c2321fa42440d7805f0fae2a4c6cd8d49055a031c07080df01b2034c36686cb1a17111c84a83c51b151f5e8488a93047a06f41d98c2321fa06bc06f80d900be0e3c87780c70e221c4c38a881f101e2004393874d0f321f6c8e891fb037e070c64187d71a16061c8ff800b021a043c12e8c9504e647f488d8cb904f231ca685c1c3037e0ecc61181bd01c2034c02f86cd0d9646bc1c291011aa232fc6aa8d4f081e140422383b507fd320e87e86cd19062cb40c6810f2321320e8d78385197e355436d85010b111f5e0ce81bd0766308c87e9091035e017c54990ef018e47ec0e181bf23a21c5440087850e26203c3cc8711103e1d34393823d01b206048ff8c83212e1f5c8e391cb04e6097468581e31971472e07080cd01a61b3436786cb015602c400d8055088e119a8e3c68b0d0214848e38c930aea31ca3ebcc2321de1be43eb91c719260c3c36d83a0a12f1a2c34085210132067c8e38cb50aea3252641c0d901be03340d783b3037a308c87e823d21222a4c877805f018e47ec0df81c323fe472c8e88713101e1e64388881f0e9a0e3c07080d30d9a1b3c36591fd240a477c8f491e31a1609cc84b8c8323aa11aa685c1bd0766308c87e825d04c2078c68f8d1b0c16342a902c0d901be0ecc11e838f1846)))) (q (q (ReplayFast.packedGroup 6 0x22c05c805f0d16031c3878715103a200437d8785212a1b6c90d8495216a028c1d0830f095e2cbc2b98b2702ae1482051c08b00be031c387881d0e061b2c04b86cd088611240c080a3231631e42f68184a4371b3c333509580be35046de8d6f1b5a091c01d840b00f12a4e0be80970d9a1b2c1ce80e3088e0ed42218449053e00746a68d5723822a4c074885e873b05f404b801d239a06d4045805f0d9a1b2c907839d00d6308c6a690ef018e485c2ca84871a96425422352179846354420791cd011606d402f90ef018e1c5c3ef88030e1e20743db8d570db619142f2806b012e1b343658237005e485622284490945483e04b80b90d96039c07780e901e2217c138802101ca121c6b2914519150e7600e838f0f161b2c366817d012e47340da808b00be1b3c063870f103a1c0c1ce8a9304da09c4139802f03d2111c2228487089240b63339145205a477e01a80a0a05b322c63c8c8518ee103c2f6824307352a4e36d801d239a022c0da838f0f16017c06387170fbe200c6a68d210faf17b4322439d812e022c05c86cd0d96355c136827104e600bc0f484451a3e112481680390142324a0bec559003a47340da808b1b8e05f43eb8d4f073a364416182b91526486a1cec5590fae353c0be829f003a371c8e681b50116017c1c286db23be0adc6b080ef018e1c54400878507620e728efc01d0ab2371c36d87d71a9e0e14908487789ea05723ebc01d239a022c0da817d053e017c2ac82b51ac203bc06a877d1b8e0afc6c886db22b2061606387170fbe200c322417d82fa00742ac8dc7239a06d404580b900be06146a782ad0fae21dc6c8920f152703bc8ef48779a9e0e1436d887710ea41aa3ebc01d0ab2371c0c28d4f055a05f48e681b50116017c3eb80c701de2a4a3ebc01d0ab206146a7817d017247ec38a88010f0a36bc06880dd1b8e0ab40da86810d160e1436d83a10fae0c3c0ae81db0b4e145a908d2151b8d061600e85591b8e47340da808b030a03bc0748d61228a321a0bec01d0ab2371c8e681b5011636fc078817d2422353c90b8d9105860ae490dcd331ac2486612382d0a42f1b3c90b82b70ccd485e2ac8dc70db60e1490ac6890d0217ec8ac8b36a423473404581b51b7e03c402f829f018e1c3c40e875f01aa0afc3be82b51b2235ee6998d61048e35ea0bec5591b7e03c400e8dc7239a06d4045805f02fa06146a782ad241f031c38a88010f0a02e48fd82ad036a0e1436d887710ea0e740728103076235820c2c05f0d9602543be82711a66077c0f482b11a26090c8ac86d482fb124c00ec08b0172017c36686cb003a06140be8097091e110c8ea84471b7611246aa83b5078a36ac01d840b241e373c85a8c9101d2425c14f82bb058a35b469f827703ca091c12e8079224a1d3a84bc097091e1b343659096a41f022c02f80f108ea478c14f82bb058a0b1c6b68d3f1b32091c0d9823ca3c711d407886cb0ca61794251902b242505f632c81851b8a022c02f8dcf01e211cc0be829f05760b141638d6d1a7e366412381b323a505f60c28dc51b9e11cc05c920f02fa35548f181b32421478e36586530bca06146e292151b32478c6dd88d988e6017c1dd88d8a42b1b2c32985e508e603c4045805f0556031c3888713103e203c393874d0f3210a46dd921380be2366207840082fb1b2c0c28dcf01e2007404580b900be1b3c04a877d04da09c469f8273004207a40728d1b05b6090c6b6829d0546426c052817d11b1483e0c28dc51b9e02e49079211875236628f1cdc508e603c4045805f0f32203c38980c70542478a907c1851b76103c06880d708e603c400e808b00be06cc1d98d550556031c3878711103a207c3db874d09461124212844b089a09846d58c91228709cc8a143b380be1b2c3be82711a7e07a415783b31a35061632c81849ab7017c24091391ab5483607780e918f9356e02f87990e7e10042058d2d1ab60794123822aa3fb06d4045805f10be350c6a68d211a9603a401a8481048e48320c2c185058e0a7c07180d50ab21b3436591fd1b1e36446ca8443088e11241da91c0a3fb061416282bb053e038c06a8559036a022c02f86cd0d9647f4221844708920ed41e2920b1a6e35946d98da3048e03bc240803b241b102c11ec23d018d482e0da808b00be03c423b91c1018e367c387841521b14826205839aa40f07948ffc2470da947f602f8dbf1ac234cc0788477048e474e063870f103a1d7c6bdc3b105ad061632c8184909b1b3436591d2830b02e436686cf0d9635ec0c28097109906160c28559217a36426bdc18523fa15640da808b017211c42478daf1b2235ec6df83ad223e03c4187810f0a02443415091dea3fb156405c91fd23aa0ea46a451fd817247ee1d48d90a3bf433c6b041858cb206128e9c097212f111c01191faa11b1b2c04a82710042477a0c2c0b90d9a1b3c3658185012e123c426c443088e008c8fe4185830a0aac4268559036a0074045805f0d96447c6df810f01e211dc063870f0e221c4c40e881f101e1edc393874d0f32061c9038dbf08ee03c406b80dd01a236bc20790d5212e09720c2c559036a022c36686cb030a423404b848f0046111a426c559003a02e4367806923a6122c32e91df23f6353c6b0810501ca0244643829904ee21328fdc6cd0d96025c8fd8442a3bf1b3c365809504da) (ReplayFast.packedGroup 6 0xc3c18e84f502ba33528a2c01d014637641688dbb0906025c0458d550efa34fc15885ed2322108c6cc81b3228946460518d5505a203bc90782b51ad9451604b877d1a7e36ac6dd91450736454e1238d6c9b571b346dd840b081e36ac2ca8dcea28b36ec04b80b9056a0ecc816840f1b9d0b4605182d101de35b407886651b9d41ae69f8dd90d121a043658dbb199717ec549c5ed16690f0615a914485a300740518dd91b8a11fc1e08d990846355430582d10b0743e469f42d1803a028c6ec84231aaa022c0bc86cb219e35b412389d105a2160c4b34423817243b21e0c01d014637641e08c2319f635521e0c01d0146376423f808b0366017c15980c70e22207c3a68d3f07823554305838503ca098a1e0c0a31a7e00746ec847f011606cc02f82b3018e0f046b682470566474a1e0c0950e22207c376870f103a1c0c051808b00be1b2c15a914504da09c4648827303be00d41ced1df013a108c0bec17f0021028e00e817d01460f041ce8a9301d203c487c8cca9527028c00e817d07820e7438e82ad012e47340da808b00be1b3436580c70e1e1c4c40e880f0e061edc3cc906b21f235646c786451b2a2a4c665485f84ee217a835c01d239a022c0da80a302fa0f041ce871d055a017c0638713101e1e64387881d0f6e02e415b902d109a21d4322c09700be19126adc40f012e017c36686cb20d521368678d948e2f031c387881d0f6e1c4c4078799012e191636686cb081e129c251857308920ffc1da8444873b06d40458385073a0adc90f80970d9a1b2c1ce80e3088e00bc15b82ab239a017c0638d5b0e2a1c5c36d88010fbe1e1440183a10c8a0c3c03585e504710e761ce80e901e2440436d807112d50e7615580b9073a213490d506ba426100c1da85731b3747b42224d5ba39a0aac02f80c70e1e207438186cf1ade47f404b86cd0d9644046e98a9384ee121c42fd1f123bd0e768e6805f018e1c5c3ef88030e2a20043c2806b232202e481691cd00be031c38a88010f0a1c4c40787990e1e20743db806b1b7a374c1ce83a1061e1f5c2f2823a8faf017c0638713101e1e64387881d0f6e47d21e0c0a302fa00743eb885f078203bc07480f119960ae490e43c1803a05f405187d710be1c7404b86cd0d96038c22383c5076a0a7c8e681b50116017c063870f0e26207440786fb0f320f0415c91c11ab617b469280871a5a34a401d840b04a201e21e0c01d0e3a017c6c78d2b0782362a42fc0970d9a1b2c0718447078a0ed42218449053e1a0434485fb04b247340da808b00be0e3c1c282c910be031c07480f122ca440436d8b370bda454a42fc29f0d021a242fd81b50e2a20043c2885f0db60e8459b920b12d6089c3328d3690bf1c5440087850e26203c3cc86810d1217ec8e6805f1a8236f46d68d9b081615fc1ff47d782fa217c3eb80ef01d203c466590cf24391f5e051801d10be1c7415686cb0d9a05f404b91cd036a022c05c805f018e1c4c407873f0fae47049048a93090e111c011906aa4131b3c8fec4950ccd470638e8d8f1a6248646af47d7803a473404581b50146217c38e82ad00be031c389880f0e7e1e64387881d0f6e05f405c902d238247f43eb50b38bda42ca3ebc08b036a0ab402f80c70fae42ca8fec39d10e947065498db28faf1f5c43a50b3a19e34aa3ebc7170fbe200c15687d6a05b025c36686cb20592a4e15680b900be34dc6ca81e50bda0eb4187822e90eb433c6c7485f803a1a040be86890bf6028c0da808b01720e1415590b30db62cdc426887501e2217a43ac6db0d9e02e44268667239a017c063870f0e2a207440087b70f0a21d41d0484d890e213243ac6db0d961b3443a809701721b3c5498443088e0394426915b878a44e607c846e95271b6c34086890bf62cdc8e680d1090e2a4c2f691391a6d2a4e5498d30a27302e420790f3894e16740ed50b3a16603a40789100a16735040f282ab0d021b2c36686890bf6025c8e6805f018e1c3c38887130e2a207440f880f10021bec3db874d0f321e1412e90b31ade425413b83c51926117422250b38d961b346de8097239a02e46cd839d1ba640b624381072166111a1cec05f081e0e726cdcb3707422a4e113896a873b025c36686cb0afe15dc1ff84a1076a112422240a381460e7461190f91a910e7600e80a30e3a05f404b91cd036a022c36686cb073a2a4c071829f057e0ad42238d8f1a5635641e285ed01de091c9048d8a95270e7400e80a30e3a05f49078a930f160a9c15890cf1a492a4e36686cb012e09c401784450892111c24381e904da09cc8e681b50116017c36780c70e1e2074381902c90bf34dc2f68db28e3b0e9c6cd439d814605f400e91cd036a022c02f8d571a423524158871d241e44e41ce471d803a355c69082b1014635246a6817d012e1b3436580e30572110c2238449076a0f148e091fc873b1cfc38e82b101720eb4187918721e6092465f915b1a8d028e0be8097003a47340da808b00be1b3436786cb073a038c14f8443088e1124017801b076a0f140518c23056e35346a58d43238200ec20580ef10be031c04c870f05322074381878f01420f7c37985cd0435028e0be80970d9a1b2c1ce80e3088e00bc14f80db15260ad413780a3243f03bc078921da41a42d46b240a384e6007434086cb0d9a05f404b8447078a00b422191cd036a)) (q (ReplayFast.packedGroup 6 0x2c4269dc411081e370c2d08dbe90cb08b4155808b0366017c0638711103e1d341308cfb10ca01ac31b8713101e1e641c2801d0d9e038c2448dbf081e435412e82730cce21c606880e305b921961308637045a0aac04581b300be031c389880f0e7e0e1434486810bf633ec699921122b20794117839515fd098600e86cb10ca09846e3849122a5098611682ab011606cc02f80c70e26203c3cc8711103e1d34393801d01721b34214826101c60b142cd859709ea0ffc208840f1a752196432822d0556022c0d9805f018e1c3c40e875f1af608b4155808b0366017c0638713101e1e64388881f0e9a1c9c387881d0f6e0e1412c838f003a02e4366842921161df46d6859b0b2e0b2427a83ff082219642d18dca90cb08b4155808b0366017c063870f103a1edc00e80b90d9a425c15b82611b8e124432c85971b7e1674432426180d608b4155808b0366017c0638713101e1e64388881f0e9a1c9c387881d0f6e0e1400e80b90d9a1b2c2148dad081e23642ba83ff0bca1124212844d09ea472443882610b3609cc0688491015e324a84bd0970cb6371a84bc22d0556022c0d9805f018e1c4c40787990e22207c3a687270e1e20743db8385003a02e4366842921161df46d6859b0b2e0aec27a8dd307fe16846ebc4111bad422e05c805f0d9a103c2ba83ff084a13d4131859b03ca12446a04dad8172017c36686cb0efa166c2cb84f507fe101420885e50ca634ee6e985a11bad1df624484911ba515d602f86cd081e0ffc8ee84a0845b06cc00e808b0d9a1b2c1168097091a110c2238449005e0f142ba8d2d0efa4754138826f056a09cc6d68dbd1a62357c6cf8479048e00ec8b291571a7536b624184751b5a440484a803b0efe0282696c6cd1a9a11d48148d508aeb1b3405c848d0b3613d404b86cb088e0f141da8023005e0e3c02f85750efa4754138878b056a031c3878713103a203c37d8799212a34b48458d309a5b017c1ff8405081617b469645758d9a02e424685970b3a025c3658447078a0ed4221844900be35346a5857508161e543cc881d101e1edc38984a1018e354414f909721dd08b600e86cd226208b423c847f205236fa116d131056606cc00e808b00be031c3878713103a203c3db8799045a308c6a78d4d23d7308c02f86cd077647ac2bac0b900be1b342cd859709ea0ffc208840f0ae947ae2448d51081e0ec61ff84f523d61642116d131056606cc00e91d902fa08b40d9808b1a620acc02f80c70762036c845c0950e26203c39f870f103a1d7c15980b900be1b2c6af82471a7609cc137802b03be08a4187831d02ae333a69dc2b305a90ec604a86cb04da09cc387881d0ebe0acc6af824707620b4a116c0950566022c0d9805f018e1c4c407873f0f3202e43658d3b1a6645646b08247045608b40ef800f061e0c74138840519a2036c43b4d3b8116017c0638713101e1e6405c86cd07760e74692873501c6166c2cb84f507fe10442078cf79a76168469b4735812a1c4440f86ed0e1e207439a86fb0116017c365826d04e209cc00c802b03be07a467b8039049a00441028079021a0bbc208840b193634ec8458d2c873b0eec04a805f018e1c4c407879901721b3436585ed11b2101427a859b01c612241388d6503be47fa0bec0950116017c06386cb056a2bbc1e0826d04e209cc0ef817d073a36ba63bc10301c90e76388881f0dda1c3c40e87030116017c6878c8500720e720bec08b00be031c388881f0dda1c3c40e870318ee00e48f68d3318f20eec0be51ed80be17b412186d498ef1c4440f86ed0e1e2074381808b00be344c63b83bb006a05f60be809ca3b30acc04581b300be031c389880f0f32353c6908d4d0172017c36683bb0bda101446c84f51aa212242cd5131803a160c3668dc7226211cc8e9d0291ba544c66ab80950efa35041c7878b0366022c02f80c70e1e1c4c40e880f0df61e648c88d6f048e44c46de51c189ea4432898c0b90d9a0eec8988411081e375c6e9919d891216842cb5131812a02e402f86cd0d960ffc03c84f5006a00e42cd8c931a3e038c89851918e26203c39f8d57012a1df46a0838f0f1602e402f86cb23b20ad412181e104e208a4010802b061e0c740ab8cd68b071b2c248858322a70b148e745838cb636142c190a5a14a36bc23991458cb236ca852c47b08ea36ae32c8dbe9b0b0a941578d248b07196c24881b30116017c36580c70e26203c3cc873f0b063534437c86f0582476a437c05f0d9634c46a68d5f012a0b04138824703be08aa2c1c6cd017212442cd84f50b2e017c36582d1077610141ff85e50822103c32982c10aeb35442d08d5285a319642ba40a3821e0c74886401d8d121a0400e80a31bb20b446dd914510de0e846cc8583220a060c86790a51ada43e46c28d3f0bf617b44b245839bb2160c15684830116017c0f290cf0bda454c36a43a190de022c0d98385074121be07480f123390e866ec82ad0d961b346dd8483012e017c063870f103a1c0c1d08d6d2412373c85a848710be32421d0cdab1bb236ec24182ad00be031c387881d0e26203c3cc873f10de01ac38a88010f0a1c4440f874d0f6e02e415b902d1b9e464490985e5046e08ec0ef830f04c618e41d05191812e1b3436583b5242921be6ec82ad1b76120c05c805f0d121a0469f85fb03ca17b4117886f0806) (q (ReplayFast.packedGroup 6 0x367e15780d101ae022c224844b089a367c64283c100aa35348f780ae87fb06cc045805f000a10a403c8d4d04862bbc68743b1803a022c02f86cd0d121a0423a840f0762196c3c585fb07fa3664695871d036a17b40638c150e1e1c4c40e880f0f6e1e6425385791b350ff61d8865b0f16103c23a801d011605e405c805f0d9a1b2c0d980c70e221c4c38a881f101e200439387990fb6366c27a810307fa025c2238023005a039415a815919050ff6389880f0f321c4440f87a90d021a242fd8475003a022c1fe9213227245642f6842b228b10c42268d21078231e289cc01d081e1b348c89131870a2c221fec6cd07760ff46e28dc71b871b6c60a4d9b87fe100c1da83bb1b5645646e343b1881e11d400e808b00be1b3434486810762366469581b50cb61c743c585fb0bda031c60a870f0e26207440787b70f32129c2bc8402997332041e08d488763103c23a8495011602e402f81b30cb61e2c24980c70e1e20743db83b109ea32e406e80d70d9a1b2c0ac82d1005a16746cd4cb9811606cc02f80c70e2a20043ed8711103e1c9c07180d7003a05e43658c83238a0ecc57782710a0232e40ef91ed19790ec6389880f0f321c4440f87270e1e20743db81b301a2035c2078475003a022c05c805f0d9a1b2c1ff83b5001a11140c48449033a12842ce81d685a303440ed417f80be1c44389881f101e1c9c3cc83ff02fb06cc00e808b001a0eec0c6838505a1007600e817f02fa03bc0788b17219e369a0bec3b102fa1b346e1801ca203196438e43b1892a1b3c88083b1219e199a880c3b1216702e48ba43b182fa05fc6c7417d87620074366817d2052486a58bc6cd162d05f60be801d0d9a05fc85980b90cb20ea46ca50b3858e2c5e8148d9482fb0ec4366801d017205f42cb859d0b3613d40bf9209162b103c23a805f162a0b1c0c183ff076a0eec6d58d90876300740bf83b110992c3619d83ac87632c5c05c817d211605fc1d8805f02fa007436680b90b3613d42cb859d081e11d45864b1588ea1b2c32985e516292c5e0bf801d162e2136366902910992c6624186cd0172166c27a859700be2c641da83bb1b56456469d84029b571b343658cf7812e111a58cc4830d9a02e42cd84f50b2e017c1ff8405082217b467b4b1782fe196c38e90b300be05f400e86cd0172166c27a85970b3a05fc32d871d081e120c58ac18308052c361dd887587fe060e8d9879482fb007436784890922199c0bf8875003a124424486cf0cce05fc00e8489109a007424884890d9e199c0bf801d091a0ec40c1817f003a124438e817d081e1b2c3058b0c83070074246817f03060ec68678d90830711c4045817f003a124438e817d055a017c0c180c70e26203c3cc870f103a1edc20786cd07760ec20bec01d09221224367866702fe05f461191b682fb05fc00e84910e3a123424480e301721a2434085fb02fa47ec58a910102fe433c6404b158d9e0264226846b0d962c5c58c8639162905f60bf801d08e2022c0c181811b5608b40be9101878246da0bec17f003a124438e848d08e231ec0be8c789b5705fc00e84910e3a12342388d4f1a6605f6158817c845b00d41dd844d013e1c1c382880f103e1e643dc857482ff0074366817f01e208b46e14ccb863a182c5524261891236ca116c01d02fe03a40788dab012203bc6d38ccb070a039c05c86cd0d121a0436582610b2e435432d822d220217ec85a84431a6e11742d185ed1b462c2a86ac06b056e0392130c01d091a09826d5c6cd2052322a116c6cd0cb640a46df8dd30c1608b26d3c6cd20523592665c6cd205212a664583c11aa109860bf80f101d203bc00e84890efa36fc6b28c8b078233ec6a8422d8d121a043658ccb1a6d05fe00e8261091a05fc11684a920721bf6365847922a636f2254c0970d9a1b2c00e848d088e0f146cf80b90b2e167422184491a62369c32d8d5f1b86091c01d805f082a01e437e880f0f7612a26d3c6cb012e1b3424684431b7a11e42578db2845b05fc00e8261091a08b4365848308ea36ac8a9873b812e1b34365848d088e0f141da802d004602e42cb84430cb612bc39d4da38822102c6d3473b8556022c05c805f1a6e35946d181e5048e00ec20580790df62074374873b00224284087830f02ae334a6d5c6cd23a600720bfc6cd003a02e4130848d0b2e16742cd84f5012e1b2c22383c5076a110c224822d055606cc045805f018e1c3c389881d101e1c0c3db87991b56367c01d817f1a62422c6af909722ca09dc0505097882a1282845c0970d9a1b2c22383c50046110c36782b7205a44e4072417f84c2025c36686cb003a123422383c50172165c2218449076a166c27a822d0556022c0d9805f018e1c3c40e87b70e26203c3cc8dab1b3e00ec388881f0dda1c0c2ce81e501460044667817f0a1e462c6db8419094136ae02f857507fe10442058da70b42368a130c2611b5636bc00e82611b5611cc81cc6cd1b8740a46d94dab88f611d46d5911c84c308b41308dc319f636ba6e1c261003a21946de8dcb1b8636ba6e5c6cb22a5370e366801d017221942cb859d045a0aac04581b300be031c388881f0e9a1c3c40e87b7070a34c40f28263084a36f481c91449af7017c2f286d5048e357a051c1b30116028a432c4911b7909861168385003a02e4366826119f621942cb8d3b0dae) (ReplayFast.packedGroup 6 0x203c3d48799118a0e6c48683a10b2e422c5fc8d3b077610c46d6439b87620adc0bd822d0cb601ac00e80b90d9a0e6c1c28b2d10da1b6c07281071ba508b60bd83b11846022c02f822d0f0e42a40638d9b1b2a12246cc4d9b8e22207c3d4817b0f0e0ec4611801d0116366c1d08489091a1df42188dbe8f0f12442458dce845b05ec1d882b71846007404580b900be08b485480c70e22207c3d48787118b35246ca871d205a10c46c84787803a1b341fe839b82f60ec46118786845b1b342458d9507fa35420bdc3b1056e01ac00e808b01721b341cd88c50366433c08188bb01ca024404b886d1b1e32046c8817b04592316867839b076223146e58dd71b1d10a62148d909baf308c00e80b90d9a1b2c6de908b1a9a0e145958d0b8c1636ba462c39b0762308c00e808b0172017c20788c50cb642a40638711103e1ea44868d490e3a10c48458d90921b1c4c40787990e22207c3d487270762308c00e808b0172017c36683a10b3613d484583ff17f200348e343a1803a022c6ec8d55074210c46e248c587360ec415b8c2300d60074045805f0d9a1b2c32d90a9018e1c4440f87a9118a352438e84311b22025c68548c587360ec415b8c2300d600740bc80b90d9a040c072886d118a1b6c8d7439ba19e0e6a218c3bb08610e6e1cd890d1a1f06cc6c7490d8736363c1d88c230cb642a4045805f018e1c5440087db0736007436686cb1b7a462c6a683851656182c6dd848d1b5d0e6e32d83b11846007404580b900be1b34365840f073606cc0d888bb1a921c74663848d1b220eec30591b316561eac0bd880f045a24343cc8c810356343c652816d1ae50e6e1d88c230cb642a400e808b00be031c1cd8711103e1ea46eb8d990e3a12346c883bb2365375e1d88c230cb642a4045805f018e1c4440f874d0e4e0e6c06882b7003a366c1c2818d0016470a6cdcc231aaa12345fcc713101e1e64387881d0f6e308c8f58d4e8737103c32d80d707620adc035801d011602e402f80c70e1e1c4c40e880f0df61e646cd871d17f2343c6b9839b0bca08dc0f38d070072093c03c439b80be031c389880f0f32103c035839b2426093c1da83b71a0e362c0f3805b02da00c408a8ca497f315c436686810d961a2c2908cc70a022fe4201863917f9366e24a85710926103c00e86cd226212541d882b7242d343e15b806b066641bc11d802b0bca057c27a8402917f363c6a683fd1b7522ee0d981b51b311b6600e86cd02fe0e142bc8b2c82fb1c4c40787990e22207c39388d9242605f46c843b1a19e0ec22cad10b018d10a636686cb012a412c45f43b1876210a43328d9488530ec400e80b908521b6432d90390d9a11c405c8597003a05e4241911d1ba640b42ca85a1056a368c8d78b088db311c432d91cd1bb2120c8f7442988520ec436c81b30116017c32d878b018e1c4c407879911762c6481c48bb8d9a02e42cd84f50b2e017c6e98dbd0b42375c6cd46d9803a1b343448681091212443be82611a6e17ec2f68b29182a0e4c5bd44298762007405c86cd0db2196c2148d3f1a6e350436d8107165a230c46280e5070a4632214c1b30116017c36c865b0f16031c00e80b90d9a1a2434085fb23de10a42f688bb165230541c286db23a6355236cc65b0f16343c0d9808b00be031c38a88010fb6007436686890d0217ec36c8d3f1a8244b636d8589182a0fec5db46d98366022c02f80c70e26203c39f80e301ae007436686cb0db217b45948c15070a0e6436d8d55225a08ba36cc1b30116017c0638429803a1b346ec919107fb0e1436c8b2c876310a41fe8d2b076202e436691390b36165c32d84f50b3a363c2078183085d44e600e808b092212346c7871d1b2217b41dd88d9236636de3cb8d9f903e1ea21fec3fd085311d423c865b1b790ff61d884290cb61e2c1fe4865812a0ad407243fd8d9a02e42cd84f50cb6022c0d9805f018e1c4c4078799085e1c4440f87a90e9a1c9c387881d0f6e1bec2cb859d0d9634c46de80a3199e143c6db8419094211241fe8daf0aeb025c22143fd803a022c1fe844d086232141e08d4c885f017c2078d9a885306cc1d8801d0116017c248848d0f16031c38787110e26207440f880f0f6e1ea43cc84291a6234cc6a083bb228a15d2214c08b0366017c0638711103e1ea43a6870f103a1c0c24680e301ae00743658429081e21946d78d9f085e10ac3058005227110a604581b300be031c388881f0f521d34393870f103a1bec34084910d1217ec24680dd003a10a46d78d9f07fa10aa214c08b0366017c0638713101e1e64388881f0e4e007405c86cd08520e140c68b290212003408785ed07fe45a466b4429811606cc02f80c70e26203c3cc919123b217b4577839b11b2090c68943b1876210a46c751f188ee36ea214c4290762007405c865b23df1b346dd8dbd0db62cb446183851a9a474e15a91d2a3bb017c063870f103a1bec03c80030da9474e365809504da46de16d80e488530ec42148d8ea36710c42158d49089a0f0464044298762007402f84291a1d462e36d91578b3e161a2c4c6db0b11454e0ce81d49a1f00743668dbb1a6236f436d8b2d070a35345778d0f048626f2214c1b308e2038c06b808b0d96123c6d78d31055e031c3878711103a207c38187270e9a1ea46cf842b000a10a489ccd4d078209b464282730141))))) (q (q (q (ReplayFast.packedGroup 6 0x1b341c2886d031a062c005810d033a0974139827704ea19646588c8b1a2e372c02b80d101550ec61628c230d963544169c48b239d0446000811302fa022c02f81110f16031c38787110e26207440f880f0ebe1c9c3a6873f07620b4c6c7801d00020964130878b0226022c36686cb070a2cac0c6800b04ba09dc8b286fd0e6b45f46a046fd8002044c045801d070a063408486cd10d62cb405c805f048e4284895830f0e6a055c8e542d38762363c1d88d3107620004089808b00be04443c580c70e1e20743af817d003a1b3412386fd05a636f44de87358d9a1b2c31c8b2b07260b5a37ec3b11a990b4e04a80c70e1e20743af86cb0b2a1b5418781df23ce09bc13982d287630004089808b00be04443c580c70e26203c39f8711103e1d34393870f103a1bec0be817b24360ec437e83851a561c7412385ed22551bf634086890bf605ec00e808b0d9a1b2c5958b2d10da06340c58b29001604340ce863904ba32d484a827304ee016464983b381f602aa1d8c1110f160004089817d0116017c36583b11a56352438e8247012a17b436a81df04de09cc84d43b1803a05ec000811124361a0434485fb0226022c02f878b018e1c5440087db0e26203c3cc817d0d9a0ec46a08d2107662c648968d3e8767038c2438735077634ca1d8c01d0002044434086890bf6044c045805f0f16031c389880f0e7e1c3c40e875f02fa1b2c12383b1012a426c16b827323ce09bc18781df04510ec63668d57230e17b459483991829044e0d98b1711750446088865902fa000400e86cd1a6e044c6ca41118cb205f400086cb1a6e35446ca82af012a0b04138826d0366077c139811082fb00040bd801d1aca05f41d8822d9abe43e46928d6f0d9a1a2434086cf0d9617b42fd8c13165226dc121822d04b2182c12d8d61145242d414c422d9a860afc851417d82f6357c0bd8d590366022c02f83b11ade0acc0638713101e1e64388881f0f5200046b2801d01721b341168c231a8605f41d98411074246746b4422d9ade3594116848916310ec60bd80010cb23592000c17b000211c423a84791b7a1bf48598d5f08f211d42398dbd23e200743668d311b1e36bc12391d5076234b22c1c385063a2a72089c2470761000624a817b0d9e0004333408784a2091c0438d288223022c02f80c70e26203c39f801d048e4274114830f23cd00068598001003a1b340888c231b96124445f41118002343c0008d8f0002160c31b817b003a022c02f86cd0d960a940638711103e1c9c426838516562cb40c6800b022604444378b290b661a9c2f791f90fe521be6bd8d30909b05ec045805f0002160c15280c70e26203c39f884d1a9a1b2c437484d803a022c02f86cb01ae038c24888bb1a62363c1578247018e1c3c389881d101e1d7c39f909b05ae09cc8f3826d061e42846a6458382f6357a000c49502f61b3c0008666845b1a0434485fb0d9a35646928d6f1ada05fe36d85ed182900060bf840f003a1b343658001058e194c3008bb70dba2ed2000c17f1b9602e43668001036622ec2cd859709ea167458a400182fe103c0bd808b0172017c365800123ae031c3878713103a203c37d87990e7e05f411683851a56091c8ee90a100f2179418780050ca60ffc06d84f5029e0574663422d803a1b34584417d8116017c0bd91d7018e1c4c40787990e22207c3938259003a02e43668c9910d60634084800d021e0ffc8b48cc0800305ec11680011b0a0a8c6954001845a05fc207808b00be1b2c063800123aa0b048ed817c8003022c02f80c70e26203c39f8711103e1c9c387881d0ebe1bec00e8d211a92091c03c800100060634114839105ad08b60bd8d591a8647542c1884d1ad905fe24a817b0d9e199c11680e3017212440bf88bb161a44120bfc0e301720ea40bf46d99ada1404660417f891e124411680d101c6037406b840f02f60074045805f02fe475c063870f0e2205f440e881f0bca1edc39391c9094e128c22486d91b8a366422683851922062c0ce80ac8db31c4c4078799081e007402f86cd0db236441dd890d07fd05fe2478491045a308c207817b003a022c02f86cd1a9235546a182a5018e1c3c0bf881d0f6e129c486c579176d08b624a817b0d9e08b433343b39ab223146b7422d81c602e4248822d075222ea116c0e301720ea424880e301ae103c0bd801d01161b341168d3f1ada366412383b31aaa0ec61c28962845b038c06b840f02f6022c02f86cb076208b413881e9109a34ac6ac8d070546091c01c823c909b103c0bd808b00be3614063870f103a1edc2cf84a68763123c06880d7081e05ec045805f23ae031c387881d0f6e129c25186d9089234ac6c88d59089a112c123909b1902450c6c5422d81a205ec045805f1a86352469082a5048e031c387881d0df61d7c03c82d5006a00dc1398c7b21ea32720bdc0b905960ec40bd822d109a2c7c8e690391b7521361168471056e11ec214902d0cba4472214d08b1b7d08b6238847508e6422c6d7417b82f608b40d990cf109a22ea116d0cf045a05ec1d882b7184601ac165801d0172098458f8dd71b2a1c74083902d08520392130c2611a9a1e1c6c78dbb118b1b341c286db16591e1e6de848b1b6508b6867822c8737031c6cf8710845b05ec1d882b71846007404580b900be1b34116865b2152031c3888713103e) (ReplayFast.packedGroup 6 0x66c305802b04e23542405c6810cb61a242fd83b301c6000405c868b101640b46e98ced1a6e373c2f6909f0db6334c290885f8a023012405c001010e196c3c580e301ae02e436686cb1016427c0cd802b022e2136138873a88531a0434485fb1aaa10c4214480b88e2038c06b8001032e1b2c6798cdb19d6340c0478aef078209c466c8c7503be03a48f643b38766035c05c86cd09fe1f5e84f87a98336045c3c2cccf02c232aa39dc001032e182437e87178c161622304c06d230913fe0008ce88767038c06e80d70cb600040cb80b90d9a1b2c1d9909f033600ac08b827121de0b4c11b85e509fe123439d860889ff196c1d9909f05a6037436680d70172066c01580e3046e1794365827121de00b420780f1092a11c4000805f010e124c222844909fe12542498001010e038c36580d70d9a02e41d9819b005609c48778117213e03c4238805f0e2e0234063870f0e26207440787b70f32356c254471781c61b2c06b86cd01720ecc0cd802b04e243bc07884710002021c345909f0d0214846ab8d55197e1b6c28088b90fad0b4e07186cb01ae1b3405c819b005609c408b909f0002065c169848d0e2e1cee0db8cd719a21cd63058cbe8e2f43bc00081970c1210c439a85ed0dfb335c322c16119691826078847100161626668816119590b4e84f868d0d020d2c07186cb01ae1b3405c819b005609c48778117005a103c078849508e2000402f80870926111422484a905a613fe848808d003913f68728c92895333540b08cb285a743bc078805f05a610c404687168863355c2f68d2085a71a0434485fb21de03c402f8429011a0b4a214cd571a4232fc36d831d15d90ece07884710002065c02f8cf305660ecc61190fd1a0612340438cf1018e1b6c38787130e2a207440788010f6e1e643ed864522ad0ece0008cf30566103c0788471032e1b3434486810bf6336c2f683b31a06123467883831b850ece000805f15de0f0466c8c75048644f21c1c00119e6336c2f686810d1217ec15980f1092a11c402f8087092633c436d88cd05a7031c3878713103a203c3db87991ab50986049819b003e31da116c001017203a40788c8b21ca33b2110c161196101d60008491010e123c23880d701721b3403a8ceb1b8a34cc84f819b19a2042418e913a831b427c65f86cd012602e40cd81170317058464e417d87fe05ee86b86fa80eb00040cb842500e9021e0db81bb19aa427c6784075811e103c02f801d818e4364387400b80be023c88188d88003007400080ef01e2002c03a8d65145608b203ad0cf001501c6695871d0d9a1a2434086cb0bf6363c2f68c128017007400080ef01e2002c36680711b4e35646b78d6d0db626f4000801d0d9a01d45db40718172007400080ef01d203c400586650d9a1a2434086cb1aca36546e984a9070a23145958b2d1b9e182c31c8dbf1652123421485fa801701c4245865d000203bc05c86cd003a03c4043800b1ab101c600080f101d203bc00e86cd1aca3654254800b870a258c0388001803a05ec005817d00020e9c87c826122f2091c0c640018cb205ec000800b02fa062c3658471018a007404586cd1aca372c69b8247209a258c12d89b8831718dc1c79101031505f6005801d0d9a1b2c0be83b3239a0e0c169838516562cb431e822085a7002c1d991cd00021c741698d98876719641d9442384ee27da1d9c17d000236546d9800b08e2372c000847b090236fc39d8dce8763479c8f2417d80161b340be91cd07060e8424190291b750e8636682208707002c8e680011ba6373c169c483207109868908d6e82fb002c0888d4d090234b46aa4111a3aa4292043cd651a860b04846400b82f600740be800b02220e9c87c8087031b1b3434486810d9626f44dc86390bf626da0c5c4231aa10446859800b82fa00040bd801d0116017c08981111846265c0638711103e1c9c3a682d307060e846c78261132e044c04586cd0d960e14595886d031a062c90d800b021a067412e827304ee09d48b28d0b07650e861c182d30002044c045805f02fa05ec0888c23132e031c388881f0f521c3c40e8703003a1b3436583a11b2a1c742188d91012e42d4243885f19010e861c182d30002044c045805f02fa05ec0888c23132e031c389880f0f321c4440f87a90e9a1c9c00e80b90d9a1b2c1c28b2b165a21b40c6818b001a002c086819d04ba09cc13b827524360ec41d988c50c720e8420284f50b350ece65a8c931a3e015c1d943b18d9a00741c2886d165a022c0688489090e0e8489a86db015632d402b8d1e87070004089808b00be05f40bd81111846265c063870f103a1d7c1d883831a990ec66a489971a8e0ebc12882d687070e0c0888c23000235446a482d31aae044c045805f02fa05ec4cb80c70e2a20043ed8711103e1ea4393806b003a05e405c86cd076240a464183a110ee16221d8cc2301161b341878333212232fc2cd810f23810e0e0888c23000235446a482d31aae044c045805f02fa05ec4cb80c70e2a20043ed87850e22207c3d487270e1e20743af8223003a05e436686cb0912121c64183a11a9e05242c486db09fe13f45968c170b0e0e0c304867510161b9c41082d7073e1dd4128832685a70004089808b00be05f40bd81111846265c0638711103e1d3439386cb058a0ec437e82d31b291bf6000801d0116)) (q (ReplayFast.packedGroup 6 0x373c290831d0db6140457041839b0a062c000805f19e6337c66d914f090603bc123894d030636ac1e28ce70816477437b80070455060e0008cf30906453c66d86cd0d021a242fd8487091a060c67683831179062e00080b900be123c8ea8dab005a0f148418ce719be33a466d90fd0076102c077824700f21bec40e870f018e11d432c8cec8017002c16b8c2309261b3404980b90336045c84f858900160b5c61184930d9a024c05c819b022e427c00081971846062a16bc00b062e000436686cf0e2e0b5c27f86cd012602e40cd8117213e1624005878b062e0b5c27f831f085211f423f84730742374a214d1930d9a024c05c819b022e182484f84290952023c36c4429a33e330218fc42f063d0b5e00582d71846124c36680930172066c08b909f0e75062e214818b0c161912214c73519ad0e766b08d430c1635ba16bc00b062e00043c5839d213e0b5c04386fd05a61df216bc31700161e2c1ce86cd012602e40cd811700561a0484f868b0ebe13f4005878b062e0e74049909f0d9a02e40cd81170952002c18b878b073a427c3c286cd012602e40cd81090d1a1a041a58609223a0b5c21491930db309cc36c47858d161a0429086890bf6023c6e38cd11b8a456428088b68db3091c02f909a885335848de8cc10db2023c88642d7873a427c304911d00be0b5c214831f1ac202340f2915923fd1d7e36580e310990e7634086890bf6447400086cd0d9e33cc2498ceb19b60e7438bd109010d0e762f6808f0002337c12380ef073a33c436d89cc83070254000805f0d96038c13881df0daa08ac04386f7081e1df203ac91d12360e4c497400b801613fc049909f01721b343d4400b80ea372c03a8183213e1bf418b86090d9a024c05c819b022e1a34340834b00160b0416b85888dfb000405c86cd0d021a2c04384fd8b3613f42cb46098172439490642d7877611ec0478d850d9a024c05c819b022e427c02f80c70e221c4c40f880f0dda1cfc0c682d7095332f40b08c9a85af1b3404980b90336045c084909f00be07940088037193e3254123831d2141002e36680930172066c00f802b2196427c365865301ca09c42f280e70cb2002c0e985968017361400086810d16021c290800b1ac234cc6688dc5048e140418e89508017017c047847b0016354469b92071ac9060e03a800119d6372c1dd847b062e000466f80ef01721b3416b85970306168c67741838d9a02e42cb859d0b3613d4000805f08220ffc0c1902919d90b5e0008cdb048e12a41608cdd03ca11ec04782a501de065c02f86cd010e031c3878713103a203c3af87b70e7e196416a82d7045233b412d8395081e128c2128b2c89530eec00081970d9a1964676840f23c610944c44075862e02e436680d70952427c0cd81170f0a0c5c07180d70d9a02e4254819b0056037403a84bd8bf208da116d1d7132e350a03ac0d70d9a02e418b84a90336045c84f848b00ea08861108cd280eb0c5c6c2848b045a038c36580d70d9a02e4254819b005609c484f81170c1202343468681069601d41d844a980021244043848b045a11c406880b900be337c6758ced19d20a94047840f018e1c3c40e87b721e50c5e00080b90d9a0c5c67291ab01260ece0cd811702c2329218bc65b01721b3436786cb07660c5c61182b704c221b42498495012e110c223915b21a90c5e1d9800101721b3436583170952025c2238ce9005a066a254c3170cb60ecc000819701721b3427f8093213e066c1308117056a1bf438b8d4f085f1b3404980b90336045c84f8001032e182c304431f8d9a024c05c819b022e427c37e43178cb61e2c1d980010172017c36686cb085e166c27a84a9012e110c2238449005e00b41da83c52106339c6798cdb229e00ec2058483080a1e543cb879d103a207c3ef878f0dda1d041ef83dd192e00040cb85af00be43f466e81e5225646240088243063e0c5c25e90b889530ecc36680b9085e166c27a85970cb61e2c340868b0952427c27ec5a30a3912a688e800100be33cc66d8ceb092617b41dd8aef080a33643ce81e104861f7c3a0822a885f1a0432d86890bf61e2c1d980010172017c36686cb010e10bc04b8447005a0ed41e2908319ce33cc678914f0816120c36d8401119a1e644078713018e03a411690b518e910be340865b0d1217ec3c583b30002065c05c868d0d16447421784a9213e09841a58521056a10a404684fd0c1645646e28cd10db6217a27ec6cd012602e40cd8109213e00040438cd7238a350418e910d01d213f2254c6810d1217ec00080b919da33cc66d8cf10926041c36d85ed012a0ad446580e4885f196c88e8001010e1e2c1d981970172017c366868d0d0203c43c38093213e066c130834b022e0ad421484a9011a031c389880f0f3210bc37e850121fd1e1e078911d000233cc66d8ceb0bda002a130c6cd04c1124e00091be8767196c00081970172038c1d9877d010e202c61190ef09261e1c6a6860b10d636ba249c0e301ba196c611886d213e1b3406b80b9033600ac084877d08e241bc1878493205a08b46e78cd31aa21404046910c89271994249486d8002065c05c8ced19e640b4681480b80020ecc3be80e301ae196c05c86cd0d96202c674909f033600ac08b82710e7621ae8168db28efb038c06b8001032e02e436686cb09121df42468ced1b7e) (q (ReplayFast.packedGroup 6 0x166c27a8d850366022c6a18c7b1aa2354c0758473018e1c4c6a6880f07070eec20691b0867708b4179c04900ce03d2116c6cd0d9e0a64235822d070a0c5c1798d651b9e09dc2ac89f6862f1b3c14c86cd18fa32442ac818d13ed0bce366844d13ea2c4c13b85591ad908b636782990d9a350c63d8d551aa215642268a19031b1bbc379407d9b0a06cc04580011892319c6258c4f00c603cc239838503ca031c388881f0e4e1d3412e827304ee09d461b8c450122014c88d80f7187602ac086819d030d01c600086cb00fa034c06f81af00e233946758c4119b6023c03182af031a01bc6798aef078209b4138847f19b231d41398019007e0bcc11080ed04590bce0008c41089a08b68128cec831b0b2c4a3417f809a40c205cc31d021e0abc03186cd070a079454e8aa9045e15fc05c8740820f1b343658aa5153a109454b4071811601f4897865b223a041c6c88d2b0e3a363c81983bb0bda06fc663810f00e2182c6a48cb915de341c01f80110dda207c3cb91270ef501c632d80710ab2070c6cc41078cca1a0403e865b0d1217ec34681071a66371c8ac81bf0696334418e8aa315da0e4c55c410780fa070c3468681020e0d2c03e865b225e022c06f80d30d9606340428aef078209b4138831704e6077c087833b0ab20ec2083c1bf00f902160428d5480fb041c000807d1881041e083800118ae01f603e80950d960ad41798270820f022c0d9865b223a44bc03e86cb012a0ad4138802104da09cc1e08aef02fe041c179822c820f041c24480e482ff196c03e86cb012a0ad4138817f05e703fc179417f8d021a242fd80010d9a31246388c5f204605fc637433b9b9e36ec68d8c91077600fc22680ed014200443788706862f1b3c23586cd223e334c639844d16262f541cc8acc845b00041168c6285e7008400c807a845b00046248c67188a30dc157803f089a03b4110d0f1014102e63ef872102a101f6110865b00de1a0400086890d9617ec05c8c571b2234ac6c7871d00ce03fc2f6860b00fa01c205cc6810cb61a242fd822100de1a3405c834b070a08b46998cd11b8e456418e8aa2845b088432d806f070a1a3434080b9069608b416bc0ff05a7019c041429f91d20e54478422d80021b2c6248c3f199631c20c6c3850d1a1a041a583b10ab206346ec42218cb61a3434080b9069635246908cbf063a355c34486811a9a17ec21886d715d9065e3468681069600043668c49187e315c8118582817302e432d806f031601a4062c0c5208101f659a818100fa2442037d14d00dd0636305906a8317000434486810d96312462b8c6318e20e1430585fb1526317a0c1cd8902ad031689f879a8187156400086cd07fa315a05cc001189603fc0348082810b355c34486811a9a17ec21883c28017013c0424001800243e40054001801602e436686cb031a025c000819b005a111c05bc0e3217900060058001017202dc8768cdc816f060c0008cdf19b6091c0c68ce90316031405b80c30016065c02f86890d020b5c1d385fb229e437c494912b21b61bdc85a840f19d9063600580b90d9a1b2c1108093033600ac89182210172060c0058001032e0b5c1d3839d21ca436c05e818d0c1609dc6434221801602e4876800b017245d4249418b8016088487c818a84430a7c005418b8442025c05c86cd0d96062c0cd802d088e038c116418b8442060c005800100be1a243408cdb19d2337c12382a303160e9c2fd84830bda2534420863e8443002c11082d321c6002c05c82c3075a0cbc179816714750bce00580b905860eb419d832f0002469c0b68cc485a7002c11080b905860eb419d832f0002338c0b38cb68443002c110829f853e1d24304429f81de002c00082f28443002c110829f2179088600580b90d9a1b2c1108093033600ac89182d30306002c000819700be01b416b83a7073a120c23f91790c7618f46a6824712d6096c8a342d79456002a169c00b045a0afc169808d011e353a169c001032e060c0058221045a0afc163839d074e063430592191a6508b685e800a8443060c005838f0002337c6758cdb044211fc239910119d90886123800119d6023c00580b900be031c31f87130926337440782c70e7e45441d64183a19e002e000800b23563394366809301720eca01dc4911b95002e18b80010172017c36686cb0016025c01d806b184608b40be8183016e0314043848d0b36165c6d584430dfa13d41da83c50892427c2878ce91b4616941ff8ced0f2a147c18f41838d961b3404b800101721b3c1108ce9033600b40c1844684431b2c36680970172017c16b82d3033618240168117088e1114238848708920884063808d0112439463d42218e1e20743db8221063f103c25142d3800202e402f86cd19be32dc87e8cf301de120c0638713101e1e641698dab076a0f14673840b07fe13d4280859b19e10b5e00080b900be427c66f90fd19e603bc24180c70e26203c3cc82d31b5600b41da83c519ce102c8e842d38d9e060e243866682fb123c6e5403b8d9a002c18b80010172017c0c180b7018a021c246859b1b561bf427a83b5078a427c2878ce719be33a466d8da30076091c0be807883071b340058097000202e40c187d719d1060e18b800b1b0a062c36586cd012e02e434686810d16060c84f819b069600b422382d3090e12346698d371ba6) (ReplayFast.packedGroup 6 0x244056901b0155066e034888c832f18d414b418384be1d443ef870b22a60272063c069037e060a062c7b7094902162d381d88107070c2d181d680ff1b1c2a8407b8f121eba038d0cf006501be47c86e1121d00ee04480eb04f600fc04e4033807600cc04980010d9a06f40cd801f002e1e6c6318c57011e06f486581a5033a439484f80010d9a313c61f9183186e30ec1528061036e00f4037809d0e0a207c388838f018e319c23e902918dd01be000827304ee464c625403b80760adc611806b0066427c04980010d9a06f487281030106432c0cd8261034a00ac00b8471046e0b742fc866504e601fc8548c5f18c630fc6338c371876019404781b701da00f42268220807700cc04986cd037a066c015803b00931b2c64b403b8d9a00cc04981bd0336005c00f8103213e1a34340834b000200ec03d8c5680771b3404981bd0336005c00f90e502f21aac84f810300f60ec400086cf1892318c61f8c4b063a1094305803b18e21974235403b810a2ab2019c071184600ec675806f058a33a4032847b032e337c0008c4119ca01ac34686810066338c06283af196e0d1418982351292079c1258cd88067000462080fd1846337415590fd00d61bbc03d8cd9002e00cc024804f04ea044463a8ce7196e03ac22781b70441065e01d80711846196c037403b807601c40418d590002315c07e8c231a92364403586cf0dde01ec68382970096012489f804f04ea329464081df1b15020e000822d18ad00ee01d80fd010601c2088c06b037e0ccc0ab403b84ba0e140cb80711846000436686cf189e044401d896315f20b344fb8297062f079c131403b800200ec811411180021b343678c7122120442131c2c500d612f212ec19700e201ac6118001189603f46a78d430d9e1bbc03d82970096012489f804f193a31ec3798d4b03bf11b40cf844f11c1065e038865b032e077c116c103010701ac04141df8002318c67d8c70832f040c0388c2300d6000462590ad00e200046118c4b0316040c15b86cf240506360df80e4831701ac88c4107981e1b845bb40f583ce086a03ed0e904c501c603e807119ca336c66f800118821b3c377818b19b2337414b823f04ea01d203ec0710d9a1b3c03e8d91020e442407a41079a56356436680f50386124458b85970b46365c36684910b3613d42cb859d01e611cc0318d8f0776103443a40f59a5636642ac8d590002315c3778d07047e062c6ac8d070d9a1b3c6a4829704ea2492061c2c10ca50216083839315a101f6038807d222601f40388001010a318c6e38dc50db6062c0008c630dde0632042c07d00e200040cb80f5010a030c637818b81fa019c04a86cb0dde062c03d40c388fe36140d986cd0d1a1a042ac86db0762230c1a581bf018a022c00080c301ee07540ed819d0356167461d8587021a1f840c487890e59030e36688c10186460c06780c703b61c542ce88010fb6161a088c0011896408c4628c6e81eb044407a41979b0a06cc04580010d1a1a046388d6f1a82376403380fd00c647342ac83b10dde0c3c1a58d1f037e41040f0823f03b60674114859d0e821f7c39587dd031216140849168831b344c6b086cf1a9e0a5c1c291a08223025400086cb189e03f4377811103170064024911104dd0446000902f189d0216088807d00e202140c583ad0675044603880f500fa0c5c04240f58002313c6a183a10675030e04a86cf0d9642fc13640b98912199a03ec0c30d9e01c4365807d012a0b04136827103d20a7407b81df00423614346868101c206fc329834b0bca02e485681c3037e0004624902318de45dc61f806323ce08ac087831d0f05030e36780710d9601f404a82c104da09c40f4829d01ee008400c8d850366022c08880e5091644bc06180f505821b2c04a827103d209b41398001189243ec8bb909a8187000407a8c4e8173008400c800100fe313a03ec1b30d1a1a04365807d01be038432985e5018634cc6a781bf03860d2c66880b91b89030e03e80cd01b206fc0e180c3031a42b40cb418d819a036400090ad1895030e03880c3062e065c1d0822c81871b3c14c868d0d020d2c00086cd1896350c6908d55197e156418e818d13d501f60388d850366022c000807d18c634cc6a7806303ca0e141798d4f1ac21b343678299190e09dc07589f704ba27fc3a6881f0e22031c2c08dc5205236fc23589f5092e27ca03ec0710d9a01f4814839d07420c5c17980c2875b012481240c38d9a40a400080c318dd0c5e1c280711b0a06cc04586cd0d9e1b2c14c83ad062e09dc07589f7109627ec2ac84271a7e031c0f291ba875b00043669023084630da1d0c385020a1b3481480010d9e313c6b680670ab21bbc14b8cff13ee09e48568c7c873b1b348148d85036600046258d431a423554031847d0ab20bcc0008c4b0d9a40a46aa8105011631ec07580c70e2a20043ed839d03ae16742d385851aa613dc6a6439da27e40da1c1c715018d01f6038807d070634841c282f31a4a348469b86cf053211ac63c844d04ee27d21c1c07100fa0cec1798382871f11cc8b9438389221b342cd84f50b2e168c0318d850d9e1b2c14c846b071e0e141c18d65191609dc4fd89f7084a27d21c1c0630366022c239839d18fa323c07980c70e26203c1c18c84873b0e1407e8067089a27d413b8279217633fa1c7c4910d9a)))) (q (q (ReplayFast.packedGroup 6 0x33da638c2af037644da102c24303c20812637c1c7032531ae08190e698cf040c0e180e498c707a41344c5f805a30ec80c814098b701a428c479d8a8a130c3ce4c578b5e1752629c05b0fa5313e01a844d013d312e2ac842a9893015c0a24c458e060272620c62f015d30fe02d80309877170c35d8694986f160c31886330165304e15081e304ea097a5fcc1c5023a057a595c6b706ee147a148c291165303e40574b1f844e0d5c7bf4b199f120c4c7884b178b5a174258ac6c90fc92c4e3f385d0961b16b485c4b09899615a20a3c1170325050e0a3801702852bbe26284ea95a3152c5494acd8e661ff21fcc6cd0da50fbe1f7801b07f12aa607d80ae953b1c5417a4a978d22160a549c4c509d928ee3e187e70b9e19bc26c4a29898a13c250cc211061527ee32c856e93ef1af429049f58d7a0d124f9c4c309d927ae17283088eab1b643aa49b987ce160a4dbc5bb0add265e21e85668f8b1f643e284da931319143dc494d827213c24a3c5bf0b7a00c2494c2d9236d24960e981d101c9246e09d830a8f6b1ed4389828092230b841c6490f83d209aa486c08f011a23c62d78610919b1b2c369488b91161b84466479d827613b2003c0630f3a44cc8589137000e08aa474c09123d1238600b821691b3015405648cb8aea45b467b48c58606015c10e48c3a2aa1e5a3a0c0f101d203bc761417b880205ec03c471f80c214043a0871f02a1230634e8699043922fe2e0856e917b22f47df84171f6d22f620584111f7522ee08e819a917318d423648b781fe002a446c5e107e521de265858b0acd21d608b81bd034a064a437c21904360b9c183486d81da010422880a08f0f09d43c3486b820644a21c7c5c9071d217e42f84770902401242fd01308ea401a426c5550b35212e34d86d2908302440d6482385ba208631786d280fb0234155807d0e32003c3cf83fe903f023415590c280fb0234155838500f920760e09128902b0ae4833480f89761572406c2e50609202e130827c901316940ed4807805604fa402c7010cea129a401c6610da520060e681568fff189c2c247f98c461b4a3dfc6230f7d0636034818c8feb037c0ea47f181c612d2331c6630da51fae2d39042830f0e140d981868fd307040ea47e38c5e0a6a3e4c1cf0f911f860a0814702320c123efc5c10b091f761db83fe8c93192407247db8c5a1b4a3ebc11502bd1d0e3a186ab8d5619023e9c78507e91f4619f83370d291f26163903c8f7f16ec2c247b38c4616123d8c2e107111ebe228809e8f531b1c1bf47a7805e08723d2c2fd04391e8e32f86d28f370c3c1bd4799805e0fca3cad04904351e4634b86d28c871974321418381de0a840468277006a060a3c6d12500f1031639080c48f1303ec23180ae8eb306b40ea46ff8eb21bfa3c3c2a103c6457412f478587920f1c34a429380a60a4c23280ae8f0706d4390477d8c5a02ba3bdc4650da51dc6025902e8ebf041425a475d8bbe1b4a3acc76305a9077e02881de8ea31af41a1434985261b4a1a0c3410d0e0d22110c08904411b5603186d48b2b018c2ca431f81e60c7a37bc0650ded1d36078909681470abc051474b80ca46223a0c47d224d1cfe04491de8e770004811473980ae43da39bc6cd208d01e602f8078830f022c0c3422980c608a2050c0890141097e046825e8313022c0c4440180ca100204ec089013910b6047842c87ff01941ff440580ca1012201c065080508be031822e8457018c115415180c20542215c08f0855027e044809e8e6b20543e84733902a1fa2393c8210f611c9640787388e43207484c461f903a187a38bc81d0f4d1c563c687708e271e343ae47118f1a1d2a387c78d0e491c2e3f187d28e0b1f8c3e446fd8fc61eca37dc7e30f491bd63f187328de7201c3ff46f1900e1fd2376c8070f451ba640387ea8c77208c31d46d990461fe2364c8230fe11aae3c488048ceb1e243df465d8fbe200a310c81f0c41191640f87908c7f207c39b463d901a19d231dc8090ce9004637a80108c431bb4008461f8dd2004230ec06b20dd186e35a907c8c13025482d45e3812a415a21fc097087d02ce04880b2815f024405743098d3a0c22185c69d061508d603582348883025c2204445812e11122c4c6cb0c3908e60358238846f01ac11b423b80d608ea138c09504e109a604a826884d70254135426d812a09b22c3c095203d09be04a826e89db1a6c27645698d9a15a22c2c6cb0c3d15ae366856a8adb1b342b645678d9a159a0abc06902ad0576034815c82bf01a40af40ad812202b2055c091015502c604880b082b701a40ad415980d205622c1c6990bc513ce34d84f289df1a6c27744eb8d3613aa278c69b09e1160636586208adf1b2c30d43078d3a0c1a186c69d06190c1634e83048a3f1a5c3644195812606520c9c09303250666049819889ff1b342b744fd884201c2024c095009112f623a91f0810f06cc04344a98202445a027c04f206d125e035901689270004638448b800231ba23fc00118d5111e0008c668887000463144318002317a217c00118b510a60008c52884f000462744238002312a1fec00118910f0e0008c448783000461f43b3800230ea1d7c001186d0eb60008c408743000462b41df8356077a1cec06921810e3e2e380308677189c36942618eda09764038758845b18c436941df81ee) (q (ReplayFast.packedGroup 6 0x2ec2d48d3a817713dc05d8411107513de05d800100d613dc45acd2f0f4513de05d800100d213dc66687a289ef2a4c05d800109ee22f46ae8d6089ef02ec12383210ae2316c27b80011b6a1e8a41dc0010816371c3d144f789f220ea05dc3210ae2316c03380bb1ca2395c27b84091c9e227403580671c5a39440118013095e19641f988b51cb537b60338c691b5f11fc36940bb864236bc54980ba9bd7019c21886d29bb3037406d80231b5642f401940bb8ae2037406c806900ce008c00f86591b761e8c6d59083220e00cc05d84269b5f0c842b88c5b00d2019c6fa8deb1bf214042048df3113a019c0358ded1bea008c00984af0cb20fcc6fe88b58bfa22d2549ca930cca36bc6ec8ef708323bd26ecc411081e3bea6d7c0671b5e37d26ebc501107522d62f688b49ba7103c7f04dbd88323f62549cdbb152536ce6da84171b3936b66d884151b392a4e6d9880286432a4c6de83211b59373e10182fb1b8b32fc2eb4dad881610446e38dad1b89371e6cd8da49b8b1044205840f000237246b090009b7b0c8454980691b7a371420c81691e61371600090091b6a10546b08ffa9b7b2a4c1908d3b0b4a36f26e1c2cb048e34fa6dec001201e36e420c87a320152a4e1908067152636f46e18dc51cea39cc2098e6500ce31746b04dc580ce2a4c6de8dc518d239fc2038d611cd537160338a931b7a10342048e6900ce31946b04dc386422a4c6de8dc31b361e8a6e1c7a300ce31a462e840918b1347e11f8d1e9b7b037406c80690d161a04366851d0b35366e01180130d361a641fa4a9380ce39dc742840d1b363a02190cd3b15260c842d080671b37122c63687a2995b09dc110483d89d2366a190ca930642019c0118013195a36f42458e81080e20f47364dbd8b4634ea6cdcdbd1b3536fe9028422859f11d40338dbf1c760aa432a8d5b0cc239bc73382cf1c8936fe06d80210c5e188c1354dbd89d2352a6ddc01f00261a7434d81449b67037403380231b5613f627e8442995b019c5498d3b0b4639da549cd3b195a2a4a6d6c0010f4532b62058415000232b42d08db90f4532b62d1900a95270c845498d3a907b13a441e4a938002008c0098a9309d20fd41f8822d8d3208b2549ca93081e168c7fe4a938b4e168c801483d87ea0fc43188d9a877b1a6c6564321877a0c840338df51b5a20f21dec32100ce37d41de8ef508323be42d18ef6877b019c1908ca91b650c86190840b1b5a0ef45498d9100ce36ce1d987a29527102c6c8840f15263bca41ec07710792a4e03383b30046004c0108a931db6178410d901b07e52a4e0358ee1048620f21dec3210822103c1de43bf9526166a1dec3bd1dfe169c77e43bd8b4a168c77d432180ce37ec69d80671b65003689b9133080a00341df83bd221a0c84360863b102136ce2d185a51b5f37e42068df69b5b167469d4da38cbe368a6d3c7a31ca9368e6cd869b0f45366e00f8013191605126ccc5650b2d365e2f088c49b2b1da417d4d918046004c34d869907ea329a6c7cfd91b13102c7e84d8582c23c726bdc699195935be369862d07e535b631a80a908dd356e06e80231ab535a61dd842a9acb08048ca4d618da6357e01180130c5a17741f94d5b8c5a188c22048319aaa39420bdc36f1061000e007800302f535662d685ce9aaf10547944d55881e10547e64d5380d2019c72781631c11353e6a78d51881e10547784d4f80ce35366fa84071be5230e461809e9a97008c00985dd07e9352631986d29a8f04b42704d439006391a6a0c4fb1e0534fe03580671c662a767a5824d1ef522ce11f82431c95227e54e8b16913b227c459853f1139227e295852f113d34ee06c80cb03b534de35b851e9a6705b40b08f1e9a630a0c16e4d2d992e4692695c24704863d52692c63304222a5c1824d21848e3eba68fc2a30da91bde37b822a9a370edc20483fe9a2f0784158822a9a2713ac0a2478d89421e343dd42d181c20b42687c0d1019e194a685c3c5087d1d4e15380eb226d1d0e83d823482a306c408781508d5701840dc91ac8cbb1334320c3cd0d290b3e03285ed011e182c0f282cf0e8608aa167c2cf04be1aac3a942cf859e19743204d0786de0d944a14d03891e18541e684408db31b643b34cff82b20d2a40dc71510361b0267dc4c319e31af434a42f987ae13843e387cb0dd21c542ea867105f133be1eb8c9b8b5e173a335c66b0cda326a676c3d50b9d339637e87ec99c71af428b4cdf85d204d4185460d8b5e1f9436c860c99b318d4054829899af015405947df812e02543ef4cd58b5e174454eca9d0fdd334e04880950c66084414d4cd18256327a667c69b0fb5332e0ff85d6998f1524641463d8c7a331638284d8996318b46584cc18ba232fe374876c997b0b7c82f4cb985be0bda65bc54513e5197632e91ac996b09e413a8ec099673a9413b8f569963025c04884af08d532b631586d2995716bc12d860e994b14dc83646b18a8e27ca192c6b10649327e25c852909b5327601280150281326e26d8c9985ee325e38a87ca9183230414d4c958dd2173a649c1ff162d32462d785d0991f02043ba4c8b8d3a1b4a642c0970126132c2b64c838d6a147a640c2bd03de08da63ec2b718ed265602a80ae83ef268c4ca83d5130907d60fa81f70d2931e604682a1235931de0f3823698eb168c2cc4c739612) (ReplayFast.packedGroup 6 0x1fc0eb828b0ec6113c2a88125032a3764369800d0d7a1ea2006c07f0ec60e0c0338661059e0a8c3bd8d8f011203ac32a807f0ec60e0c0dc80bb0216120409281d7051615440ca84f5221a0c6c2d18c5b00ce1b1c291806b00ba0efc2fd85ed001a23223bdc0cb00263102227cdd90fb506563638dd900ce153c34d84f1098a169c2d18195080e39b428087db1162101c06e80cb00ce008c00988ab087e399c22685591b1e38440d380ac832b168c06e80d900ce008c00f8e811cd2140445887db115610fc73d8559089e38546c781a7032915463638551024a1b1c6dd85528ec73764549472b89761362392c1e11a3d08ae858822a8cf3085c2c146578cf246e463c43bf9d06101c737438380d6019c6c88e30851702ec0b080bb02ca019c634847f00fe0a2c73584070f4639fa190c6850d260d2a145cd5f1bd9075e05d8067085201fc03481d71c0a330c20787a31a65075e05d816103ae019c62880bb085201fc6a984071b4d075e03380bb02c2314441d418788521b4a03fc0bb00d201fc6c28187017601fc0b0806902de3cca0c3c3211b3602ec03f828b006e019c21880690f461b1c1df81d702c201cc7988f171e121df479283831d1e1dec0c381a7021a3c021c1c06900d60584787803701960174044827b070606740948083040a3cd4392847718e10e0e13d81e10546195c383872522be081411482ef0f35061e034806b1e1e0a8c03384311b361e8c79880cb00ba004c3bd81a7030e3c043958729011606cc3b1838308e60b54797827308ba02ba3bdc0cb00261dec056418780d2019c21880db004206740d38f01030e3c54134828d0da51df6034806b1e1e019c21883bf1e1207841518d9b01b2032c011801321260754187819d04521cf48aa86571d1e1b4c2ee846507e5195e13d809c877f366c01180130bc235ba190c07f01760c840b080691aae3cc2190c3210cbe37aa190c69b0fd636ca145c28b1b3619946d6428b80ce10c440141d79b8634fc051c2431eb101fe05d807f1a76019c0348e0b0216075c73a8c5d0862169c2d18e731cee028c4128d4300ce01a470581b908ee01ac71980db01b20a8c079910d061e0c741d58e5e8147019c0eb8e750b4e01a470585a31cee06e4739847702160a2c0358e3318ba10c42a283211c26022c1df88031c8e03cc051910d22f6397a1dfc06700d638cc15182b11c8e196c73c432180ce39cc0ce806b1c663174218805d034e379c3698089007a03b46a58e650f5e19843818e4705461c82145c0d9051508be35e834a83af019c03481651c1501fe05d806700d2382c27a81d71ce601fc73a84f9082639dc1178e648517032c0ea422f80ce3174218812501ba036436983bf1a9501fe03381d71ce601fc0348e0b1ca23174218814f029a168c73b86c70da618bc23b806b00ce38cc145822f05460ac472386571cf108be190806b00ce38cc06d805d004244dc8af822f04d238f2190c0db00ce0084046808f1c7a39c4309826a8517032c033801301da1df46f3422f83ca0aa411785e50c5618120ebc07f00ce01a470585a50b4e39dc27c8e7480ff019c03f8e5083071a3c278407f89ea019c44e807f1ce902ee19080bb107a060c14581d70cbe333445e8deb19521b1c6d185530aa236ee26184f0999b075c0c18067085231443d141d7830620f403381d71ca2393c2038e5483af0c842b88069030620f466680bb01b20a2c06581d70d8e410c2a884e50276148435e837c9b23101c71a4d8f9bd2101c6f242cf9c8a101c724428b830620f405d832100d2019c02e859d051622f416784311cca382c6fa85a70da606e473981df08ee379c04480ed08a2198472382a301890b3e45e806900ce32a46c78e090372169c36982cf1cd1363e2d383b7080e32a424088bd00ce01746668d610372140436981df1bd219847248d8f0f3e10142f686551d05363e04482a301d61c626b0c06900ce38246a7c4071c1933360338d4f1bed32a62b880dd01b201a40338023003e1a2c34086cd078236ac84185210a021cec45848bd80ce007c009869d0d36051461c48b580d2019c1e08c3d1c12101c3d18e0c8517060c41e806b00ce38cc71884071c6a019c0358c4707fa1e8a0c1c06b000222f46668415030622d47cd4183917a060c000828b19521b4a145c0011b761b4a0c1cccd082a22f40108d611b1e060c0f281e10cbe3ea41458f6a9b1f197c77a4d61999a105441e865f1b1d060e6668415117a198432f81831f79356e13d80a08307036c06c80cb0026008432f86230c5a18bc32a8d5b04d602bc802900d1f52060c7674ccd917a000441e8d9d199a1b4a145c28b0e7133360358f9701b60364065801300421984311862d0c5e19546ad8fb704d602bc7ff8ff71f4e3b2c0f281838c16060a45ec83d0816103c6668dbb000201a445e87a31e5522f603b88bd1bae0c8245ec40f081620f445e8ccd800236443d18ef2917b00046d18d3b0642103c205883d00d23cac0dc806b1f323f446dd84810176017400f80130a8a05040a283031ece090c00086d3034a06ac3308f451d9a1d047dc808b04f60a8c84d483d917a02ec190857100d2333427486c70a9e20f434586810a4120f605d883d199b019c1d98a9298b701a434786830a412a4e6cd8d60917b366c033883b8852358227bceeb081e3bb205dc3210ae2))) (q (ReplayFast.packedGroup 6 0x16c02b84f08cf318ac33c4253913a094a79ac62d0f21268e0fe89a29e6712e4797c3d719de331666287ec9e2f12e45fd4f158406080448e4b838dc61b945c14ef99df22f72784d03514793c0e11a85fa9e030d4417a4eff978e1b7c5dc4efd98561b845c84ef1890e3bc277dc05b07e928ee1ed8a3a9d1f0f6c74787c709b13be63728b569de312bc2ba4ee197e61b845af4c99993213825a2c6e116893b6e0968dd79bae1fb2766c201125d3b0e1ed85ce9d831db43748b169d5f0b7c17a4eab8d760d1a754c1030fea0b72753c5af19813a961b189d290bb326442e4ea18f961c3c0bb4e9f895e16a20bac7cb0e1e05d26f5cdeb14c938562d78e149d3b115467285d49d1f1ba464d4e7b88aa339464d4e718c6e199a733c053016538f635f8a929c770b7c1aa82f48c830f2c3204a31947a1b7c51849278402249a70ac6e90ba1384e36e90348cf300bc00d86789bf7038c0688dfa9c2329743708a869bfb026c22a4dfb85ba333233cc3cd078a19e26fac3f10b0537ce02980ac9b87370c674c6e519d137b610089809bd718e452f4dd78e0a13826e3c35112fd370e48a86e111fd2f765aa86e117b933362438ccc9b77080458b4db3890e11026d6c3db20a5369e1638666905b1b9c36f88988a3320b428c4da38d7217ea4a6c3e91299366e08b813e96ff366437086dd16fd36665c086e5183136464c586e712d92a4e6c786e11525363e5b386e517ed35868b186e12301356e6ad8d5f8dc61b9436e8b8a9ab7356c37086e71841356e5cf86df1711355e6ab88bd8dca22f26abca910dc2298a6a9c02b005a09c40718cf69a0f037c0708d069a9700b400d81449a87006c10e4d3f824a0bda699c4cd006134ae1c08d009a3f1c143f64d1b891e0b046834d13807a0882683c271005e33da67dc8130ed21f0c17b867309b533ce076822099d7133c34a4ce98dba240266ec4cf02a627da00ec0f30039336e1b18367139d333624786669993008406d8270996b037c0ed4cb399661b843738c1a99672e4c36f8b8299531b843728b3a95072c1436f8afa931323044c486e11505327e64f86e10dce2fb264fcb5d0dbe2d9a63cc6e117c52cc61c98b3098eb2dd436f8b6a98e3262454186e114b531ae1eb905498b70fac620c2130b052a76366879095271b745b249b78dba2e4a4c4c6e70dbe29924c1c1ef057a09c2486c1e9043923260de81929183298c45ec6dd14c91e36078878c911b016c446481f8366207a457c6d11181077e36781de915b32d4659475381121d4a42ac06318e11c7e0dc871e863f11e418f4853807e356a41fc2491a5520ae1b98d06903b1a6c67d4205807208123d7c0ed0f5d1ff615c8c6a8e97070c63a432b81ee2072156c2ad0e9507c60f8832a8c8b11cc3224551839215423aac1bf02b11cfe074873e8e6f000439b46178116023c6758ce9011a33746118cdb23aa33cc344868110a506663668199005a1b2c86480e119ee071c01946098c4a26da0ebc5f703ad161e30b860881830af42c340bf8c26117c146883f016a02ba001c62310aa000c044808f0c5e18ac3fe80bf04323aa205fc62b0c5e20aa001c7fd0c5e21543aa844901120234315800301a220fc220802f00360302001c00310aa022404687fd0c5e18ac10c80be8183087c05fc82b1d3d000e3fe862f0eaa112436886cf016a1e8c00140b58032006c13580e30881000e81787fd0c5e1d542248003005e1104071826c80071ff431785e30c56215405a80c1017e0224135821f05820ad44158eab1d4e3abc6ee8e9d1d42103c2f68247000521563fe885501ee18bc3aa862b089202bc02980b11056022c04781a71e7521563fe8755089222b40688441005e006c317883f0ffa1d5422480b30c56087c42a48ad8eaa112431780b1015e006400d80530882038c135885581160234315882b034e3ce2415c82b040207f442a483f819e0344135802f088120ae41f82031055218607b80ae90a717b42fd888a8eab18ac3aa862d11591d56316862f011202344298623040622bc1408755121921760968c9e9093152c28f482d99c62a223fec62f109218ac42e862310c224343fe87330b5e17440ff882c916b0adc11d48b183fe22ae12a8b17113b1f9c3a3483d8056005c10e432b865608e241dc1e704711bde077800380061bda412c4911047073c2cb480387b6315a3f5c6ad0d461aa461847a987b60f5c4c1422983c20abc114479b8bc21e5e0f4821a8efb13142b4477b8392051a3b1c0ed08f2088232ec5c5006119161dc844b0855178e0f785e281472a7412380a28aa312346cc444f8c4e171c21d856e877f040c411438380360f1432e82e51a250a2e08a832d02ad075e341867b0d121a3c83d82b7046d01fe2098451008203b423a83b700fe346c3cb91330c8a1eec1ee8537094101fe2098451008203b4294852b07ba2624250400d801a01fc0eb828b08160e0c034806707821e8a1c1c0691b363322145c06900ce00341e0807f187a1b4c6af88b483af003403f81d71abe01fc00681d700d2019c6cd83c10da5075e0348d610816103c79541958b4e1a6c05dc6970aa5003605d81610ec60a2c05d81d70aa2169c05d812500fe075c14587630aa2065403485a3001a0c6e33e86770a410036033807f0ec60a2c05d81d70aa2168c0068e6d00bb101c740400d8176) (q (ReplayFast.packedGroup 6 0x3e22156c0c305e618ac34c82ad1ab645b436986cb0d121a342c19047041a2aa413784230356111c21786cb0766127c23f841309ae2c1c5d4825b1429127e223842f0b3a074c2d1854f015e12f427a844908620edc20383ff2056127a8b6ca6322d9432606690c8a2db0bcc315869922d31b4c1c08428955312bc554514b858608da883d0250a2d430e1638652831f063c0df8122932b265451e4af196760e445784fb985ca33c278bc37106b62572546ce491f72102c7de42ad818617f4179862b0d3209cc0548a8d0da61b2c34486cd0b061114144828f2286110c0198423084e124c1d290f90542182c18783fd08620794156914b04bd2f968618f1717c92a3605480c30bfa0bcc31586990b7a160c1088289051e441c36986cd08460e0421483671dde450c22184930c161b745464eef999a15d2061c5fd018514de29b8eeea2cb40848a69164a2731aec89f8694954f2a9c89c516582620c1a8b1c39315293cae532919516092e76582825b1739336e4ae896b072226024afc95f23e6252241fcf2b1c3a20fc7a44a8d99b62a328aecfb51ec609d47d2515b83fa46528acc34722af048434a49959866096c59d45098a12143482440c385e6030c02a899501f202bc22e84fd045945462c2864b04d145160988030932b030c3158699228a0f1422e899501a236ac369514f86fe0c128a6c2e705d200c289dc3e5227544fe175913ea23b01ac06d911ca28b030c3c4862b228a199a3c4c0550f11451e288850b0d2945163158699228720ac36948cd8c561a644664a6386ce1b74531512d8dc22842795cf2b2259030e2f080c2a27f0bb4018513d891212d24afc3950732257a82dc00d107129861628236905741fc01940c3815218ac34c910701860f141fc84448187441c02a80c305e60244315869920b60f943698dd9092644ec1c0842914c60db44158a60a27704ec6f5513996060e6455e505ba20e015405482f30c561a641f8802f20b60a5c13886d3057e00ca82dc4fd0da515e62bc8bfa97d70c3418582e506fd2ee65dc905b17d544d60e583a89bd7337c18582e700612aee55d8639157129866f58a609e57093411f8e2c9d4b04ec18640c38c56441c061865b052d030e31586990186038424790ed176300cc369454197623caa29ac4bf0afe41da299c5330a6a1502117c8250b2e16440e6822e97ef02a4235436797ee0d9c7528a9097ef2e7c1b68a6486cf0d9c81c4a9b87260e5454d4533978e2fdc2998c208a6b14e429a8bba8a6f14dc793513186ca251229bc1611cc514ae29b852aa25b3ddc41f8e4294c7298c415836912fd256e896835906de256a896cabd06ba25fa895caf507322aba553c39507262a9a894c15513ed449e819893106b224ca890c6b72241448e08c811b0d2944861768342a23f070c2cc511d80d2036488cc3a90681444e2c781550a41442e3508c04a21328fc1cc8a4897db0db45f651078d32441631488cca20714ec5db50ffa20614ec87f510397c614bc5d65101a20614ec880510396b214bc59e4f2b9e562d925d8c53d176144062948b3ea1ff14a45d94bb18a622d625d5cbab0a7614a45d84f2b8a522dca465c46b119610cc8224be18a7a150c50a4bab97c214bc5d54f299b8a0bd2704cf2b1c12103c79448018a3a200428b50fd8b5e33b2428c00d10a1184612c8610a1ef131c02d83f28c23108430850f5840608044964bd1884a2f4282cc57f20b126a625c89a8a1e7053c79050e985720eaa872c8130d81416625f9058a1c70f6c5ee50df8402248286cc6e1142d0be609682f896b72d6c3708be6a1af28443708a3ca1ab2f1c3708b4aa0fb41f439550cb9b3e1ee2864c0d10b353a3e25c8e8ea18712ec25f8be0a183003443c509fa13e0bd232ec6b90d2a170e2e1865ca17f3fdc01850bb87c213c285cc05b07e642ce017821a9d4b3a945cf4a639056298a858c62d08dd42b626685c31e9542962668c3aa1471c5c38146578542195a64bcc9709bd38561018e14a143347c401509f997e315a83ecd1f18ad33161ed84b9198a200a766c07720fa332a70acecd13c132966528e150f8d2f3e1eb8bcea0670d94819509d8b5e183a84cc7130fdd19ce33991f8a12f080c66a5095844e22c2849c2270be1424626f8d1f193542362128452a117080c757507d8fda1bec20f506f9a3e175a835c0510289417e0968c988a5714fc2958ba2975f14ec2948baea0b714fc5d5505781c212d282ac12102b541362468574a097121c2ba5047826e08541854f0185be07f4780485d825a2172812c48d08811e3e0f490248c3f187c3c783de90c321840d65043803200bc1f84bed86c224c41b88a3e977314dc29d8bb88a8315045f64dc786da0d946e350418d3e1a943508aeca07b05641a0503994ca0dc44a250358192034c0ed459381a2164a420c093108140ce1a98369129140c635286a31561371e6e38abca05b06b407b81daa04b0ad4135502386f2147a69fc3c5088119ce25b86731a7e13c280fc62b0f21405e261854709d5404e0bc8560a00f0f142225003a006402c2058e8099b7336c5cd49278406249a802cc0d0dbe30627ffc02d003604fa7fbc6bb0b8a1a525ffc57f0aee2ffa7ddc68f0d0a08c42fd4f4581c23d127d3c3c51ef701641f94f5796ae026c5094f4b8d721a527a2c0d103a93cee66082fa9e73) (ReplayFast.packedGroup 6 0xf9c27542bb89220aea8edc4cb05590c8e11382e3064547665068b9504b62bfa8ebcbeb0701474e02f91d2a3ab1b3c14b9186a3a701840328e0aa3a3079c46251cf95520f1401951cd996e15148e5c05909d5418e82984b920c50e261cc82e30711369e2e08da6a39312bc23351c78c8e22fa55ccb9915fe0e6455c51c5858608d28e1c0e900f13d46160827096370e1458d4a858d5e089c7a84a45820a16a24a1c9c71286080c49649ed83fa07fc54249d593aa29140fe89ec93ab08040ff89d4a383091c78851bf80520fca8dec1f504d146ee2468d0aa36f1b744d951b387e600b409f51b183320eb28d7c2af0e41409e090815e9a7f121c69f4f91802e3e421c5c2e30715064e0e481929f2300b41f9431386263e0c18e8fc486270c541898f908dab18a43c842bd839a409a0e2c1ef057a08d2007c11d03890026004800f0da946b60eb8c7d0b0540961e29024a25b189489651ab8c5e0a5a8d3c11502b54686162823a8dff03bc37f8078a33f11cc251421f80b6087a8cec12b09c1464609d90749d433a84270518d8e1e1f2a8c5c48d087d1b6634e86d8a31340642755181899e147275ac5af0dd21bcc75a85d0a2f7411428b516580b63d4a37bc2a30ded44ee07984a2847b017c11e4765a0f608e216ac0f305aa128c33a876487ff11ec1dd83fea25b16ec2c45111863a3f227e5cfcb0bda3f12876c6190881157e0c0855e8c770b8431d509d9c5a17b47285051962a17ca7a8c2e307220c8a75ad09d03f2096414b44e58d361a54272830a83bf1b440ef485f8ae2217a6d3c6231ea122e605488b898b718d462d4d1b8c32346a4dcc6311371214e075885299e704543aa4c5f805e317a1c1c3cb070501f60d9807c9037206c8d24cc980b241440a04bb987f601dc73a49958a9e36023b5c12923490fc602c83f0834306843b591a491370ae46d342bb8576319a331c589018217ea236c091012e11b2258c1530a3910d60a98346845b1b8444941cf8dba073a109c6910d060d120e7c6e51135030e0e783a8817b18ac06180bd042608442fe829b053a320416d822d1d6a0fac81782110c560a744668449053609cc34c88cb0cc600ac8c086650cb603842388435091a322c84090ed09160f0c3c5912f075e111c1d681b5007e33ca116c0c30c5602f410982110536334c75a88cd177233241f6913a842702f4061862b045a084c1f3846f070212c475a9117132a298c214499587ce2652109ca63017a030c3158699225a3ad410983812221450e81b8428888b1114019512d817a08b406183e50c561a642f0829d0da6233445b86cd088a13f2116ca630459198e235866321bb4374019422d817a030c1c0912d2286084c81b84290459450e3158699053a0b6c0c3c2d3030d44b61c080bd018618ac34c8bb90426444681b8186996b033c65a4c0d837a42025ffc059028915e65ff857918192bc65788b9ea2173dfc1218e4ca08f15d40194bb99d6a18ac14d80950d3217645dc91110da540e62df8bb89d6b18ac14d829d0b060b642df85bb04e11fae3f5910a91970a6c14e82d904e1183e10a9164817b030c307834d1196356c31586990da61b2c34686cd1bb2411c1838305206e04c410683af017a00cc7788eb51ea611ba4a4c37506c22522465ca630c1f17f430746d985ca30ea307c60f0a46030c31586990db2356c36984af0d961b34405c8cb0b511b6636c80c30c561a6436986cb0d1a1b348238eb5206e00cc1d780bd902a02f421346d9a0721b64466880aa073183c795c6dd0dca150c5a64335866a1a526fdc64b22f6199a13ec25b04f92ec62c58b08932b18ac34c87a308dd183e2fe862b1ab6030c4668bb1095e11bc23583e31bf636ac645860f13292ec646686990c56030c36986cd1d6a2ec401990c7102a445c81549959e56202e5cf8a3d13a62a4459d8995059a07f4405915a8db32334307c6dd225a35846ab86e1172e2c0c4bf85b30c72096c8ad86d90c1d40ae21380bd075d3ad62ba88711ddd2ec631586990da61a242c1914317621b4c75a86669f470fec6054f2b8dca2e6479586a110353e7e1f284c709e13d463238588976320545d84ceb8d7233aa7a7c1c1218e076a5dcc62b17713ace7cf8f4f04f63aca6fac62b0b0601646fa4eb5a10a461a456c8ad1f423ad413d8f509ea7025c81c4ec59ec63ed413d8ec89beb18ac8158df49d7b1b348c44ead9d5a3e8c76282791eb53ab6756827504f63af2756cead04ee3d4a4f1c3950726278a8c4d13f19e1461e2138033160e0f0a8c2c4890b31460e06480d505b9460631586990cca1b4c3668dab0aea0f8c237517d8722291a795ca651302284c0fe8f2a99e3132c67846798cf211028bdc2b5057616228bcc2b504d145de12d8388a0af033482b4ec79ec23b1c13d8fb0838b07140ac50c5859a095a85bc0df218902f685b80bd04ee108a3d7c0410f5d45ce0f4826e86db1b741b6516d80ee39aa25ac0cf01c612d43334bfb8c5616ec32d858891c300ac4704bd197f62f446035039878a00c21b6c36d2071429e22285bd20570f142c14dbfa1860b1c8b34bb9803200bc6fa485f88fa217a5d4c2bf04e114ce29986dd17712c1e36590a71b7d2aa66d58032855b0f2c21f40c38c561a6406182ad22da04ec278868b0da528561a383430396056226bc68f0b05127e72b8fb1048e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3bb268bc16302c2395268ac6850d260d12688c6991a91342606f82369a0b27fc20a8e7498ff01ac63f4cf989864772670c12f1a5a1382661c6330b0532be12d83888a4f149c6d64ca782f22442650c5310d812fde107813d06151cb631a8bf68e531a4434183428e1311dc0dd872083130b1c873407b88ba401a002c47701da11342ac81890e5a1ca403d87090856001404f4c89886e189c45f4c7f83ce2a823d2c05b0bc21e945504c7d856a34c261fc40f00f120164028078977b41ec11b4b378b76160a202c48d1a29002630c8f50800f001c0048404966712443a54b318c2a15a467b4afb85d63eec7fb433585da048419a47dd880e1f72578c1f504e12ae623983b908592a8e08f915695431e1461f4a31839a056203cc0f100f128be22b8d3e93ff27fc735840f200127fe203840b1cfd27c6182907513df015c0a0499596622e42457cab9166e0e44576473d95d62e4c1c88b328e1b18fc55b839915f918fe1ca83931541100e55c839507262a8a1fbc3f713ca27c41cc8a1287ef278c4f7839113fd0d9e5538af085b32ad41cc8afa840f16b42f9420594621b743718a3283df07bc13c82751d1907be74482771e0d063689f89f481bb055435e851a803f007c8d19218803f1a5c34e838101ba0a1400f86970d361a7416d82d920d6328453183671a8a024402f818d037e11c416881d5095a06740d38d7d19c20ea4078810d244103a68f88dc881bb07bc07880e90c5e037401c86970d361a7416d82730702298c63f8205013a1c1c899912500f2090c693865b18fa361c2f28d7708f22ef420184f50a622652102c69d0d2e298c1c0869b033a07540a18ca102c206fc66141ef8d2e1a741c08a630cca35f2074c62f01ba07e414d801f0d321a5c34d82730cca196c30285e507ee32246e880e91a6a01ac0f78db1081636841f7846b1ea6016465786970d3a28ba074c0e900721a6434d869d0486078468b873d22aa18fc39f809d040a081c224819d02520f541f78143194d0fde34b869d081e0e045318d7686cf058466140dd8c5e03741b38d05092a0fdc20a915e87ef037463f8d0501ba0d9c14188af0d321a7470c801f05b60b6413983f70e1a114434b869d19f11c3607886970d361a7439f870d0702298c6248d0887ef03c434c86970d361a7402d83f708921cfc386838114c62ffc684cca10cea05842518cc308e20632682c367003e1a5c34d869d0702298c6248ca11afa05bc0b08d81243e330a63fc6970d3a0e045318c7e99f30e045318d74945f05b41c08d7c86cf1a5c34e838114c6340206ec65b145e0a3c686840f08ea467c1428cf91a3a03741148d110c160eec1b3844910d7341425143678d321a6c1f7422980aa1a6434d886a81bb0a3c1428cf91a3a18bc33d8589145e34342078475092a467c04882db05b234241db82291a220d9c01180d901ba11046b681d486cf0d9c2468c668453112c114860b1a0b1ee46cf842c86cf347468c8367217a34121b3c6970d3a1b6c1b38d2a945f0a3c1658a2ea33f0a3c16580f1145d457e90b8da1081e3672435c3c523d908a6225919e803f1a5c34e83810d3a1a5c5319223243a005c00f802505b608a4494886b01e203a46be8c7f095606ac056486b803e009411489292446487434e8699107a340401c82db04e600b400b84710d321a6c34e814310d6076c0ce8c7f0b3a12b404e8d7d0e1a19d4253841507ea35d2114d21d0d3a1a6441e8d010072488c08a8cc3003e009401586770cfe1a6c16c827301c2050c0ce87fd03560d146b88c7f046a03a404e8d270e0e090c18e915f0451488e90e869d0d2e298c1c08ca10cca35f4078805f0212009416d82d902c2330c08e818d037e338423881d5033a06b41428d450752488640f8d70a43f06fc8b74bbd8d321a5c34e8bbd132208045334ca18d2e1a741c08a631941487600b82db205e486290dd1b5094531f66408c7d0535486634b869d0702298c62848af805e006c45752178d321a6c1f7805b08d60f141fa48e7825a04ac47347c5939a1b844bd455d89761f142ae4a9f87260e5454f52158dce1b7c4c052138dc2271287fd0ff0dc244028b1c39522c5484656c8b1d07222d9a907cb2715c20e445ba520d92663c544bc520b94d21b845284bbba4162d343738bbaa4171b8436f8b42a413006401783f4a40f130c7a552058276210226dc4b90a4e136a901c63107ce11b23f1c091012a1f8a70cc015004e0872130d15b04c209f26f0cc2d2329377670c92031bba09d46f0520384ee09e470d51ff812e02543d94e3989d20fd270ccddf1c3209ec71c51fd8c5e1e420c1c3e7030626e20c9c56d0326159a3dfc095012e1efa620c63307da31028fdc29b01f202b20ebcc8103ae16228fcc6dd180547d636e8a68a3e71b745ba51f1881e36d281dc19d118534562b2903a950303c40778d62945f34543328cfc93bb1b744d349bf927a2a040ff89dc8f4f016c3d383f4924f249c51781fd137d339667285d6a3df19c417a4171a34605c24ecc1ff13b105c60b781710d2e1a741c08c50a3db11741fb51eb88c62362461c0ed07fe113446151e98dc2302a8f3c6bb06950e36170825b0719424e3579092814b029414e41cb8d360d0c1a381cb22b220740ac477b8ada1dec2b351e59c4a10447b5479980321e628f1c0510165477e1738304a3bb) (ReplayFast.packedGroup 6 0x84011806902c201ac4448ee506062314422838080d7003443c8dd900d6091c69c882080d301ac03491c11e31008e00688791bb201ac03481690046091c65d8820804705a40b7817b00d200844448ed3060623144428380801b003443c802302f60d3442882cd0196036c16e80d900ce00840ea887d0e7206ac44482691bb9222643c806b111205a47ad82431ef9222603580691e0e004e1218f0a801b21e4011817b069a214416680cb01b60b74006806900ce004c010821b114207fc70d8f0702d23d6a0f7cddd1d5a05a40f7487d90fa05ec6ec901f23ad21f6011817b069a00346ec85df0f2221f2442cdd9108910fe2aa843e90ff1a4c278487d8dca229243cc17b069a416a433c6e91d8521163198790907304ec2788693060d05ee0bd858f8b1e008a0bdd11d0046036c06c83ab02f6180441c8395108920e641c8359001920e603588a3163e20e2422c8a7108a0d5c006417b90ce0034011835902f5218e1228e1a90671acc28f45b78c5e322a189c5ad1bae174a011c0230dba225a011cae901b603640358069111e430443c8d3b198e21fc01186b30d6e0eac444886307f60c4c79283111e1d008e574888f1a76331c43f887900ce008c009851f0a96180c300887d07ea2214444883300ee0f5c1fd8e648b6b16d42db4e9b849a38da574c34d218126fe02d886e89b704ac26d4927889a1cfa36cc927137d09f6389827c84eb09d475145638112023c74d42ad8ac6123415644d381a60ea2050c473089a12848da80a089a34064278437189a61344018435b86b62ba44aa8371156d0d6e1ad89c706ae2e421adc35f06b625e21e5c3cb0db143b623c84a69dcf45f428d4ed5838616a2259c4b30ccd0aa6274814284bf0794154825e9be318a42e482670b112f665ec8e4d02c637c25ecc16102ce3b9a5e5ced51e3605b470348f3891e43b23c1c08b0f0523ae5d08bcb07ae2f6237bc40f0ded0a7e14f88eb11e548c62d682010ba541e683c86c09c2b38544a281ff0402278200ec479003948be377830c9d83023415091369b6f11ec6db83fe985b30b412b4d6587b6375c7614ced84023b045424c8f8b5a33b2542c3631ac90e2e1c58c8f150933e62a38cf8a2830de430d511590a644548a0522da2c62c42915d13f0062172440e51bf802a46fa468c48f087d163e37086e511a103762c780dc921337c40b48ed49137226c1d448e791ce24240948a70a45309646d3517d837e45f2870c543167923be06a913f21c10a7e14f88eb91de23ac48050e18d7a43840c64aa78dba2a9a475c39911d5489e26184eaa2fb29140ea4d2d9a5a41b2527d17d149d0e2e1c8838a91df0e4c1c888ee95072a0c37086e7165d47b634891ec9a630b846984ce1865a1472110c0eb044124fe1eb8ce08e7b1cf452e836912f10abe15782ab1ee523264648bb08e7b0dbc1b2893e8e1b1c3439e4af18d0e19fc346869315e1489625f857f0a05481e2bc8c18a2771a6c9034a8586ae2a12404c1c3101135a623c913a88f711ec6b447dd88ea1f72815d0db2055472631691c88dab1b2c36a51c3806a470a3f5c6bf0fd53a260d58e88a38f188c8e351cd898647328f5c0fb23d5317e0148c5e87071af41c1407d80ca01f28acc2ed22b145463119150a22718bc465422f892208ba82cc6a920b138561778e149f731a747dc4cf18d9a33c26fdc6231bf51fae34f87ea97571af48894ba397462eaa7fbc2eb1fed236607b88d8a0e7015c8394ff980aa0f1422e83f29cd315948224baf85821864487418583761b6c0c249ff975e27fc208840d081239a25d7cbaf1ff2105c2098e729ff33fe420c8e64975f2ebc7fd483190623f62911c54b0b514886161823aa43b151c145861aa1a318bc425461f86b20e4481345b78b5a16dc30f43238d5e0c8a813c2e306493c162a584ec9b5b152c0ac8115024213b23ebd0270fae13b20a6c6351095052e0a6814b21a1341630183ee992b0f6c6d68bdf992a1f1a5d7cd0520112e961088bea9747150c298853d174514ae2958baf174a14bc5ef4e8b89d2352a71cc0591c7107be78281ef1d1514662628cb70a8a162c28c4f4b8b723d2a90bc10303b547c628e8115100147be76082faa3db0d141a382c3177947761bb880ca33f0c14343851ea2bf1a2c3c851578b5a3b0a86cd0d914010a2e26189f309d601641f9802d07920f1428b851d039a42ac0ab828b0066207259bc625166d3ca63a38254894711d42514f1384061f9c3b491ef0ba123d6094812d11e934761708f28933317e48d047a9891a34720fbc7a903ee26626a5c0591a960fd2782c09903de3c1413d8f12a1cf026413b8eb2a17f0dbc1ae8aaa931b006401581408feb033c3fa41f783ee1ea41e9898ca00304dc09885c29f7701643e947a98f5207da058c0f70161312e1c88399169911f623e8c4a9e77015c02981ac9a67046c6994ed785ca1b6485f4e8d928e08446614e8981ee383602880ac9ba3080479d4a97952e0c2a6c3ca9b156136062bc8c20889f00bc134826f0582113a69fc2011a7e0bea6bac02b002e086a3fcc6cb0ff1192632586489a930fa42784d4585ca0c144fa820f02a600c269fccbf0ba534c61008cd49a571afc5bf4d1d878a33da243c487120a04a45364487825604b44724459890e11642ba4d179a2e3b5c78f816d1c19345e68b8df702ce)) (q (ReplayFast.packedGroup 6 0x2e4a1a9cea5027626fc41c42db86a61afc056835b06fe18bc645868d08521bbc8a740ad8dca02b435283610d82204c3f38c910d7e0dfc37182db19360f3c8108527217612bc1798831080e102c72a4527a04225bc87e81ff14050b6e50481ff12ed02b61a985270d4a1afc1bf83610d82204c3f38c9103f22fac182868d05ce444c02882db100602b216dc62f019e0b6c57882968a4f1b941a986a50d7e0dfc1b086c10a4e204c3f38081192207e475286bf16c633bc82d45278d7e1a9431786c110261f9c64881f9229e1a3464543538dca0d4a26dc04f08510d4e3528bed0d82204c3b487e70d7e0dfc293835309b6173c3398a5519de29422e7c6a50d82204c3f3876912f218bc6c1898889b71a945f686c110261da429388f70f86173c26d867391ea32e226dc8e309b629522e7c6a517da1b0440987e719360f3c2d786bf1aae1da416f86728a4f1a945f686c110261f9c3b489790a4e1afc1bf8bed136e1a9436088130fce1da44bc862f0ff616bc6488c9b03f20f3c2e789891b0607dc100902119de29524b7c96f21fa25b24bcce3b12f2282c7808a5c9c7732445c1cf15241a07fc4eb45278d4a2fb436088130ff61f0c3b487e70d7e0dfc4db862f0b5e324464d81f9079e173c8da8527040232e4096897093131b8c35f8989170625dc1008e3a8a4f295c529852714a946d6425868b0852443c278517d8256375a6c1c84b0a8a360a876c687248523f636e8b5686a729741a988fc93731fd447448f794ae0d4c47b418f82b6057408f818e830726e4901917d0305184666f861119861a445fb50e781e643b265ec6a924490f3634783cc963f481458f42dd8d960b721a9c353197942ee25790b09013041440445638116158a746c4c721750126367829d00920a6a0a5c06102950e0e01683829c931ad490e4b318d3a39224f8c2e513e10076153801c91730b2c8734005836a00121e6c3cd166118466698e8c8c1f183c92045cf911e184445c43d187a216c42e750e18dba48ca6a4c53d21c11dee34982ff1a91051e3bd844101c2051c8da43f18d2a1e1427383f095970f5c565465d8d3a130c65b91cd026a1972269c0d509a532163668c85099619723d4c0330f521482924c6931a9342ec17385991a9234e2813c399204d228e1e788a297630834761419183222ec2594c28f1651491e0ad91a7099213b25b1cb6316cd3c6e78d81691c9922be214884a8807100c4574b9d973a284a922c02d099a2002921c69305d22002920c305061a04dc69c523f90a20c2a91ec8511a720c1a78bcf1713020d7c55f4b6396c628120c2c48503092d8e57a8caf16c527be18283071aea27ba761c2e71d8548ee37292398dba2afa58fc13b1f3e008427684c9163d37ce1f282e70b3103ee07d8df2a46f282c5c78caf15f948d689181408b730f942dc517d8b7a16fc2cc45b98b720fb48be52338dca3d5c67440dd8986151406e522da31200ca530cc8114c21622258c6bd0961071e0e39174983b15cc60e49b78dca26da915c6e712f5489e1ba837312f1472e017801b043547062618520a36b1df4246877b898a1dea8c4c4fd2055012e02584f0a2fb1a6c5748deaa2cb0064107830b22c701448894c5f8036317a8acc6dd229b1b944c050f78dba26022ccc13d21ed07262cc81c90ad9451600f90b6a27f472c2765139a39a15141f99226a23b150c5d94ebd8d963af287bc1350061439608a8346a183456450a5073899a197264bc4bb192e469282dd02121a9414e2a292268ec31b743b050218dba1b945a650198dba2c42625d019155640646258af2a03348b41c891631591404e0fa826ea0031a6c3fc4f9985be227a7a9c37512d923c612d88f09e4b048c6a480308beb13c406d84c9098e083c1048030839717e42fa81ca9e3306fc0ae4f0f85c2425a785c5591b6d303660681ac9dcb04ec01084f321ee13b276bc2031a393b4e13d891e9d87263418544d1997e48c2006c00d09a10dc600683709d7b00349154ead801a41ca477c00d11dd3a360068e8c9a8b00346a24d33801a34ca2e1c00d0b851976006865c9ccb00348004e49801a3b5a324c00d0c912a860068aa08f4b00343d24e1b801a45920c4c00d03110636006818c9bd7003489c4947801a251a6eec00d23110aee00682ba9bb300347a94d3b801a3af2307c00d0c1d34e6006914c99af00346f54cbb801a44fa432c00d10c9317e0068c5e98cf003463347fd801a1ff2494c00d125123a600688e8924b003449247c9801a1f2258fc00d2041039600680e4806300340184ae9801a4062401c635191509f613e880295471a743fc48a794764392452c2511c610e2e0c0838a914702a445c81ad0842404a331c5c10cc52286333801f0fb5225e13e8c90911f18d4054829a84fb09f43f74889824a41d2059c0b319ae014c59b48858d2a0e3e006838e90ff188c333487d837a06940ea487987c213aa428c00d026e4512422c11502b11ce655181588b1f38c42f68e6487bb102c7cc43bf876e0f7216ec627191505ee7ed8f890bda3f9a06dc87f0615036609d887f1235008609d80211235032e11f8c4680d738d4712823f1c9101a63168c8a80cf008418540238a52414a010c69309d900360bd800d0d8e163a006cdd901b60034010801f077d00860338021243200346ec88208043003443c817b1bb2) (q (ReplayFast.packedGroup 6 0xdcc1ba898087e317f4059804f07ca23340c182e50e4e1af426183f10a463a8c88387ea9d47176440e47eb806620548c343f181661af4027818305ca1a646af8545196e11fc2ec83f08e4f0f3c39381470d7e2faa393cf2b0fd61b0440987271e361b94870845516ad02ce35f80b3030602b459b83cf0dba370c91d8a9320423c5c35285390d82204c3e1919c933314e439540b381661b9436e89b722b2438478b8a1303fe02c41bf8ea281671b7478b86e50dba02b48ac923b21c202cc2fe89991732089c1bf8eb08cc7188c3314bfba2f22fea793d10b1eb93bfe78b883f2299303637089d2910b1b2c4424b31859a3e82572c861181a014c572437186e22cc2765c1f3128e035411b47df8c521f7a712c5bb1c4a2cda3cac69d0f29391e172830a92930bcc0bf82988b2703342c9492d86e6252246fc8df1336026c4964e33814638cc11f8e469d3b0f4c1fd8eca90c33cec4304b2980a62ca2052c62f014937de04d84251d391abe357822720a2324a3bac7750fce35624d4c4bb135132e611c883b23bd2d3e5fb830504122d3a546ca8d1bee32e25e3cfa3178d34e631886911a720fac2c145ef87f617ba61fceff0b5126564ca8c2a807300e461f40f987ca1662055c0ab01f23bd278dc6bf0dba1b945bf8d61084a2d5a78ac6490b1110ee1c7843b00613c4609a813d0d3a00c43c28bca9e03030c4fa4effa1923602605c5ad0be12a7e3138c0a8723414c54942d987222a7c16c4ef59a1e12ca4f9c4c310f216644f94ddd89d2361e6c48de69b033b540ea4bcb827a37723ffcd8117961ffa6c0cfe91cba10447f648e387da238a5ecc5a702d52f2e20b84091cbd2b965728c0c965f2f645e54ae5815e033484040e381c6459a2f7c5ad0bde174658a85d0889f171c21dc44f08750e465978b8b07222b9254dd20f1b0e0e6454d8af697e32e5c3708c3097b747ec14b4bcd979a2f6c5f84a99a42244ac1c9839515312f6e1e983d717b52f361ea83d7179905ce42b825b10e505ae0b9816b1e350cee365833a82e73c9c73181671f9105ae0b581731c0d302e365884a8adf188c8a8856e8fff398c2058ff0887710ec3ff45798af23604903857318153bce3468eaf8dde443c1854a4b85e60c34525829c97d34904104820f24792f5e5f483d317ad2f261ea83d7179115d636686cf0d9600cc8e7857499d70f5c72747df8fbe33aa752c66508dd3a6e2f086049d0f102c7b54e7d900200b48bd477ba3ee154c3bd830a9b7b016c6de4d4f9cfa353c20584151fdd39f67f58e5d081e3fa2675c6cb0b8233aa739c47f1af533ae6759073006135466a88ef308163bd2736c48108ee39ca6fbc415081e3eda6a6cd4d1bed2f8636585c12275288e5f0853b144538fe01683f49c6318ac2c14e0b82760fba704c6030179085666783f2801b08342f082150019374e03b82548cc7191c33145bf8c5616fc2c14d4f9cbe101c7304bed97da025c1e28b4e974b2e946e94999838a26648964cf79c6238b2651ce091946353c7054ba18bda2e82167c3dd048a33dc1678e469763150c5d84b4f9a722d3a71dce3b1f1205a47864e3b82e6059c7884e359b4e44b43024dd39fb6374c72b4e319f06103c7c3405d9cda017473b4acb95962b3a459ce311166389c1238f5a9c633df474d8f4c9c4b016491a4df39c4e3dbc2078f6c9bcf01641fa4dd78d3a1e8a3b0c7611dfd34962f08dbc96333d2475882791ee5127e24f8315862a09141248e4a862b38dc1288f7c86232c6418891111e410c4618a83111e4d2c6658c8f9487bb0f746924dbda1660fd22bac46f0ae93626016801b02811e3e141878e9b07386c1e2820d07e935b6128824f04923d1a6aace231c4a101c7104d259a4a38d26a4d12313e118363068c909a4b38c42038e3299ef09241eec3dd082a103c7cb43dd87ba3e6a677cde51bd2101c6f34cd79c7e3a1c3058e7c997339142038e46994710542058f3097db016402d830c976314bc4d84a97888e10bc2038430906320c454b8d891ca92e965d28e55081a39425d2c4111b792d8e887922e89df0c2c34984ee969f16641834af187ae375c6774a979aaa101c72741dd860a0c1c02b81dc94130f5c8378c6a8e8f1d1c12b49bf928e32ec40e4989a39225e67a28cf6901712bc405496f9876170c6f5466f8cde137a451d06d0e5604944514929812a024414d48f7a0da1cac09283cf152d1f8e2d9863921251f8629c88a68ce72d3c3958b50814b1f8c49480a501c9036e7cf80db07da335a336c2f3116e0a72296c52d1e65183e3728d48815b3cac37280ac86a70e946b9426f84de0d4a056c0ad22c1173e1008eae815b02b491d44db85ea19b436043619a720c12137c839240a0f9430740ad8dca02b42fe86bf06fe02b43f086730b9e456426d86bf06fe0d845d8823904de1b745ce8b99044e3dca26dc6bf06fe0d8426d80ac8b9f334c1088ba51a4a0c146f985ce91c70f9469c46738fc202b41b086bf06fe1b9435286c110261da433988e309b6050c52a812b194635ea26dc62b09b519ce31584db0ce523d611c8019206d1fee09c8133128d12d645a823b234212d23f0c6bf017a02b2396c22714bd173e5f58ec322c61f82293c6cd0b6d136e42584db236902b637280ac86b7091c7d642db9ada376439640ad8d4a1afc056835b0d82204c04082db246e) (ReplayFast.packedGroup 6 0x1f943f686390f9a1bec5c3853508361b2c3118b77079e33c20a5c93d069a052c37382e50b9a1adc28f86010a9a27bc0f6c2e50d6e1a5c406907523961bbc09b88510f2e03d40f68343068e451c365907f08460ff421883a70bda47620a5c6e71776330c49e8889069a186c35b851f0a46180436f8077105a22845cc8b750fca1fb42d686ad07f61f3436486fb0bde106c20e85f307b2127424c859f056208940a54889869a1adc28f85230c02173490a898b138216b458b87e50fda1b243828cfb13420f5c4444cfb8c02270417286b70c3626ac35683fb0be6088c50a81351aea0c22444c88909c133c66788a28927b24f41b48c70927b485449e4a5b86de0da44eb493d927a0dbc1b48a5a927b24f41b2897694a30da45284cc3869a07e44068cc299e30b9435b851f0d2e1534664813522be41ec50a4cc38b9a330a674c98d199333248a590e5142933261a283431a122112661cb830dce1b62495cf3507dd218e5e18203125509061208d6d10c6385a120c24b0482093c71547d18a161f4221ac2ed086930c66a88d4c93ef05540e18d1513ed172e3aa85cb0e712fee3f38b1685e312ec31e872b05e21f1c37485d2979f14ec6a344dfa142137a522c4b90a4a3cba4bcd1e916e51dee7b28f67081e35522cdc77b179d0f6e2e688eb07b625e2072c59b148a03925f6c903176a2fae0c08b0e978f2f1c6184bdb9d56045450a4b838b9a2e0a5ebc6231e2926fe36589be86e31b341b849f3820211ba061c8ef0752030c89448bf8c5e2034104907501ba1514829884b13e63a245f68033219a436a1e5c6cb0c520f2c45f4bc98d7a0b94182820920ea36240ee8d45174f42241a3472989a617dc39442db82620b6a5cecba913060d0a59bc1531e023372329c0df01c2194a21bc4370d7e12bc6ad44378d7e02b41ba8d5f196229842e091c71bf610dc4924b07960e109a58fc9991d592a7e34090648ff71fec6da4999805e350a1bac6dd1e2e0dd434e8999015922865cc89811926284a12fd1b904bd184625786270d96191c450437586ea02b454f90210d7e2a4c29c861094c31734302499986760dd24c4c3d71331087e3cc821e88ab02cc22a89b684e309c446547e18dba0dca22ac6dd06e6115226fc3db09bd115622a85278dca23f222ac6bf0fc2262422a8d6119361fbc38986bf22b233a436e86e506ea0b945828a610a4e16dc1858b7f221e06048d84a618dba1b948708b9d1426292e0ff828088ab1afc8ac80b313121b7437286cb0b6e43845098ccb0fda1bf422a8421238e18123f0c6e50fc126fe2e08dea8fc343dc36e8a6504021b7458289891a390dd68ac83750dca23f437287e093130f5481047e18dba48e43528b4d015a188c365884b0fc22d9a4bcc3d5174d23de276913f236613aa357c5ad0d5d173e1a885ce90f30b9487646f7848e1bda1e6c48f0799131e263887891c73a3479241cb8d76072a46cd19323790616159818491932c7c77246f788ea1bda415c19d090d130637184c08ff7102c6d247eb8d3644123bdc3db07aa2eb2283c2011f3113065e48bd6814303b4050414b87f641dc28384c102951d8e1fd8ed089af135c275427180a209c2298c53122391c9e25f863a8cf31b745b346118d7e355c549812f19d118260518e331c4516fe34787fb09e112c6347868923d90fae26184b107da0f944df40b381661a643158608816702cc08188cd0d3218ac1fc800b200e13f46bd40b387d602cc319829d0d321b4c34486108167233405986790c561a642df86088cf318ac66686788c4b32dc8e684c30a8a12c409f461191b2330a304c5830d121b4a2dfc04f230e35ea097c12f0cd633ec36040ff81fe0a722dec4291af516ee7b08e57049a3ec222eca9b18960fc61fd840283070ac43b140b38d7e02f405941478d7a1a5428e8331006502ce0598cd3028e1a4466188e30c1e060c1f18d388307051c17280b319a61a4466188e3015a1a3434c85fd0d261a1c3b2863303060bfc6fa8a4b0c12196c36e8efe830702cc186834d0a4e1b742fe86bf028e0b9482086c110261f0c0598cd30d22330c47186330b7a23dc5bf414781660c2c35f8147030616ec8b280ad0282046c1f8845c828f02cc18586330b764594312802f131a16fc0a3910f200e1842312c2712225184642584fd1d120a722dec6e516cd1176059830b0bfa18cc34c85bb22ca16f4761911304e2117466186890fb5117617991eb08ba1f6c41584fd0ccd09c65ed8e0d019e09c22dec0b30c661a6430884e9221e36ba2ddcb370d9602cc18586330d32212c3ed8cc887e3148c2588ba2816702cc1f5c6bf017902ce2fe86dd0d7e0fac2dd86310d322cdc71885bd01660fc417286251ab642ec4c480ab002e2322312c30b221e18922ddc69907d62cdc71886890d061a3c80983f10dba1afc3728dc3152640848708b57173a0f4c0958eb723c63b8a1f5c6dd0b76013c1f880b305ca1afc34c880d061633246c480590282009408d862509620fac3bd46258a7a1afc2a7847f0fb50fae1f5862b0d3212bc05585d908d633c44bc45bb8dba013c059915907e21afc29e8beb0c4a16ec36586991c4a263435e8a6117f6153c459453d8a8614f45d643f18dba17f41b983f10d7e1c9c8298d5a8e4f02cc172837307e20c2c09e81351c620b9434189471d96034c2698cfe86e7)))) (q (q (ReplayFast.packedGroup 6 0xb6c09b834d0d321d7440640c3826e0d3416d822520ea2034301820d018602f44f880f9179615140ec4137844a04dc1a68365198e32ca112c2250bfa04dc112860106c9089616d82e5069a0ea440690750262089435b80bd06e10ea61a682db0752126426c85351cce0ef421985e10dba1b94266443387520b6c26c834d093210d429a83bd1cce2e8c2a786ef093a137a1dec2db07521364219834d041a0b946648681077914d61a682db075210cc26c820d0c620b9454f8cc8893b0dbc24e8b9717722dca26fc991139626c446f8bb10ec5136616d834d101913365b38b9916ea24045a68f571d3a2d5a24ecf5316951266108880c886b0ea416d834d083510ce29a82da88371adc17290751992083440643cb93921b744e343a985b60dc609b834d05620d9691389c706de2e42158c2e50d6e0ac483a8135044a203202ed00300ba103c20a8ffc86271a3c6208ae885e31af421a42db85b6180c53142db826e1cf2163c5450986338a116c6b7109107b64c9836b14d105b60b6899083bb4184836418d8bb216fa061c017005a054c26780c30319052e58383c2826f04dc3f0814b045a235209bc49906260b940a5869d0fc217341a6859f0d7607b40ee9191101a41d409881371cca321416d8be904121f7c26690a50d9e2eac5ce90811292108c1d682f104660d0c16385fa85e30ea44928033074210cc1e28b1b21c610ba16dd075026e203435d82e50d3a086c07a8eab0686055416d83a9218e2054163836485b705548ba8afa83bb07b424c8313069a0b6c45f880d041e41d417281dd1b1223bc59b89f085b707b42cf849906260b942e6834d13de1aec1728cb70cba130c8e68be10a8a1464887880d239603d48bd8343223646220f6c59f0d761264189814b0fc217341a683cb083646444069075026204dc0f681f9041204941b88be505e2127426c84af05b5136626f85ee85e326c44e789a5137614a4178907c8837167c35d831305ca0d3483a841b046613640ee90bd06891366189882f069a203410782e50b3e41d420d818b046208cc0a587e109321a745a7813518be0dc48d884dd106e136442d842f07aa2fb242dc4e919e611fc218897909f60f0241bc3e1239242ec21989071b964662417c31305ca17341a6882f13dd137e26f84d8905f167c18982e50b9a0d3483a880d083604f407a43cb8b3e1aec24c831305ca1a742e6834d0d9617048608233046220bc83a81ed10a20f2c3288924905f167c365834d06261a7417286bb0b8243041188233105e352483a482f8d3a1b2c2e0869515d22fdc1348da686cb466481783648bdf0dbc5b2459f8296298229ac2e5069a0c1a26ecc0d12fd13661b78b54893b0dbc5cd44998296356a20dc6bb17b50d96057902a8627052c53142f187ae26420b6c36914cd052e0a580d501a6009435b834d02da0b9481a8cc702b20ea41a2416d8296034c01286b70d2e0d340b68365198e056428f85230a960bc46588601096247fc1894365a06a052a178c36910b505b60a5882f06ca20da0a5c6b70b9a0d340a58cc70a3e152c0b68601056105b617886cd23fa05b40a5834d0d6e147c2a5888509b20f5c3008523198e296c66587ed0df60dbc1b48077093a24d41fd841a86270dbc1b4893517863a3c529416d869a173435b814b198e147c2a586010562148c18985ef0b3e0f5c6ac87ed0df61c1447d84b907f613740b6841a85e30d3435b814b0a3e152c66385cd0c020ac417888a1093213661b78a50893324f429183d709b21f043e6849911120da449a8535128122861a685cd0d6e052c663851f0a961804158888505e10ac617282b120ea3324104880c85e30d340a58cc70d6e18044c589a90a3e148c24c85ef0b3e218c1eb85ad1142136417887c112721f3429a498b869a1adc28f854b062524f625d84b906d229ca442c36916d5138610089d8893312641b4836f14b112664ba836512750c4e5c3893682971804504834d127a052c83a880d04121264270898b041e07e409282e50d6e1a5c6648d33179204c428f88850a460dbc1898b4293170dbc5ae44e189320d340a58a09127a41d44068209041e07e409282e50d6e1a5c2708d330c5e180428f8bc90a4604c454e8885193e0dbc1898b71194a2d02189caf107ae0c4c5ca44e1869a1adc2a6851e89330d340a58a09127a26bc4068209041e07e483a812505ca1adc34b898b13420f5c29d84e10f8e1ba462b89c3093234cc3ef888502622f224d7c34d127a052c83a880d0412083c09282e514121adc34b89af1a66147c3008523179204c44428bbb0dbe264c57889d097771b7c4d349afa0ea203410482e50d6e26ba2cfc59f12f52e1e1b28970970b3b6c6ac4b6b86de2952504c14b069a24f41729075169e00bc17286b70c3626be3008cc892830dbc24e48fb91f624e249ac36f14ad23ee1b2897291431a9c35489ae90c7218c444c36906de2992431d131130117be4b683651269167e1b28940893b0da452f44999316268450489aa87b32f0c100886285630b940f68ce9061235d4112ca15211231dc1a280df02b107b6172880d20ea04dc09880f51429052e66186b7069a24f428f86011112052c112836f0a9a148c2e68b4316ba2e140f683d7162e45f447d422591120d341b7861b0d6e147c291860116862e145b58b8b00ee2c5c1fd86ad0bde) (ReplayFast.packedGroup 6 0x9cc13b849d18c63dca110c1031eed082e07b8eb083cb04147c38cf71f06101c0d6c04f1f01065e5d78f728317027c0ce8c6e8307094c649417d835a096465341138d8e3efa053c8db025224da03dccbb0ea100fe3658e09089218cc139817d130600fc10582830bc20a245d48f5108de1e2c24a84a9086244bc21791b1084e0ebc24984830082044c110403f8d9605f44c18e090332185c366868d0d121a0434584490c6609cc30e83e30cda46c41e183fd00c601ec14e83af09fa00fc22b8d1b0e6e111c24981b5030501ee365898307fa018c04a86cd089201ec0538463050a00cc2218447084e11cc07982a31ce2124c3e4843109160eec23e81b5073505f63448c5b0d9a1b2c704863302fa0a6c61b819700f601c20bec6330bc219742f086cd1c121124139817d216a12a48148033085e46c421184430916196487c83b908fa0e9c1fe87ad0c16097a0bec0a71c121be431985e108da1a2462d827308ce062c0be902f225e46c42118427088e10c487d83fd092611d40f2848f03120e841c281b30cad062e3198e090df239c20bec17d0316124a32ecea50531193668390828beb04ec2fa464b8ff2411c36946318e0a19ba30ec6990b061b3c34a460d8ca63bd40ea45ef9f3a3f041238e7e86d717841f74013802622ca1afc36b14810d461a8835f14ed0d564d88355127115962b2918a8b7f428c04f455b89d22ffa22cc4e307e90e1e00c8806846b250c11a89ed21ea277a11ac9c713da28d200dc01b005e04041c38235041a0ff403186cd0d96006c016802f1bb210c454b8459075e199432c8089084e40ac249916b074217b40c29029091508d636686cf0d96308c11c91c50c3a08d421185e5074200cc2138ccd01be0b140468eef22d6124c3338431095e01942cb818509150e1e810801b02021b34365802d005e136482d860104720ff42df85ef1586252c5638ac9158a18e435384930cb647847a884272106108c11f83ad070e2c34306855b158117be00d8101005e08e41fe85bf0bde2f041cc83a5074117be2df86cb044e263c4c9863907321c746df83a08b7f2a544b0822716150406179902f01a20404847857489b31b343018bb5017a240c5f586890d9646c426c902f0bfa343a2cfc377004114f61cc832284c30b34130453197661b8459f426183fa09820f6cdf323ca10642068e228343377c75c840f1d7505b60b68603016643520b6c60302da4064587416d8b3e17840fc86030bfa07b40b68603017a240c3158699025206841fc8bb483db1b740f68bc10d4241e43b0853120a614f22cfc60323ea299a29bc3790d6e0e0229ac091206514ae0ac8d3b02ad13be36f89b289bf25fc4b4839313a5136631584d90b06421445b866689b312a40bf866689a30244496895a899b2e0c9068a5d03fa282a251c68d06151276120883e889728844d18a6e886b19342fd44339ca639642ac8e0e86933f0c7c782491cb90bf617e80bd22e62a8c10c42fd8c060bf41a480cf18c50d260f48c7d04d245cc325887e85fb1e5c02b80530d2e06b48c987a2853f1344542420d874a00ca06bc0d7219619120efd1bf1f221e643d2417380a60d2410d40d788e6112c3a640d5880e128a051c34910c1004e00980a301aa08fc71984fb1c01035671184fb1bfd028e051824d048e3502009c17309f63c1c0098e028163257c66d40a58dce2602010c37f0c0200843468eaf074a0e8422e843080430dfc363802106fe02c44208303240a034c06a8015206e035c0148603014a0fd421981de81630084033c0d301920752010c37f053e008418180671e6a02c486890b91aea28a457240b186fe1b1c010837f1e6a0a7c1f786ef0d3a0ef414f83a5189600841bf8f3507de0c0c377883b016214ac6c88fed1cc63e547f882471f6a2ca4332865b1d923fcc7fa8451174102c61d28c4b0f22197c76a815d0161019e1bf86c700420bf41bf829f0d3a019c79a8f910f321b14550406780420c0c279802106061bbc1068f1918960e94058402186fe10d403386c70041019e21a837f00ce443c02786c709dd03963208db280cf07646eb837f086a152c033829f13fe3b546c080cf01a21b1424e8ad101c9127634e82ff027a1e146b7449985a21d7a21ac29f06fe3cd41f791a300ce1b1c219c7910cbe27fa1dec7a313fd059631782da8163059429b40678b6e02c414f806706e301a41f7406786e20dfc363806682cb24240b781651c0d0dc6058829f06fe0dc479a8e0a86e302c417f829f06fe37746c38f350f321b1478840b186fe1b1c14f837f01623cd406c837106160ba40f8815b0866468c3c88661077910ce4c2894b130e07dc0a785291e590dc605880d903bf0dfc3c890d90cc2077c62583a521fe3b12058c37f0d8a0dc4277830b03e20c2c174815b0d261a743ed91a30d3a1fd483380b1086646f40f7891e86e30dc47618239221e0ea4219c7f520ce0ef687f88b286e31a74577837103b10ea64b686e113250dc63d18c3e852b071445a829486cb005c71f42db85e603fc169429f8c060dfa112c0cf0fe108361d287ff053e100c54c8a9b07f604ac29d8ef682e738cc7ac40f99f0612047c540c39dda3ba42038eea809740bc005804a8123030c07c8097006603240488015205e462209bd183012a210c44988d510e6215c09b8393166104de0b988ce81f3)) (q (ReplayFast.packedGroup 6 0x3e04005849519ee020c0ce8eb100fe00747c0800b1c5a00d47bb80411e92127401d877f00f101060648083003a3e040208f85012e0f1402d85e110de0fcc5f4890d19b10106041819d1d6201fc00e8f81001638b401a844d08e60102064c0c91e1a020c0ce8eb100fe00747c0800b1c5a00d424a8d271a5233cc08a8a8900b2024c27a85110a1620348248f8319ee37644618f848193020c0ce807f003a3e040058e2d02c23b7c2748eb11c5a00d424a8f8319ee11d404a83ef0892010204acf771d6217842ee8f49093a0a747694093822a156a041c07f003a3e040058e2d010640fc71d408380fe00747c0800b1c5a020c24e85e11bba3b7c0b0903f1e19020e03f80831f1611dc00e8f81001638b4758849519ee00d407680790e0219d4253859d03b10106076921b013d007603f801d082a0b4c716401d9d6211441e78495003a024c86780408127027422880ed012609cc90d886c8127027422880ed1d52067490d87ae80833dfc0498095012e3cf47b98469070a21a200ec0c91c5a3ac47bb80410f2603247168f771d620074020c4510e0e1eac3dd873f10a635a413982771e923e347b981e9175e0b041358f850c0e2ae200ecf771c5a017c2288041011244cc89291c3093a093406a8edf00ae039c7c18edf076e11d420083bf0fba0f7c35684d509ea16b40a08cf31626069478687f31e7a06c400e8c0a81cf3b7c02f8109022a045c7868f3d036200747c183b708ea10043ee83df0d5a16d42e88c0a81ab04940b08f0d1f0606fc1db87dd07be13d42e6875502ba41d441e40c980fe0b4a050c72302ed027623c84771f1a0aec7c54009811209a400482731f1a027415990f080ff028403f811d0d221a1c0668d271a5203f471680c91f021ce47868e3b02c2168c9008ede8193035479e80cd019e03444748eb1020a3e1c228808901fa38b402f80c918ce3ddc03f811d0d221a1c0f28d271a521ce47868e3b036200745998f8c81ab033406780d111d23ac40828f8708a203246338f7701fa38b403f80e70e7e1c0c08c87170b46164c202855501a904660cb8f8881cf04743438693019e349c1398277023103563228f8480ff039c7c081051f0e3e0c06a850f1f1201fc10540d581ce3e040828f871f060474343869301a20334067851d11d23ac422880d481cf04147c380e708ea3e0a08cc8d91ee5039e073818b1f12143c786804f023a03340678e2d02c23b7c08c805909d2051417283a28317039c291811d0d0e1a4c28e811d0d0e1a4c19b811f1001039e06880cf01923dfc07b8eb101fa319c7168f77054a062c7c480e703663cf40cbc16f10ea3b7a073ce2d006a022408e81e501ce08f424e81eb00b617840b7821d06023b7a0c5cf7f019203440678c671eee0a9407b8eb101fa38b401a805f011213d408e81e501ce143c7c18f0d036e1c6411e81610f3e127476f83ff03d6046470d8f84823b082c08e8f89020a3e1c0c58f8100fe3e0a0c5c18b0192034405080cf18ce03f4716811d1f1204147c380cd1a4e34a471d816f1dbe211408a85150a261e1475681971f05062e05081051f0e112422684511f0a3e041e29025237603f4716811d1f1203246938e3b02de3b7c02c818b022a0e3a0c5c0cd0192016408a852a823b03f407b8eb1020a3e1c7c180a103ca034406680cf0192349c69485a318ce04740cb80d51f02062c7c2874b0b2e13d42aa8db681ab03440828f8701ce03543dd91330e9613d43ee41979eee3d2401c877f10a5062e1e285a300b6178477d8e3908b20fcc3a585510a1e1424471411d8192034405080cf1f0603dc6338eb1020a3e1c224844d08a23e147c083c5023a44944468038823b112405080f71d6204147c3844d1f0a11447c083c50aca3cf481282ad019203440678f8318ce3ddc23a80650e96349c694850d0a1e1a54786861503621d4c7c640a181423e0c06680cf01a204147c38f8b11d23ac407e8e2d006a040c7bb81e503163e140cb844908a204747c08f8d078a0a9c11086ff111a1272110cf8708a23e047bb827304f609dc7a48f7300b61e6a0cbc18b1f0a033406780d1020a3e1c4748eb1011203f4716805f02063ddc23b81e5032e09cc13d82771e923dcc5d7890f1f1a181c153801d063e15ec32187bc832f033406780d1020a3e1c4748eb101fa38b423b81e501ce486c39f418b820a3e1c0818f77019a033c06888e91d6203f4716847703ca0eec226818b124e1c1c38191330e2e0ffc2b9842a831704147c3844d03ca039c067827304f609dc7a48f73121e181c43540a19f163e0c07b8eb101fa040c0c580a11f09062e07e8e2d006a040c7bb818b020a3e1c23b81e501ce0474250878d0f7212748aa873f04e609dc0cb411d82063ddc07e808900ca04147c3847701ce034406680c91a4e112422882211a063e047b983c51a160a84220860704be1d3c8a491b9224a434c3558039036a3c3402d8f3d023a14aa12fc3c5182622347a442218892114447983c51f01062e7c6818b0441094e2aa8d0a8317022403281051f0e11dc0f280e701a203346938d2905960a9c87387bb0f721edc89291550e421c243c180fd007206e47bf8f3d1c5a028478680351f0a04740c5844908a2055c0078f81067e476c8248e1a807338b424e80391e91028671680351eee04147c3847703ca033c22680a10f1a) (q (ReplayFast.packedGroup 6 0xf604890be806f00dc01e4041820a01020f4c0911b8d07963288c8883b719ec25841d580b634920e4c05b1b0506d6316880a83630e940d841b3a0e24344010826e83631b2c366801b088906b63708aaa833f2d145df41978dde05920c7cc93162a1f8a0c5c2e1040646543b687670de645c465586d722ed061e17982d3009e27ca0becc2d2329057610082cd1e261d1a081c3d5040237142e740fb86ee1adc17280910d3a013c2148fbb18a60c22022c20117f500f601e80451bc903160d389b880e331ac68f8c8e80a735845ee842516fd0036466862b0d32003430180710da602f401f805280e31a64315807101f6003437780c5119a18ac34c83f91de103ee301800d017a03ea062d22d0da501c631580710cce17f4301815c80e300342ce88cd0bc21bbc3c7865b0c5617f48d68b291af61b3403890cf215210bc22383a108460ebc1fe904d08a212f4043808d01da018c062400d8c060032059cfc91f8a1044726400d81660e04006862b0d32433c1fc80bd1e8a3aa4645803f0c9502ce0068699020613443158186801b02f4315817d0cce1bac2d384b30d321fd40ea81c1037e062c25780b30dd617f4315818f06fe0b940069039046e1374459834b0d7a2e8a006c0dd0019063e059818f05ca084c1a089f50b0608dc0069042831f0d9c5ec418b89a245a20bec5fd02bb233431580bd0c19055e1ad8e4c828b287431c8a1a82830f9c302413d93fa28f41c98a1081571a647a54053895e18b42f085fd2162014c055413793aa24c448c820312a9047626686e1023738544e48a3703fa2a1a08cd22b1381045e1c08342821b1ae435a860482130cf45de40f9a34e415427840f1a34e41540c740e781222abc1b7894e81b7024455f836f12b9035e1b2815681ab3cd480f83ee81a7089c002400d81aa00343df8cd301ad0036069800d01b6337c09e89471c62013c2748e7281c721c485b8864801b035410880e301ce0c0c00640e78c56024437788ae81c71efc06bc4d3026d03561bb85ff0835034e291862b01a613b4345884a81a7024488780d3060616f2069c6030a46443c09e862b0bfa135c5f8862b0d321fe46bd83f9200e1364218844307f62f42064c4bb114502be054817d111d027e1d2834d013e02c4057409fa21e11fc04f831509a202fe3308790815f443c544816a814740cc893835d06de28fa04fc09f058607041d5409f869a134404f919f013e0d3426880af01460714064915d235602fa064c0a3016102fe48b8919069e247204fc4d1069a027a051c4d1069a02bc0518251049e027c7ad40af906622d2051c34d014620cc47a40a3869a392c1258e27013f20cc41d409d842a3bea04ace5b048e3eca041d09d1cb501fe37782da80fb24e40ff89da80f737ac3a140798922430a020c5a5227900ee0e485908073080c86f401d8bba0fba005c5d9224500260a1813f023613aa002c0051f0e349c69487a2800b002403f800b03aa00141798f83037e3c340e18f8b0a02002400284951a5238b467b8e3b02c23b7c744911b1006050c2a2853080170764004c00500fe06ac76f80091c5a058478681bf03b600140d58edf001238b40b78f8901e2069c79e8f8308ea019403f8d271a52168c7c586d3036a002c7c080550526119414880af00723ddc14691251d823dca005c005034e3cf40d58edf001238b40b78f890b463e2c2ce8037092a33dc7c1800b003a3e142ac80d6803b34a40028d270da6002471680f103563b7c0d38f3d021a06747c1847500ca117c05f80a31ee6127440f90cf1efd002e0788475100900261798005803a3e0400480411c5a38ec78681611dbe13a40b48005037a3cf408781c11efe070c7c5803b01a602740d780e11d6203b404484951f0633dc280800b1f0a0f146f385310bb22c24639860700fa3dcc30c8f8d1b460acc36d8bc1221a2edc5d685eb0bce0c642ab863c808300740d6400b889a3c2a002c009003a3e0403f80051c76002c7164005803a3e0401d80091e1a018475880ed00fe349c694804f1c5a058476f90cf1efe075490b887d033a168c79e86d31f16043c23b8005103e3e147b98613056a0a1c136400980fe06fc0048cf3001e1d62004ceb1037e01041ce8edf007a22ec79e819f0076055c012809d002e13d4076849500fe3e0c03280091f0a230c8178cf6801306fc1ce8edf007a22ec79e819f02ae042401580791efe06cc40f8f73056a002203cc1bf02ae009407187fc80833ac400e8f810076010403c819d1dbe00f427a80ed0112125403f800b1c5a017c0b78f890a16143c7c18cf71f1603e44618f85012e0f1404190cf1efe01ec0dd82af00b61c8458c8c44810706747588edf007a1af46938d29056a07d485e8f7f0376002203cc1bf00fe0752020c4f5037e00ec00e8f811d6201fc00580790082025c7c291531c5a03b424a8c4f0e0e44cc7c18cf707fd01e6716803500b213d424a8d29078e0f241e28fb91f0a3e0c67b903b209d010602c90cf00f500ee00e8f811d6201fc0058e2d006a020c0ce803b1f1238ec20c816f1dbe33cc544804109ea349c69483831f0a230c7c14041810601fc00e8f81001638b401d8f8902de3b7c71d8cf315121af408a84191d6203b402c819d1d6238b401a8d271a5202546f383f30276139c224809f0e0e44948e1849d1c322c7a01dc07f003a) (ReplayFast.packedGroup 6 0x24412b82cd170102be1ae9094811f26f4291910300ee150c29f852f17ce30646078bfd011e0034608408f998e0d345c08cb7137a023c1bb803f14fe0574516408f8d6a0922038c9bd16fe02d40fc81ff015e28b404791dd176e0f5c26a85cd018a2f541f780d517fa18040388c1481ab2edc2a48197220645b2062c69710060cec1d2868d0762006c8b283f51b1502d65bf89bd09aa17340578bb707ae02d45db836f00ee1b1c5b184291256393a05ac6011656305457185ad044e0d5c2e987ef0e22374a057ca7f137a02bc5db83d7025a093a057c091069e2b8a047c6e7181d023675988b904f23d52045c48108ee1214045900d01161204242808d243e4042046c08b0902121479b408b8cb2196c000848108ee15c47988fd92012217c6d88fbd0116142c288808f011a1a52047c2730b0e0f347d48277018a3b3a046c32d023e066a045cdb1001e0f3478c83350ea90226044835106a9022604881a712a100b604c8e7a803b0494057400380061b9400186dd1131000e001808f003a000c41a80b5109e00343008887111600b484c8c92800702d40f180030dc2211a001c089011a0b3413f80030eb61bd404580890345000e00188270dc220a205ac01d000605b48fe40038006007644886e111a5000e001801c811f20b4441401d905a220c37088c68007000c36a91fd011e022404686cd0c2e007463d81e1190d00768c786168007022404680030c2e464c8c78c7a80071e4431680d500061e4434b8089011a00742a491a303a6167c18683070d260b9c1748ae50bbe21bc0b985a70b46159c0d086130169007600187911192074c00e869723460ef206ac0e3000604ec06a40e38f22468c07181a903a6084442386e11069084603b80890cbe33ba0e9c87b0dc222a2071d1a30f22022c044808d04223a4c2b18e971bb6074c30985e301c63a4474c8e950816091c1d442119e6a3a220f1c6e110b107866a9821282db066430b400380061e42016c089011a292a012c025005a2d3c6ba415385621adc5958091050a10a4406815305ca1a7415d87d1174d054e406907500ae024435b828508521a3c8fe879482a300fc0de414181221b0426d8669198104fe316919681470244051410fa1a202e401f86cb09a20dfc056836706a503fe3658e7d041902e601f84c30a8e1ad48f886b080f305346888e48808f00bc31485c904ce0aa201fc079008e053434d80470582130c61d803f227202e2023c047007e1fac35e809109861a24377842901fe10d409f91d109e103fe0488047098600fc377842901fe474419791cf09e103fe048804709861fac160803f01fe00b43778429005e1b3434486cf0d7a17ec32d8f51118a0a6465b84f11ff208bc10891c081ff130c79c868901221a6c087813f1b5603fc2a28147228504fe36686890d7a02440689117085210d419783330f51043e34486bd0122130c82984f101fe03443b8842923a210d207fc6cd0d7a02445548dab104633748e086ef0421011e0238cb7017304fc6ad4079807e04fc30240478c5e011c00c80510092212a023c84b028203fc0a990530fd60c3c27a83c3085e0f04023806100f200bc1da88cb22fe185c1d68151021e1c6c31081e103c60ff4611842280f31b34261816d04d64114019882300f213f405c426b8d7a47020b6c09108521af429086cd0d121af48228033065e20942fd41538d7a130c274851c828324a401f813f05821fac35e809109861a6c0a9816d09d2016407f826b0f0a25bc0a083f284d71b3410883c522f5084621490ab006505b60b6813901fe09ac09f8381042108f63bd8d55082a3a1a108c091115d05b682981d8807f34443448c41027e0b040b6803f206e08f4178416d807e1b3431987eb214e401c82582110dde2a5c0b642f1812210a450c8380827f0b043f584c30d36151c80b813f07ce0bc434486cd0c36401c0a342f1827e18cc80b8547058220742ed892907d504fe3588547098644fc80b87eb0d7a0bc405591fd0d9a186c09f83e1015245ec86e413f8d7a0a2a055c0ab027d0bc62a38b2a85b73ce410e42c18d1a4342154c58911a2161207fc2f301fe40ba03dc5f700f502ae0a9802d0d7a02ac71c91808157005c81b84cf02a60bb401686bd01221a6415488ef05e210a40558bbc8553054c35e82c105524602160c1530d7a46041bb800d23ed0aee8a389f4856b01dc2978df8838b071445a8296856713bc4d542ad87a62f3a153c063235d0a861fe87908507177c141429b8bc2314a143c04f221e13ca0bbc53b02ed01f6143807d14e90a1e1008286852b468c23f429398062c841c98b6c85230034302428d8c0a191c71a42898dc22dba143c1fd1449034e1ae80d2850b1bbc88789ea8307089c0c14249898647c2122c2451c8a09247bc4245848a2292141c62f043109b604883a484d748142fa42178d6a1a7417f87851e6a3dea075c74101e603ac6f441a781220d7c56f40c5818a069c7a24015804e005410b42618b5a173c1008cc083070b340ff818284bf32e40024009801213ca128c6e111cd093e10082fb1a7e18c43b7424b8a76327a053c0a7025604b446b400b80b23ffc09f800b1ef508f6744922c84431a14261859f0a3d06f61bb82b0818b06f406242138d9a1932105c36304c107d641d8294838307044fb41db8d06076a0f5d1ff17ad))))) (q (q (q (ReplayFast.packedGroup 6 0x32dc8298a13024a0f3c6e7802514c902768638574812f1b9436e800d17261afc04b408b81162dd204bc0251aae37b40a0408f825a19aa045c6a31941000e00182a680f7000c384406380061c9202ec00310a9016e00191368023000c00840498006426a01bc201075100a68e680aa804b00a41bb802480530094301860102a5009601290d52042009603d805b0d3a1b4c0148377004a012401b8303001a181434e805b0fb6023c172865515f6017422a80d90a9e42b40e7885080bb009404b802906ee00dc1818661151a18bc32a8049001a181435d869d00b61f6c11e8125011e148c02e80630bf60f742d5823f138e26946b2899a80c70cbc6a7813d132a07fc26f405d8d760b9482984e5027633cc2fb87f5217a479a01bc69d00b61b4c07685e50052027404b808f00b60124012869d0bbe19543d1862f0ff2198457d8c31151a05cc075806306662a3c2f191d31946353c2d18003054a06dc01b805d030a058407d4063800602740128049012e03b42ef805b0d3a00a41bb865515f605cc3d18661151a03ac61880370c5e1fe42f2808f0182148c048830f0bf60f743478063054613c42a785a300ba148407a81490662243c6a78185037603ec12380750116165207dccef1cda39bc7418e4108a232b207ac5210fea0cc417e82c881db00a402483770521030634286bd09e2153a04ec1510051025e0148377012d023e0148377011e025e377910f23ad023e01289ff00f7375c02dc0251de610c4217805b081211fa02dc049004a169c54b404980520ddc6ad4029804a024414288310852375a013c2b70681009601285fd0091009602486bb009e00a4172869d01220094013842913d6016408a8fbb09ce1a54394896e804f00a4024802506ee0b9435d869d06620ccc02d8785004e18b47bd91d6804f00a402486bb06620ccc02d8c8a804b1aec01283310666009c02dc689086a473a013c6bb05ca1a743c2807a804b016c35d804f05ca1a7404884290f0a0a6c0e5802515f6009c01840498092021e301809e80f7016c04e40498c0a0ddc07d861b056100a60b183770052027c30240298052058c1bb82e50d7601ec8eb808f23ce08c42fe862f1252021c0248ff90065021e34e8785010d023e1bb91d70d760b9419784d30bfa18bc04785fb0cb60cac14e408f8d3a1a242e283c9010f16647dd407b8d7600a40b182e50d3a01ec02c8087123604c404788712306170c2fe865b0fa617ec19791ce811f01ec0b18029010e04c4172891b00b21aec027869d011e17f47dd408f85ca1a2c0a5808f23cd021e0278087012e17f46c3409780b21aec172869d026a139c047834b09a6052c4b7408f8d760b9434e8231018217dc6ec91d50d29021e02c86bb05ca1a7443891830bfa196c6c3813509ce170c4b785fb21d6473a03dce470053058c1bb80290d763a6a014c16306ee3a6c02d81630606013c172869d061e17942f0807b06ca0fd41f78dbd0fa60724014863508620f041d98033245a110c863810b051e118c33387c90e3e122a03dc5e102c6016c181804f23a60b9434e802701ea09cc104808f012e386c7fc83c51f22048c4df844908ae39a40c491e7046601ec1d98aa907420ebc2238c2308e2123c04390ef01da344a0c4c63517521d2414c40f580b60b9407a821b0696171451585fa812f058c2f0802700b60c0c172869d0412025c7c88aa10b8600cc19790c7016e06242fd409785ca023c4718097065e053434481c70bf5025e019814c804f016c013809709a646fc10d80331005058e17281630d763aac1a284d3060a08c435d8091009e10a4172869d18fe0a6c17285b90049058e1728163068a1adc74d830482c70244027842909a6058c30280bd218e1fa20b1c1db05ca1a7435b83470f0a452c844924100320c2459584e9246905468ee91d681cf456426e40db9076071201ec35d0079027e0068d5a807b00f4051809f09a102fe2a5822109d5027e8d181d3013e090406d81a1069a331c0d381e3017d027e06d81a1069a331c0d381e303a6027c2a580e70d3a06a40b181d502a1058e0d081d3013e152c06d834d198e069c0f181a90c02039c2918091074a1aa42bf8163084200348e481e106920fc4831416383420d3466381a701b615fc25c86a9101e15743ec873502c614120f1c0910d9a083400d81510afe1cda0f0c3d3159507560ea866107f107560d0800d0122091416783d707a612bc56741d38c0202441a68cb8813f02440d0834d198e069c28f868503a613b4297809e83a706841a6851f0d0e331c0d3809101ce149404f830683530754401836a8343036c36f81a0834f02441b78ab0834302441b78ab4833715dc2bf8ada82db1b84038415181220dbc1ae8ab2820f01c436f8106823f1b1c73a40e39ca21bbc16b8f5f047e3eba06ac53b20bd02d605182f8815f1ba46dd408f97ee2ba2038cbb71b3218044de8077015e28b43018c11137a305434b808f016a2b8c1ae8227018a29fc5c0825f032e01c40108be70d6a1b1c261847f0eca38da062c227008a080479440b58c0630444de80b514fe080405a8a7f015e28b43018c11137a3054062876d0dd248c46478c9107ae2f5460b8be70d960532062c091232a2cb205ac091015e28b43018c1102a20ddc07d828519d62f9a057c603182226f460a81ff19261fbc38880af15c6) (ReplayFast.packedGroup 6 0x1a6c1f7801f189a000c368869d08c60154114866718ca0fd463084910c9e17e407984731332311c6218063035e23a2003c03700061a6434b869b000e0fbc02e8035082a102c5e68db10b42130201ac0370d321a6c1f7803500b9001e01b80030d2e1a6c003805d00b6105420580491b61016e01b805d0d3600d6001869700920182003c007006a36d2024c5a10aa500d634d86970aa6168c00140078d321a6c1b280370006103c00385a30d361a641b28037081e02ec003c4490006007c33b867d1b92359c24484af08ae118c0778dc1191a00d401d851d057a15540c9847b033a16fa001c6990cee1a6c33e8003000e00dc024805b0a2e01741f78457095e159c0a5405d8ff6105c2088d9c809300dc00380030d321a5c34d805d1baa154c0248db880bb00dc00380030d321a6c20b8da907de12bc125405b832a000a024c40b095e0fbc6d440078cee19f4024805b18d2146c003405b8d2e1a6c2a7831b0093000c34b869b009231a42d385528093007c62686970d361b4434e8171187204548358c49186a0a74621827b144600da003c6970d362e8a001c0070006045c6284003800e02240248c3d18ba01946328c6d08ee03cc27a86970d3a000c62c87dd22660df4198833300b63152001c173000e31a40248c3d18ca31b423b80f30d321a5c34d855307de0d942ce8449215612940888c550f6e311c0dd8002800f022400f86990cee1a5c34d867d00be2a0418d8117000e00dc207841500c20fbc1b284490a2e05046dc8d5d0aa642ac23b859d1b1a01ec252405b803e06ec02e805b054a348a003c4f51b6200dc6e68481022e35f400f8d6315021a6434b869b081636841b28111215634d46c98247054606ec00385e50c0901ee3db82a500f502260b986970d36054401b86970d36153c07440619b3a36842078c588093052418d8173003e1b4433386990d2e1a74060821900920224030808f0192191c30240c98d2e1a64600869d14ee301c6988b24811f1a5c34e80890d3247e431b80c90dba1a6c34e8be314f2023c45340c98d361a7436e8a7917a610dc0458be3025e242c00f86d10cfa204c40b87c30eee3ad46048997019201c2030c6970305012600f86d10cce1a7434c80c1043209cc18b81730d2e1a6c0248dcd18da35ac6dc8d3d0546103c23a82470dee0b5403085e9031632544d240618d321a6c34e836d0d461b0440987e70dba269c8ab89c8809301840dc8501003e36c46ae8c5d1a5e03cc23b82a3048e0122060c01f0da2199c34c86970d3a061409a80cb0bf2320414b80c11a32140468641358d32062409a418b8d321a5c1e54189803e1b4433386990d2e191c01b83cb0d2e1a6c0c489a5148a273a0c4c69b0dba269c29689d0830b007c36886670d2e04f42fc80cb030746dc4d840f3803e2a040798c4c82e7148c2d481658d2e1a6c2994163883200da0b0c6e100fd032e0b080cb1886091c67a40cb849a032a0b0c01f189a33f41218d2282a70a7406041518a9e31a20a5c6971abe15e208bc69d0145007e08b801f228a1a7434b837b14c61a6410c8d01099a04dc874811b072a35c208bc6770cfe1a5c34e814b05720adc08b414b803e419a060c0c1046905066be840f1aed04f634c81358d2e1812098c367074a0dfc6b88d73104103fe34580fe806f04d40988037028104c601b8135178100de82d8603033e00dc1d4803d004a1794098905b027a2d345648183044e285c06d8197054104f60cf8037075200f401285e50dc22aac113813d162e1f943b9853d15e504f61d480250262416c0fc81ff1402059406d82a0806f067c905813d0dc200dc1d4803d1b761fbc38a919515e500de01b920a827b482c5a6819f075233b45884037806e067a098c62f029604c409e90d8826304c401281ad1591052e09a8bc102831b845a3413d875200f482d8603033e188c0c18b4902620ea482d8025026a180c0cf8b4d1556063c5a341358c02416a098d20b20b61b3c0988135027a2d343118a17178a0ea41058b10827b04d41d4803d0c461b845a48a0103162bca09ad05b0d9e47f2098d01f033d048e0068ccf103a414c1e491388217143c39c408d9d66023413a8ebe81f7274c0ff8c2a81eb02944e240eb8dc2269a06cc0d91265038e1448c0481a700f46f0825480ff327c4b8800d16be01fc5b280d3040203b452a40d380fe2d940698aaf0116204c3f3800d16be03ac58b8b6081a701fc5b280fb01ea18bc0068b5f01d62d8418780ad0d96322c2838a5480ff25c407d80f50c5e00345af80eb16c22cf403b80d30a921ad403f8025155e089c45581f9004a21e418591f10d16322a03fc0f50c5e034c03f854912e22cf40068b5f01d62d8434b80fb14aa0804071810b081248c43f78715232a2bd2085c4311041038e23f882081a725c459e8077001a2d7c0758b6101f603d43178b5922021ab41fd80d314aa080408580e300fe047a085c255040e1b243a240d396c206f40108aaf1972034a07ac0f501f700f44b840f5801a2d7c50280f514aa03ac5b0897119261fbc38a915b15e903d60068a0516be03ac5b0897116ce00f464987e50ee60094557853d15e903b60128aa3015903ae300867916c903663968a3e81831b7408d40978dba2c72045c6dd0dca1b8c5c58091012e1b9436e808a812f1b9436e80970c1e00345c98091007e)) (q (ReplayFast.packedGroup 6 0x1b3403840e98c06039200ed195234a07e400e40e5a3e62dca022c04512e5032e01e8972808b2db4100803d01c6032c5b9889f05be2ac404580451025032e0718b6d040200f4065807f0a96039409284f3079e48c43f78715232a2bda072cb6d040200f48f780e28197038c064c5ad007a04b46e840038006042a062c0030211030e00181de8183000c07240bf8006172a05dc003177902e60018640816b000c1fc40b380060cea047c003202502260018738810b000c410407b80061f6a03cc0031f7501c6001901a80df000c3e940678006448a032c0031fed018600187a280bf000c369405d80061a5202bcb3b152230ac51e8f0f186500e601c844a80ab000c35e8ce10d29004604386e50021010e2cd8036802326dc6af803706ea02b435f805500ae01741bf84d1086e01842a186dd0d82017c44a8abf16ae2c14532881310222dd416f83d51036040c68e87e70ee60c940a783d11ab2010c09381fb072e0c9c115801080c3000c882826e80bf043c8e6819100bd01763f08037136e01fc29c8057086e229c47e40578d3e1a9455f4055806e26dc004805500fe14e44c4870510321b741b98abf0d4a1b0202ac9b71abe00dc1ba80ad0d7e017409d81390266134421b80350a86017c81886c110261da402b83d50d7e134481886c110261f9c02a405fa0a644e43cc8dd90b8e15ba01ac003006901760768037136e000c6af8cb7206202b435f910509a2150c21b86c110261f9c3b4805707aa015202bcaad14a6422c50140559706175a01ad1050159002e001910480132dfc301805f16fe05b45bc807100aa2acc01b800900fe0f5c29d805d16a20fbc24d8b7715f20e941cc8fed00ae152450380350015017601b816d00fe0f5c0388055156618b457c83a505c60e6402e8a590146035202ecc8b030e0e82005c0370a7605b40058a58801305b45bc816d12ea01545bf800900ba018409d81b30b3e1a34183406182da00dc03b803d00aa2acc5bf8a59018a18045bd405f82da2de402a8ab312ea018402e8b69029e01941e7803501f2017a032c05502da2acc01b897500c201745b4814f0a5e00247668a07032e434407883c080c3000c01b807702da01fc1eb853b083e1e843f387c31476326c339833b16f9017e051803700ee0de48d18e04806b05b401b8b7f001200d42cf897516c620e403b8ceb00fd01760b68b7f001241c405c90170d62296450383cf024a028c6e7405582da009452c803716fe25d402f8b770a7e017402a807e80bb00dc0b6805f16ee14fc02e8061004a2964440809116fe019480b810f0d62151c1e7804f140e049423f8dcf07d62de2032c16d12ea00dc03b8b7b16fe2da41fd86c700c70a1c73a405f82da25d401b807700c22dec5bf80630a960a1c02f8b690a5e0fec73a405f80062dfc031854b00ba05b40128a591102024400490170986043c65b83cf140e04946e78b79058e33e40c6805f07ca462c0a3406396fe05b44ba8037004a296403f853b00a901760b68975006e01dc0308b7b004a29640488b7f00c62ddc1168cc700fe2da409683fb00ba443c72840638b3a041a030c60116fd017e1f283ed1975015e0018821074a468c1d0402987aa00da010c0030ff1006e01280208017080c05a4009806e2dfc037816d020e018c00d8065001214bc5b480292281002600d83871102017c03080a3050e25d403b8e570a6e002c275800900ae389c10081fd16f20c4c503400b800611fc00d83870016365c1f38e2704022de2032c10700c60184094805f196e2da414382b512e9018e00d814300c204a402f806500ee018c29d8b5a80cb180c00d80610146267c4da853b127e258a031d1a31bf1015602a860316f1017e00d80a3020e152c0a1806100be1b1c04284f71bde013c06140618036041c472806514e601842a58a6d19a21f2c387806300cd018600d806514e6239449d807700c229b4033918d19a1018600d80611a6e24ec03b806514e614bc143811f07f6180453e406180360194539852f11ca041c521814f00f2152c0304079814629b4415817519a1018600d806514e614bc051893b06f201dc03082871cad019600d807900ca290a03cc10700362394051893b00ee003453d862514da20ac1eb853b1d4100a6014901680cf028c536882b02ed019608385490d6a006c187902280c701dc49d40618036050c03b848700b9017e094812d120901766f7804f0dd6030a02dc3d7006d015610080b48037006c5bf4049807a07fc862401b80aa01c4024801b00b600d401b807702da23e403f83d70a7604ac750401b803600d6012803d12ea0d644a9401b804a015400d86c700421b1407f81d9004a00848298035196d006e300801b004a00dc02a8b6303b202fc2a58ba5095e19943cc90b9074a08e4059849d0161006e033862f004a0174104805f0b32006c645405f80ba083c1048ae91e0a076202ec05d060a1a340a68003060a0b9c186910504e1017601286c700421b1407f807880b701c4370897480ab34ac301800d200901263708b78806b085c2cf4003a346000a00fcc9f025a31c2003c413006d000e0038003006e48642088417083200d42578db0800f0594001c00718d2000c34d869718ba00dc00f8c59080e0124632401f827a1a6434d80070d3a01543d3801f0d321a5c368869d02a6310a02ac5e50d32) (q (ReplayFast.packedGroup 6 0x315a10bc2dd01dd0846088809d03fe01fc097825b05021d5c399805b18ad03be07382111df203fc7848d8f01de0b3404f801101f62a8c13e8d6084270c3c553812f0222062c6578389029248a46b04211828200b409e86e10272356c5498aa3001a3584008854102a63312107c1af029108160e28d851dd5060e091811c829b10a40c1814d012202c41d041ed83da073e21981c502ef3f747a085591fad05a6071857f1839048e0918e4f038a3f32091c1cb03763942076c6e701d900b601680bd839e356a01fc03f041e00340ec803f017902ae78f8fe102d2443c72a403f8a8e00fc35a82490d6100fe01f8603015504767e88e55038e3f62055c09f007f009401f405581f63c2201fc03f015632ca01fc03f0d121a44091403f807e083c2a38219202e331c02784c300aa04741e140dd98521b845c740ab841e405c10280dd0b5616bc0558177178647fc108417781ba19c410281250122083c2a3803f098616ac17b876d0dd216bc80b83cf0c3605dc365805482ef0f642eb40dd841e405c1e78205024a00fc04880dd02ee373c85740dd81ba31c2108c13300b200fc75e844f1c91037610785470d7a331c145820f0a8e405c06e862d1d3e12bc44d87910b1a473a107c02d0021082658b8148840b081435884c309e20f3c65b8208841b427c6b04209802202446388ed7150508163588cb7007e08120f6c1ed1fbd03961018cc101c907f67028f21037a3c720fdc66100bd02b60688129015907b67f185591e85078e3658a2f0e7507862d7814102a604e46fb8dc283bf00441008d5683b705e40d041d58dc201120e9c08b09d9073e0068010806f107401b41cd883e00da0e5c407006d07262068036838f102c01b41c5881e00da0dec411006d06ee20a803680e701cc01b41b9882e00da0dbc53b006d06d62048036836714bc01b41af87f600da0d6c555210100262b48008834f15ac00441a18ada00220cfc4ff0011067621e8008832b10e400441938b1600220c8c4cb0011063e3668008818717840614003839a000a055c059015505f601e817c831b00f469840c5818a48820c5c03d0645062601e88b0830b00f412b4183807a10a20bbc3691a7d05761b4815c82af00f40ab40c5858603120bac03d0b7505ce01e8f2682e317b47a6416da3fe1922087c6e10999043656688f081e725ec52f8b8d15fe34c45ca40b592fa283c5ca8b011b7632fc8ad405384063a9c072402d805a356c01b85cd016a00846b08c570fda1bf40798009021a05c409c8053211a12540b68a9320a6043c65b8141221e37f40f68dc30f3a087a0b6c0b5005a315c3f686fd211a125408687e50faa356c0b6880e82e300846b080f30012043405a802d1ab600dc0da8171152614ec83e4171821e446c65b410d816a00b46ad85230a8a41f454940f380421b3403d8d5b0a322a4c43b84210b1602d40168d6118ae1fb437e80370b9a04e41f78453092a16a429184d105f2355c01291a3026a03ca05acd5b006e0f3c1eb8390808f32a4097402d9ab6173401686cb0c46054c0a080b500f6011c0b88d57004a0434148828d0c8e17041328f02805b07e40a98141005a355c0b8c20101cd00b631780b50012043c54984bb006e0f5c6b09091024a128c185807b05ce04e4029802d222505b62b885a882cb2a8c6b0415383fe039a0a8c49b006d053e100809c829b09b4214414b832e11fc02f40818e76017a00ec76901020072008c0111df903e600880f880af004402b40fb802203ea029c01100a505260088bf0828f004426f414380222f1a0a0c01121ad04f60088978827300445ee413580220d9a098c011112504be0088b02825700445c4412780222d5208bc011149904560088abc8223004450840ff80222e7a077c011167503b60088c2081a3004454840b3802223fa056c01112290276008897e812f189c22b89fa8117131400440118d7e00446ad403581a20272008c00d136e004404580910069022e008803501da02cc08b80ad0116204c3f38097178643f401b40ad822202b2059c0970116204c3f380290bad025e04b8526815b004401a808b10261f0c01b80ad024e0022056c0ff0021025e04b80ef0021025e0598115086e022c409877701021da4408830f089200440048097003a04ac05684bf0b5e16c436e86e51226060482e8911233615842be81bb05560e7c2168d9f0f0104ae08a84370116204c3b48097232a08040408011003a04ac01f88dd022a10dc04588130ed21daa095c4370116204c3b48115012e465410087c3006e00244c489dc812f025c0928437022a022c4098d9504021b744b54097886e022c409811501661f9c09782010256025c278901d002104be21b808b102602cc3f38c910dba2ce2095c3cf1936259a04bc4370116204c3e180370012262404b4127931238f208bc20122b1045607688bc82231fac008410b8ace0022084c77d001102b635187268023384c0768011015a024478988bc815b004435f80ad0d96188c2688c8b117a3c4c70940119026022c00841078c46017a081c3d3006d03fe31780b481f30094098407780ee00da06ac037055a03543e3867110cd03ce1d28d4e81d33f547e785591e7d039610182fa819727fc01b4045819631d4072804514ae009455889730c02038c113859f04bd011607480450c020392078c00901df) (ReplayFast.packedGroup 6 0x282056c1c90c1102963708bf280230044006807f0dc2180c5f9401180fe03ac0528c9f00fe31e4006801106ee01fc05686e1001a01fc56c860117ea0e2c58e40a5801a327c052816114e2269c473820105f618043b680af17e902b600685490d6a06440c98ee6814b003403f834d0122014466380a4815309845fa40a595a60d3c535403d807a016c127405580aa069a04fc085043102766f781c51dd5026e21480608133051450f405580aa03a2028c0250132014436f803d01490266028803d002225dc008921280a300343008051074a3f1404c823b000a0e9402891a31c9a026c00881c51f8e19940ab8118813701441d285e5013208ec0028fcb00a2468c7268fc5038a19647e34099802232d2028c025001a180c00680510c02100a028d1a3029a1c34058803d00a200fc54c805b00ee0dc472740518bca0142016ce051ca2020c27d80e2802300340088025005a331c8d18a9b0162053401e81b300ee395c2a58a99010e1c3402d81a91c9d022e04580991cbe06e47f84099836a071c731408b9fda39740de8fe8802300941d2802d004a00440bf814d03f5014e7268fc9037a3f12008c02d0022468c0a680528023003404591a30021022e006802d198e35d40ad808b0dde2cba045c02d20d2079c045803d000a443c0ab408b801a00b48e58cc71aea056c045854b1c72468c0a6807b03ee39747e181671e45022e887816a805b0034300800d004a0e948d18cc7005a152c923816b00a3468c0128050805b00348d18025198e00b4028c0b108ba00f403b8e50805b00348d1814d004a0e94663808b0132049402883050f221a4c34382e7197205cc0d281ab0b4600245519113074a00b40478661115900b6491892f124200b448c409986120ba40ad8b2e80a300348d1814d004a0e944c68d89193a08e40b9836100a247f43fa83a51d5209a445690ae8117467c00640659a0a003202bc1a503b1015621981c702ed014e2ef805e808f01840c140218c02003200ed00b202a06f47404011829a47f2006c09f001a355c008801d027200a401084d1001a050a010cca9004100360068047007e0bbc01280fb074a134400d8fc480430074010862f00a600940d88c8a80a7134404e88c1003a049c0088029027a04ba010c053025e003400e84d10022044407688c104060b840938011004200a410640538222004400e81270166026c04e81ff005202646b08c570fde1c4c140825b025d00766ad801d008e014c1c084d1001a35e48684053801a00fc0cb88030036053200ec00d007e007417784d1004a006c316818701f60e94726807701cd00760a080551ac2134400e801100a602cc09588c080a71b8402a8d6109a2007400880d11e1202b402940558282355c080801109a200740a485ad01ca04a46e1401d803a003401f8d57240a04ec924801b060d00766ad853500ca022c00e8055232a1db437480ef02020bbc02b401d8dc20072045cca90039019605490bb008e02140278430803b0034023803f008a03fc097853500ca00743e781b3197a03c2032c535025e0b8407f800d007e011409880470022044410182f503661db43b386e90ee645c43e69027197a04540c7808b129a02f41e784f1026603bc032843b006235840ca81db071903be1048010817b04bc76b8110808f356c077804705de1344008814f01de0bbc05e811709a2011c05490bb079e050a08bc047004203bc0088141040613441708cd51ac103be6ab811701de050208bc00d017a355c13980ed84de00fc00d40bd89a2011c0a3811701da00440068dc3027200a405e90d103020664673804f2361051e07680111aae054c0938147025d054e6ab80ed002232a40a7c139028f00a40a1c01101ce04f60ef8d1c822f05046e180ed02720044014809b01da0044006803f027a054c0a1808b022e10840d0817903461cbc398873304ba175462b82810b56358412c87b2828700440148153013607846b081af0292471c6d3842104b21ed46fe413583863d144264117805233946fe40ed81da0504076811701ce00440a98d6119221fbc388813501fe01dc02441359ac200440a98c910fca45c43b986e1026a00941098114826b370c6b080111aae04ae0948052822f003401f8d5b027a083c080c4af0c8e17046fd9067027d03ee09a802501a223041c9811681db011c07680fb1aae004408086cb1ac206340734101999e003207dc00d004a0e9440180250d1a0e845fb810081db0034008803f026a00946ab804701f603fc0a18147031a358430880ec81f7011c0068135004a00fc1c98045016606bc0a4800d007e01146ab8011013a077c0c691951ac21d9c30887d501f6157c09540fb83ca03ea086ce571fa6071c7ed40fb807e022c0ce803b033a022c0854099a0020032016c52903ba4162006c0fb021a026403f80ff118204bc016813d1ab612e4354800d002205943e087cb22e218ec38a85ad0b5e05246b08da704b21ec40a7813482cb00b4011813c829f0034008812f01322304048814f2329043607d807f1ab6003402d801081f72a4c04c8d5719520b840f4802d10ba04f207cc7750315026604c80ef89a203e205ec18f0b6d026604c814101ce1b846ad82cd001a004407d8ca9112e059204cc0bd013a044407781ff025e085c6b082110132356c31684af08de11ac1e78421021a)))) (q (q (ReplayFast.packedGroup 6 0x14404f8007234603b40098087002a053424e8085216e485a00ac23b047208943cc81828027468c316814d00bd001e8d1800700a2028c01083a5023a01dc728845d1c99001e003801f074a001402880a3085202c47268b2f0376024c7e140078b4e0016003811901da001401640078cca0052002c0150b4a00ec00a866501da04440948051006200140d780870dd612bc10c800707de1e6409d823900261f12002c00502320752018c03b002a199407f868501da044408c812900a23f6c01a8031010e1bac10c808d01d23d7a018c0ed02323f747ed80ff0d0a04a400284f90afe3c745fc8008802b01440518087003e02cc028803b002a014c0878004802b445c00a908711c20134017803080a73d840e48f5e807704a402880a3234600ec08c80510166007c00380870cca196407f802d0d0a04fc1f7879905b60e9424e80b100a500ee09480210c5e036a01ac2f3000e00d409e400782720432002c05110c6001c0788004800f00140038665003d001e002805110c6001c0e480b3116e3f32002c111010e00145cc80c301fe1a0401d82cd010a28e201dc0ff000a309406180511516045457685cf0eda309c10088631f6203940c240058186014443180050076033c028886301860b14043811901fe00b408a813f047220ec3cc8019205e04e40ba403b8076030c0288863000b0014113806500a2218c0618087023203fc08a8ae1148e2bac0d782010dde3d7a032c05110c6019432c814080cb030c0288863000a025404185ed1a4100ee094823a805b00b404c86eb003e00ec0e480071f9900ee027802d81320144043802101fe02cc3428115003e196432f8139007612d4112806520ae1e647c88005075644fc8c2815f043a3764029810b03fa00b424e831d037a030c0cd8fdc80770264059801f027203fc34284ab08ae00ec08580c500f239640de8fdc818b0084059801f013204e407f86850852118c08a808700a20acc04f808d808a10a424e8c81018a07d4046805313d20e5451341418166007a04cc0990223044407f409981e2026432c801f1fb602cc0e5804f1fa503c6332801f016622dc7e981cb1fb5026607f81150d0a02640598141003e030c08681430956115c01d8fe501e2042a0a1c0990166007c086865f01fe04540a084b5044a019482b817b0fae0eac188895681333f9c043805105e61bac00f86670c5e18b41418ec71ec21b640a886230131050624f883b02e902ce0a080b31fb505060e481c51cad04f63c4801e827700fc9234139827239440dc8fcc827306d40de8e4e826742f41a040ad826602b40b181c91cbd04ce7308fef037a3fca07bc0a1149e2992056ce63038a3fc201ac16303923942017c10501fa032c0178087241100be043802e803b007401a8e7703923a1201ac163038a403a017c10501fa032c07b8035005e006410a40798ae615fc068406b80d602b4459406b8bde18240de806a80cf01e40338bfe80f3352c17f807882632a6402d870c825f01fc02d810316a5047e06186e10dbe25da006c11f0019044e089800c825708b400641299a6e0032093d223001904966d6800c8243408c006411d998e003208ccc830019045e362800c822b1adc00641118d660032080c6c7001903fe28f800c81f7152c00640f58dc2030a078c57f0aee26aa008c01111d903be0db805b039903b602880a281d70034176802b0d6e08dc1a39135224103a649c80e7935a080c49140ab88ca017a049c55b1d16003436180678bb2019a00fc0510146007c8d18d17015635fc02f81830bba3a2a00fc00d00a2028c073803f198e007c7f081b7193d007e00680510146039c663803f23460474049801f1dd9039e0068051014606fc8d18e55001e33cc0ac8f191dda04840b78fe101ce152c81681d881cf003435b8051014635fc176805d234604742ec836481cb06f47d7401b8036014206ac76d184e01dc0c240c3804603d2014c3a5036e0fbc0588fec8047021c4e480e700522514431802301aa269c01f89b30366030c07240d58052021c4e480e7133a251443180d48053003404389c90046039c4ce8051004a00a42cf83a5007e02c44d383ef036e3fb2011c00d01ce26742a4854b1366269c08180230f8e1ba40748603139103a6006915701d1039e006860301d6251407389c881d703b44d3862d001a01442cf854901d503b60068051007e167a075c00d234606dc23f879081d318044e640e781ce269c09682ef014625ac02d8c97031e0bbc051807112d63854074803f134e016c68e40e9801a25ac17082ef0146260470a82f50ece1dcc3b686e9125e26cc30f895d0d6e425c58b89d10cc62732073c00d007e26cc0d980f50a960a1c23f807a81cb26cc0518f1912ba0de487940c39302267406a89a7007e26cc0d980c30dce0342061c00d0d6e0bbc116800d0a960a1c23f803f136626740148601139a06bc7fd80c31eda434470a40d580520352068c00d0c06306c0688c711716271403b815d14662a0c0c6800b183d03460068051004a468c1d289c50b3e0b6403b803f193e1b1c05ec1b71cc502ce0b18e50815f06cc07140a9807e0752050c6e1221100460b089a7001a02840b08ad9002229c4301860101522fca008c00d002213d42cf8050814301fc075800d0c060094048801100fe3b84128816114e208046ca81b300ee) (q (ReplayFast.packedGroup 6 0x18e42f2801115762b9c1008bc300360e9401f8aa515ae0e4c02c4011801a000c00480550bca18dc0088ab7003204dc6f88239074a18fc01b4019956e006c1d2803f0c7e016456a40118c4600340fc8003004e002402a81ff0402004409b801b074a00fc4f3805913c62792008c5e50c6e37c411c83a5002203dc01b4011803600fc43c9245125248fc18580111bce016c2c7400d801a000c2f2883b004e0024377801900360e9401f9245010e3bec2c78131011500660018012801b000c02a86392346009c00480870bca0f0c71380571c46125c11c823b006a06bc0da801903e600bc06f8e2100de07ac01f8adc800701940068025010e086400481b7036600e4001816f037206f476c8f65002e352a001c0650006003404381b7036600e431b85e5004a0864311806300ae00b40eb8e1f0cce1b6c4048e2880730094025806701ce00fc01c404b80fa00fc270844a801b019400186390dae18dc31180630012003403b804a801b003473185ed005a38da025c025010e086431b862300c600240398075005a205402581711ed9012e02880810bda012c3c38faa81033df43c38f7480eb00242f280ad1fe23d8c33285ed1f6a3e543c38c811f49019e0128939007e24da032c00b0005018e37582d70ccd01760d781b31ce900de72f80078bda38ba001c0090c7246a40018037007e2c8c03b81b3000d015e70b85ed1c4500de043802517861b845c780c900fd000e31c802517861794043803701ba1b840014037810e18e48d480251786002435386370c5e1b845c780770b5a0804069803102fa17b43b6876705961ba4376863b0cce174c25b8495079e015c2759101006d015631c86e100aa0024043801b23460c3c1d2805d154625f202ec03f00fe0c3c2f2822700c604c403b81b71cd6017471b4063807e016403f405f80ee06dc0048e6280ab1b8402a8639178618dc0438a5d061e1a9c2f2893301b2017c4eb8df104720e940508a49031600243bc8f950de2081c0de81c91c5e1bac7c9405f810e0c3c2f2827303121abc0ff8219035e071c0de8045001200fc7a68f6900bb482411c405980ee02f202bc03f00b601fa02ac2ef00a70c3c0094051857e42f2000c0670001000e00180b4809b000c079400d801a0002025c1130001011e0018c988083000c696403b8006373a01ac1f1000100ce00191a48063000c8ca402d865e0002013c1170001007e00182fa802f016401f801b003e021c00b401f834a366a00bc01709ce007c0c781a108b6212a00fd10f003e005c013845b109611fc22381c90861009e00f80170c5a009c0d5846a8057049c03c801c804f00fc0ec8135024d007e00b910f09ce041422b8461101221f404081a0802f443c01f801b09ce3e9c47b81a50342005c02081e300c1005e2738f7b07923e9c7448799221e008400f922d03f6005a00fc001022e07c48a5803300b9005e0008799007e443c6cb811709ce006c7bd83c91f4e3a24679922d00d601740908107010a0ca404780ad03de01d200ac0250749004e1bc8000801f074c02b8108801304040004007835e018a002c0010202032a001c34d0003001c0488001023a00840168429008e000c000811d000e0014010802d010e04ac04880511d160fbc04e84af003d000e003809100020474010802d0852021c095808500060d9400490b702b2009a004c001010e001c095800307de0d940288009014e024408e8021005a10a408a802b142a00c409f8691002e003c0e8816c801f001c0488001023a00840168429010e045432990c3017e0d02004c0070122000408e8005004200b421481150076003c00980350096320419c81830b42197c32c84af095a005405c80c1087e162434780088097004c003809100020474010802d0852021c028809f093900d6000811d000e00840168087025601443d38034802700ec000811d000e00840168087025602443328013216e05641b28182807700ec009c00700020084048811d005a004a01dc001023a001c0028021005a021c095809100a208642d38183004e00d6015849c804f001c40a802720cd00ae043920907de098c09f4017800e0454000811d01c202dc0448340800300840008003a346001c0488429008d00060018007010e000401f809100a2013c1f787a7241210a42248e1d002e32d405590bd20ce08dc1348de31c86127472682af2229005e0038091009e004e21480848003000c00280130a1e005c0038091000201b40028051003e060c04982048027021c0018013002f001400381c122dd004e0038091000201b401f818300260fbc22d805e8027001c66e809100da0014028801f03063a2c00b850b02aa004a00bc0070122081200ac00701220152009c0070122004c0d6810a8007001c0018091005a026a001c007005a00142a681150122005465a800300560bac50a818309c602ea001c237006a001c11b8003000a153401680eb001e001c0488a310212060c6ec81ec800700142a68015003e001c01681150122005c50a869103060fa401a800f02b2000c08481cf01c2094a01ac133000d00c600380cd218e40f2016c00705a640dc06780cd0032005c11b81592231005600380910d1610a407e804a800f0014003921f00a2028c00380c7003e021c0918f19037e00fc06b401383da067a003c021000e047c8d18087029a) (ReplayFast.packedGroup 5 0xa60038042804f001c1ed4023800e23aa00fc0071531007600383ee8037001c03f4019800e2fba009c00717e900360038ad88017001c5f94005800e2c72001c021000e00040078003000a080403f8aff00621db4374805b199601340058a0c800b0084000897a800700040108b8c8003001c00780130002000c03f8087172604b43538085000e01fc365818f15fa2e3c25d80330b6618ec3b34003810e00040098007010a002414a81b7014900060038013001e00040618087146e2fcc5c9811b025a0b3406a801e80031b8404380070026003c266800d00a62adc096801f0ede1c1408a8219000606dc836818f0032002432c8edd221e0004002401980123dc2009c007002601fc370800f0026006400389a68033001c03f8ced1639004e007805b036e2e12007c00f0dc2030c0438e11000e00840098a711516016c2d68019036e2f7c0038a710e56004200cc007002629c402d800f13c201dc00bcccb113a0122009c6e1001f003c0438a5c801f008452f8a65000e16b4499807f00b6003c5c185d70fde1c443f686fb0fca1b242e682190d4e000c2f8822300ee06dc0778185092a0b2c0048f69009e01aa008c18f0109003e003862f00fe00240db814a801b0584003c009000e13ac00b84ec800f001c3458060800f001c004800d03a5001e0078013000e468c010803f00120034276802b0d1e13240e18159109a02dc248848d015a0c8464085810022006400e83930036259200ec97b003701dc0d98cd680332cd41c98b94802306bc0019011201a058c73c400f8026004400391a30042003c01f80d1004603ec2d48ed5001a049442684ed016e1244246868f0642088c6408581003230bc03b805c803303ec01f8019015e01dc66b4019897e1ab40d785b30be61fdc38581b30a05004e00391a30042009401f804501c6004c07d85a91daa00340928005109a13b41e780b709221234345868f015a0c84640858103aa008c5938a7918120a7c10582931a22289a009c00f01520342008c00f0ae2049c06880790151003e2ce8007004a00fc01082d123463d3c88f8009001e0044056801d019600ac2bb8169079e01145938a7901860a7c0438292802300242ce82d11e9e12642638aa900f5003688780170009001e01f801b0025000e04380550006179400680550006001c03680770026006c01f83a5004e00244a789550162016c056808b0052025c1b2868f100100363708aba800f000c00480550022468c0068087000d003600d83a5016200fc73181b7129d001e31c80550006003400891a3074a179431b8959026e02c46f88e5f0472001a008d1a3010e0034001800900aa))) (q (ReplayFast.packedGroup 3 0x468c012870d00bd003603b81b7002e0fdc038800b80120a52002c001002a468c012801f074201a2001c0030022021c07a8001004a007c370800b001a001401480f8802300048d18025010e007400880b1000e01dc0db8013801239aa008c0f5001f000400a91a300bd000e07a8001004a100c00a91a30006021c03b8019003a009c72e40038002009420180152346021c00e800300ee3972001c1030045000604380210006000400786e10025003e016805b001e06dc096802f002200c4170804680630004007803b13f100be007812d036e00b40008041007a2592016c001184a1b840014007800e04c2015c007025d) (q (ReplayFast.packedGroup 1 0x7401580091fd900160438001234600940588007036e01dc009801d001601ea001c0210006001407a808700020094008805b001a003a008c001002a) (ReplayFast.packedGroup 0 0x3000200548d1801b000a0e8404381b700f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36503 : (runProg 6 (evenMask 217) (s36503,get4 s36503 0) p36503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h84 h93 h94 h96 h99 h100 h110 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u52 := (R u116 Z2666 116)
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36503 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7808,(R u1 Z5 1)⟩,⟨Z879,(R (R Z5235 u96 96) u100 100),Z879,Z879⟩,⟨Z1788,Z5805,Z1788,Z1788⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6751,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4440 u96 96),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5397,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6068,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z6875,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4990 u96 96) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R (R Z5517 u93 93) u96 96),Z1322,Z1322⟩,⟨Z2207,Z6362,Z2207,Z2207⟩,⟨Z3359,(R Z7181 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z609,(R (R (R Z5126 u84 84) u96 96) u127 127),Z609,Z609⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5631 u96 96) u127 127),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨Z2415,Z6554,Z2415,Z2415⟩,⟨Z3608,Z7589,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z916 u84 84),Z5271,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1871,(R Z5852 u127 127),Z1871,Z1871⟩,⟨Z2771,Z6798,Z2771,Z2771⟩⟩,⟨⟨Z270,(R Z4490 u100 100),Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z5425 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2052,Z6130,Z2052,Z2052⟩,⟨(R u57 Z3020 57),Z6948,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5063 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1361,(R Z5553 u93 93),Z1361,Z1361⟩,⟨(R Z2241 u99 99),Z6404,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3428,Z7253,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5150 u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1579,(R Z5658 u100 100),Z1579,Z1579⟩,⟨Z2485,Z6610,Z2485,Z2485⟩,⟨Z3653,Z7634,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4171 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z972,Z5318,Z972,Z972⟩,⟨Z1920,Z5968,Z1920,Z1920⟩,⟨(R Z2848 u56 56),Z6828,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4645 u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R Z5446 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z6192,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3095 u52 52) u58 58),Z6983,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z488 u76 76),(R Z5083 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1388,(R (R Z5590 u96 96) u100 100),Z1388,Z1388⟩,⟨(R u12 Z2261 12),Z6448,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3505,(R Z7355 u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5173 u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1677 1),(R (R Z5701 u100 100) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2544 121),Z6658,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3707,Z7723,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4299,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1047,(R Z5348 u96 96),Z1047,Z1047⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,⟨(R u120 (R u116 Z2917 116) 120),Z6851,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4926,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R Z5480 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6254,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7102,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u12 Z1404 12),(R Z5612 u96 96),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6512,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,Z7527,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R Z5207 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5759,Z1743,Z1743⟩,⟨(R u116 Z2602 116),Z6720,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3757,Z7759,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R Z7823 u99 99),(R u1 Z14 1)⟩,⟨Z895,(R Z5240 u96 96),Z895,Z895⟩,⟨Z1820,(R Z5813 u127 127),Z1820,Z1820⟩,⟨Z2731,Z6756,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4450 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5408,Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z6082,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2958 121),Z6903,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z387,(R Z5020 u127 127),Z387,Z387⟩,⟨Z1338,(R (R Z5524 u93 93) u100 100),Z1338,Z1338⟩,⟨Z2216,Z6370,Z2216,Z2216⟩,⟨Z3376,(R Z7208 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z621,(R (R Z5130 u84 84) u100 100),Z621,Z621⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5636 u96 96),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2427,Z6568,Z2427,Z2427⟩,⟨Z3613,Z7593,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4119 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,Z5287,Z938,Z938⟩,⟨Z1888,(R Z5859 u127 127),Z1888,Z1888⟩,⟨(R u126 Z2807 126),Z6803,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z293,(R (R Z4511 u100 100) u127 127),Z293,Z293⟩,⟨(R u7 Z1141 7),(R (R Z5430 u93 93) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2056 u56 56),(R Z6142 u99 99),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3030 57),Z6953,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z452 12),(R Z5068 u84 84),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1368,(R Z5561 u93 93),Z1368,Z1368⟩,⟨(R u12 Z2246 12),Z6412,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3446,(R Z7265 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z683,(R Z5157 u84 84),Z683,Z683⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z5668 u100 100),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6618,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3663,(R Z7668 u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4191,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z978,(R (R Z5327 u93 93) u96 96),Z978,Z978⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R u120 Z2854 120),Z6834,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z318 71),Z4702,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1177,(R (R Z5453 u100 100) u127 127),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6202,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),Z7005,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z493,(R (R Z5089 u84 84) u96 96),Z493,Z493⟩,⟨Z1392,(R (R Z5594 u96 96) u100 100),Z1392,Z1392⟩,⟨Z2274,Z6460,Z2274,Z2274⟩,⟨Z3512,Z7491,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5182 u84 84) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),Z5710,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),Z6674,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3713,Z7737,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4380 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5362 u100 100) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1972 u110 110),Z6014,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2939 57),Z6858,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4952 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z5497,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2177,(R Z6268 u99 99),Z2177,Z2177⟩,⟨Z3317,Z7129,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5113 u84 84) u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u12 Z1408 12),(R Z5617 u96 96),(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R Z2344 u110 110),Z6520,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3564,Z7542,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),Z5213,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,Z5768,Z1756,Z1756⟩,⟨Z2629,Z6726,Z2629,Z2629⟩,⟨Z3778,(R Z7769 u99 99),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R Z7829 u99 99),(R u1 Z18 1)⟩,⟨Z908,(R Z5245 u96 96),Z908,Z908⟩,⟨Z1827,(R Z5827 u127 127),Z1827,Z1827⟩,⟨(R (R Z2744 u54 54) u61 61),Z6771,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4463 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z5417 u127 127),Z1118,Z1118⟩,⟨(R u71 Z2023 71),Z6092,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6919,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z404 1),Z5047,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1346,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1346,Z1346⟩,⟨Z2225,Z6378,Z2225,Z2225⟩,⟨Z3384,Z7223,Z3384,Z3384⟩⟩,⟨⟨Z632,(R (R Z5136 u84 84) u100 100),Z632,Z632⟩,⟨Z1554,(R Z5641 u96 96),Z1554,Z1554⟩,⟨(R Z2448 u127 127),Z6580,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3633,(R Z7598 u99 99),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,Z5296,Z958,Z958⟩,⟨Z1897,(R Z5868 u127 127),Z1897,Z1897⟩,⟨(R u126 Z2815 126),Z6810,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z297,Z4590,Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5434 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2072 120),Z6152,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3034 57),Z6961,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z472,(R Z5073 u84 84),Z472,Z472⟩,⟨Z1373,(R Z5575 u93 93),Z1373,Z1373⟩,⟨(R u12 Z2252 12),(R Z6424 u99 99),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3455,(R Z7273 u99 99),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),(R Z5163 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u64 Z1615 64),(R Z5678 u100 100),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u57 Z2515 57),(R Z6634 u99 99),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3672,Z7693,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4206 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z987,(R (R Z5340 u96 96) u100 100),Z987,Z987⟩,⟨Z1937,Z5990,Z1937,Z1937⟩,⟨Z2863,(R Z6841 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z322 71),(R Z4730 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1199,(R Z5463 u127 127),Z1199,Z1199⟩,⟨(R u121 Z2126 121),Z6212,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),(R Z7018 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z519,(R Z5093 u84 84),Z519,Z519⟩,⟨Z1396,(R Z5600 u96 96),Z1396,Z1396⟩,⟨(R (R Z2293 u76 76) u100 100),Z6476,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3524,Z7503,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z5189 u84 84) u127 127),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1715,Z5723,Z1715,Z1715⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6686,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3719,Z7743,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4408 u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1075 u93 93),(R Z5381 u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z1977,Z6028,Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6863 u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4966 u93 93) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1290,(R Z5508 u127 127),Z1290,Z1290⟩,⟨(R Z2187 u110 110),Z6284,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3321,(R Z7145 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z562 12),(R (R Z5117 u84 84) u96 96),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1412,(R Z5621 u96 96),Z1412,Z1412⟩,⟨Z2401,Z6534,Z2401,Z2401⟩,⟨Z3570,Z7563,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5222 u93 93) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1760 u100 100),Z5777,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2635 u52 52),Z6739,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3784,(R Z7778 u99 99),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z912 u84 84),Z5260,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1836,(R Z5837 u127 127),Z1836,Z1836⟩,⟨Z2761,Z6794,Z2761,Z2761⟩⟩,⟨⟨Z247,(R (R Z4467 u96 96) u127 127),Z247,Z247⟩,⟨(R Z1126 u94 94),(R Z5421 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2035,Z6116,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6925 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5058 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1353,(R (R Z5541 u93 93) u127 127),Z1353,Z1353⟩,⟨(R Z2237 u99 99),Z6390,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3390,Z7244,Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),(R Z5142 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1566,(R (R Z5646 u96 96) u127 127),Z1566,Z1566⟩,⟨(R Z2452 u127 127),Z6592,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3645,Z7607,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4142 u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5306 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1902,Z5958,Z1902,Z1902⟩,⟨Z2836,Z6818,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z305 7),(R Z4619 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R Z5438 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6180,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3058 121),(R Z6975 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z484,(R Z5079 u84 84),Z484,Z484⟩,⟨Z1381,(R (R Z5583 u93 93) u127 127),Z1381,Z1381⟩,⟨Z2256,Z6434,Z2256,Z2256⟩,⟨Z3491,Z7308,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),(R Z5168 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5691 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),(R Z6642 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3690,Z7707,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4251 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5344 u96 96),Z1023,Z1023⟩,⟨Z1954,Z5998,Z1954,Z1954⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6845,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4907 u84 84) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1212 120),(R Z5472 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6240,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 Z3221 64),(R Z7088 u99 99),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R Z541 u76 76),(R Z5098 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1400 12),(R Z5608 u96 96),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2310,Z6500,Z2310,Z2310⟩,⟨Z3531,(R Z7515 u99 99),Z3531,Z3531⟩⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u96 96),Z5198,(R (R u80 (R Z807 u76 76) 80) u96 96),(R (R u80 (R Z807 u76 76) 80) u96 96)⟩,⟨Z1728,Z5738,Z1728,Z1728⟩,⟨(R u116 Z2589 116),Z6708,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3737,(R Z7749 u99 99),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4422 u96 96) u100 100),Z164,Z164⟩,⟨Z1082,(R Z5389 u127 127),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6052,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),(R Z6868 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4983 u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1312 u58 58),(R (R Z5513 u93 93) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2196,Z6354,Z2196,Z2196⟩,⟨Z3328,(R Z7155 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z599,(R (R Z5121 u84 84) u96 96),Z599,Z599⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R Z5626 u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2407,(R Z6544 u99 99),Z2407,Z2407⟩,⟨Z3577,Z7580,Z3577,Z3577⟩⟩,⟨⟨Z864,(R Z5230 u93 93),Z864,Z864⟩,⟨(R Z1764 u100 100),Z5792,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2646 116),Z6744,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3801,(R Z7798 u99 99),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,Z7809,(R u1 Z6 1)⟩,⟨Z882,(R Z5236 u96 96),Z882,Z882⟩,⟨Z1790,(R Z5806 u127 127),Z1790,Z1790⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6753,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z4443 u96 96),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1103,(R Z5402 u127 127),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z6072,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6877,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5000 u100 100),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1328,(R (R Z5519 u93 93) u96 96),Z1328,Z1328⟩,⟨Z2210,Z6364,Z2210,Z2210⟩,⟨Z3372,Z7202,Z3372,Z3372⟩⟩,⟨⟨Z615,(R (R Z5127 u84 84) u100 100),Z615,Z615⟩,⟨Z1459,(R Z5632 u96 96),Z1459,Z1459⟩,⟨Z2417,Z6556,Z2417,Z2417⟩,⟨Z3609,(R Z7590 u99 99),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5275,Z917,Z917⟩,⟨Z1876,Z5853,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z6799 u99 99),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨Z271,(R Z4494 u100 100),Z271,Z271⟩,⟨(R u7 Z1135 7),(R Z5426 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2053 u56 56),Z6132,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3021 57),Z6949,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,(R Z5064 u84 84),Z436,Z436⟩,⟨Z1363,(R Z5555 u93 93),Z1363,Z1363⟩,⟨Z2242,Z6406,Z2242,Z2242⟩,⟨Z3433,Z7257,Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5151 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5663 u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u80 Z2487 80),Z6612,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3656,Z7639,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4184 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,Z5319,Z973,Z973⟩,⟨Z1921,Z5974,Z1921,Z1921⟩,⟨(R Z2849 u56 56),Z6829,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4646 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R Z5448 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2112 121),Z6194,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 Z3105 116),Z6987,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z489 u76 76),(R Z5086 u84 84),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1389,(R (R Z5591 u96 96) u100 100),Z1389,Z1389⟩,⟨(R u12 Z2262 12),Z6452,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3506,Z7357,Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5174 u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1678 1),(R Z5703 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2547 121),Z6660,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,Z7733,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4318 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1049,(R Z5350 u96 96),Z1049,Z1049⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨(R u120 Z2920 120),Z6852,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4939 u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),(R Z5487 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z6256,Z2164,Z2164⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7110,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u12 Z549 12),(R (R Z5107 u84 84) u93 93),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨Z1405,(R Z5613 u96 96),Z1405,Z1405⟩,⟨Z2332,Z6514,Z2332,Z2332⟩,⟨Z3550,Z7535,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),(R Z5208 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1744,(R Z5760 u127 127),Z1744,Z1744⟩,⟨Z2611,Z6721,Z2611,Z2611⟩,⟨Z3763,Z7760,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R Z7824 u99 99),(R u1 Z15 1)⟩,⟨Z897,(R Z5241 u96 96),Z897,Z897⟩,⟨Z1822,(R Z5816 u127 127),Z1822,Z1822⟩,⟨Z2735,(R Z6757 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4451 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1109,(R Z5411 u127 127),Z1109,Z1109⟩,⟨(R u71 Z2013 71),Z6084,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2959 121),Z6905,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5028 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1339 u94 94),(R (R Z5527 u93 93) u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2219,Z6372,Z2219,Z2219⟩,⟨Z3378,Z7216,Z3378,Z3378⟩⟩,⟨⟨Z623,(R (R Z5131 u84 84) u100 100),Z623,Z623⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5637 u96 96) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,Z6572,Z2428,Z2428⟩,⟨Z3615,Z7594,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4123 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,Z5288,Z940,Z940⟩,⟨Z1893,(R Z5862 u127 127),Z1893,Z1893⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6807,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z294,Z4518,Z294,Z294⟩,⟨(R u7 Z1143 7),(R (R Z5431 u96 96) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 Z2059 120),(R Z6144 u99 99),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3031 57),Z6954,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5069 u84 84),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1369,(R Z5562 u93 93),Z1369,Z1369⟩,⟨(R u12 Z2249 12),Z6416,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3447,Z7267,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z689 80),(R Z5158 u84 84),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5670 u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2507,Z6620,Z2507,Z2507⟩,⟨Z3665,(R Z7669 u99 99),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4197 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z981,(R Z5336 u93 93),Z981,Z981⟩,⟨Z1925,Z5984,Z1925,Z1925⟩,⟨(R u120 Z2855 120),Z6835,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4706 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5454,Z1182,Z1182⟩,⟨(R u121 Z2121 121),Z6204,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7009 u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z5090 u84 84) u100 100),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1393,(R (R Z5596 u96 96) u100 100),Z1393,Z1393⟩,⟨Z2280,Z6464,Z2280,Z2280⟩,⟨Z3515,(R Z7494 u99 99),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z748 71),(R Z5185 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5712,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2556,Z6676,Z2556,Z2556⟩,⟨Z3715,Z7740,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4390 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1072,Z5373,Z1072,Z1072⟩,⟨(R Z1974 u110 110),Z6016,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2940 57),Z6859,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4953 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5498 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u110 110),Z6272,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3318,(R Z7130 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z556 12),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1409,(R Z5618 u96 96),Z1409,Z1409⟩,⟨(R Z2345 u110 110),Z6522,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3566,(R Z7547 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),Z5214,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z5772,Z1757,Z1757⟩,⟨Z2630,Z6731,Z2630,Z2630⟩,⟨Z3780,Z7771,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,Z7834,(R u65 Z19 65)⟩,⟨Z909,(R (R Z5246 u96 96) u127 127),Z909,Z909⟩,⟨Z1829,Z5828,Z1829,Z1829⟩,⟨Z2755,(R Z6772 u99 99),Z2755,Z2755⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R Z5418 u93 93) u96 96),Z1121,Z1121⟩,⟨(R Z2024 u99 99),Z6100,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z5053 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1347,(R Z5534 u93 93),Z1347,Z1347⟩,⟨Z2228,Z6380,Z2228,Z2228⟩,⟨Z3385,Z7227,Z3385,Z3385⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1557,(R (R Z5642 u96 96) u127 127),Z1557,Z1557⟩,⟨Z2449,Z6582,Z2449,Z2449⟩,⟨Z3635,Z7600,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4138 u84 84) u96 96),Z35,Z35⟩,⟨Z961,(R Z5297 u127 127),Z961,Z961⟩,⟨Z1898,(R Z5871 u127 127),Z1898,Z1898⟩,⟨(R u126 Z2816 126),(R Z6811 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z298,Z4594,Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5435 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2076 120),Z6160,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3046 121),Z6972,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z473,(R (R Z5075 u84 84) u96 96),Z473,Z473⟩,⟨Z1375,(R (R Z5576 u93 93) u127 127),Z1375,Z1375⟩,⟨Z2253,Z6428,Z2253,Z2253⟩,⟨Z3456,(R Z7274 u99 99),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5164 u84 84) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1627 u16 16) u30 30),(R (R Z5679 u100 100) u127 127),(R (R Z1627 u16 16) u30 30),(R (R Z1627 u16 16) u30 30)⟩,⟨(R u57 Z2518 57),(R Z6636 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3677,Z7696,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4211,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z992 u52 52),(R Z5341 u96 96),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5992,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2877 u127 127),Z6842,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4731 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,Z5464,Z1203,Z1203⟩,⟨(R u121 Z2128 121),Z6216,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7042,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z535,(R Z5094 u84 84),Z535,Z535⟩,⟨(R u12 Z1397 12),(R Z5602 u96 96),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6480,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3525,Z7508,Z3525,Z3525⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z5192 u84 84) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1723,(R Z5724 u127 127),Z1723,Z1723⟩,⟨(R (R Z2584 u52 52) u58 58),Z6688,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3722,Z7744,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4416 u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1076,Z5382,Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6036,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6864 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4978 u93 93) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1302,(R (R (R Z5509 u93 93) u96 96) u100 100),Z1302,Z1302⟩,⟨(R Z2188 u110 110),Z6292,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3322,Z7147,Z3322,Z3322⟩⟩,⟨⟨(R u12 Z566 12),(R (R Z5118 u84 84) u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1413 12),(R Z5623 u96 96),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2402,Z6536,Z2402,Z2402⟩,⟨Z3572,Z7568,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5223 u93 93) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1761 u100 100),(R Z5778 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2637 u52 52),Z6740,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3786,Z7787,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),Z5263,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1842 u52 52),(R Z5842 u127 127),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2766,Z6795,Z2766,Z2766⟩⟩,⟨⟨Z267,(R (R Z4468 u96 96) u127 127),Z267,Z267⟩,⟨(R Z1127 u94 94),(R Z5422 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2041,Z6120,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6926,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5059 u84 84) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1355,(R Z5549 u93 93),Z1355,Z1355⟩,⟨Z2238,Z6392,Z2238,Z2238⟩,⟨Z3424,Z7248,Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),(R Z5146 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1574,(R Z5648 u96 96),Z1574,Z1574⟩,⟨(R Z2453 u127 127),Z6600,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3647,(R Z7613 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4154 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5309 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1903,Z5960,Z1903,Z1903⟩,⟨Z2837,Z6821,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z306 7),Z4630,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5439 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z6182,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6977,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z485,(R Z5080 u84 84),Z485,Z485⟩,⟨Z1384,(R (R Z5586 u93 93) u127 127),Z1384,Z1384⟩,⟨(R u12 Z2257 12),Z6436,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3498,Z7314,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),(R Z5170 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R (R Z5692 u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2538 121),(R Z6644 u99 99),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3691,Z7708,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4276,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R Z5345 u96 96),Z1032,Z1032⟩,⟨Z1956,Z6000,Z1956,Z1956⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6847,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4911 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1224 120),Z5474,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6244,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3231,Z7090,Z3231,Z3231⟩⟩,⟨⟨(R Z543 u76 76),(R Z5100 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1401,(R Z5609 u96 96),Z1401,Z1401⟩,⟨Z2313,Z6504,Z2313,Z2313⟩,⟨Z3533,Z7518,Z3533,Z3533⟩⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u96 96),Z5199,(R (R u80 (R Z809 u76 76) 80) u96 96),(R (R u80 (R Z809 u76 76) 80) u96 96)⟩,⟨Z1729,Z5741,Z1729,Z1729⟩,⟨Z2596,Z6715,Z2596,Z2596⟩,⟨Z3754,(R Z7750 u99 99),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4423 u96 96) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1088,Z5391,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z6056,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6869,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4984 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5514 u93 93) u96 96),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2198,Z6356,Z2198,Z2198⟩,⟨Z3351,Z7163,Z3351,Z3351⟩⟩,⟨⟨Z602,(R (R Z5122 u84 84) u96 96),Z602,Z602⟩,⟨(R (R Z1442 u84 84) u96 96),(R Z5627 u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2411,Z6548,Z2411,Z2411⟩,⟨Z3589,(R Z7581 u99 99),Z3589,Z3589⟩⟩,⟨⟨Z873,(R Z5231 u93 93),Z873,Z873⟩,⟨Z1773,Z5794,Z1773,Z1773⟩,⟨(R Z2665 u99 99),Z6745,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3803,(R Z7799 u99 99),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3825,(R Z7818 u99 99),(R u1 Z7 1)⟩,⟨Z885,(R Z5237 u96 96),Z885,Z885⟩,⟨Z1791,(R Z5810 u127 127),Z1791,Z1791⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6754,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z4446 u96 96),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1105,Z5406,Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z6076 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6878,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5013,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1336 u94 94),(R (R (R Z5520 u93 93) u96 96) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2212,Z6366,Z2212,Z2212⟩,⟨Z3373,Z7203,Z3373,Z3373⟩⟩,⟨⟨Z618,(R (R Z5128 u84 84) u100 100),Z618,Z618⟩,⟨Z1461,(R Z5633 u96 96),Z1461,Z1461⟩,⟨Z2423,Z6560,Z2423,Z2423⟩,⟨Z3610,Z7591,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,Z5279,Z921,Z921⟩,⟨Z1879,(R Z5856 u127 127),Z1879,Z1879⟩,⟨(R u126 Z2803 126),Z6801,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z287,(R Z4506 u100 100),Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z5427 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2054 u56 56),Z6136,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3022 57),Z6950,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,(R Z5065 u84 84),Z440,Z440⟩,⟨Z1364,(R Z5557 u93 93),Z1364,Z1364⟩,⟨Z2244,Z6408,Z2244,Z2244⟩,⟨Z3439,(R Z7258 u99 99),Z3439,Z3439⟩⟩,⟨⟨(R u80 Z679 80),(R Z5155 u84 84),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5665 u100 100),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u80 Z2489 80),Z6614,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3658,Z7656,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4186 u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z975,Z5321,Z975,Z975⟩,⟨Z1922,Z5976,Z1922,Z1922⟩,⟨(R Z2850 u56 56),Z6831,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4648 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R Z5449 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6196,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3106 116),Z6988,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z5087 u84 84) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1390,(R (R Z5592 u96 96) u100 100),Z1390,Z1390⟩,⟨Z2269,Z6454,Z2269,Z2269⟩,⟨Z3508,Z7372,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5177 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R Z5704 u100 100) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6664,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R Z7734 u99 99),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4319 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R (R Z5351 u96 96) u127 127),Z1053,Z1053⟩,⟨Z1969,Z6010,Z1969,Z1969⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6856 u99 99),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4944,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),(R Z5493 u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,Z6260,Z2166,Z2166⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7124,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5110 u84 84) u93 93),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u12 Z1406 12),(R Z5615 u96 96),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2336,Z6516,Z2336,Z2336⟩,⟨Z3551,(R Z7539 u99 99),Z3551,Z3551⟩⟩,⟨⟨(R u1 Z823 1),(R Z5209 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1746,Z5766,Z1746,Z1746⟩,⟨Z2613,Z6723,Z2613,Z2613⟩,⟨Z3775,Z7763,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,(R Z7826 u99 99),(R u1 Z16 1)⟩,⟨Z899,(R Z5242 u96 96),Z899,Z899⟩,⟨Z1823,Z5821,Z1823,Z1823⟩,⟨(R (R Z2740 u54 54) u61 61),Z6759,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4456 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1112,Z5413,Z1112,Z1112⟩,⟨(R u71 Z2018 71),Z6086,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),Z6906,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z392 1),Z5032,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1340 u94 94),(R (R Z5528 u93 93) u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2221,(R Z6374 u99 99),Z2221,Z2221⟩,⟨Z3380,Z7217,Z3380,Z3380⟩⟩,⟨⟨Z625,(R (R Z5132 u84 84) u100 100),Z625,Z625⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5638 u96 96),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,(R Z6574 u99 99),Z2432,Z2432⟩,⟨Z3620,Z7596,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4127 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5291 u127 127),Z942,Z942⟩,⟨Z1894,Z5864,Z1894,Z1894⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6808,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨Z295,Z4531,Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5432 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2064 120),Z6148,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3032 57),Z6955,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z5071 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1370,(R (R Z5565 u93 93) u127 127),Z1370,Z1370⟩,⟨Z2250,Z6420,Z2250,Z2250⟩,⟨Z3449,Z7268,Z3449,Z3449⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5159 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5671 u100 100) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6628,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3668,Z7688,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4200 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5338 u93 93),Z982,Z982⟩,⟨Z1928,Z5986,Z1928,Z1928⟩,⟨(R u120 Z2857 120),Z6839,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4707 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,Z5456,Z1193,Z1193⟩,⟨(R u121 Z2123 121),(R Z6206 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7011,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u12 Z500 12),(R Z5091 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1394,(R (R (R Z5597 u96 96) u100 100) u127 127),Z1394,Z1394⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z6468 u99 99),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3519,Z7497,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5186 u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5715,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6678,Z2560,Z2560⟩,⟨Z3716,(R Z7741 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z141,(R Z4392 u93 93),Z141,Z141⟩,⟨(R Z1073 u93 93),Z5374,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z1975 u110 110),Z6018,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2941 57),Z6860,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4956,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5502 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u110 110),Z6276,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3319,Z7132,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z560 12),(R (R (R Z5115 u84 84) u96 96) u100 100),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1410 12),(R Z5619 u96 96),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R Z2346 u110 110),Z6524,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3568,(R Z7548 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z847 65),Z5216,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,(R Z5773 u127 127),Z1758,Z1758⟩,⟨Z2632,Z6735,Z2632,Z2632⟩,⟨Z3782,Z7772,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z7843,(R u65 Z20 65)⟩,⟨Z910,(R Z5248 u100 100),Z910,Z910⟩,⟨Z1831,(R Z5831 u127 127),Z1831,Z1831⟩,⟨Z2757,Z6774,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4465 u96 96) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5419 u93 93) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,Z6104,Z2030,Z2030⟩,⟨(R u121 Z2964 121),Z6921,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5056 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R Z5537 u93 93),Z1349,Z1349⟩,⟨Z2234,Z6382,Z2234,Z2234⟩,⟨Z3386,(R Z7231 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z647,(R Z5138 u84 84),Z647,Z647⟩,⟨Z1560,(R Z5643 u96 96),Z1560,Z1560⟩,⟨(R Z2450 u127 127),Z6584,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3642,Z7601,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4139 u84 84) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z5301,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1899,Z5954,Z1899,Z1899⟩,⟨(R u126 Z2818 126),Z6813,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4602,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),(R Z5436 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),Z6168,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3047 121),Z6973,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z476,(R (R Z5076 u84 84) u100 100),Z476,Z476⟩,⟨Z1377,(R Z5577 u93 93),Z1377,Z1377⟩,⟨Z2254,Z6430,Z2254,Z2254⟩,⟨Z3488,(R Z7275 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z720 7),(R Z5166 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5685 u100 100),Z1659,Z1659⟩,⟨(R u57 Z2521 57),(R Z6638 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3679,Z7701,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4231,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z994 u52 52),(R Z5342 u96 96),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5994,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z6843,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4732 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1205 u56 56),Z5467,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2136,Z6224,Z2136,Z2136⟩,⟨(R u64 Z3219 64),Z7044,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z538,(R Z5096 u84 84),Z538,Z538⟩,⟨Z1398,(R Z5606 u96 96),Z1398,Z1398⟩,⟨Z2295,Z6484,Z2295,Z2295⟩,⟨Z3527,Z7512,Z3527,Z3527⟩⟩,⟨⟨(R (R u80 (R Z805 u76 76) 80) u96 96),Z5193,(R (R u80 (R Z805 u76 76) 80) u96 96),(R (R u80 (R Z805 u76 76) 80) u96 96)⟩,⟨Z1724,(R Z5731 u127 127),Z1724,Z1724⟩,⟨(R (R Z2585 u54 54) u58 58),Z6690,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3733,Z7745,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4418 u93 93) u127 127),Z160,Z160⟩,⟨Z1077,Z5384,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6040,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6865 u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4981 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5511 u93 93) u96 96),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,⟨Z3325,(R Z7153 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R (R u12 Z569 12) u16 16),(R (R Z5119 u84 84) u96 96),(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u12 Z1414 12),(R (R Z5624 u96 96) u127 127),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨Z2403,Z6538,Z2403,Z2403⟩,⟨Z3574,Z7574,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z854 65),(R Z5224 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1762 u100 100),(R Z5782 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2640 116),(R Z6741 u99 99),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3789,Z7793,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z914 u84 84),Z5264,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z1843 u52 52),(R Z5846 u127 127),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2767,Z6796,Z2767,Z2767⟩⟩,⟨⟨Z268,(R Z4478 u100 100),Z268,Z268⟩,⟨(R Z1128 u94 94),(R Z5423 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2048,Z6124,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6946,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5060 u84 84) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5550 u93 93) u127 127),Z1358,Z1358⟩,⟨(R Z2239 u99 99),Z6398,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3425,(R Z7250 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z5147 u84 84) u127 127),Z652,Z652⟩,⟨Z1577,(R (R Z5649 u96 96) u127 127),Z1577,Z1577⟩,⟨Z2454,(R Z6602 u99 99),Z2454,Z2454⟩,⟨Z3649,Z7623,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4162 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R Z5312 u127 127),Z969,Z969⟩,⟨Z1905,Z5962,Z1905,Z1905⟩,⟨Z2839,(R Z6822 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z308 7),Z4631,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1167 71),(R Z5441 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),Z6184,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3060 121),Z6978,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z486,(R Z5081 u84 84),Z486,Z486⟩,⟨Z1385,(R (R Z5588 u96 96) u100 100),Z1385,Z1385⟩,⟨(R u12 Z2258 12),Z6438,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3500,Z7322,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5171 u84 84) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1674 1),(R Z5696 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2541 121),(R Z6652 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3694,(R Z7713 u99 99),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z88,Z4291,Z88,Z88⟩,⟨Z1044,(R Z5346 u96 96),Z1044,Z1044⟩,⟨Z1957,(R Z6002 u99 99),Z1957,Z1957⟩,⟨(R u120 Z2914 120),Z6848,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4912 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5477,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2160 u58 58),Z6248,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7091,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z5101 u84 84) u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u12 Z1402 12),(R Z5610 u96 96),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6506 u99 99),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3534,Z7522,Z3534,Z3534⟩⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u96 96),Z5201,(R (R u80 (R Z810 u76 76) 80) u96 96),(R (R u80 (R Z810 u76 76) 80) u96 96)⟩,⟨Z1734,(R Z5752 u127 127),Z1734,Z1734⟩,⟨(R u116 Z2598 116),Z6717,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3755,(R Z7751 u99 99),Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4430 u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5392,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6060,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6870,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4985 u96 96),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1316,(R (R Z5515 u93 93) u96 96),Z1316,Z1316⟩,⟨Z2200,Z6358,Z2200,Z2200⟩,⟨Z3353,Z7164,Z3353,Z3353⟩⟩,⟨⟨Z603,(R (R Z5123 u84 84) u96 96),Z603,Z603⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5628 u96 96),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2412,Z6550,Z2412,Z2412⟩,⟨Z3591,Z7584,Z3591,Z3591⟩⟩,⟨⟨Z875,(R Z5233 u93 93),Z875,Z875⟩,⟨Z1779,(R Z5795 u127 127),Z1779,Z1779⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6747,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3805,(R Z7800 u99 99),Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3830,(R Z7820 u99 99),(R u1 Z13 1)⟩,⟨Z887,(R Z5239 u96 96),Z887,Z887⟩,⟨Z1819,Z5812,Z1819,Z1819⟩,⟨Z2719,Z6755,Z2719,Z2719⟩⟩,⟨⟨Z194,(R Z4447 u96 96),Z194,Z194⟩,⟨Z1106,(R Z5407 u127 127),Z1106,Z1106⟩,⟨(R u71 Z2007 71),Z6080,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2957 121),Z6880,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z370 71),Z5017,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1337 u94 94),(R (R Z5522 u93 93) u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2214,Z6368,Z2214,Z2214⟩,⟨Z3375,Z7204,Z3375,Z3375⟩⟩,⟨⟨Z620,(R (R Z5129 u84 84) u100 100),Z620,Z620⟩,⟨Z1464,(R Z5634 u96 96),Z1464,Z1464⟩,⟨Z2425,Z6566,Z2425,Z2425⟩,⟨Z3611,Z7592,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4071 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z926,(R Z5284 u127 127),Z926,Z926⟩,⟨Z1885,Z5858,Z1885,Z1885⟩,⟨(R u126 Z2806 126),Z6802,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z289,(R (R Z4510 u100 100) u127 127),Z289,Z289⟩,⟨(R u7 Z1139 7),(R Z5429 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u56 56),Z6138,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3029 57),(R Z6952 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z443 12),(R Z5066 u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1365,(R (R Z5558 u93 93) u127 127),Z1365,Z1365⟩,⟨Z2245,Z6410,Z2245,Z2245⟩,⟨Z3443,Z7261,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z5156 u84 84) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R Z5667 u100 100),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u80 Z2498 80),Z6616,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3661,(R Z7660 u99 99),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4187 u84 84) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R Z5326 u127 127),Z976,Z976⟩,⟨Z1923,Z5978,Z1923,Z1923⟩,⟨(R u120 Z2852 120),(R Z6832 u99 99),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4671 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5450 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6200,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),Z6997,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z5088 u84 84) u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1391,(R (R Z5593 u96 96) u100 100),Z1391,Z1391⟩,⟨Z2271,Z6456,Z2271,Z2271⟩,⟨Z3509,Z7490,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z745 71),(R Z5181 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5707 u100 100) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6672,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3712,Z7736,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4322 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,(R Z5361 u100 100),Z1056,Z1056⟩,⟨(R Z1971 u110 110),Z6012,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u120 Z2928 120) u128 128),Z6857,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z334,(R Z4951 u127 127),Z334,Z334⟩,⟨(R u121 Z1270 121),Z5495,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7128,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u12 Z554 12),(R (R Z5111 u84 84) u93 93),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1407,(R (R Z5616 u96 96) u127 127),Z1407,Z1407⟩,⟨(R Z2342 u110 110),Z6518,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3563,Z7541,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),Z5212,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5767 u127 127),Z1755,Z1755⟩,⟨Z2625,(R Z6724 u99 99),Z2625,Z2625⟩,⟨Z3776,Z7765,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3854,(R Z7827 u99 99),(R u1 Z17 1)⟩,⟨Z907,(R Z5243 u96 96),Z907,Z907⟩,⟨Z1825,(R Z5822 u127 127),Z1825,Z1825⟩,⟨(R (R Z2741 u54 54) u61 61),Z6769,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4462 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R Z5414 u127 127),Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6088,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z6910 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5035 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,(R (R Z5530 u93 93) u100 100),Z1341,Z1341⟩,⟨Z2222,(R Z6376 u99 99),Z2222,Z2222⟩,⟨Z3382,(R Z7220 u99 99),Z3382,Z3382⟩⟩,⟨⟨Z626,(R (R Z5134 u84 84) u100 100),Z626,Z626⟩,⟨Z1553,(R Z5639 u96 96),Z1553,Z1553⟩,⟨Z2434,(R Z6576 u99 99),Z2434,Z2434⟩,⟨Z3632,Z7597,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4128 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,Z5292,Z943,Z943⟩,⟨Z1895,(R Z5865 u127 127),Z1895,Z1895⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6809,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z296,Z4539,Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5433 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2070 120),Z6150,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z3033 57),Z6958,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,(R (R Z5072 u84 84) u127 127),Z459,Z459⟩,⟨Z1372,(R (R Z5571 u93 93) u127 127),Z1372,Z1372⟩,⟨(R u12 Z2251 12),(R Z6422 u99 99),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3454,(R Z7272 u99 99),Z3454,Z3454⟩⟩,⟨⟨Z705,(R Z5160 u84 84),Z705,Z705⟩,⟨Z1611,(R Z5673 u100 100),Z1611,Z1611⟩,⟨(R u57 Z2512 57),(R Z6632 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7690 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4203 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,(R (R Z5339 u93 93) u127 127),Z984,Z984⟩,⟨Z1931,Z5988,Z1931,Z1931⟩,⟨(R u120 Z2858 120),Z6840,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4716,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,Z5458,Z1194,Z1194⟩,⟨(R u121 Z2125 121),(R Z6208 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3197 126),(R Z7017 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u12 Z503 12),(R Z5092 u84 84),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1395,(R Z5598 u96 96),Z1395,Z1395⟩,⟨(R (R Z2292 u76 76) u100 100),Z6472,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3521,Z7502,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R Z5188 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5716 u127 127),Z1712,Z1712⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6680,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3718,Z7742,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4402 u93 93),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1074 u93 93),Z5376,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1976 u110 110),Z6020,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2945 57),Z6862,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4965 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1288,(R Z5505 u127 127),Z1288,Z1288⟩,⟨Z2186,Z6280,Z2186,Z2186⟩,⟨Z3320,Z7141,Z3320,Z3320⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5116 u84 84) u96 96),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u12 Z1411 12),(R Z5620 u96 96),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨Z2347,Z6532,Z2347,Z2347⟩,⟨Z3569,Z7557,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z849 65),(R Z5221 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1759 u100 100),Z5774,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2634 u52 52),Z6738,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3783,(R Z7777 u99 99),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z911 u84 84),(R (R Z5257 u100 100) u127 127),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1833,(R Z5834 u127 127),Z1833,Z1833⟩,⟨Z2758,Z6793,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4466 u96 96) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),(R Z5420 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2031,Z6108,Z2031,Z2031⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6924,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5057 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R Z5538 u93 93),Z1352,Z1352⟩,⟨(R Z2236 u99 99),Z6384,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3388,(R Z7241 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R Z649 u93 93),(R Z5140 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1564,(R Z5645 u96 96),Z1564,Z1564⟩,⟨(R Z2451 u127 127),Z6588,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3644,(R Z7605 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4140 u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5302 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1900,Z5956,Z1900,Z1900⟩,⟨Z2825,Z6814,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z304 7),Z4603,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5437 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6172,Z2083,Z2083⟩,⟨(R u121 Z3048 121),Z6974,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z483,(R Z5078 u84 84),Z483,Z483⟩,⟨Z1379,(R (R Z5580 u93 93) u127 127),Z1379,Z1379⟩,⟨(R u12 Z2255 12),Z6432,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3489,(R Z7277 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z722 7),(R Z5167 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R (R Z5686 u100 100) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2522 57),(R Z6640 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3689,(R Z7705 u99 99),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z996 u52 52),(R Z5343 u96 96),(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1951,Z5996,Z1951,Z1951⟩,⟨(R u120 Z2908 120),Z6844,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4905 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),Z5469,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2151,Z6232,Z2151,Z2151⟩,⟨(R u64 Z3220 64),Z7048,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z540 u76 76),(R Z5097 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1399,(R (R Z5607 u96 96) u127 127),Z1399,Z1399⟩,⟨Z2308,Z6492,Z2308,Z2308⟩,⟨Z3530,Z7513,Z3530,Z3530⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5195 u96 96),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1726,Z5732,Z1726,Z1726⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6700,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3735,(R Z7748 u99 99),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4420 u93 93) u127 127),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1079,Z5388,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6048,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6866 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4982 u96 96),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5512 u93 93) u96 96),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2194,Z6352,Z2194,Z2194⟩,⟨Z3326,(R Z7154 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R (R Z5120 u84 84) u96 96),(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨Z1424,(R Z5625 u96 96),Z1424,Z1424⟩,⟨Z2404,(R Z6542 u99 99),Z2404,Z2404⟩,⟨Z3575,Z7578,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z856 65),(R Z5227 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R Z5788 u127 127),Z1763,Z1763⟩,⟨(R u116 Z2643 116),Z6743,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3791,(R Z7797 u99 99),Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,(R Z5267 u127 127),Z915,Z915⟩,⟨(R Z1844 u52 52),(R Z5849 u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2770,Z6797,Z2770,Z2770⟩⟩,⟨⟨Z269,(R Z4486 u100 100),Z269,Z269⟩,⟨Z1129,(R Z5424 u93 93),Z1129,Z1129⟩,⟨(R Z2051 u56 56),Z6128,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z3019 57),Z6947,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5061 u84 84) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1359,(R Z5551 u93 93),Z1359,Z1359⟩,⟨(R Z2240 u99 99),Z6400,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3427,Z7252,Z3427,Z3427⟩⟩,⟨⟨Z657,(R Z5149 u84 84),Z657,Z657⟩,⟨Z1578,(R (R Z5652 u96 96) u127 127),Z1578,Z1578⟩,⟨(R u64 Z2462 64),(R Z6604 u99 99),(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3651,Z7633,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4167 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5314 u96 96),Z971,Z971⟩,⟨Z1919,Z5964,Z1919,Z1919⟩,⟨Z2842,Z6825,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z309 7),Z4636,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5442 u96 96) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z6188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6982,Z3071,Z3071⟩⟩,⟨⟨(R Z487 u76 76),(R Z5082 u84 84),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1386,(R (R Z5589 u96 96) u100 100),Z1386,Z1386⟩,⟨(R u12 Z2260 12),Z6440,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3501,Z7354,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5172 u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1675 1),(R (R Z5697 u100 100) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2542 121),Z6656,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3696,(R Z7714 u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4298,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1046,(R Z5347 u96 96),Z1046,Z1046⟩,⟨Z1960,(R Z6004 u99 99),Z1960,Z1960⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z6849 u99 99),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4919 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z5479,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6252,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7097,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z545,(R (R (R Z5102 u84 84) u93 93) u96 96),Z545,Z545⟩,⟨Z1403,(R Z5611 u96 96),Z1403,Z1403⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6508 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,(R Z7524 u99 99),Z3545,Z3545⟩⟩,⟨⟨Z811,Z5206,Z811,Z811⟩,⟨Z1735,Z5754,Z1735,Z1735⟩,⟨(R u116 Z2599 116),Z6719,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3756,Z7754,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4434 u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5396 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6062,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),Z6874,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4989 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1317,(R (R Z5516 u93 93) u96 96),Z1317,Z1317⟩,⟨Z2206,Z6360,Z2206,Z2206⟩,⟨Z3357,Z7167,Z3357,Z3357⟩⟩,⟨⟨Z606,(R (R Z5125 u84 84) u96 96),Z606,Z606⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5630 u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2413,Z6552,Z2413,Z2413⟩,⟨Z3593,Z7588,Z3593,Z3593⟩⟩,⟨⟨Z877,(R (R Z5234 u93 93) u127 127),Z877,Z877⟩,⟨Z1787,Z5800,Z1787,Z1787⟩,⟨(R u116 Z2694 116),Z6750,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3806,(R Z7802 u99 99),Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36503 ok36503)
