import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123156845395979) (lf 57349) (lf 57349)) (node (lf 99517413499043) (lf 8486457146985404858440) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681115943860034904068) (lf 1130514569895690302) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15906480301) (lf 7969876235535350530084) (lf 15906480301) (lf 15906480301))) (node (node (lf 80999653353768227677749252) (lf 119853881704459) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1035951074228093018) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 6789194527430081380360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136905573990584) (lf 909834883848290372) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 46732801187861) (lf 1008906383632285740) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170899) (lf 1103478675124649996) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 7453250294686092181516) (lf 52232775720983) (lf 52232775720983)) (lf 3309863)) (node (node (lf 120409073885339) (lf 1008908583326662710) (lf 120409073885339) (lf 120409073885339)) (node (lf 1414164371814629418) (lf 138002265882656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245099727) (lf 1071939182068498454) (lf 122610245099727) (lf 122610245099727)) (lf 3359063))) (node (node (node (lf 1597573) (lf 837769595577647158) (lf 1597573) (lf 1597573)) (node (lf 6912663591) (lf 1035937872572366920) (lf 6912663591) (lf 6912663591)) (node (lf 7822338331541218279556) (lf 138002266128458) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407076245678) (lf 7231952430489609371686) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 253969) (lf 136354743484427) (lf 253969) (lf 253969)) (node (lf 130304007577765) (lf 136354878718054) (lf 130304007577765) (lf 130304007577765)) (node (lf 129756131049612) (lf 74773770665992) (lf 129756131049612) (lf 129756131049612)) (lf 3187075)) (node (node (lf 117108525670533) (lf 1026943871886327852) (lf 117108525670533) (lf 117108525670533)) (node (lf 99517816152213) (lf 1103473178103300116) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571222) (lf 909804097522712588) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3375413)) (node (node (lf 103914386186389) (lf 1008923976489680950) (lf 103914386186389) (lf 103914386186389)) (node (lf 12685107381) (lf 134701180911652) (lf 12685107381) (lf 12685107381)) (node (lf 7181492323) (lf 738675003700281370) (lf 7181492323) (lf 7181492323)) (lf 3424613))) (node (node (node (lf 4630683653) (lf 102263910383674) (lf 4630683653) (lf 4630683653)) (node (lf 3825524745) (lf 136354475901004) (lf 3825524745) (lf 3825524745)) (node (lf 126458200129730) (lf 630578721601978376) (lf 126458200129730) (lf 126458200129730)) (node (lf 2056439) (lf 7453277332776530870314) (lf 2056439) (lf 2056439))) (node (node (lf 1695919) (lf 1116991674103791644) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1130488177992351752) (lf 4228243499) (lf 4228243499)) (node (lf 12396576851988690042896) (lf 666609716033650700) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244301)) (node (node (lf 118209782145171) (lf 7896107282434980642868) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 1130494776001740822) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930389) (lf 747678904554356756) (lf 136904298930389) (lf 136904298930389)) (lf 3506491)) (node (node (lf 6375858207) (lf 1117019163639726134) (lf 6375858207) (lf 6375858207)) (node (lf 12819325087) (lf 134701315325990) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260036) (lf 828747000811290650) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3482023))) (node (node (node (lf 9740205138888510980100) (lf 131955086163979) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 1117018066141347924) (lf 32438747504683) (lf 32438747504683)) (node (lf 13490495625) (lf 7453223270889304653832) (lf 13490495625) (lf 13490495625)) (node (lf 974935) (lf 909823887121399856) (lf 974935) (lf 974935))) (node (node (lf 96766755176584) (lf 981870487788011548) (lf 96766755176584) (lf 96766755176584)) (node (lf 1369121227842879504) (lf 1130522262853320712) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698569923) (lf 738667307118886924) (lf 14698569923) (lf 14698569923)) (lf 3277079)) (node (node (lf 972878684649324680) (lf 1080983769416679476) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653868811560468630) (lf 1130500273828397082) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 792714905257377812) (lf 122610245066955) (lf 122610245066955)) (lf 3375437)) (node (node (lf 2886000675) (lf 981886980462428218) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1103489672657010736) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 747687705076613156) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 981870490002604060)))) (node (node (node (node (lf 548869) (lf 94567328989228) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 8486466154184659615816) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840311491) (lf 134702925938750) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076833871) (lf 909817291662245924) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293082253) (lf 136354072313867) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351106279510458404) (lf 1117018066544001114) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 981897982089117834) (lf 7231952413996934955016) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056381) (lf 1071964470836527172) (lf 2056381) (lf 2056381))) (node (node (lf 10537312403) (lf 837764095804915756) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 1103492968776024076) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 7453277316283856453644) (lf 119311441748119) (lf 119311441748119)) (lf 3244331)) (node (node (lf 8043492070650799079562) (lf 7896107283534492270646) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105016045559979) (lf 138004682096672) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926708973726) (lf 7010528442413815775254) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277145))) (node (node (node (lf 1335443) (lf 123157517262902) (lf 1335443) (lf 1335443)) (node (lf 100067236438178) (lf 136352864485448) (lf 100067236438178) (lf 100067236438178)) (node (lf 8412670172896167501956) (lf 16845176912) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 132507124990128) (lf 8191183122324250886182) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 647199) (lf 136354878021734) (lf 647199) (lf 647199)) (node (lf 6936768500368374268044) (lf 1080990369707769956) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 1071931485487693832) (lf 5436465227) (lf 5436465227)) (lf 3260675)) (node (node (lf 1237015) (lf 136354475638828) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 1103478675661520916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 189121973354568) (lf 1071933684510949388) (lf 189121973354568) (lf 189121973354568)) (lf 3506485)) (node (node (lf 846763051944411276) (lf 8486484158687564480566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1548461) (lf 137999715991588) (lf 1548461) (lf 1548461)) (node (lf 15504007363) (lf 1071941381091754010) (lf 15504007363) (lf 15504007363)) (lf 3359079))) (node (node (node (lf 13221568645) (lf 136351925231674) (lf 13221568645) (lf 13221568645)) (node (lf 3288637449) (lf 136353132920908) (lf 3288637449) (lf 3288637449)) (node (lf 48933703852101) (lf 6124985639985762959368) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056419) (lf 7969822195638356869162) (lf 2056419) (lf 2056419))) (node (node (lf 2214731789) (lf 1116992773615435804) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1103473177297993736) (lf 7449600047) (lf 7449600047)) (node (lf 1513254010118275088) (lf 8781316788803793485836) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3211535)) (node (node (lf 12416376981) (lf 1117002670830846004) (lf 12416376981) (lf 12416376981)) (node (lf 135802102669479) (lf 1130507970141470742) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885013) (lf 1071938082556870676) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 12819095703) (lf 7896107285733515526202) (lf 12819095703) (lf 12819095703)) (node (lf 105015911309471) (lf 1103483075184492586) (lf 105015911309471) (lf 105015911309471)) (node (lf 1099008066820014244) (lf 828753594659684384) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539315))) (node (node (node (lf 1138699) (lf 123159530078219) (lf 1138699) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 1008926177660452950) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 6494001586253917896712) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 8191210153817619808312) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 131956428996636) (lf 1812127763) (lf 1812127763)) (node (lf 11879686289) (lf 1130534357481406472) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 6125057699778824273932) (lf 48933972254741) (lf 48933972254741)) (lf 3195163)) (node (node (lf 32437673631771) (lf 123157382774836) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 137999044706330) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331868826) (lf 909808493958610964) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3539277)) (node (node (lf 15235063971) (lf 123157785428026) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 1103500667773452336) (lf 15235326147) (lf 15235326147)) (node (lf 7047258185) (lf 765702103586127908) (lf 7047258185) (lf 7047258185)) (lf 136349911056395)))) (node (node (node (node (lf 286731) (lf 918833285130780683) (lf 286731) (lf 286731)) (node (lf 1026919682631049378) (lf 1008926176720928840) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125908377215173) (lf 1103500669115629636) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503516619794991923246) (lf 6789167522324991524902) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479093893) (lf 15033253899) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351106279510409228) (lf 136354072445018) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 42336231399437) (lf 7453367386077380771848) (lf 42336231399437) (lf 42336231399437)) (node (lf 137455329968316) (lf 118754235842640) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 117108525670547) (lf 1117002670293975084) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638464533) (lf 134699570495500) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577667287) (lf 7453313345080875483148) (lf 16577667287) (lf 16577667287)) (lf 3440941)) (node (node (lf 1286173) (lf 1117002670965063734) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 1103478676735262756) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313240) (lf 8191210135125922136086) (lf 15101313240) (lf 15101313240)) (lf 3490139))) (node (node (node (lf 1089541) (lf 136351656796214) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652258) (lf 1117009269511323724) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430101705) (lf 134705073422430) (lf 14430101705) (lf 14430101705)) (node (lf 811059) (lf 8781505954281794551846) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 16644137066) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 131956831240294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449731147) (lf 6051198665889813790732) (lf 7449731147) (lf 7449731147)) (lf 3383707)) (node (node (lf 10256777044239291965446) (lf 136355549380652) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499191) (lf 1130514567077117972) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 8781325800401094754324) (lf 14564384981) (lf 14564384981)) (lf 3424567)) (node (node (lf 2214846487) (lf 1026943872557416502) (lf 2214846487) (lf 2214846487)) (node (lf 12684992669) (lf 1130500274633703462) (lf 12684992669) (lf 12684992669)) (node (lf 57731139018789) (lf 6789149501329412243482) (lf 57731139018789) (lf 57731139018789)) (lf 3391851))) (node (node (node (lf 11074183301) (lf 109958276907019) (lf 11074183301) (lf 11074183301)) (node (lf 7046733833) (lf 1008926177526235220) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 7010456377123196321800) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 8191264189316566958122) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1117002669220233244) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1130500272620437512) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 8191029985643268849676) (lf 6107619411) (lf 6107619411)) (lf 3326223)) (node (node (lf 14564139159) (lf 1008922876843819060) (lf 14564139159) (lf 14564139159)) (node (lf 105015642742935) (lf 134700241584150) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 7231862348601457147924) (lf 16711885001) (lf 16711885001)) (lf 3227973)) (node (node (lf 1297054836638056464) (lf 8486421110491804434490) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12819308721) (lf 1130514568553513002) (lf 12819308721) (lf 12819308721)) (node (lf 108203214782563847118798886) (lf 101162049536032) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847))) (node (node (node (lf 614411) (lf 136353669611531) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 123159664476246) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979607107) (lf 747672311913824264) (lf 58829979607107) (lf 58829979607107)) (node (lf 16577781975) (lf 882806689014251576) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161191059) (lf 136349911695388) (lf 14161191059) (lf 14161191059)) (node (lf 1080961229026328720) (lf 1103466580496564236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1531272257522401300) (lf 7453223273088327909388) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178785)) (node (node (lf 50031738707987) (lf 1117018063993864244) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622839) (lf 1130534358689366042) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 999880488116797460) (lf 1826911) (lf 1826911)) (lf 3260753)) (node (node (lf 12013887651) (lf 131953878450234) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 138000521297968) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545428901930) (lf 8781442902787499622436) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 810742500255236140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131953476067380) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049348) (lf 123158724952136) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 138002265931850) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235950) (lf 7453277330577507614758) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7526974222789667537028) (lf 16644833419) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 95119232770189) (lf 131956697989220) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 8781532959386884407304) (lf 130305886871693) (lf 130305886871693)) (lf 778303)) (node (node (lf 14295474325) (lf 1117009267363840044) (lf 14295474325) (lf 14295474325)) (node (lf 1387137825643986964) (lf 1130488178797658132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716439) (lf 8781478918390379118604) (lf 16577716439) (lf 16577716439)) (lf 3178801)) (node (node (lf 18143888187405) (lf 1117004869988352054) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150619963546) (lf 1103486373316771876) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843416) (lf 909809595080851478) (lf 1843416) (lf 1843416)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 123157785698362) (lf 4630585349) (lf 4630585349)) (node (lf 7046750245) (lf 1026943874033811532) (lf 7046750245) (lf 7046750245)) (node (lf 15503909059) (lf 138004682096744) (lf 15503909059) (lf 15503909059)) (node (lf 2056437) (lf 972868785957175334) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 8043555121041219354652) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1103458883646619656) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 6789068428839538032652) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 12282224791) (lf 1116992775226048564) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 1130534358286712852) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043081) (lf 7010456383720266088468) (lf 136903762043081) (lf 136903762043081)) (lf 3359035)) (node (node (lf 4228112411) (lf 136354475720758) (lf 4228112411) (lf 4228112411)) (node (lf 4228309039) (lf 1103489671985922086) (lf 4228309039) (lf 4228309039)) (node (lf 1603336999258325028) (lf 7231889373497756303386) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307))) (node (node (node (lf 73735) (lf 981896878281670732) (lf 73735) (lf 73735)) (node (lf 7046897673) (lf 1035951073825439828) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874249) (lf 6493992579054663139336) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007269) (lf 828759095439196208) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 1117004868243521564) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 1130511267736879112) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 3326229)) (node (node (lf 14564139145) (lf 963869283418030132) (lf 14564139145) (lf 14564139145)) (node (lf 9076653869361651925158) (lf 137999044313114) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275530) (lf 6789167512429386874900) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443)) (node (node (lf 158331889238032) (lf 1117009268303364154) (lf 158331889238032) (lf 158331889238032)) (node (lf 12752224432) (lf 138000118644778) (lf 12752224432) (lf 12752224432)) (node (lf 15504007335) (lf 6494001601647080685604) (lf 15504007335) (lf 15504007335)) (lf 3539327))) (node (node (node (lf 1663115) (lf 117657073172566) (lf 1663115) (lf 1663115)) (node (lf 837765199746654346) (lf 1117019165787209814) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291233317385788735498) (lf 7231889363602151653384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905708437720) (lf 972878681561825336) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013756563) (lf 1008905284120641580) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 1103472078054785036) (lf 3959873587) (lf 3959873587)) (node (lf 9002984002601856041108) (lf 7453232280287582666764) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293473)) (node (node (lf 85232590957989897410068490) (lf 136351522308148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622837) (lf 138000118136864) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195727) (lf 8191048005539336503318) (lf 123710025195727) (lf 123710025195727)) (lf 3424597)) (node (node (lf 3557138469) (lf 8412634141893413404744) (lf 3557138469) (lf 3557138469)) (node (lf 55530505183301) (lf 1130525564609478712) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177933) (lf 8191183121224739258404) (lf 16175177933) (lf 16175177933)) (lf 837764098019508268))))) (node (node (node (node (node (lf 90117) (lf 1026915279751708683) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 1117009269242888264) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111478853827) (lf 138001460625470) (lf 117111478853827) (lf 117111478853827)) (node (lf 1080994217999302828) (lf 8191237164420267802660) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81000833945388945089052676) (lf 119856096428122) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 123159932911706) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 7453277314084833198088) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056411) (lf 972885277557784644) (lf 2056411) (lf 2056411))) (node (node (lf 46732801122309) (lf 819749697295401004) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 1130500272888872972) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856315822162) (lf 765688907835981836) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 3457321)) (node (node (lf 120409073901723) (lf 837769593363054646) (lf 120409073901723) (lf 120409073901723)) (node (lf 1414164371814629402) (lf 16844980256) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245099679) (lf 738672809240461334) (lf 122610245099679) (lf 122610245099679)) (lf 3424599))) (node (node (node (lf 1204363) (lf 918834388870463542) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1080990367828721736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412634141899923931268) (lf 1130534361910591562) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192107185) (lf 7453313359374526644262) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 385041) (lf 136354743804004) (lf 385041) (lf 385041)) (node (lf 130304007577741) (lf 16107962474) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062962225558880396) (lf 1071931485487497224) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195139)) (node (node (lf 117110136348821) (lf 1035951071141085228) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 1130494775867523092) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777753) (lf 76972793921548) (lf 1777753) (lf 1777753)) (lf 3391797)) (node (node (lf 86321998758028) (lf 963870382929657910) (lf 86321998758028) (lf 86321998758028)) (node (lf 12685107373) (lf 1103500666968145956) (lf 12685107373) (lf 12685107373)) (node (lf 15504023779) (lf 747682203089240090) (lf 15504023779) (lf 15504023779)) (lf 3457381))) (node (node (node (lf 9463472261) (lf 131953878056971) (lf 9463472261) (lf 9463472261)) (node (lf 7046897703) (lf 8486529206778466173004) (lf 7046897703) (lf 7046897703)) (node (lf 126458200178888) (lf 5682263782215928414216) (lf 126458200178888) (lf 126458200178888)) (node (lf 2023651) (lf 792726999885283370) (lf 2023651) (lf 2023651))) (node (node (lf 927837191354318986) (lf 7527091322972686172188) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7449468971) (lf 137997836353544) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 7969660049559096819724) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3260685)) (node (node (lf 118209782210711) (lf 1008916279773954100) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015777091751) (lf 1130496975025029142) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 828743699054985236) (lf 15101272277) (lf 15101272277)) (lf 3522875)) (node (node (lf 10671579287) (lf 131953610014774) (lf 10671579287) (lf 10671579287)) (node (lf 12819292335) (lf 137999850209318) (lf 12819292335) (lf 12819292335)) (node (lf 1099008066820260004) (lf 747687700647411744) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359091))) (node (node (node (lf 9731907717) (lf 131955086680140) (lf 9731907717) (lf 9731907717)) (node (lf 58827026571307) (lf 1117019165652992084) (lf 58827026571307) (lf 58827026571307)) (node (lf 14564270217) (lf 738665112659066888) (lf 14564270217) (lf 14564270217)) (node (lf 974903) (lf 8781623053369664536624) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 1080983767806066716) (lf 1204243) (lf 1204243)) (node (lf 11879702701) (lf 1130525561388253192) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 747674506507845644) (lf 14698569875) (lf 14698569875)) (lf 3293463)) (node (node (lf 118759605059720) (lf 1117012566435643444) (lf 118759605059720) (lf 118759605059720)) (node (lf 1515577) (lf 1130504671874973722) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 8781442893991406600212) (lf 122610245066907) (lf 122610245066907)) (lf 3440973)) (node (node (lf 11208532131) (lf 1080983769819332666) (lf 11208532131) (lf 11208532131)) (node (lf 1614019) (lf 1130514568956166192) (lf 1614019) (lf 1614019)) (node (lf 57731273498697) (lf 8781397866791225835556) (lf 57731273498697) (lf 57731273498697)) (lf 123155771523083)))) (node (node (node (node (lf 155655) (lf 131952938418187) (lf 155655) (lf 155655)) (node (lf 125905692565637) (lf 963880278534307912) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182403) (lf 138001460822078) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449960527) (lf 90166933454884) (lf 7449960527) (lf 7449960527))) (node (node (lf 112710479126669) (lf 136354072715354) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068262641749675245580) (lf 1080990369036681306) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1679437) (lf 828737103596027912) (lf 1679437) (lf 1679437)) (node (lf 2007277) (lf 999910174259544138) (lf 2007277) (lf 2007277))) (node (node (lf 12147925139) (lf 1116994973712465964) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 1130514566540247052) (lf 12550824083) (lf 12550824083)) (node (lf 14967054551) (lf 792710507210866700) (lf 14967054551) (lf 14967054551)) (lf 3260715)) (node (node (lf 8043618172539944263818) (lf 1008916279908171830) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 103916399583387) (lf 1103473179177041956) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008928926708908190) (lf 792716004769005590) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359067))) (node (node (node (lf 1597587) (lf 100064887128118) (lf 1597587) (lf 1597587)) (node (lf 126455515504802) (lf 136355549610056) (lf 126455515504802) (lf 126455515504802)) (node (lf 13893181635) (lf 138004682096720) (lf 13893181635) (lf 13893181635)) (node (lf 16175186096) (lf 828753597881057318) (lf 16175186096) (lf 16175186096))) (node (node (lf 647215) (lf 16106995723) (lf 647215) (lf 647215)) (node (lf 8707709976289488486564) (lf 1117019166726733924) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376005711) (lf 5534689831825006821388) (lf 6376005711) (lf 6376005711)) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 1117018063456993324) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 1130507970007253012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509781) (lf 5682272796012252938260) (lf 123709622509781) (lf 123709622509781)) (lf 3522869)) (node (node (lf 103364630315148) (lf 981884781439172662) (lf 103364630315148) (lf 103364630315148)) (node (lf 1548445) (lf 1130534359360454692) (lf 1548445) (lf 1548445)) (node (lf 15504007331) (lf 6125057707475405668378) (lf 15504007331) (lf 15504007331)) (lf 3408231))) (node (node (node (lf 10000375941) (lf 963880277192015879) (lf 10000375941) (lf 10000375941)) (node (lf 7046832165) (lf 136355549642828) (lf 7046832165) (lf 7046832165)) (node (lf 57729796874309) (lf 6493920521460625080328) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056403) (lf 828755796904312874) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 7527109337371195686940) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1130494775062216712) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 5682272791614206427148) (lf 1728595) (lf 1728595)) (lf 3244303)) (node (node (lf 14563860629) (lf 1008918478797242420) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841255) (lf 1130514567211335702) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930377) (lf 6125057704176870785044) (lf 136904298930377) (lf 136904298930377)) (lf 3547567)) (node (node (lf 14966579351) (lf 1117002671233499194) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 1130504672948715562) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892455) (lf 91264834125856) (lf 1892455) (lf 1892455)) (lf 3252619))) (node (node (node (lf 106507) (lf 116555346771979) (lf 106507) (lf 106507)) (node (lf 90068884478223274941366282) (lf 1117012568717344854) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829040083011) (lf 6789149491433807593480) (lf 58829040083011) (lf 58829040083011)) (node (lf 16712130791) (lf 8781505964177399201848) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 136354475507740) (lf 10134659219) (lf 10134659219)) (node (lf 16174686381) (lf 1103463281961631756) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522516036) (lf 6272631652368769122316) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3244315)) (node (node (lf 50029725442067) (lf 131956429193268) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416639157) (lf 1130522264061280282) (lf 12416639157) (lf 12416639157)) (node (lf 1126021967331803290) (lf 8781559987581718446100) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3178833)) (node (node (lf 11476983971) (lf 136354475753530) (lf 11476983971) (lf 11476983971)) (node (lf 1663171) (lf 1130522265537675312) (lf 1663171) (lf 1663171)) (node (lf 61030076604459) (lf 6789194542823244169252) (lf 61030076604459) (lf 61030076604459)) (lf 136349911965724)))) (node (node (node (node (lf 286739) (lf 1026919677798285323) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 1117012567777820744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111478853765) (lf 134703328591940) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507192058063) (lf 7010528451209908797478) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 112711552835717) (lf 16107962379) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 136355549757530) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 882780299124572168) (lf 44535388872717) (lf 44535388872717)) (node (lf 974943) (lf 130849266532432) (lf 974943) (lf 974943))) (node (node (lf 117110136283283) (lf 1008918478260371500) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387139475112869924) (lf 137998105378828) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14564384919) (lf 828739302619283468) (lf 14564384919) (lf 14564384919)) (lf 3457325)) (node (node (lf 18143888236565) (lf 8043699250522946633782) (lf 18143888236565) (lf 18143888236565)) (node (lf 102816351084699) (lf 1130500274499485732) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101313240) (lf 8781505945485701529622) (lf 15101313240) (lf 15101313240)) (lf 3539291))) (node (node (node (lf 872488965) (lf 918836587893719098) (lf 872488965) (lf 872488965)) (node (lf 3288653861) (lf 1117010369022967884) (lf 3288653861) (lf 3288653861)) (node (lf 15503843529) (lf 138003608305758) (lf 15503843529) (lf 15503843529)) (node (lf 679987) (lf 8781532975879558823974) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 16644964363) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 136354877751398) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449862223) (lf 6124985642184786214924) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 84023517546408279781031942) (lf 7379517383576880857140) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930791) (lf 1130525562193559572) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509769) (lf 6051225691885624573972) (lf 123709622509769) (lf 123709622509769)) (lf 3178809)) (node (node (lf 4228128799) (lf 1035951071812173878) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 1103483074916057126) (lf 1564735) (lf 1564735)) (node (lf 1603338648727339076) (lf 8191102050933888303130) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3441003))) (node (node (node (lf 13221666949) (lf 131954817695755) (lf 13221666949) (lf 13221666949)) (node (lf 3825606665) (lf 1080983771564163156) (lf 3825606665) (lf 3825606665)) (node (lf 57729259970569) (lf 738665108095631368) (lf 57729259970569) (lf 57729259970569)) (node (lf 1728691) (lf 909820590197129258) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 8043699236229295472668) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1130504670667014152) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 675616916899020812) (lf 14430150867) (lf 14430150867)) (lf 3195157)) (node (node (lf 12416360585) (lf 954862084163272756) (lf 12416360585) (lf 12416360585)) (node (lf 135802505322663) (lf 137998776467478) (lf 135802505322663) (lf 135802505322663)) (node (lf 9150593986187843240136) (lf 738671709728833556) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3260741)) (node (node (lf 1297054836638056464) (lf 918836585679126586) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12685090993) (lf 138000118448170) (lf 12685090993) (lf 12685090993)) (node (lf 13208400238713586335782) (lf 107759119400992) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3416479))) (node (node (node (lf 1155211) (lf 136353670062164) (lf 1155211) (lf 1155211)) (node (lf 102816082649251) (lf 131956429471830) (lf 102816082649251) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 8781397851398063046664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 909828285167910968) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 136355549249564) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1130488178260787212) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 738667311682322444) (lf 119311307415701) (lf 119311307415701)) (lf 3211553)) (node (node (lf 85231410240267290920763402) (lf 1035926877456089140) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622839) (lf 134701180551200) (lf 16711622839) (lf 16711622839)) (node (lf 6376087639) (lf 1071938082557460500) (lf 6376087639) (lf 6376087639)) (lf 3293521)) (node (node (lf 15235113123) (lf 136351924961338) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1130534360165761072) (lf 15235375299) (lf 15235375299)) (node (lf 1630361895557480490) (lf 7010591500505180471332) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 819749693805658123)))) (node (node (node (node (lf 1138821) (lf 136351521865739) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 131956429357128) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 1130522267282505802) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080995317645164718) (lf 8191147093527231856678) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046280383705464964) (lf 125351439925259) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 136354744500324) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 909801896888844296) (lf 130305886822541) (lf 130305886822541)) (lf 7449862207)) (node (node (lf 12147925125) (lf 1008926174841880620) (lf 12147925125) (lf 12147925125)) (node (lf 1387139475112755220) (lf 137998641659924) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14967038103) (lf 7453340366678639755276) (lf 14967038103) (lf 14967038103)) (lf 3211569)) (node (node (lf 1279038238836817932) (lf 1008922876978036790) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224218816401005428890) (lf 1130507971080994852) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859683) (lf 82470352060438) (lf 1859683) (lf 1859683)) (lf 3514795))) (node (node (node (lf 1409392645) (lf 1026922976333217803) (lf 1409392645) (lf 1409392645)) (node (lf 3825606695) (lf 1035951073288568908) (lf 3825606695) (lf 3825606695)) (node (lf 15503909071) (lf 5460866824533992112136) (lf 15503909071) (lf 15503909071)) (node (lf 2007267) (lf 8781623047872106397734) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 8412490002516081475612) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1130480481410842632) (lf 4228259887) (lf 4228259887)) (node (lf 1827023) (lf 7010429357724455305228) (lf 1827023) (lf 1827023)) (lf 3326217)) (node (node (lf 14429708439) (lf 1008908583192444980) (lf 14429708439) (lf 14429708439)) (node (lf 93696104730989123407855654) (lf 1130488178931875862) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384969) (lf 693635713455046676) (lf 14564384969) (lf 14564384969)) (lf 3391803)) (node (node (lf 6375596059) (lf 1117018064128081974) (lf 6375596059) (lf 6375596059)) (node (lf 11732412989545260630046) (lf 1130514568285077542) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603338648727093284) (lf 8191120065332397817882) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3285391))) (node (node (node (lf 188423) (lf 123158993657932) (lf 188423) (lf 188423)) (node (lf 10920940896786848202788) (lf 123159530258516) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57730333745161) (lf 6789140484234552836104) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007253) (lf 8781478938181588418608) (lf 2007253) (lf 2007253))) (node (node (lf 9731940489) (lf 1117009266290098204) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1130514566271811592) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 6789095450437302304780) (lf 14698602707) (lf 14698602707)) (lf 3162391)) (node (node (lf 101165137297544) (lf 1117010367412355124) (lf 101165137297544) (lf 101165137297544)) (node (lf 9076653869361651925142) (lf 1130493676758532122) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224275482) (lf 7231889370199221420052) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 158331889221648) (lf 1008923976758116410) (lf 158331889221648) (lf 158331889221648)) (node (lf 12752191664) (lf 1130534359763107882) (lf 12752191664) (lf 12752191664)) (node (lf 16577847527) (lf 6789149506826970382372) (lf 16577847527) (lf 16577847527)) (lf 774704907143184412))) (node (node (node (lf 1155085) (lf 136353804279894) (lf 1155085) (lf 1155085)) (node (lf 837764100167843978) (lf 136353804009558) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 113813212455107) (lf 7453250292487068925960) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905708437688) (lf 999900279326097464) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161240211) (lf 810742498040643628) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1130493675819008012) (lf 12282405043) (lf 12282405043)) (node (lf 1098995421161226388) (lf 8191102043237306908684) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326241)) (node (node (lf 102815008792731) (lf 136355549446196) (lf 102815008792731) (lf 102815008792731)) (node (lf 2039993) (lf 138000520839200) (lf 2039993) (lf 2039993)) (node (lf 123710025195679) (lf 693636812966674454) (lf 123710025195679) (lf 123710025195679)) (lf 3473749)) (node (node (lf 6778363941) (lf 8486421118188385828936) (lf 6778363941) (lf 6778363941)) (node (lf 55531042054213) (lf 134702523285560) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177901) (lf 828752498369429540) (lf 16175177901) (lf 16175177901)) (lf 918828887084204043))))) (node (node (node (node (node (lf 155653) (lf 1035922481624170540) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 1008923977697640520) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907571876035) (lf 1130522266477199422) (lf 125907571876035) (lf 125907571876035)) (node (lf 1957999) (lf 882795693897973796) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017446539126980612) (lf 131956025802763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 131956429504602) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982156300426) (lf 792708308187611144) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056379) (lf 107759119499332) (lf 2056379) (lf 2056379))) (node (node (lf 10182981046450943836164) (lf 1116992774689177644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 1130504670935449612) (lf 12282388643) (lf 12282388643)) (node (lf 122610110882003) (lf 8191120057635816423436) (lf 122610110882003) (lf 122610110882003)) (lf 3162411)) (node (node (lf 120409073868947) (lf 1080966177364590646) (lf 120409073868947) (lf 120409073868947)) (node (lf 1414164371814563866) (lf 138003608223776) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1008928926708973774) (lf 6789149499130388987926) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3211609))) (node (node (node (lf 1335435) (lf 963870385144250422) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1117019164847685704) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412670170696942895236) (lf 138003608223824) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175186156) (lf 828753596270444582) (lf 16175186156) (lf 16175186156))) (node (node (lf 385035) (lf 131956831510630) (lf 385035) (lf 385035)) (node (lf 103915460010125) (lf 16644833386) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756131000460) (lf 972852293282758664) (lf 129756131000460) (lf 129756131000460)) (lf 3219847)) (node (node (lf 117110136283269) (lf 123156845903916) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996881045) (lf 1103475377126588436) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106603593) (lf 972854492306014220) (lf 48934106603593) (lf 48934106603593)) (lf 3424565)) (node (node (lf 103364630364308) (lf 1117010367546572854) (lf 103364630364308) (lf 103364630364308)) (node (lf 12685107357) (lf 1130525563267301412) (lf 12685107357) (lf 12685107357)) (node (lf 15369789635) (lf 828746997589868570) (lf 15369789635) (lf 15369789635)) (lf 3506533))) (node (node (node (lf 10000343173) (lf 131953878720570) (lf 10000343173) (lf 10000343173)) (node (lf 7046750217) (lf 1117018065604477004) (lf 7046750217) (lf 7046750217)) (node (lf 126458200178882) (lf 666607513789169672) (lf 126458200178882) (lf 126458200178882)) (node (lf 2023635) (lf 7010591503803715354666) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1008906382558543900) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1103472077786349576) (lf 4228243495) (lf 4228243495)) (node (lf 1513254010252525584) (lf 8191020978444014092300) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3326221)) (node (node (lf 963870386419851410) (lf 8486403092794760036404) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 105015777091735) (lf 1130500273559961622) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026697) (lf 855765297221861396) (lf 136903762026697) (lf 136903762026697)) (lf 3244351)) (node (node (lf 12819095707) (lf 136351656525878) (lf 12819095707) (lf 12819095707)) (node (lf 12819292319) (lf 1130534359494672422) (lf 12819292319) (lf 12819292319)) (node (lf 1099004218327990436) (lf 828752495148040224) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424627))) (node (node (node (lf 13490069641) (lf 136353132675083) (lf 13490069641) (lf 13490069641)) (node (lf 58827831877675) (lf 136353669791828) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502109321) (lf 8781388844198808289288) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798679) (lf 999895881279586352) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 1117012564825030684) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 134699302060040) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 828739301008474124) (lf 1744981) (lf 1744981)) (lf 3326231)) (node (node (lf 118759605043336) (lf 1026943872423198772) (lf 118759605043336) (lf 118759605043336)) (node (lf 3825655861) (lf 1130507970409906202) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 828743702276407316) (lf 122610245001371) (lf 122610245001371)) (lf 3457357)) (node (node (lf 11476967587) (lf 1117012566838296634) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 134701986218032) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 6789167521225479897124) (lf 7047274597) (lf 7047274597)) (lf 85771235967004)))) (node (node (node (node (lf 548871) (lf 136350984929291) (lf 548871) (lf 548871)) (node (lf 125906229436549) (lf 1080981571735568456) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747322053) (lf 1130534361105285182) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449960495) (lf 999889284209819684) (lf 7449960495) (lf 7449960495))) (node (node (lf 112711552868493) (lf 125359358771211) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351106279510458380) (lf 1117019166055645274) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388921925) (lf 828737105206640648) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007229) (lf 999910174930747466) (lf 2007229) (lf 2007229))) (node (node (lf 14295408787) (lf 7896107278036934131756) (lf 14295408787) (lf 14295408787)) (node (lf 6863008549520194945170) (lf 137998105182220) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653084887) (lf 7010591487311040937996) (lf 135804653084887) (lf 135804653084887)) (lf 3309867)) (node (node (lf 8043618171440365453450) (lf 8486403093894271664182) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105015911276715) (lf 1130494776941264932) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926440472734) (lf 828744801788035094) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3440987))) (node (node (node (lf 1597603) (lf 131953610285110) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 1008922878454431820) (lf 126456052375714) (lf 126456052375714)) (node (lf 14430052547) (lf 1130525566756962392) (lf 14430052547) (lf 14430052547)) (node (lf 16175169712) (lf 8781478932684030279718) (lf 16175169712) (lf 16175169712))) (node (node (lf 81605370723245044590002182) (lf 16107266154) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707655931444491223180) (lf 136354743533668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449747535) (lf 5682263784414951669772) (lf 7449747535) (lf 7449747535)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 1117019162968637484) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 1103489670777962516) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441764553) (lf 675621310113693716) (lf 119311441764553) (lf 119311441764553)) (lf 3359031)) (node (node (lf 1302559) (lf 1080983769550897206) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 1130496976098770982) (lf 12685058221) (lf 12685058221)) (node (lf 1035953273856082082) (lf 6789140494130157486106) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457383))) (node (node (node (lf 11074117765) (lf 123158724673543) (lf 11074117765) (lf 11074117765)) (node (lf 3825508361) (lf 1008923978502946900) (lf 3825508361) (lf 3825508361)) (node (lf 44535120437257) (lf 675614713043927048) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056371) (lf 7453340383171314171946) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 837755299711893532) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1130496974085505032) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 675616912067182604) (lf 5839167571) (lf 5839167571)) (lf 3260687)) (node (node (lf 12416376969) (lf 918833287144243252) (lf 12416376969) (lf 12416376969)) (node (lf 105015642841239) (lf 137998776270870) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 6493992585651732906004) (lf 15101272265) (lf 15101272265)) (lf 3178821)) (node (node (lf 14966841503) (lf 7896125300132025040954) (lf 14966841503) (lf 14966841503)) (node (lf 12819341497) (lf 1130507971483648042) (lf 12819341497) (lf 12819341497)) (node (lf 61029942616103) (lf 96764002959392) (lf 61029942616103) (lf 61029942616103)) (lf 3449251))) (node (node (node (lf 221195) (lf 131955623100427) (lf 221195) (lf 221195)) (node (lf 90068884532267570048622602) (lf 1026943874704900182) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979623499) (lf 7453232278088559411208) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130775) (lf 7453367412465659838520) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 1117018062383251484) (lf 10403094675) (lf 10403094675)) (node (lf 132503030833297) (lf 1130484879725854732) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522515988) (lf 6789140486433576091660) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3277083)) (node (node (lf 50031738724379) (lf 136354475704372) (lf 50031738724379) (lf 50031738724379)) (node (lf 136901614297269) (lf 1130525562596212762) (lf 136901614297269) (lf 136901614297269)) (node (lf 1126020317460381850) (lf 81370840432660) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211601)) (node (node (lf 12013854883) (lf 1117018064396517434) (lf 12013854883) (lf 12013854883)) (node (lf 1728707) (lf 1130525564072607792) (lf 1728707) (lf 1728707)) (node (lf 1630363545429098570) (lf 7453277329477995986980) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 810742494416699399)))) (node (node (node (node (lf 548883) (lf 98963160465419) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 1026943873765376072) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907571875973) (lf 138001863475268) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507192058031) (lf 765703203097755686) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 112711552966797) (lf 16107962507) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 1035953273654001764) (lf 97318390292621) (lf 97318390292621)) (node (lf 1495237412451287052) (lf 7969876220142187741192) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 909407)) (node (node (lf 10537312389) (lf 1117004869317263404) (lf 10537312389) (lf 10537312389)) (node (lf 1387139475112869908) (lf 1130534357749841932) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14967038163) (lf 8191183108030599725068) (lf 14967038163) (lf 14967038163)) (lf 3506477)) (node (node (lf 18143888236557) (lf 1008918478931460150) (lf 18143888236557) (lf 18143888236557)) (node (lf 9224227824150620029098) (lf 1103483074781839396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843422) (lf 882787997316579350) (lf 1843422) (lf 1843422)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 963872584167505978) (lf 1409359877) (lf 1409359877)) (node (lf 3825524773) (lf 1008926176989364300) (lf 3825524773) (lf 3825524773)) (node (lf 15503909065) (lf 1130534363252768862) (lf 15503909065) (lf 15503909065)) (node (lf 1666396739890462770) (lf 8191264187117543702566) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1695889) (lf 16644964491) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 136355549855846) (lf 1433647) (lf 1433647)) (node (lf 1695947) (lf 6272559594774731063308) (lf 1695947) (lf 1695947)) (lf 3211529)) (node (node (lf 12282159251) (lf 1008906384169156660) (lf 12282159251) (lf 12282159251)) (node (lf 34638441930775) (lf 134700107366420) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930391) (lf 6125012668180596998164) (lf 136904298930391) (lf 136904298930391)) (lf 3227961)) (node (node (lf 6375612447) (lf 123157516992566) (lf 6375612447) (lf 6375612447)) (node (lf 4228341815) (lf 1130504672680280102) (lf 4228341815) (lf 4228341815)) (node (lf 1603338648727339044) (lf 6789167515727921758234) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457387))) (node (node (node (lf 13221798021) (lf 131954818244680) (lf 13221798021) (lf 13221798021)) (node (lf 7046897713) (lf 1117012568583127124) (lf 7046897713) (lf 7046897713)) (node (lf 57730333810761) (lf 747672307484590088) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224480056518695862450) (lf 93465468338218) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 1008918477186629660) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 1130507969201946632) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 6051225687487578062860) (lf 14698586323) (lf 14698586323)) (lf 3227925)) (node (node (lf 14563844233) (lf 1117009267900710964) (lf 14563844233) (lf 14563844233)) (node (lf 135802505322647) (lf 1130534358420930582) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 6494001592850987663380) (lf 1794139) (lf 1794139)) (lf 3342661)) (node (node (lf 158331889238044) (lf 1117004870256787514) (lf 158331889238044) (lf 158331889238044)) (node (lf 104466222612656) (lf 1130522265135022122) (lf 104466222612656) (lf 104466222612656)) (node (lf 13208400242012188368934) (lf 122052770775072) (lf 13208400242012188368934) (lf 13208400242012188368934)) (lf 3383707))) (node (node (node (lf 1269899) (lf 123159664312331) (lf 1269899) (lf 1269899)) (node (lf 6862972516324592599178) (lf 136354475982934) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99740291179273090748661770) (lf 6494019600652427411464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577650871) (lf 909828286778523704) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 6862999537914772619308) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 134699569905676) (lf 3691421747) (lf 3691421747)) (node (lf 1098997070630109380) (lf 6789149493632830849036) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244321)) (node (node (lf 85232590831888008332066826) (lf 1117019163505508404) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515701) (lf 137999715434528) (lf 1515701) (lf 1515701)) (node (lf 12913148743045081579550) (lf 693636808134836246) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3342673)) (node (node (lf 8338730055520019054755) (lf 136355549495354) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1130507972423172152) (lf 1613893) (lf 1613893)) (node (lf 13355938164155175485482) (lf 7231952429390097743908) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 819749699509993516)))) (node (node (node (node (lf 1204357) (lf 136351522578484) (lf 1204357) (lf 1204357)) (node (lf 3691307043) (lf 136354475868232) (lf 3691307043) (lf 3691307043)) (node (lf 125908377182341) (lf 1130525565817438282) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436039342) (lf 792724800862027814) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7527046286980976582794) (lf 131956696973323) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739125901) (lf 126458870448230) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131049668) (lf 909801898499457032) (lf 129756131049668) (lf 129756131049668)) (lf 1720439936224313406)) (node (node (lf 14295408773) (lf 981879283881033772) (lf 14295408773) (lf 14295408773)) (node (lf 103916265447603) (lf 1103472078591655956) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804653068439) (lf 882782499758440460) (lf 135804653068439) (lf 135804653068439)) (lf 3260721)) (node (node (lf 1279039888305586188) (lf 1117009268034928694) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9224227823600260169882) (lf 1103489671851704356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913040483) (lf 999881587628425238) (lf 6913040483) (lf 6913040483)) (lf 3375461))) (node (node (node (lf 2483134469) (lf 1035930178205564986) (lf 2483134469) (lf 2483134469)) (node (lf 3288653833) (lf 123158993387596) (lf 3288653833) (lf 3288653833)) (node (lf 117661570236610) (lf 5682227753418909384712) (lf 117661570236610) (lf 117661570236610)) (node (lf 2007251) (lf 999890383721447462) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 1116987276057215004) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1130484879457419272) (lf 7449485359) (lf 7449485359)) (node (lf 1958095) (lf 7231790286609372577804) (lf 1958095) (lf 1958095)) (lf 3178765)) (node (node (lf 14429905047) (lf 837768493851426868) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855638) (lf 137998775877654) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885015) (lf 8781343814799604269076) (lf 16711885015) (lf 16711885015)) (lf 3440955)) (node (node (lf 4228112407) (lf 1035927976967716918) (lf 4228112407) (lf 4228112407)) (node (lf 12819325111) (lf 137999850012710) (lf 12819325111) (lf 12819325111)) (node (lf 125909316706469) (lf 7010591495007622332442) (lf 125909316706469) (lf 125909316706469)) (lf 3309935))) (node (node (node (lf 319495) (lf 1026932871938015243) (lf 319495) (lf 319495)) (node (lf 10920940896786177097736) (lf 131956429455444) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 12101532535098123517960) (lf 7010501413119470108680) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 2007221) (lf 882802290967740464) (lf 2007221) (lf 2007221))) (node (node (lf 11879456909) (lf 1117010365801742364) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 134699301863432) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 7010456379322219577356) (lf 14430134467) (lf 14430134467)) (lf 3211543)) (node (node (lf 118757323341960) (lf 1008926175378751540) (lf 118757323341960) (lf 118757323341960)) (node (lf 9076626847213796245654) (lf 1130494776270176282) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558297154224209946) (lf 765693307493105684) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3260747)) (node (node (lf 1335331) (lf 1117010367815008314) (lf 1335331) (lf 1335331)) (node (lf 12617973936) (lf 1130504673351368752) (lf 12617973936) (lf 12617973936)) (node (lf 16040911015) (lf 7453232293481722200100) (lf 16040911015) (lf 16040911015)) (lf 819740903416971292))) (node (node (node (lf 24740152582149) (lf 123159932780555) (lf 24740152582149) (lf 24740152582149)) (node (lf 837765199679471754) (lf 136355549724758) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 120410416455883) (lf 765686708812726280) (lf 120410416455883) (lf 120410416455883)) (node (lf 1121531563521802424) (lf 8781650079365475319864) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7748434236364146507923) (lf 1116991675177533484) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 1130494775330652172) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070629994644) (lf 6789167508031340363788) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227943)) (node (node (lf 120407194837147) (lf 7527109351664846848054) (lf 120407194837147) (lf 120407194837147)) (node (lf 1531963) (lf 138001057775648) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 8781343815899115896854) (lf 123710025162959) (lf 123710025162959)) (lf 3490133)) (node (node (lf 6778429477) (lf 1117004871196311624) (lf 6778429477) (lf 6778429477)) (node (lf 55531042086981) (lf 1130534360702631992) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906676941) (lf 855774094523088932) (lf 15906676941) (lf 15906676941)) (lf 981879282806915079))))) (node (node (node (node (node (lf 286725) (lf 94565113888779) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 8412679177889687191624) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747289283) (lf 1130525565012131902) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449960551) (lf 8191264186018032074788) (lf 7449960551) (lf 7449960551))) (node (node (lf 86321394720901) (lf 136354072313863) (lf 86321394720901) (lf 86321394720901)) (node (lf 26941055082509) (lf 136354476015706) (lf 26941055082509) (lf 26941055082509)) (node (lf 981896882577490058) (lf 8781442887394336833544) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056429) (lf 972885278631592004) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645083369476) (lf 8043618180232095678508) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388627) (lf 1130507969470382092) (lf 12282388627) (lf 12282388627)) (node (lf 14564384979) (lf 765688909446594572) (lf 14564384979) (lf 14564384979)) (lf 3195179)) (node (node (lf 6862900449933387776138) (lf 1116994974383554614) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1414162721943142426) (lf 16845176864) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8265145767599913156766) (lf 8781397859094644441110) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227993))) (node (node (node (lf 1597579) (lf 981884783653765174) (lf 1597579) (lf 1597579)) (node (lf 127005875364007) (lf 131954817974344) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 16442523728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507124990128) (lf 7969822193439333613606) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 385055) (lf 136354877718539) (lf 385055) (lf 385055)) (node (lf 130303739076749) (lf 16644964576) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 999873891047030792) (lf 1695823) (lf 1695823)) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 131956429127724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759972) (lf 1130496974890811412) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1549287205854937160) (lf 999876090070286348) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3473717)) (node (node (lf 103364630364300) (lf 1008926175512969270) (lf 103364630364300) (lf 103364630364300)) (node (lf 1548469) (lf 134701181108260) (lf 1548469) (lf 1548469)) (node (lf 15369789603) (lf 855768595756744730) (lf 15369789603) (lf 15369789603)) (lf 3539301))) (node (node (node (lf 11074084997) (lf 136351924568075) (lf 11074084997) (lf 11074084997)) (node (lf 3825606693) (lf 1117019165116121164) (lf 3825606693) (lf 3825606693)) (node (lf 1646665) (lf 6051198663690790535176) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 828755795293700138) (lf 2023603) (lf 2023603))) (node (node (lf 1140957193) (lf 819740901202378780) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1130493675550572552) (lf 7449468967) (lf 7449468967)) (node (lf 1513254010252492816) (lf 666609717644263436) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3162383)) (node (node (lf 10134659209) (lf 900818888634728500) (lf 10134659209) (lf 10134659209)) (node (lf 101717107859607) (lf 1130504671606538262) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564368585) (lf 81370840039444) (lf 14564368585) (lf 14564368585)) (lf 3277119)) (node (node (lf 14966579355) (lf 136355549462582) (lf 14966579355) (lf 14966579355)) (node (lf 105015911309487) (lf 1130500274902138922) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074083391570215076) (lf 90166933094432) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506547))) (node (node (node (lf 109960827576452) (lf 136353133191244) (lf 109960827576452) (lf 109960827576452)) (node (lf 58827831894059) (lf 136355549708372) (lf 58827831894059) (lf 58827831894059)) (node (lf 118760746287240) (lf 6272640657369000624136) (lf 118760746287240) (lf 118760746287240)) (node (lf 7986798647) (lf 1071953475720249392) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 123155772162076) (lf 1812111379) (lf 1812111379)) (node (lf 16174686383) (lf 137997836943368) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 855760899175350284) (lf 48933972369477) (lf 48933972369477)) (lf 3162395)) (node (node (lf 1269787) (lf 1035951071677956148) (lf 1269787) (lf 1269787)) (node (lf 171527639580724) (lf 1130514567479771162) (lf 171527639580724) (lf 171527639580724)) (node (lf 1126021967331868874) (lf 882786897804951572) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490125)) (node (node (lf 12013838499) (lf 1035951072080609338) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 138000521101360) (lf 14161584323) (lf 14161584323)) (node (lf 7047274569) (lf 7453250307880231714852) (lf 7047274569) (lf 7047274569)) (lf 136349911056391)))) (node (node (node (node (lf 155659) (lf 136350985707564) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 1117010368754532424) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125907840344261) (lf 1130514570298343492) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449927759) (lf 1071946878650482724) (lf 7449927759) (lf 7449927759))) (node (node (lf 95118293049477) (lf 126458870415371) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351104630041640972) (lf 131956025933914) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 44535388921869) (lf 8781478916191355863048) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941693) (lf 1071967769371410506) (lf 1941693) (lf 1941693))) (node (node (lf 99516339626131) (lf 8486403088396713525292) (lf 99516339626131) (lf 99516339626131)) (node (lf 1482805) (lf 1130525561656688652) (lf 1482805) (lf 1482805)) (node (lf 122610110881943) (lf 7231952416195958210572) (lf 122610110881943) (lf 122610110881943)) (lf 3375405)) (node (node (lf 8043618172539877081226) (lf 900819988146356278) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276699) (lf 1130496975964553252) (lf 105015911276699) (lf 105015911276699)) (node (lf 1004422578034032798) (lf 8781478923887937257494) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473755))) (node (node (node (lf 873787397950750852) (lf 136351656099851) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 126456052433063) (lf 8486457149184428113996) (lf 126456052433063) (lf 126456052433063)) (node (lf 15503794371) (lf 134704670769240) (lf 15503794371) (lf 15503794371)) (node (lf 811091) (lf 8191210143922015158310) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 16643866635) (lf 1187979) (lf 1187979)) (node (lf 8707709976289488486540) (lf 136355549839460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6375989323) (lf 666609712812425228) (lf 6375989323) (lf 6375989323)) (lf 3350935)) (node (node (lf 10256777044238822162438) (lf 136350985437228) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9002857885867424645268) (lf 1103492969312894996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136903762043093) (lf 675621314945531924) (lf 136903762043093) (lf 136903762043093)) (lf 3408183)) (node (node (lf 2214846491) (lf 1117012566569861174) (lf 2214846491) (lf 2214846491)) (node (lf 12685058205) (lf 1103478676869480486) (lf 12685058205) (lf 12685058205)) (node (lf 1876069) (lf 6272640667264605274138) (lf 1876069) (lf 1876069)) (lf 3359083))) (node (node (node (lf 13221601413) (lf 123158724673547) (lf 13221601413) (lf 13221601413)) (node (lf 7046897701) (lf 1117010369559838804) (lf 7046897701) (lf 7046897701)) (node (lf 57730333745221) (lf 693629111553441800) (lf 57730333745221) (lf 57730333745221)) (node (lf 1859795) (lf 882798992432857130) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 1116994972638724124) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1103478674856214536) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 6272568601973985820684) (lf 6107603027) (lf 6107603027)) (lf 3293455)) (node (node (lf 14563860617) (lf 1117004869854134324) (lf 14563860617) (lf 14563860617)) (node (lf 100617327796375) (lf 1130525562327777302) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 6789140490831622602772) (lf 16711950553) (lf 16711950553)) (lf 3195205)) (node (node (lf 999903581552459926) (lf 8043699252721969889338) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819341489) (lf 1103489672254357546) (lf 12819341489) (lf 12819341489)) (node (lf 13208400242012188368994) (lf 855785088431357984) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3187075))) (node (node (node (lf 352267) (lf 131955623551060) (lf 352267) (lf 352267)) (node (lf 90068884532267569981440010) (lf 1035951073959657558) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979639883) (lf 8191102041038283653128) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130743) (lf 882806687403638840) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 1117019161894895644) (lf 12013707411) (lf 12013707411)) (node (lf 16174686353) (lf 1130485979237498892) (lf 16174686353) (lf 16174686353)) (node (lf 1531270608053633044) (lf 7231862344203410636812) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3490077)) (node (node (lf 50031738740763) (lf 1026919678201331764) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515703) (lf 137999044902938) (lf 1515703) (lf 1515703)) (node (lf 9224371956382669815962) (lf 1071938082557263892) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244369)) (node (node (lf 15235080355) (lf 1117019163908161594) (lf 15235080355) (lf 15235080355)) (node (lf 1859779) (lf 134701986414640) (lf 1859779) (lf 1859779)) (node (lf 1630363545429098538) (lf 792723701350400036) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810742494416699403)))) (node (node (node (node (lf 548899) (lf 131953475354635) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 1035951073020133448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 1130534361507938372) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235982) (lf 6789194543922755797030) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 6346382602072256233604) (lf 16644833291) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577771) (lf 125359358820452) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 882780300735184904) (lf 112713566560397) (lf 112713566560397)) (lf 909375)) (node (node (lf 12147990677) (lf 1008922876306948140) (lf 12147990677) (lf 12147990677)) (node (lf 11363446580124630417428) (lf 1130485979774369812) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134423) (lf 828739304229896204) (lf 14430134423) (lf 14430134423)) (lf 3522861)) (node (node (lf 15944730714125) (lf 8486421108292781178934) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029082) (lf 1130504672546062372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101313240) (lf 8191264178321450680342) (lf 15101313240) (lf 15101313240)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 981886982677020730) (lf 2483101701) (lf 2483101701)) (node (lf 2617548809) (lf 1117012568046256204) (lf 2617548809) (lf 2617548809)) (node (lf 14430101699) (lf 134706147213416) (lf 14430101699) (lf 14430101699)) (node (lf 2023669) (lf 909818391173873702) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 6641602571436743295004) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 16644964458) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 6493920523659648335884) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 14429642899) (lf 819754095341912116) (lf 14429642899) (lf 14429642899)) (node (lf 31339772698647) (lf 137998642249748) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101272279) (lf 6789095454835348815892) (lf 15101272279) (lf 15101272279)) (lf 3277113)) (node (node (lf 2080595991) (lf 131956429209654) (lf 2080595991) (lf 2080595991)) (node (lf 4228341807) (lf 1130507971215212582) (lf 4228341807) (lf 4228341807)) (node (lf 13134550210374361710628) (lf 7010528444612839030810) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3506539))) (node (node (node (lf 7231862348606289805445) (lf 136352864755784) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046832137) (lf 1026943874570682452) (lf 7046832137) (lf 7046832137)) (node (lf 48933703852041) (lf 6125057697579801018376) (lf 48933703852041) (lf 48933703852041)) (node (lf 2040053) (lf 999892582744703018) (lf 2040053) (lf 2040053))) (node (node (lf 5436088337) (lf 918820093004709916) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 1103489669972656136) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (lf 3277077)) (node (node (lf 14564139157) (lf 1008923976355463220) (lf 14564139157) (lf 14564139157)) (node (lf 7010591510958326464662) (lf 134700509429786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909840411) (lf 6789149498030877360148) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 1297054836638056464) (lf 954865382698156090) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 12752224440) (lf 1130525563669954602) (lf 12752224440) (lf 12752224440)) (node (lf 16040911075) (lf 130849266532384) (lf 16040911075) (lf 16040911075)) (lf 3441023))) (node (node (node (lf 1400971) (lf 123159664746582) (lf 1400971) (lf 1400971)) (node (lf 783720904639398026) (lf 1117018066275565654) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385855918090) (lf 6789167505832317108232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117028512710705334) (lf 101162049732664) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14161207443) (lf 7379508371979579588652) (lf 14161207443) (lf 14161207443)) (node (lf 3959857203) (lf 137998104789004) (lf 3959857203) (lf 3959857203)) (node (lf 1098997070630109332) (lf 7231871351402665394188) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3277089)) (node (node (lf 85232590957989897477251082) (lf 131953475797044) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622837) (lf 137999849668640) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195735) (lf 6051225692985136201750) (lf 123710025195735) (lf 123710025195735)) (lf 3375445)) (node (node (lf 1351717) (lf 1008918480139419720) (lf 1351717) (lf 1351717)) (node (lf 46734412161093) (lf 1130514569493037112) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177957) (lf 828752496758816804) (lf 16175177957) (lf 16175177957)) (lf 837764092583575563)))) (node (node (node (node (lf 1335429) (lf 837769590141796359) (lf 1335429) (lf 1335429)) (node (lf 3691372583) (lf 1117018065336041544) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172896167502018) (lf 134703731245130) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080995317645164718) (lf 7010591501604692099110) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046286980775231620) (lf 131956697292900) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 131956832206950) (lf 97318390243469) (lf 97318390243469)) (node (lf 112713499443340) (lf 972852292208951304) (lf 112713499443340) (lf 112713499443340)) (lf 3162371)) (node (node (lf 14295670933) (lf 1117012565898772524) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740197) (lf 1130493676355878932) (lf 101716973740197) (lf 101716973740197)) (node (lf 16577650839) (lf 8191264172823892541452) (lf 16577650839) (lf 16577650839)) (lf 3309873)) (node (node (lf 86322065875085) (lf 8043744286519220420662) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548475) (lf 1130514568150859812) (lf 1548475) (lf 1548475)) (node (lf 7181475939) (lf 1071939182069088278) (lf 7181475939) (lf 7181475939)) (lf 3391845))) (node (node (node (lf 4630618117) (lf 102261695397895) (lf 4630618117) (lf 4630618117)) (node (lf 7046832167) (lf 131956429389900) (lf 7046832167) (lf 7046832167)) (node (lf 126457663258818) (lf 630578716770140168) (lf 126457663258818) (lf 126457663258818)) (node (lf 2007219) (lf 1071947978162110502) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 8412526031313100505116) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1130485978969063432) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 7453151215494289850380) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 118208171532435) (lf 1116994974249336884) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 1130493676490096662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622493385) (lf 738671705165398036) (lf 123709622493385) (lf 123709622493385)) (lf 3473723)) (node (node (lf 6375596055) (lf 1080990366620762166) (lf 6375596055) (lf 6375596055)) (node (lf 12819325103) (lf 1130525563401519142) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 8191183115727181119514) (lf 130307497435301) (lf 130307497435301)) (lf 3342703))) (node (node (node (lf 1122313) (lf 112157300195339) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 136354475966548) (lf 1400875) (lf 1400875)) (node (lf 14564270277) (lf 7231862342004387381256) (lf 14564270277) (lf 14564270277)) (node (lf 974951) (lf 8781532981377116962864) (lf 974951) (lf 974951))) (node (node (lf 11879456905) (lf 1008926173768138780) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 137997836746760) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 7453178237092054122508) (lf 14430134419) (lf 14430134419)) (lf 3227927)) (node (node (lf 118759605059732) (lf 981883681927544884) (lf 118759605059732) (lf 118759605059732)) (node (lf 9076653869361651826838) (lf 1130496975293464602) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558295504352788506) (lf 7231916391796985692180) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342667)) (node (node (lf 2885984291) (lf 1008926175781404730) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1130507971886301232) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 8191102056431446442020) (lf 16577781927) (lf 16577781927)) (lf 837755301926486044))) (node (node (node (lf 42334217805837) (lf 123159933182042) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1026943874973335642) (lf 1417261) (lf 1417261)) (node (lf 120410282221763) (lf 765686710423339016) (lf 120410282221763) (lf 120410282221763)) (node (lf 1121531563521802424) (lf 1071957873766760504) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1220629) (lf 8043600165833586163756) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1130496974353940492) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 7010528436916257636364) (lf 1761367) (lf 1761367)) (lf 3260711)) (node (node (lf 120407060603027) (lf 8043618185729653817398) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638576050203) (lf 138001460477984) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025162911) (lf 82470351667222) (lf 123710025162911) (lf 123710025162911)) (lf 3539285)) (node (node (lf 55528894341157) (lf 1008922878185996360) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 1130511271360757822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676909) (lf 7453367401470543560740) (lf 15906676909) (lf 15906676909)) (lf 981879286095626284))))))
set_option maxRecDepth 524288 in
private def p34166 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17415f81951ede2c541308b89005223d45b881951f062f6c34486870562078c5e282bf00ba00b40648f4900d61a0c05f81cd0392122461a8b5518463ccc07485570eb93e163e886e89f0709847be82cf0d0a0a4c13e802911ea2eac130827f162a00f45c480c91e9201ac5b8819501023e0635f86a51eff1bcc0e84f7d8d121a1c34282af056601dc16a8f789e9b098434486870d0a02bc05982e91e9a0abc7bdc2b31ef3079413e4f4d84c20ba45f98f3d0d12036c1ee8f4d15d13dde2548c2a9eeb02b436386a10ffb1dac260475d82ea02b437484878fa21b22006c1750dd21bb435286ab0d921d74056800d08e509862438f5117b62e247a487fd016207340e481c5186a2d545b88f331e7e3d041304f738dda1eec3ae426181d2016c0378f59015a09847b2c1731ec73d5c37347fd97121ff43448f651ec60f727b4c6891e593d963fe8f5d1eca0d445e28bfd0d123da41ee80df04822ba27b4cf5117b6121c7b887fd1eba3d941a88bc5057e01745c48f4917fa01bc7b4823b1ede0b3c5f94f718d121a140398075034e1f9413287de9edf030c2538f5a9edb02b47b5cf450de13da67b28b890d1203240678b1515d201cc0218f47012e3d9e0a381a49ecb1ff47ae833117123d243448b5500b60f74791812b0db61a843788f631e8207427b1c1911ec22dc479f819501ba2c527b0c6850d063d7e03a818a9e7f3cfc0ca807316293d7634486851eab0f2c16783dc8ffb1ff41e88bf28ffb3d445ed848705022eac1418b15009a01cc3fe837517123d0c5748f550322025c7a68f3c9eab016406a8f49056e01bc7aa81cd186a3ccc7adc0ad1eb31b1c7abc6a10de2074a7aac68507963d361a18f4b847a2f127a1c04d00e61a2406d820f012e00a40a981a511eb071479047fd86ea121c7a88bdb0d1202cc05c80bd05b20b3c5e28bf305020a0c5d58b15009a025c11e8ae9041e054c0148f2103491fc637087bb0dfd1fb636d87cf0d651e2e37986d38fa21b4a243c6850ffa1e2c24383691e860f2a243c78b07a22fcc3fe84870d0a08445d58233178a3d0c1a183ca8f171ff47a584870f163d445ed806f0d0a2ff47a68211175607f4126824711ea23ec3f887ed15d22fcc7a1826701be0f2c0618b890662129c61580d7015a1b1c350873306cd3d365fe87fd090e1a24342864d0c8218e4193832900a2084c0f18f43178a0f2c1ae8241028e2ba27a1c48705b20b3c5e28bf3047608cc5fe8bab06ea08423fecf4d0d061ffc3fe8f4b1ea22f6c05881cd0392071461a8b5516e203a47a18f269ea71f543e14f518d0a086603b82189e47038c0748f229d7f01e475f4f4f8d5a1c027a6c683039a071461a8b710aae3c9a3d8c7d30f613d1e34286831e8d086616a82788423084400f82189e972e247a4c1ad0d0a1a0c0d781b116e22d5403a8f4781e6063a7a2c7cf0d8d3d0e5b88b891e7e3ccc03686850d06155c48e890704ce05d437486a50d9202b47a0c0d718553cfe0c88193032a2ce458a8f398096025a799c683095e3c9e7698c22890f121c16c82cf178a2fcc11f8c38890f3ccc7938f3d090e2ba479c8bfd07a22fcc11e8249178a3cd45d54f2b8a6e1482243cf2b00ce1a1c3248639090e170279ec6851e7702c405983ca9e7309341208bab178a3cde16c8f3583c608a2799c6870c92190431c85c30b8230e433d805506ee0f441078bf303c608fc5e24f279e4e190431c83730cf53cc616c8f2f83c608aa796c0df07b93cae34386490c72011c02485c69e5301240334f278d0e18944984487901e1a0c48f892f081e10142434f25804200b41074f239e422dc2243c915090e11b46114f218d0a1a0c78fc075031d3c763258641087e110425d85209e3719d41b7813d060a0d6a78cc65b081a13d2784cf090e7107be0f681ef0ca93c5e1d58eea9e2b195c2a286789e2704f41ae47238fa61c8a788c65d05f60ca2787c66f0cae0dc433e4f0d9d8600ba1bcc3a5022e0de2396c7d50e590de632b82fd06f20ca2785c65b09a614c408c84f69e131f543904f07899e13b23e2c7c50c691de63e687788f171e2c4904f058d1e18a23c5cf0112551ac6358878b0ab13c0e1e8862a9e03153c2cc4eff8ab60e0c77ec7910f361d0277dc7771df31f543c54ef78cae19e277ac5030eee1e063ea87809de71a141cb8399061209da392c7cd0e493bc61bd83d69ddf0bbc17380c29ddb07cc16b82769dd7022c0d34ee98c9218ec7514ee785a609da772c5fd082e1272771c65909e93b862928edf899a13aa76ec01d0056108276dc1e703ca3b4276cc3971da23b5e03b81e505aa09da76ac3eb1d593b4e03c84b507d612221cdc68507460e6a768c68507353b3e25d81cb0a36161a766c3a90d213b2e21f867108793b263dd86e09d8f0e8417e83269d8b02ec0174ec383ce07a432a4ec1896a10f275fc4b709113af633685849d77189431682d11d7312fc0614eb78c86193c290467f8cd619fa75ac4a909891a0632b86809d67037c0334eb18f9e1daa757c2d10c3d3ab603c84b50901162656d855715c516162c480bf0b093aae26e84df0ca618f41938ea9841a08140174ea787621a42752c64b0c7a3a8e1d586909d4307ac13a479f8fa61e7a74fc6010d213a763298645038607141ad4e9b88da157a74cc0fb03113a5e26b84d9005d3a560f582d30461) (ReplayFast.packedGroup 6 0xecc34186850466247c48588fd02da3e4a48ec323041d1a861b783ca82df1a845818fcd035a1a0c7d5816f04c23d4435585eb1da624265c081b1169505be58186a1035a1a0c342891d121208cc0b78f951f9b05343f94f958d0a24241b183b30d1218e43268f21005200740768f43065a23ec7c9c2f71fa93d0e1ba820e960708f411f8ae68fe73f3459d81af16791aae0d68b79035e06c45af8fab16851a8611e82611ea23e543508acd16063fa2350c2331f2a3fac13086a1057201747a881530fe62e3c59f8b1f00de078407286ab0c1d1fce7f58f511f2601bc03587f315fe0dac7a14f939f2a3fac13086a1057201747a88fed16861a9409586e10f761b347c980ac9fdb3e547f682608c1f017436686ff015a183c1114fed83c21c127f5c26106ea0ae402e8f51046608f410e8fed0e0a2b345c78f4315fe3fac5e9471984d6121e05684870e0d1c1603782b900ba1c7c170860b0e3209ac3e787049fdb032c7cd80d515ee3d0c5ba4feb80d62ff27f4c05d04c20af4037871e9fcf1a0c7698bd09fcb1f2c37e4fe382562d0a350c68503920d141e582d50d4205347cd46a19f563e743504fe18dea3f7e3e586b68d4305347ef86a10de2076411e8ac29fbf017415e86c7015a12c411e8fdd8d063b4c56d4fb584c20af40068fd91fbe3ed47ee81c91f562d745bb81af029a05245658b2300b2064c7ad4fdd801a3ed47ef8b411fba06c45bb4fb58d0a01a4036806f16ba2eb40e28fb49fbf03545bb4fdd801a2d0402d82611fb20af405686c70d421bc40ec8b769fb73b4c5dd4fd9895a2ef27ebc05b015a3e940994fd586263c241c14fd38faa1ce27e8c0bf07953f3e3418ed295631a1c32486410c4e17845588b869f9b06c40db8b58956317345584fcb8fa21afa7e4c5b51ea718d47a9879c9f8f013404b4fc58fa21c1a7dcc4bb1f713f0e05680831f831b1c3e786bc9f7f01cc02180968d5f02b435786d09f7b1b2c0564fbb896e163a7dcc6831f5d3ede342806d00de2d845e38fb59e420b547d9c02904f93ec616a827c9e8f06bc0d88b611e8e2d127d7c51b0b1d3eb634184b11da62f8a7d5c0751e8d3e8e02d8fa29f2712b45e946a581c603a447a8b5e801b098400686a51e452ff606c84ad0e3d2c0e2568ade95f703a47d148b980b604aa352cf7d1ea20b6434486850d060d0c1e58229016e02fc0d681cd038a00b40ee81e3034e12245fe86a516f62d845818b93178e2fb45f181950aae0a1445c46a580b63e747c98fab0d4a0a041418afa9f570af45c08b0b16ce307406a819509663e5a7c9c689034e1a0c57f8b8f16be2de45e88bd7050e06542ab88b897fb072405b8f511f262d0a006c2d9001a078c5fe8f229f533e940564fa39f4602b27d3c7cb0dbd3e9636f87cb0d953e8e35586cc97cf034c5f3471f815a1b3c17086ad8d5a1c7a7d0cfa116da06fc59d4fa1836e06ec5a74f9f8bd62d2a7cec06d00de2d7a7cdc0d901a22b7a7ccc7cf0db53e5e02d8f5a9f1302b47a2cf450d6500360068f889f2b035406c8b829f131a241ee8f7385b22ff61a18228801b1a2434382d900e61d7415582610d06007c014802d11ea3e2405880bf035a073404d8097091206942458191001a07245fe400d805223d40ee86890d0e0b643ae82ab00de0b0c7ca805b001a3e5c5b08bed17c603a425985570bd611dc7b981748ddb1eec3764f978492091c14086a517ee054c56d46a5858601bc34184b10bd6247413587070d4a1b2405680d516b2155c5c2400d97262d6c5ba8ba5173e03a406a800c9f131a2416c86851f120f2a7cac6890d0e0b643ae82ab0d0a3e4c1e5834306a22d1c5a28247167d3e4e01488f5005a1a0c05f81cd039212245a28b3f16762d2c5a782810bd6155c48e4bfd97fa2d0a791c68907b92ff65bc8bc716be2f5c5e880d5057a01b4074800d8966155c006475d8d0a3e4a130c6890d0e1a14130875d00e63c8c7c682d917fa0aac7c9c1eb04f93e460c881d097fb3c8c1e88bfd1756093c61c4f8d9e462eac5e2823918713d067a08b889f171bfc355c6ab0dc204aa791c75d04c20a6414f8bdb17e601bc15b8f23035a07340e481c5186a2d545b88b891e66016c06a80ad1f162f1406a823d04762ba45fe8f8d1eb13e3e114833102553c8e79181911ec22dc43ae8261053e2fcc7c58bc5047a08ec5748bfd1f1b054c5c4819316713e2e3ae8261053e1a2416c81e304523e261a183dc9f0706dc0954f4985b20d72791cb890eba098414f8bf31e9203547c182d9178a01747c4833104762ff41a28b551e463e1a7c4cf8305b22f147c48ae900ba03043ae8261053e2fcc06a8f4905322f6c15b806f0d063d740a681d116aa1bc479186a10d8e1b6c056812d1e6613fc2c78c349f131d741308f8305b22f1414f823d17e53e0e3ae8261053e1a2434283cb1e9b0dbc1ee475d8eba02dc7a6475d962a09847be8b8901920b3c0358f8317b61d747a681cd0392071461a8b5516e20654074805b1e663d247ac80ad057e2f1411483311f0f04ac7abcf570db53d361308f7d17120b3c58a827f0d0a0f2c1988f4d032206547b08b709e9b03247a4806b03a21bc437986a10d4a1b6c35f80810002001401d803302562ce4574814716a91d76344868704c23e0c1588bdb162a3df45c480c91e920b3c0358f4d0052078c47a8bc516e2)) (q (ReplayFast.packedGroup 6 0x3ffa7bcc0e9036e01bc1bf833902e63cac7d386ea8e1b1e5c3864b938d0a2e4c5e380771ef140ce1688620a06340c45b84fd583ca3f52818c37f17b540be2448be28ea31f2c3a8502d83ca0aba815c0730d0a0a5413c50299f8202b2813c04d053240960f2820ea0471b240564eb1815a131c75886c6a0430b44312501f819e2dda80ec0e701ca2d747d58b40a03706b47b087f2a0332f1c1bf8bdea02b01dc49e5005832206544d18b049fab1a1403b829304f53f367f081d09f8f078c7b94fb780a2078c1074f878c9219048024f4780b2031c04080611e8b3f7c3604f2b81d204aa5fec06f04d12fae3098bdd8d0e18925b5cf2101da06aa39cc0750d121a0c342801d00a2013439c4b19859609f249ec68512792ac60b788e700be0dbc3e9cfab0c9a19040ad8b0306b51cee3e9873a93d3016406781b11f0d275e7d386f491cf275c4738b190d122ac44f48ac0956305bc4eb8b6104a60dbc5b149e982a60f724ebc8e7163205bc341864d0c82275c02280df00ce054c0aa814716d62cec1ad83c513d22db4558843120392ac6341895e93d31904325901a93af2b044eb83d116c609645b749d782de193432089d706de0d6a4ebc8e70eba2c624b9c7750e921b124afc5990b09239e0b7836f0d120f7434480ff12be2d8c4b981a506222d6c4eb854f1346242c47349a380e6268a4ebc689034a22c4478890b1347037414f8fc692e703fc34486390c82192c27b867d14ca04040d288f092bf03fc32686890c720ca44bc868312be18e4320867d0a7a153c4ac85850ae62db2357c6af0ee924f60f582d304f924de34d8b5492070b34114425b84b61c9c381c7c10e0523367a280608e7306ac0c6416f82de1ce434483b307ae0dec1da89c48fb31a240a983d68ebb1a240a483d68e731a140b783b3119a1a241eb4705859a3cd20b7c6850e0a260c39c87d902de240c5fa416f8e0a1a1439c893d13061f64420816f0eba07141e582d9059e24dc5588beb17ba08cc5cb49378e0a240e34288cd86f627ca3aec6850d1218e43258b19034a233408089d709ee150c4f4416f8d121a1c5818b6307a22d844818b5b03f208cc0b78b5d05560b643ae490396060f445b08f3716ba08f40a98ac08e731a1438289830d1218e43268375064e0ca439c8ab116c91ce634288410d0625ca382c7051e8e0d8c39c81f71f262ff239cc7390d0a1c147a389a3038a0f2c16a8b0307a20d8c34486390c9a1a1c19682ab126e240c4dac2f703f23f524d1c3d11e7a20ac5b089a305aa0b6416e8b5f202607841198fcd16b5268e34189ab0c821a143258fe9079607345b6857313463cac4da4f478e0a271431c86410cfa153c4da47398d121ce41eb4bfd86ea24da39cc70506f62712382c7390d121c1455883d697d71a2431c864d16ba2ed458183290fb12ac634483dd1eba0b3c0e281c916c62cec19b8f3516b91c1639c86830d0a0dd480c8f3d07a240541e580b901820ad416a82d905ba404c130821d1f9a3eac47a8029003a00ac071820f091209fc558901300ba09845f58bfd1f3608f45668abf03621c125fecfb71e8e2f1c7d68ad104d6033c2434beba0260174130868302b22ff45a28fb71e8e2f1c5f5826b0e121f2c36f812d09fe14042c78bec97fb1a0c06a8bfd036206d45a7901d8b32162a5fec05d0e0a2f440388bfd17a53f36130868916b22d845af80d5047a2b047e680470e0a054c13f8283034a025c5795015a03207140e481cd202a2db280cc3750e72403c5b28129203a2f7c0c581c7180e40561bd9014831701d43418685031e062c3448029003a03b480c820ea03b1a2416f83d8a03714042b885210b2629c280cc29f0355404e7da8bb08e731a2431c864d0e720dd419349738216045c0c647398e721f6631c864106c60d944bc867d0a9e25a239cc66305f218e432486870fb20e0c39c873d0faa1f34390873106260cec0fe8239046625cc2e18aac92e718e4320867b18160f445f847d992f2198c17c86490c820e0c39e87430f9a1d2c39887d9067a0cec094821b0442404c4b9869d0c0a1782809c68312be190432585710ae625648098968a02f1a2431c864d17ea2d8c5818328a02b1a0c54886410c9615c42b98a7b1e562a92809c5350a41404636780aca01f2d947d58b48a01b2d1c7d58b62a0170bdc18a500985ee0e0a803c27d179940162f084bd0c39400e17b8312a00330042588c0c9ffb01d43428ffc9fff07141e54ffd84f609e401480bd1e413eae0e18faa9ff301d434186851ff13fee03a86830d0a00cc01a8b0716563fe6076819f03193fde17c83b507053fd65af85eb16cd16262c48ac09fe718b430e4ff182de0b7c7914fef856e0ae45d64fed897e162a7edc4af1fb53fae2b98b4e9fd31a140e4834507953e5606d8fbe960703b447a416f85be05bc7da82dd0d120dec7ca81c51606069408a815305be3ed47f48feb04922b9a7f5cbc305ba0d0c11481e317513fa6125825715962b1c0f1891c960722f405f80b1016e2c0c0a98f391fd23fac0ca8ac304ae2e1a7f5cac104ae2dba7f4cabb04ae2c4a79cc0b1016e3ce2581c6830d0e242c04b809d0042013c244849c9217242c5818aed03262bca581c199032a2c62485cb1b16b2065c57b416f86c61a240b782dd1606054c1ba837b1f2a07140d2890b11793e5634286a09217) (ReplayFast.packedGroup 6 0x18241e886db04822c1236dc9a304822e5a34fc0cf08d606b402c869f164608f44d68b6517be03a479589e90db606440ca87cf180a2c1c3598061134600dc5cd49ad835a1a7c59180bd016e01643448685058a08dc12289ad04f23fe40748f2b13d21b7c0c881950f961d141ec83bb06fe2bfc4d18b8e9ff311ac5b749ad96461a7c11b823d02521934320836108d602fc05e8683135a2ac45b08b5b1faa0bac30e8b711da63fd24d6c1ad058a0164344868301d23cac4f486df0f961d141ec82eb077605b44d64b238d3e11ac0d680bd00b22d745db80e91e563fe44f486df15fa06440c987cb16461d1479c8ffb175a0b041bf83ba8d3f11ac06781ad017a1a7c5ae8bb700da3fe457e90070322064c5918f3904fe3fec5d682c106fe2e1c4d18b8d03be09a438387d10de607627fdd02b05323fea803cff915fa11ac5ae80cf035a02f405b86851eca0dfc5d6827d205607947fdcbb104922e327fcc46b16ba01b406781ad017a02dc342819503a23d9437b837f0f762eb4361827904fe00cc0404f6581d201b47b2469f88d6033c0d680bf00b21a2419c8b651e8e01b4074869f032206940d381d100960f6437a86f70f961eec35386b70dbe1dc409684ff1ff2018400c844707be10f27fcc0b1016e00dc01c8b9b17fe0a7c04d848b092e300c75a8c008d3f0ce47a38129180a1a7c0198037160e2e6c4d1823d20751a7e2358b6501d201b409481cf019e06b405f80b700b21a0c03086b30f9e1a7c36d8019025a0f7c27f84890b0a30042cc83e117fe3eb622f843c9e8f02f405b868503ba07848034c05825211ac0e78c0308ae3d1c2858c049e8f111c05f844d17fe3cce1f1843c926f055c2cc47398b96188235fcbdb1faa2eaa304c1ad017e02f45c981e1057e02b41118fad0b9618845f9446b835a02fc05e80b70d061a140e3846b0c1224dc35f8bbf16ee414c5d68ffd04fa09fc014802d031a12240c88bbb00e2414480f81d113d21bdc80e87bb16461b0c7fc808115f91afe05f80bd202a415c39c8f330d7d1ce603780711fcd1afe80a81c5035a016435f8bcd16f2033c7a3873901593d1e80a80bf017a0b248268bda8e73182480a8b79019e24dc82c46bfa08624dc30481c5035a016435f80051ff604ac1608fa88d7f410c49b8609038a06b405e80b700b21a0c34286bf031a00a4071812b0dc21eec36680ad05820b0c11585dd18191afe0e281ad017e02f402c86bf20861ce40568b1b85820b0c8268c0c8e7324dc30481ad00b21b1c36587cf0f961bc436f812b01ca40e457b8ff916351afe0c88167156207140d680590d1201ec06381ab0d7e09fc1318285015a1b1c3e786f1206e0f5c0f1873912391afe06389370c1207140d680bf00b202047a386c10d7e111c3e587d10dbe1b2409880ad09fe0b041618c0d0bba110a82bd015126e18240e381c5035a01646038b8517ae033c03782c120ae02b482cc6c70d961f3c3e586f10dbe40e282bc1c70d0640fe81f90559da6307281fc0bf017a12c48268c34926f24dc0e3833108d62efc81f8ba504a230ca7bfc5eb183924de23581ad017e02f405b86830d0a24dc80f8b7720a2414c5d68ffd04fa09fc014802d03ca06342448b8d03222eec0388f7f0fa21afc0408afd205609245d8505388d641447ed81c5176e407c0d6805900de0b0405686c70f9e1acc5e1806108b22ef2828c033006a2bf47fc8b22a09f016401c845300c13f6e3418fda926f02fc05e89371e6712cc799904d8bba1882825c2c917b541263418ed3173d24de49b9015066207140d680bf017a02dc02c86830d0a08a4014802d031a12240c88b8118022f44067806f05823d6a49bd0150662059c55889370bd640fc820cb8f04a22f6281fc0bd1e6924de19880bd045208bc0f185dd1756094461c46099f56071c5a781c5169211ac5a080bd0c122cfc0f1822b0d3617745aa46099f5609445a9446b838e07147d581ad017e02f402c846b0c122cf45a48b4f019e0b1481f9049208202b436587cb0dfa08dc59f8fd51686078411185cb0c4224da824c1c5170f1a241ec460980be2e1c30480cf1f362dea304cb8708d6059c55881c7035a02fc05e8059047a08dc5bd8b930c121eec37086f72071411e2598f32a07b3b4c5c04b87846e091482181c7017e02f481e8b87208a2e3c5d28ffd05d6187434d8baaa08b3f545ec4b7596f23f545ba5043819e034c5c14b8788d6059c55881c7035a02fc05e80590c121eec37086f7170e40e60d680b700b21a0c3429038a07b11ac0b38ab1038e07140d680bf017a02dc02c86830d0a2dfc5cd80cf1faa2f3430487bb0dc21bdc81cc12b03a2038c81e446b838a11ac19c8f91848a302a7b5c0ad1ed60762235c1c50d120f647d5903915de00cc0e38b4f207e07145a482c5167a033c0d68059017a410405686c90fa21a8c36387cf0de21af40b38ab1016e1a0c342821d08d63e440c6446b9f562cf405f80b70d0600ac07180ed0912006458b8b4b08d6066404150399f56071c5a7903f038a2d241628b3d019e06b402c80bd208202b436387cf0de208dc59f903913454106037806b168640ac577503f8d0612bc7698b4aa07b06440c6503b97be0ce45a2503983223eac0d681d1167940de0d681d116e9182615f81e100de1b3437f80ad0446172c30486211e6630d281ac685059e))) (q (q (ReplayFast.packedGroup 6 0x1adc80a8f9716651a96055846b043a40547ce81ad017e02f482f87090d6e072413082c316f22d0c3528b3f1ec605d259fc21d202a1c2482f80bd017e1adc13082c316f23f6c1e88bcb1617064479f4709a0be08747ed903f015611ac80a8f9d035a016434180ad0d921f44374875b0e120f440e48261161605d400a80e916863b4c59f4b0b88d6087480a8f9d035a016405686c90fa21d6c0558fdb0d063dfc7698b0b002a03a459fc47916952c2e3418ed31fb63dfc235821d202a3e740d68059015a1b2c3e586df0d921f443ad86c70f9e1acc0558b0b167a2e0423c812d09fe3e7a585c6831da60644235821d202a3e740d68059015a1b2c3e586df0d921f443ad86c70f9e1acc0558fdb032a2cfc82b84ff1f3e11e45fb8b0b134609345cf4f9f817e01641ef8009087a111c0304f7f8322087480a8b7917963cfe0ca8aff134609345c747098d921f443ad87070dd23e740d68683039e1c240bb8175002a3ce41bf8c0d1da611e46004f39979a2cae5eb8b058d362f6a384c1ad016202dc34181910e121d745828b7f1da6064c0ca8c0116562c1c2f5804b08ee122c04c4b058d061a141bf89e11da61a6c7bf475d9712303479f837f04fe05e400982688e131d7459346d18da202b2353cb4f0aae2d2a307cc350aae3c9a055c21d035a02fc05e8683160a07340e580ab0d6e1a9c3848ed3209a40041bf8b1b1eca183a58dcb5509622d2a384d015209a3e5a35bcb1b202a2f34826902e8d4f02ac58281cb08d6087480a8f9d035a02fc05e80590d0602b436487d10dd21c1c769904d04da1a9c0b9801301d209bc7cf8b548d4f2c14055826d0d8e1f3c37881cd035a0dfc0e98b7e84db1b1c3e786f1043a405481e40ab960a072c136905f0156183e3078b888157087480a8f97015605ac0b681911fb611ac7ce81ad017e01640c98195207212c47e78b4b16622c2c4d18f39173e09fc01b81df04d21c243e586a70d6e1b7c00c806120ae0f7c22384ff087940e67bb8f269f2f3f9c2588bda84db2c140e6821d202a417c1368baba05e4122136cb0520be05b40c8846b043a40547ce81ad016202dc02c8683015a1b1c36487cf0fa21bc437487070eb62ccc7698bab17121b6c5c08ff90bd611d4136848b00fe09fc04e8af6975706b40ec4b3388d6087480a8f9d035a016405686c70f9e1bc47ed903913464102582c46b043a40547ce81ad00b2416c81f8b05039e417c13082c3015a1b1c3e786f116662eac0e88b8497572ccc10e901520b611ac58281cf20be0984161903f1f3a06b434185571da62e047cb8b4a966711ac10e90151f3a40fc0d6805920b62c140e7905f04c20b0c05686c90fa21c1c341819102da2ccc0b6819108d6087480a8f9d1fb640fc0d6805920b62c140e7905f04c20b0c05686c90fa21c1c34185571da62e040c9819516622c2c4d18f3904fe2eaa582c21d207e405482d846b1f3a06b402c8683039241741bf82c1015a418c36487d10dd21c1c82f8173002609bc8308b05186940fe05f80bd0d064134823903ea0c7064410e901520b6072482e82c106fe11ac7ce81ad00b21a0c05686c90fa21c1c82f9063186a2cce5c28ed30326065460e8b33161e17ac79c827f04d9418e82e90618aae1a6c793c6831e4d417e10e80bf017a413282ec683180e3b4c2ab8c00a0b73f9c2ab8bd6a0932f341618c0c967f2d1c57789a3049a2cfa5d5c46b043a40547ce826904da077c5d585eb209140f681e8b78964f2de40c98b26a0b31bc40ec505780b204b2829c21d202a11ac828cab120973fd45b844798bd611e281ec1ad03a140e610e901516f211ac5af81ad15fe40de0ca81d0a05f0b04825501f89fe4076074812ca00f1dac2634ffb9fbe1dba7fcc2c106fe005400b817908e209ba7edc21d017e02f43448b750c3a00341ec4fb5980e072c5a44b758d0e18b2304c6c70159087610e8b77019e11ac5ae806d16ea06b402c8609177e3f6c05686c70f9e1dac5e18bbd08b2131a10ec21d0c1209146194f59895e306210ec21d047a08dc122846b16de18245f886830d0a2ea42ca8ed31faa30845ec8b8d8aae2dee1bf89de843b08740e48f9096eb08740e48b75058a3e425bac21d03922edc16082bb175a2ec47ea8bc304a22e325a9cb53058e0b245db4b53978a0b146064b058bd641523a3c1e5046e2e923a2cfd5046e2d6a1ddc5eb13c1087610e83ba8c1308740e583bb968209145a9421d843a18241dd8b048c1f1a0c258903c877711ac5ac8237047a0ce416281ad017e02f402c806d16f6410c5ba81e106fe0eec3a287470f961eec37e860f04461ce45c44b2397963f545cb4b05843a2dfc10e8609048208f45be83d116f51b6e0e68b7e8d3f1f2c36f8f2a8c132ddc10ec69f043a18241e88bb504b22f0a304c69f043a02fc05e868717623c8c7f98fb4843b0734067846b035a02fc05b80590d06182436d8b050dea1bdc3e587bb0d4e1b34591823d043e08745b08bed00da03a40568019095e0f7c8174b23819e06b402c8003047a087c5f680ad095e3f3c5f14b05835a26b606781d88db7182419b81cd07a22fe436d8237172d1b6e2358b6300da033c0d680591faa40145e58f59057e02b42578fcf17ed1826235823d0c122d8412083d116c518260d6823d019e016403680e91e5627a43708191032a1eec36686ff046e) (ReplayFast.packedGroup 6 0x2df634185951506181c5404b3f87a201b402c82c7015a1b1c12082370f9e2df45cb86f1200a0742599c1bb1e452c9e0ec8b7896471a0c7698f5918491d6e1758278802f005c6148bbc8d7f1f443ad4017802e02ac34186bf16352c4e03b82cb0185233603c84848d7f12ec00bc46b002e3e445db446b8d0612ac2549054802f2c9c4668b53182e1a0c769806d0372016405686c90fa21d6c0b8846b08ae005c589907720e5005e223806d0372016405686cb0f961bf436487d10dd205c41ef8015002e10fc21e81790b9613fc1bf822315f61afc19982370d362c8c6168151169d11ae36487d10dd21b1c3e786b3037205c40368059167e2ccc1bf846b02f12cce3418ed316271b243e8875b02e201b459986be919b06e403680ab00b21a0c168861d1da63fe44668b1317862eb422c82c11d612c4e0dc817100da02ac02c86830d0a0b1405686c90fa21d6c5d4845918422f64239848f06fe2c4c41b904581ba030a5d4c0591d6123360dc806d00b200245d48bc308b22eb446682c101593fe6342807704f20bb617680c2919b01644664ba9837201b402c82c5015a1b2412282370fa230845d486e90e0e3fe48224b27964e301c25e90798d2a2dd2593c4a702e201b402c8683037212f45a980ad0d921f443ad8ed302ee2c9c599907788f21a6c60e4b338d3630745eb84730e8e123c5874b2780b205c425e84a700da06e45a980ad02ee02ac36487d10dd2305c5998457088e1b2c3e586fd07be005400b8179164e13fc22085cb076a088a593c4a715f61a6c5a78c2d0a262c9a0bbc6c90fa21c1c37481b900da3c9c35f8ff902ed305e5df869b17892cce3418ed30d921f443ad8b3f02ee1a6c25380c1017605c40368b3282ef1b243e8875b0dd206e425380b5017605c40368f270d7e11cc1bf848b091a123c0bb8c17162a0644027809896672ccc60e847917ad2cfe36387cf0d662cfa83acbad0e8e2bf2839c59502e21a0c3428b7b0d7d2c9e3268641164e05140a88358964f06e406080bb00da1a1401480e301d609f40bc817506fe2c9a838c6830b16163c32686410d0a0b3c1e5859907a2143c1ae506f815a3e940964ff38d0e0b747f9503b8d0e40ea836d0690b1d41ae0b38685035e1fcc5bf8351079541a629b8598a0cf14cc2cc50658d06418e03c8488a0c30af41638bb093a708f45d649d18d0e01ec24784a10d0a274c30389d0a0bf0ce42f58982a0a70b340615049961a1d1c5e9504197b61d1c58a503f889a13025fbc0790d0612241f284850d0e0b345fb80c2a07b0b348264bf1847a09145f84afb837201b457d4c29848a30a259fc059167d40ee16d8ff2a07312fc615501f815601643418fb909762d0480f858e968b016481d8131168905c60b880ab20571a0c25d8b1a8d7f2f6c03b893d178a08dc35f4fdb85b641327cfc0ab1ec93e5e5d6823d178d3d9634184bf1637163c2c5850b0b312bee07483391fad05c63418ed302e108767958b4e82e308740b880d318491d1e165902a82e305c410e8c35183a12c40368167015601643428f97180e1d1c5eb82c316362efc16c83cb06620d447d08afb0d4d2c6e10e8f6507a22c6a3a3c68500ee24f416a87469f2f05c410e8f7f8d2e30d27b2c23d17d93d8e7958b4c9e7f1a6c6154c0d87ca2fde06e84a497cf034c615421d8d063b4c10e4b7584c230323aec0d117cd08760b88557043a3cfc60082d9059e1d7210ec5571832034c0b88c23208e06ec03680ab00b21a1410e8bd1058602b436587cb0dbe2fdc4f08c0107960cc45ba4bf797761a6c5fb8c00843b1a1410e4bf7848208f45fb83d117c53cfe2ab89e18d36308a0b8c9e102e20b4416d8bed047a2efa791c1af17092dd61a88f2b0d4d2cce342893d0e8d27860b882db05a2155c3418ed30ebb2f8c35bc23d177505c625e861d02e202ac3428b751dde165441c446b800a018210ec077127a11aa0b8c16d02e21adc10e875d05ba2784603475d969e02ac34289e1180e0f2c19889e91709087610e875d05ba41723aec687166601e434184b9090a12241f2875d094930161408ff0966708742ab86b702e205b405586850d4e300416e83cb066227a45c046b781561a1435b89e1180e0b747f483cb06a22efc58dc24117f12786342837f17ae01dc49e82d70e8f09f43a38bbe8d6f087482e82dd01563fa42ab86b700f212e4061861d05de3c8a3aec0ab0c3a030c384c0dd0c591ade055868518020b747f483cb17ee0d441208bba8d4b0374791421d8aae1a141bf905b00ee24f416b827d03ca0874342807705ae09f401686830972122210ec21d177511ae13e8bbb03ca087611b8b9e8157410c10e80bf017a1a0c0558ed3209a414a136c695180d02ae055846b043a40547ce81ad017e02f402c86830d0a1a940e681cb0d6e417c3848ed304da1d7437487d10d9202b458d900106fe27847b2860b17111d760ba817701d20dfc5a4426d817a02fc10e81cd0d6e11ac80a8f9d035a01647cb826d01591c2682f86a5039a02ac341868503221c243ae8ed320020dfc4f0860b20711d760c8870920be02f405f821d0d4a073435b81cb015611ac80a8f9d035a02c402c8683015a1b1c36487cf0fa21acc37487070eb61d747698b3301d205e41bf8c01180a11e459fc00900c12cce5a48b4b1ff211e2384d05f017a02fc10e86a5039a)) (q (ReplayFast.packedGroup 6 0x38c16581770b1e13fc5d48bdf0bd62eec5a581e1067204bc37087bb0dfe088c2e68c2097bf3eac5e88b43037a2f7a5d4cbc5048a30e20bbc2cb002e07045d4817717bf1a0c34280750156063c0718fab002e2ac402c8071096217ac5d68b43067204ac37087bb0d9a02b40678b789753005c0e086830d0a01d4055818f01c63eac02c8bdb186a2ea403790470dc21eec3668be701592ec62f58bd29727005c5ae8745167d2c2e34486830d0a2c2a59fc01720a12cae5a189e916f1274e4e98b2b018202ec00b8ab101561a0c3429039096e2da460c818f0bd600a413e8bd296572a2c4e98c2b0d3630924e9c0bb1516005c05586830d0a12ec0e089d3202a40bc5c9818f01da405481780170382034c2538ab100b22cac03780ad0d8e1f3c3598b3f0bd605de34d8176967f034c02c8b39187200d422c806093a7005c25d81c115162d4c06980c1017602ac341868517263eac0c7802901c609f476984a7002e2ac402c89d300de02b436587cb0dbe2ea42f58bbb167e2d2a5d4c05916aa2cfc5e249d3894e030405d805913a62eb45a18071067202b47d28fe29727034c25380c10176005c55880590d061a145b88ed31fea2d9c7ea874704f201c45ad8af304fe02b401b848f1f8202125b6c5eb16852cfe19c812a96471a6c5b64a8b85a2005c05586890d061a1425e8b231516005c5a282d1097a2cfc30e4b458d061a1c03a807300f22bcc250885916cd2cfe0558eee964f0b145d64a8b85a2005c05586890d061a145458b6500ea3d840c780ed097a2a3a545c2d1002e02ac34486830d0a12f45458b2396d22c2e03a8f61031e03b4547ca8f01852a2e34190431da62a2c160806f002e02ac02c902b038211ac05686c70f9e1dac5858c2108b22ea2585d043002e2ac42368eb49517005c05586890d061a14545901516be01d47b0818f01da12f48298a8f81ba06aa49ec01701561a0c3428b65179a01d449e4a8b95160b4400b80ab097a18747fc8fe717a62eb45ec807109520b1422c902b03822ea2545c0c701a641224e9c01701561a0c3428b6717a224f67d9818e838306f40e08b4f1f562db200bd043002d0eee2a68590802f274c00b41778d06415200bc01702ee1a0c61584b11da630620bbc017095a12a42358f9f1e4d05c61bf833912fd005e00b89d302e200340bb8253047a404c5da4177802e274c0b8800d17d905c600b868713a618a40b8806d015601643418685127a05dc80a8bab151e06e405686cb0f961b7c545869b13c60eec1bf8b3f0b1d2a2e4e98177202a05c400b86870c522a3c0b38a8a82ef24f4055868302ee06e40db8b930c1905de0bb8b2313a62d4c0368059015a1b2c3e586df02ee2c2c34d823d203e2efa585c9d31e9605da49ec0170d0e274c3148171127a40545858a8f8d062dd45e68ed3151d2c2e80a80170d0e274c314817102ce12ec1dd869b151740c4585493d82ee2c8c4e984bb047a305a0bbc0170d0e274c314817100da01645ef8bf3151606e41648077127a02b45d886cb0f961b7c0bb8b2701561a0c2c7851b09fe2d120bbc01700ee24f45d8825f018205da4e9c01713a612f47f949d3802e274c25e903a97273ebc5a449d397e22c8c00b86870c5a2e4c5f884bd0c3a0b5c4e94bf1802e12f47ed8bed97e22ec25c9c37f16152c9e34d8bec964708f45db4a8f980217ac5474b0b82e21a0c34289e295171a0c342901913c51ffe3418a8f0c0e2a2a34fcb5320c23e3210ecfef057e2ec20bbc2371725005e0558017202a0b340bb84a7043a41343ff8b7509621a7a3ffd04718511a7e5fb8c18843b129c25684a91fb63c9a0bbc017059a02ac5918177002e0b3480a806d01560164342869f07960cc41a8821d209a09843ff8bd2843b01b402c8bd3043a1ffe16180ad0d961f2c36f80591ec51a7e0bb8017059a40540b8869f209a300c79f8c2c8d3f12ec25e821d18061a6c1dd421d897a30aa0bbc017059a02ac5918177002e0b3480a80ab0d061a1459383cb06620d4434f8fdb04c22c6c036805917ae08741618fa88d3f2c9c585801701560b3434283cb06a20cc41d98177202a05c434185710d3e16545ba826d0c3a3bbc175888304ca1ffa593c177002e02ac5938fdb185a40ac6034c2da02a30a60b880ab20560eea59fc4ff00b2146c80e8b4287771a0c3428bd7186a3b4c1bf83bb18392c9e59f8b2720f12cfe0bb903d002d2c9e2b8869b20e521662478858876f15c41db8eb082ef005c166901501561a140bb83b3079641ac1988351097a1a7c130421d80b2087234fc06d00b21a7c16180ad0d8e1b2c3e787cb0de21b7c7958b3e8d3f01645938b430d3e1bd25e1c9d703b12c2e00b80ab059a1a141e5835106620f4480a8b7917962d0c0748b0b13d12cfe0ec8b3c84db1a0c34289de82ef05dc25d860c82ef12f40bb8b75097609b20bbc017202a12f45d5806d00b202b40b886830d0e1a140bb869b167e0dfc31289e2967f12ec5eb4b23837241aa306c1b90376301a1dbc5950d061a144ef8a8304ce0edc5e64017815619343208685002e0b3c1e583d106ba183459f8fb916452cfe253907108d518363068017015605c434190710b2a21fc7778a848c1b02ac306902b1665183600b84bd04c219043268685059e02ac1e883cb06ba05c403680590d062cfc5bb8fb90b2a2a0c0ec860d1ed9) (q (ReplayFast.packedGroup 6 0x1a1459e8b4d0d522bba370cbd316f22eb457f8b43091e065419c88c2890b0704133c031017e02f430e80b70d0a1d6c01881cb0b2a099c3a2837f0dc22efc0e584848e8b1654341868520b6269c1da89de8dc3155c13646a9832a123c465460f8d061a144c1897f08da25f2133c139006107060e7803080fb1b84354403184ce00c45b28b7120562c8a018c2670d0a00c403b82cb04fa007c00b868700fa2b545ba80df018640ac411905d0c4a1ffa03ec06d04ce1a140188077059609f400f827904fe1d1c7ea825f0c9a19040dc902b103e037c3a280c306c2208c3ae86870c4a12840e0860f0dd601f43ff46eb8dd6181c4e1460f978a0ce4307482381be10cc033460f8d0630ac820860f091e264a40fc01702ee2b6a3a2c03100ee1a14165827d0052007c326864101be05340618359028a10c40334177802e2ba42588acb00ba05da375c683135226f423689968dc305341eb46a9802e2ba4134c69b15c5099e01884bd05963fe430e41c18d0e128434186850d4e2d34577848f139e0ed44c94177802e2b2c56f8ac715760b1401e848f019a05c68148084806300c40b88b65037a07047dc8b3a82e306e40db860d1f722d22018cf9d0d0605dc0b887f304ce00c46008b750bd609a458d8471a0ba20e2134c4bb0e8900c6326864106c202ac341868506fe00c45dd8b4b184601740f080e90672260c34d8607183a088c25d858f0e0213fc3cb86e3026500c6326864106c202ac1bf882301be00c441983390d2e2d5203ec5570d4e0ce45df403186fe1a0c342881f104225fc4c1846f0aae1bfc2f5847101d22f1461a84bb03c2163c27f8afb02661b8436f87bb0f961aa438586eb003209a40b9803100fa09fc0c88097162920ce34b8bc49047005c3428acb157e417c574426782e2099c5e64489893a118403342678d2e2f6a0b8c64d0c8205dc1b080170d0e0b440b888e716ca2d9c5608b5d16762da406f8339097a030c0398267168905c60bb8489097a40ac168864d0c820d84341868702e2037c06180730942208c600905d1806216458348238d061a141bf8821106e210441986a708da0ce45dd41718c9a19041b080170d061a145658abf15aa16240b8448985a219343208361002e1a0c3438acd179a2f445d68b4301be0ce425e80c300e620ac4138267894211b4411417782ee099c3f98fb90912300482e885b96ea17ac41cc6830b2a2a0a244c7f30d2e3ee430784888ff3155c244c59509111fce82588e68fa717ac4f847458e8a30043aec9e118391d162ca87451efe301a3a2c6830aae12245ba85eb15051226341868516f5099e16880170d0e099c4738b6715822da406f84bd01863ee40398b450b2a1284236885a84cf05dc25e8266890b30cc00b8ae3048605345fc42679f72165416880170d0a099c2c4905d01be0dfc41c80c284cf3ee42ca82d1002e1a0c136837f15aa037c43f80c284c7306406b8b80843b300c06b8b7e831f005c56180d715bd05de0bb8fb91e7105de1688017159a037c5af8bd10d0612f47b280c30b2a2f5c2ab887e815702ac16082bf176d02ae5938bcc802f1a140558177043a063c16c83cb06620d4400b82630fe6099c25b8b0a84c7005c0c7826302ed005e0bb818f01561a1416c83cb06861a241ee848502ee063c055868505b20f2c1a88331202a2c2c00b8267097e0982242c177031e02ac34282d907960d443f9821c831f05dc05586830d0a121403c8ba9031e00ac24480c1096e0f2c1988266890b05dc05586830d0a2ea403a818f00523ec45d48fab02ee121400b82608daf1eec36b4017843a005c55886ab0bd62422242c17701562e4c34282dd07960cc413384bf1fe5099e341868500ea02ac0c780e31ec206447d5821d04ce27a40df8b8484cf2cf40da8b4e84c7274c006421d9f9e410c0bb821d01561a1416c83cb06864054242868504c602ac0bb83cb00be1f4a131c6850156005c5588b3f16be0adc133826316c212f430e8eef05d61fe2242c177043a02ac34282d907960d0c344848507ba1a0c34280750156063c07180291ec206440bb82d907960d44198901500b22c2c59580b5094e01bc7b780ad15162cf2242c21d202a005c5b38f9d002e01645ac8b6909523daa10ec1770c9a190410e84851f561d7435bd03507a20d72242c0cf002e2d6210ec17701561a0c32686410d0a121415a83cb06621adc03a8fab1ec2063c1ae81910052038c1e8827d043a2caa35bc01716ba0ae415f8b610e8a2d7a242c17701561a0c3428ba900ea063c0148fb10d6e2e4c0bb801715622f1c1308485047a3f625e3c6b7094e05dc5c98ff28d6f005c5588b9302ee2ea45e382d505ba12141308f970bd61ada5e3c6830d0a01d4055818f01c600a47b081911f5605dc02c83cb04fa0cc4595806f015a1b1c36587cf0f961bc436f81d102562cf25d4cb93002e2d8411e8b5c972705dc00b80ab0c9a190434282cf07960f441ae81291f5640341208b5c96db01640568a8b80b21b2c3e586df1f1d274e25c903a927b12c47bb46ff96da2d52242cbe3178e17ac5f94177970e005c5588683151605dc5ba84850bd63b4c600448582ee24f41658bcc82ef2a2c05586830d0e274c0bb9015059a2c2c59f8079090a1224606905282ef1a0c7698a8b16a6274c00b8ab1015601643418685172601d47d5818f1616) (ReplayFast.packedGroup 6 0x1bfc02d81df127a01c40c58f5a843b02ac80a801715b62b3423585eb15d1077e5bc85eb171105de0bb8bd683173d0406b8bb0815b1a1458c40ab8062062c600801715aa01d434486830d0a098c0388b7f02ce403c0d88fab0c1a02ac601821d095202b436387cf0de206c40ec418b80623eac326864106c2077c03a86890d061a140c582638e8e0b2c134418b80623eac326864106c2098c5a9868907ae077c0b3816f0316054c7d583b688df127404d43b7876e2eec5cf823918410ede37f81bd076e17ac59c8f4101ca11ba1dbcbad171e08e45ec418b86ea077c0a980df0d0e062c05e83b7053e189417843b7838e06b40b3816f1f5601d434486830d0a0edc0d5818d01c61d74237c60d00e21bfc49e80ad0d961f2c36f812b06722eb42f58bc484c70b440188fab0c9a19041b081df00ea1a24341868504c61d1c134c27d005206343ec81aa84c700c47d5864d0c820d8434480ab090a0f5c0ef81531f5618341348bbb12122e041318b4b16620ce40728bc3025509a60ef80df00ea1a1c134804300ce11bc04d8461093911be16882eb1f0e1862134c1df02b216640a980df05a209a40378fab0c1a059c0b780750d121a0c32086870d0a192c15884a1076e06ac7b0818d2036071c00e80e30a42019c223848704ca09b4237846d0c163fac4e644878d061a142438907076a23fa242c0311f56193432083610d120f5c24281de890f1834237846d090d183602d805d1681121e1db86890356406c243860b815a1b1c36587cf0f961dac36f84c302560ce45de44878d1206ac80d8b4d15de2cf458b80d7007605c2242c0471d660b4431c86490d0e0dd40c580bf0c3a118417585c1042109a67d58bd1175a2de43558b4317a601c402e83390952035c05686cb0f961b7c37e812b00ba038c0098f21044602fc39c41df82ce05bc7d58075002e1a145658adb15862afc16281b30672077457485eb159a0b2c13e80291e42071c13441dd80e2017400b868505a22b7c0c784a9015a1b2c3e586fd03be088c0ee81e104fa2b320efc2d10b9612f4310403183be00c480a846b0fe511c60d980d71d61077e34481df07b1099e0f1821283bf12140188471002e2b5413381de890b00c40ef8471090a099e343862501be0b3480a86890d061a1c17883d704ce0ac4021806706de0564367822e890b005c34b8ae8876f0edc5c180cd15ed0ede06b80c91619077e018901503be30045e68c070aae11ac42d41df8062077c60e846b13c1077e01884710c1a40547ce868907ae099c1db8485170a035c25481de876f30943fc8bd283bf16548178685076e121461a8bd706fe17ac0ef883f090e09ba242c7f9160911c6018846b897a3f6a1dbc6830d0a2e3c5c68ba484cf0dbc38241cf85ae18820e0c04700cd05de2f58c3482e701dc34486870d0a3dec13c407d8d9a02b2018cb870d0a00c405b80bd035a01f45b28b6716ba01c402e82c502e61fcc5b88fd50e8e09e42588b5b15e609fc01e817702e203245ac4177891e2da20b9cb5d16de05cc7ea823916b505ce5b38b69095202f405f86210b962dbc0388b5d035a05cc06b8b5882e72d7c0f082c500ba005c56080ad04861b2c5b187cb0dfa05341118339167501f603e8bb702e62f347ea8b9b0472302a0b9c03100fa2edc600817316ea17ac0bb8641039e1b6c8008b531e8e017400b8ad500da06b405f80b1016e1924343821d015a1b243e8870704d609fc0e08043013612742f083e308c210fa0e0cc0318021a243438b070942069c247819511ad05de0e5847082e701f401880bd017e18846058bb7002e2b543418173048608e45fa8b9b008e208c7594173838201f46008c03095200c46058bb700da04a40e58fb5043a41740b98fd504722e6a0b9cbb700ba005c56a81ad01620edc223844b1e522ffa03ec031017a02dc32686490c8205cc5a981771776308c03e836116960ce413385e11842173423589be84cf2eec02e8c2300da06b4342837f03c2260c305860704461c043cb8263202105de3428031017a02dc133827d005a09e413f86890e8e069c7ea825f0c9a190403e836102e601b40d680bf0c7219243438177094218942f0843f08c619e424286eb076a1d1419c8bbd13a241d2242c6870c4a30ac58a848f1495099e01882670c9a190403e836102e62d4c242448980ba3de2242c6870d0a1aa4312881f06fe1f4c34386250d0a2f145aa83391309099e0e0807d8062072c0b9868900f905ce0368031035a02fc05e80b70c4218742e581731776308402e82c504ce2d2c074833908d607847c5822288d71a143ad8bd084cf30640d680bf0396098c23580ad0d8e1f3c3b584c7088e112c22a8c0f18360f8c289843c82e700c405f80bd0c3a02dc342875b0c9a19041338361006201b40d680b1016e005c34380ab090a1aa440f837f0c1e2d045658bbd16ee016c07480430952035c05686c90fa21ba40b9819109120262307c0bd017e188405880170d06183c19c8333157e2d1c021806710470564367c43512bd183e0f0805d017a02fc31085cb035a1a0c34386850c1e260c4bf8223093a11bc380804f0f2e1b3c056818f08c23aca40fc0b1002e1a0c5668bd316f22eb45a180430952035c57d84ff0b0a019c370c54d0b311aa634486870d0a12840d386e106fe183c3a28339177a2ddc3548afc8e8b))))) (q (q (q (ReplayFast.packedGroup 6 0x206035808088eb01c423a422380ba088a099c05b026504b602d812c825f016c097413180b604c2239c07108e511de0388476810701ac041426f80de09ba0bbc65702ed1e6e3e687c48f071f343c147318f9a1cc23c3c7cd0f411d663e587868e6b1f2c39a46d58f961b52304c7cf0c111d2e3e787588e871d2c3a1472b8e961caa38bc74b0e2d1e463cd87908efb1e6c3be47678f361d9a377c79b0ddd1e8e3e087b48f331f043d647658f821d923abc7c10ead1e5e3e087a28d471f5435147958faa1eba3c4c7d50f511d263a487be8eeb1d243cc475f8e921dd23aac7490ea91d763cb87bc8eb71eec3ca474f8f761e2239bc7bb0e6d1bde3dd86f680331f4400c47458fa21d3a31ac7c90c691ce63e386348d471f0c31a40198d460062389c0e900b63e0a383c66b1e291c0603b8eec8dff01dc773467f8cae19fa240c0790901027e039809e813701cc04d45c38cb2170a195c65d06550cb632e832c890701e4241427d80ee09f213ac07704e909de03b827684f301dc13c46fd80ee3a8213dc07704f50e5e342839689ef196c27b45698d0615a22b5c6830ad515b6341856c8acf1a0c2b3409980e6026204bc073012d0276039809c8b8319642e045c98cb217222e2c6590b89171e32c85c689fb196c27e44f98cb613e227ac65b09e913ee32d84fa86531974194432f8cba0cba193c65d064d19ee32b867a8cfb195c33e439d8d0a0e721ccc68507310e5634283948dd701d474c418980ea06220c3c075030d063603a818c8adf1a0c2b7412b88d204aa056c07701591ba600b8fdc8dcf19ac77b46df8cba3b1a36dc3eb1d811b3e0238eb28d9b005c57446cb802e2b8a364c01715c11b1e00b8ade8d6f005c56d46ab802e2b62354c01715a51a9e00b8ad08cf3005c5664639802e2b2a307c017158d183600b8ac28c17005c55f4539802e2af2243c017157511be00b8ac08857005c56a43b7802e2b9a152c2a50d2109b614782698e4e098e3e08712843b0ea415541df8bfa1a420eec14d07b505de29c866d0cf105be300849c825700c4326864102563eac35b412b8062077c1678685079602fc0b78f5105d6187413182610ffe00c4167868503be0f2c05f816f1ea20bac30e82610e8e3f540e681c907a204ac13186eb04d22d7459d833716c505be0ef816f02ee077401883d1059e1a141e581c90d0626ac10e8043039a3cf4033842b04c22df4131c6490c82178210ec017157e2b4c19b8aca83bb05bc4738031059e1a140ef83cb039207341e880170d1218e432085890d4e155c5df8bf9066e260c0b688c7034a055433e89c482ef05bc4738031059e1a140ef83cb039a0f443448683034e05dc0ee88e1121605542c98a8283bb00c434283cb039a07243538557177e2fe41368337118d05de00b858903b905be01882cf0d0a077c1e581cd039206b405b83d11e7a05bc10e804302ee098c3f9842b00cd05de01881df07a20b3c34283cb016e06b40e4816f043a010c0e68f3d0d121a0c320864b00ce0edc0d281550a4210ac13086ff02ee17ac5d68bcb17aa0cdc280899e8857010c01882cf0d0a0f2c05f80b71e7a1a1c30e846105d611ba1dbc3d1059e1a141e580b7035a07240b780bf1e7a268c7df82eb0c3a09842f58bad179608d45c742638aae2efc5fc82431865087601883d1043a2d745b1824316dd08760ef86890062069c10e82cf0d0a0f2c0e680bf076e17ac7c6861d0b2a0bac13143b7876e2de2136cb85032a2c3a131c68304da099448d421d80620b3c34283cb039a07241e8868708da1a9c2ab8b85177e2fe45878337032a1284461416f802e2afc5698acb066e05ba0efc6890c72193432081df06ba098c10e8747034e051c095890b029e19f4478842b08d711b446c442b8d062392134c557177e2fe411a8ba4843b098c320864d03be0d74134821d0d12069c0a3890b11e2053c787426981be1904326835d0d1209a47b38fbe84d300c40e482cf01be01cc06180430c9a192414f806703ea04d4215802e843b00c4320864d03be0d740e48fb90d12069c13186410c9a077c1ae8687043a2bcc2508b690b2a123c23588d4843b1a2401881a704c60b3c320864d03be0d743418269043a121c5c2421d8d12069c341821d090f155c3f0846b828e242a10ec0bb17ae05dc10e8b0e84d300c413180df0c8219340ef835d03920b3c061826908d62de2242c7490ebd09a601882630c8219340ef835d039209a401886410c9a077c1ae81c9059e098c06f80c30d12069c1db846b8bd612f47c643b78d061a1c57f819517a6128424788d284d30b3c06f8b3300e2155c5df8bd7161e017415f819501923dba131c1df002e2b4c56582631faa08d4563426380620b3c320864d03be0d740e4833104c640ac00b85891071098e00b8acd15822b0c0d7868902de17ac03980bb15d2069c55d821d8c3a06541758f710fb5077e1e8803083bb005c56188e70d121a0c0d38abb032a23820c5c6bd0f9e1b9a0b7c01715962b3415f85eb03ba2ba2095c687094100c6344803107b102ae072812a806302ac0188689031630041eb8167202a2f341b7816f0bd611ac5ba418b8d120f5c01880ab06de240c0148f21038e19047d5864b02ce05bc10e81590a4206b434280750d0606342ca818b1696306c60e850113420ed44ed418b832240547d5846b1756) (ReplayFast.packedGroup 6 0x153c33e4ccb99b6332c19b8cd69b4f1ce46bbc77d09d535d62fb86909a8714ec2904d379a8634dc0ca8cb88f9b1f340ec473186f61cc25ffcbff0e5130d62fc8c349a8b16d4666c7970e4d2f9e5f38193032e3332610c3a900e601dc1758c209a730bd418a4d2d80fe11b46784d0d8a562c3a673cd3f032a32c266ec1991ae9314616f83b307b130d603c8073094130ce0fd8c2d8b3e16d2615c0b9016e01e41e58030984b167c60bc2650bdd2fc6236855897db01e403a89b497cf34ac65581951a591cc6424833f0e622fdc3f5816d111620c405c80b700f201cc03a856d09aa2fb41e583b517cd2fb6011801b06ea049a5edc4ed062a26fe395877e936b13542b64731937e1cc41b18375136a20724dfc731106202e4012807517b608a44df81f906ea20725edc27f003600947a147319062203c1da8730937f36ac19c8d768e630ea41b1807300ee0dd440e8f9303ee07f415885ff11450cfe05c80b717e22fdc60b83cb004602dc0a2812900ea30945ef87eb10620be45ed89bf07061cf43988bed028e31443318241067d30a62b8855a937f008c05b814500f205b444589bf11312f6e039807517b636f2612c37b0fd605245f64c1980e601d46d18d350332335a60bcbf1004602dc0a28c170a7a306260bcbf1016e008c60b81449847277c1584c218bf60aba60dc7a30e7d305e60b8c19876a20c260bc37b17e9303e0fd8b54981b0ed44134c0b817202bc1784c0786ea0f5a5f6c07317da2f9e5f38d45032e339a5f6c07300ea2fb46d34c0380e601d46d28cdb033234da600c6cf07b92c3632e8b0c97ff1df42764bf989b615b25fbc3ab00e601d40d34bf58cda19f25f9c3a707ad2fc65f880b7004605145ef884897e30dec4244bed9a72066466e4be78326065465d4bdf8cda14f433e4bdb9a1a06546e74bd985a607ac11547eda09e1fb445c4bd7859a3cba5eac04f01352f4e0f881f30ca92f4603782b720212f360748b86978f2d1c8314bc584ae2ec47154bbf81ba0a5404d4bbd897a110a5ddc2cb0526079413a4bb1976232141208e1c976f345c01d8d649763095411d825318e12eb626d8af69757167c2dc4ba9891e123465e4ba58066123c0414b9f8bba08c25cdc0d3172712a45c347cb80821f2a5c6c07705aa030a5c4c0e501d232b25c3c05b20dd2e1602a802e970716a45bfc6730ca92df617483a90c0202341574b7b818202d4115801f00cd2de60e180f302892dde2858b758976110a5a0c4b516812dc60d88fa902612dbe17d83af06512da616682f096cb19bc1b6867c96c70a8c5b0c0dd01352d7e1de830307292d7604a81aa96b70b3c1e54b598a9e1a025aac59d0b692d4e3c4879c969f16747e44b4d822e0ca25a5c11f06ea0ca25a4c66f0cf52d1e26d8568914f03b40c3488f968e229c4474b478b32223a453c54f114d2d1626a8f189687135427a4b4187d610fa59fc1f9051d2cf6035806f03f60a3a59dc5f70c5910a62d382030b85107e20f802108512ce6027849707ca1082599c72b06252cc62bb85909657135427b4b2785fa3b42591c4d509f52c6e104832c96330dd41974b178cea0d6a58ac41109a613e21f3c64f0b86170402a83e708412c3e26984f6961b0e9c3484b0b874e0ca2583c7950e1d2c1620b85c695ff3c248054afd8cea04f41ad4afb8cea04f4298852095ef06042b44af388223b8a577c5a7005d2ba62d385a5005d2b9e26a856685db0b941764ae387461a42570c12306592b7e131873e95b704040cd4ad98e2e0a3a56ac2eb07b12b4e0ab81a495a30bac3144acd85ee0e1a565c1e504ed2b1e038806f1587167c2f94ac1899e157a55fc2d507223ffa55ec0710962182255dc01d041d2ac61f18fac9517013c04c49f1919a418c1f284a493c300ec02d80c913c202ac4f4cf990d7927860cc808093bf197432c821493af010c04c49d38b02136c2b349d1838603cc0c346eb8ac61baa4e7c0b5016618724e6c2cf10720bc24e1c0f905fa061a4dfc4db0aee159a4dec211075e26ae108821305fe0ca23f9c3e30a361fca4d4c0cd007e124c042499f830e3d7c07d8566932f175c2ed8654932716b432a49858d1e18924c1c3ef07da19524bfc3af064d25f61f4842092bf1e6c49ec78d0ab12476131828892130bec193490787560f5a47fc4ab0c11239e0e480c291c30f4c34848d980661134249806111af3d1404148d58ebe131a469c51b0b19232e2ce85b8918f0f0406148c3807a0a1442dcf81010121660e687fe907f14b42698f18907317e4348483781d60512419c5cb087d208e0e980831f961bca40fc3e908491c4e19b87128f9312fc3e447ff85ba3ae23fcc6d50d811fce25d843c8fe30bdc1c047e18926020a3edc12d0fe2088a3ecc5bf0d211f561f184208fa700b421147d18cae1a423e7c50103a61f364eb812c8f9713a408247c985ba187a3e3c4ff0b9611123e2cec3042d1f0e25e83e3087d0ab6351872085530ab434782a88f83103c24e47bf9f9a01823dec3e308490fa61f483e70ca90a9e02682a70936026a152c2a705491eee189833b06bf1cb4390435786ae191c1af417180d605c23dac0d3207d1ebe25584c688f301c423c47ad8d0a3b62055c1b101551ea60d890568b13005c2c447a180a22472030c05900c10216035808484d701bc135417580da05d20bcc06d02f1)) (q (ReplayFast.packedGroup 6 0x22cc44287610ed21e5438b85f3051e166c2d081f7111e19ac77b85c515b312ec2858ab0910b22cc038806b092a22142cc8892910b221443683f70aa2214a442c541112520ee036807100d617fc2fd889d158e1edc3b38791092a15741fa83fd07f22214436885309aa13d429f8892900f22ac2fd88068fef01ac037883b0fee21860ff828e90bf151c27a485d8a7e164240ac1811e7d1fee3fd85f70bfa21823fdc7fb10ba17e444e47fb80d601bc40a87fb0bf222ac4058817958e07fc56c87b88ff72054035806f0ff607fc42f828f160e2b1a40ac5fb0c022182409c30306b11fbe3f78816902314b427a47ef902a17dc4098ac70f6e1d9c038806b0bf2204424a85fb0fde01bc3dc87171eda16c41474f6d8bf61fbc2fb8813102a2b1c3d9878718653d9e1d08394981f17946074f65859a08ba083c4e9020d3d8e014801d04293d861a0822c9eb7078c1164837906e05927acc1cd0b15300e0f08c029e9701440934f4787fa2eaa7a2ced105261eb27a1ca6307fa291a67dc0fb19f51ffe06d87fe93af036c4eb4f4183ca084a79fc4d50ad139160e388a682e303342568170918716ac01740a787c2123423940a3814e028c0ca88c2917f0f2c1cf8ed08dff07ac37f48bb868a2afa45bc8bf116e07f445d48bf83f207ec45f46198762391230bc6170182186279cc2cd04553cae02780969e4f133c2754f2387a218b278cc75f09893bb60d5818897fb15940c44823807603244114bd1841e171a386cbfd0e1a2f42773c19910b7032442d4cf980d601c467c4ee38916108276ccb2b08413b1e1d281a49d830664760401980de078400c4ec18192020a75cc67506c1062e020818a9047066441147f9807603243fc4eb58b823ac632784fa98eb0ae415f8c749d430a1c0424e998aea1dd437246af8d5e131273ec3a5031139ae3bf872b063539a666685ba9c8b17ec3484c05980a19e2642c12b0d6d31162d185c2988732146384c3f8ace06223fcc1990ff12f360db8bcc987b30f46228c3b032a310a61ecc3d187e065c6274c3d8332064c61e4e3183fe16ea3fcc0830ff20412717c5f90905384e39283129bd717dc2e04dcf87520bac1ee4dbf8cde36f61b8867a9b7717fc3484db78e8a0ffa6d9c66f0cf932161198c8496bb0ec45ae4daf87421a426c9c39f07b136464df900a9b1f08f411b8dea98471a346114d89803e08a267fc3a3072d062e06681bb032e155c3f0818b19fd361e762843e9af312f421f429783d60a5c37f4d2b816a02cc3104d1587ca120267fc0e7032e05d267dc5631e3d33760f7822899a30e943484ccf8aae05e2665c0af07ca014c0174c0d8aca3b52601c2bf04452f9e23e89d296df036c0334b5f883a01442e345338a661642599c16708d215aa456c7a30f1d22963ca8720913f0e7c5af488388d217b243fc685073e1a4243cc4d310df19d432a486387f621562cf85b2908b0dac5b7483d8d1e20d60d381a50096026a416c5a30b8120ae3b387a4904b0c04089832c90330ec43008095055d20262028415005d0cd6027809e84b71cc419983351012209461083a9105a2294110825b1842227c45283a900e601dc45685a110561e745aa85b303ee07f415888190c020c9c431864707fa0fe433e886f0a8a2152415c8a5115a168433382210f12181c2e8425b80e601dc2ff87dd055e0ac440c82df03ee0d9412d90029053384471185eb1c5920961998821984222d2404c8090666308439888a50bce22d43ef885490130ccc61088090cd622d2404c33318421cc433d88b4900b167c2da8b330f4d1f963ce866704421e242e847df8aa21a023eec07300ee17fc10482b08b0f152433e43358666308442243338b0e21242c387dd0e6220a4199867b10420cfc05d80b9016e19b433588251d7a20d441e83cb10fe210431086071a2a0cd473e43338e6220a42c38821067e02ec05c80b70fbe19f4335883d07962104310860706651f7e5fb85490b0e1f7c410873110520cfc05c80b70046006c3f28127074e33423f2c07300ea2f9c60147dd8a9e1cc434043339b26363c1998d868b0f1cc43ee8587199620a43f2854f0cfa202419f80bb017202dc33588050c420f2c30383b51b2639ac19b8e308fcb1cc44148bf7067e02e405b807710561f9413283cb076a333a415c731105220ac19f80bb017202dc03a88830aaa05b41e5858f19f63034132857310f1303603b80751b6a36bc1998db691071cc46068cdd04ca01e403a8dbd11053036606807900ea36f266ec829067e02e405b80770796333e7098d89066e3912665cbf70fba1cc440787eb199630d445a4ccb90ce01fc66582651161332e19f80b9016e01cc03b8cfd199e0cd41e58cfe98330e9c193458791321cc45ef858690ef07ec2dd45878b0e21da601c07500e6332c60c8c03066e33746954cd187960f5a413c66b0cf5161e27f87dd0e620cfc05d80b9016e0094413858719a219ac11883cb10fe0ed468ace691b220cdc7174cfb9b7e35e419b8db299a31cc433d487f8ae621fa418cd1519a20cdc67d48298172009411448278e6213fc33d8825817602dc03c80750c8a16342b747f585be0a423eec82910621cc4413882b17ee1f7441287f4905714d45fa482582da155405d80b700ee01d4412858f0ae636ec132882a904f1cc403c8075104e36f62b686451b57) (q (ReplayFast.packedGroup 6 0x2b8a82dcccd16a9415e1668626a0ab19cc2d58654a0a3012c06e8096a09715cc53a50498dfe0e52823ced1072e0b5413b50438cb617e443f5039823213ea3c3c7250f0e0c6481c85b8a083135427a8b2b07ca40fe0298422a07b17dc416503b8ce219527f3cfe7175540e61fa80ff09f540d67d28aa0a067135402a805109f53e1e2fb8f86a06317dc312502f8cb240ae2fb887e95a317dc4668ead09722b447c3502987820e526bbc5fb15a1218e1fd88630f4b35dc3d25021899e407e2668a6aa03b3d4c5d5501b86ca0c4a668c68519a13f267e48ed2a0330e7c768863f10fd3dc67ee8f70a02b097c561501386f61f7a808c4cd0d4540360808f7b17553f268068fc8a01f153c373500d8bf22002802c303113e0ef433783710dfe0d62800c01f12053ffe3358ff986f619ea5ffc4cd17fd3fd61108de09fe725c42f189749fdf168430385ce95df17242e1841b15dd3fae17a83129fcf333418d4fe38cb221fa7eed0210c593f6e819862c9fb319cc1ae4fd58a7a3bda7e6cbff1a713f26400847d00f221fc31e856903063f0677788849f7f097c44f482b892a20ac2dc4fb9892a20ac42a4fb585be3ece30286289f63013404f4faf85be18aa7d6c6950bd93ea626684ec9f0f00b40108f869f4b168430385ec9f3f01fc24a4f9d8c7a1a427cbc1ff00fe0a3a7c8c65710fd3e3e39583189f1b0e7c18183bd072d3e2e0ff8f469f0f0fcc1f28bd09f07013404c435f86760d7c69c4f7f999a0c627bdc7a50f4e1cac3be83190c6613ba7bcc6050c4934f669e8d49032a33227bbc1fd16a93dd61fe8ede90030fac4004f718972188256ac3a915a92b8e3428ae29edf02d48314f6d8f0e2eaa7b3c7a315853d8601082149e7f13740174f099e121fc277dc77d0f493b061f983e50b813a861658b669cd7103c4164e4186b638660e180f30311288e3038a229b73181c54f4d8f805e0c2c68dc4df0ca933ee2678cfb1581342673584ee99f73bec2754cdf8ae629ba667c0d91ee9320e31b869098f70bac3164c61897218a241bc83702c52b365668f09200517d62d086070be930ae1fd8ee09847106c5e2c20b0b8d2e7e479810114cd2dc62a7859096df016c5b84b699cd613c25b3c2d70c4d2d8e0f582d304f92d3607681269697017c5e247cf836a1f3a083c041020d2cfe3458c2291b3033c0e947ff80e61ffa455c03d1d4122761208d8e8033017400c489b8376333a43cc65b10f11f8606687e0910b17e4316486d819a23623d7c0d70f5d11e6258847890d707b47b040a78952029a434c1c717f9217e1d78b4c90bb00ec760485386f6161a422c0df16d1210e1d38b4a90170b6c5cf40ab80b602aa401c06d0d0601c47698b668ff71a0c342818d00563d7c05f9063038a00c23fbc2fd1ecd1fbe0e38cfa8fbb0eb43ee4769822e21123b3c04316dd1c561bd8bde8dd7071c37546fd85a61bf22cdc68518550a6e3f7806d00e201ac037859b0e2a1da44018d1f1a02337c3fb829b1016221439f888110860e4434c8d1a853701ac03780711a021fec2ff829b113a33c456387b70ece12542d88d208fef1da440187f690a3214413b47f780d601c42fd85f70fde1fdc1088cf08fef17dc2fd87f69007166c40185951125201e466848309aa0f9427d480390061da4035806f0fde166c40385f704221fdc67548038fde166c403880310a30b5c165862a90071fec2458277005a200625a84828ed31fbc2cd87690b2a224c2ca8715100601ac03785f71002205c446483b830215aa401c7fb0d161a1c038806b00de17fc2fd82a5053a22746f38ac70f6e1d9c24a85b11ca51da63f7859b0ff6122c036806f10a602d446684830b2a00841f283f10ad2217441d809f1006067c27d88510fde1fec2458769013d21762fd889290a71fec245806d00de201c5ea809d0136007c010885f1d5a120c060827710061da4428c80b1086221417b873f070d200e34781810ad2194c76847698ff617dc3b48595111a0ff443447f783fa07e4401476980da01c4035806f092a36e43b0876903023f4c38b88810fed201e38a87fb00e201ac2ff85fb113a2b1c3db8767092a0ff41fc886d10a6217444947158ff601c4035806f1156201c2fb889b03fe0a3c38a8767092a0ff41fc886b10a22174448488180da01bc566485f8042012c5918eac907702cc05a8277005a120a2cdc7ef0ff601b4038806b00de15c42cd88ab100e17dc44d81ff051e1c3c38a8ef90ece157424a888107ea0ff41fc886b10a2135442f459b8fde15c43fd883b0b3617dc59f8c61042201c4037806b1a021fec2458de719062d8c729804304a231ea67cc4bb0185320e03780711bce01ac68087fb0ae220ec2458e4119f2036c6414cf980d601bc0388d010136010c641c24918f5318659f87ef0ff615c441d807100d61bfc64180b304ee079463080dd1a4233e411c8cf098c301c40358d0901b63182641c7ef0ff615c441d86ff167e166c2fb8c831e7e084470c4f3f80da01ac0388cdf038e12ec5894e1980d601c4684ccf119f208cc6844ddd897e0b5c0614c838dfe1fec245809b003e010c0268277059631860388ddd1906318411e8dec990708cc11b8c829bbb377470c824918d92cfe3f787fb091612dc1f584828b371fec2b8883b0916202c2cd8602910b01ac0378263167d166e038806b00de) (ReplayFast.packedGroup 6 0x204e1bc89290b8a25b40ff8aa50b3e214c1d28aa7146a423452689b91f1a059c51683bd1025293617a86630c6b28e431a4a3586f224a40ff8aa50b3e22641d28181146a3e3476887ad208e29044dc86ff04e63d1c17a866314ea40443ce4a3f80f61252139c3a503023b440f9802d072e0f045d684db0b0215b41398f17090528f67a387a714731cac80d48138c6e204a51ac3a503023b4482381f30dfe0e5c1e087ad0fb23c5c34e82730c7a2f9c8434a2d8d3a290484c8e8b1e8d26c62fc84a4929713742d4903a924f13745c1485386f2297a41ec97309811c3615b870c90270dbc409469d8bf233421bcc71510a61a748028111074a1a1454b89b114da2a6452b84cd218628e41bc8965107a29fc23685730ab21e3486485a11ffe2a5234ec8530e2a1a72492c9bf09dd246e85a8720855b0ab418c469d82221a741bc8f8b0b0a246c51e892514b629c44b48a8307fa07fc2b99013083e0844701491ba00a1a741bc8f8b1236249c4ca8901126a26844cd846d07fa07fc2b984d10d622eaa493d0050d3a0de47c5891b0b3e16144938fc90222198c809821112960bd40fe8a2d099e433480e4a2d945a293423690d09297107c47c894b12a207ec6ff491b8b3e246c5348a51134e257451a8669099a431a493c96b15462974542859f099e28fc53989b708da24f23ebcf531e8d1a7680283a50d0a430c5518a5d0b3e426c54284cf06f225ac1bd83d707ba0ecc16f892714e626dc0ff86690ae64324388878d0fae0a242ac85eb0d39426e1d2818121363c5c32786530fb20e5c3d68ed1208e0f0437f827308fa12ec41d50d39df63d1a6ffc4cf07fa11b45d5879d1df215642b88fc907fa11b41088dfea1a315cc70350cf999a2eaa49ec573127943361fe83fb13ed432e77d8baa8d631ac43ce47a58f4a3d1a7c5c657022221fc3018715107928d64ae8f8b1469412603e875b0ae9204e1819049102524f6864893ca1171a8c3ce8c2c812302440d5483d874a06048438653072e0f0432b887f0d0a422c861883d1075432617a86690f3543160b381a490a7214c32290c49b7b19ac6de50c785ea3d4a862c1190a9213da861c5f90fa143062cf85eea10f06041d28af70ada3bcc84350bf83fe38c414790b18e2e1e9a84dc181074a15b457b847d1de6163284ac499034d423e11085d0a10305240d2502b881a4202456c8ad0bd921562778efb10a926d60c089b4a02b07fc7f54fa58a5e1b9a67dc46d07fa3c9c67d877b02ce1e8c80a8ed09d173be43ce4e13930611123bccefb0b7504460888e8a8b8b0bf442f4111a0e6044480290130b8a0604858877914ba296c516899b14a2254484d846d05ea29647d2908f0f660d9470947798b8a06040b3900520e619641d2837b0e2a0f741eb8b79059e40ac1bd8aa3150a4254267878d0ef20bc406f815b02c603fc29184eca163171408890b08b8b404c8398111074a17127fcc5210976162a2e2c5c50c8e3fe284aca85212a28fa858c18120e60e9434282fd06ee0ca4340867b01fe148c335907f1546297454284cf09da1dec3d190b097b70bd42678bdaa17b170402a820e8e031a14380483d8b1a02d441e50bb89ba3aa242fc37510bd42e625b88cca16f137432a50b59df2156a84dc5f70cd640f484d8c44a1230bd40fc901a8b8b424482387ad003e00b421085c4a16720242e050b1950a28fc54f846d1f4942be1d290ad8d0a2052855c4b7090542a607f81a49dc30fdc77050a78c263bba852c1e517a1428e2d185c4a1430dbc57e509f8bee311284ec5f70b91426e02a83e7112a083a84bc36f212d4266520908d150e3a6c5524eb9827a3ae284bc3bd074a0f5a84ac4cf1d35424e00f802d08412dfe32c85a316fd424632885a7208d423e0fc8916a11b2a1c2678a5e9de702dc779508b9f92421e25b858c84e707d413980c28a1b143452f47d980ea0094823450d943a149453a41118a1a0de4088450d8a1a0e9432c8685210e0bf409187d9065914361d2850d05fa048c27d906b065a422626b84d91d51143628690890d0a0e9483f896aa11314348179089024625ea844c3a509f641ac32984d709b2421c754832ca10f1434817897aa10b0b2c06e82f0a1070e5c1cc807720f141ee03a8077073141e6184830b005d41ae03a807303512e6e0388b9aa07306ac06d815c9d7b169c0fa4d75818202d41784bd1859609da380c3950e02195240ac6591ae914361878111822213540c0856d102a12dc75e84fb02420e945f68ef30b1a13d42868895208e19445e89079154d2f462fb8bd09d7b105c3c1c3e5090504463c181111d170e9432c86850d2217dc55341118b0a41e420e840b0b0a134c75e852f09ee044444a802f1d8a02dc2c548958cb21a1418485a70ca91e0e81c83a50cb21a1434885f7154619641d286850d2217dc8398a85112a2a9c51f900508da26dc331906b082241ec50d8a730ae613447468e8b0ab211543c150818232151c27e507f8bee1f4283ec1f9062541ee20e84110816196434284d30a5e2c3c088907b0cda00bc1848654a0f7169c2d18d86a0f3134c29784f4a0ef178483ac4bd08793bce05e81cd1de540e68398ead07e20f9481c4e6b8bfa39aa839c6590bfa3342835c54920d541c61f28eac8f07140c3c1878ca0df012c04b506b823213f2830c54920bf0dec340505d8bf6)))) (q (q (ReplayFast.packedGroup 6 0x641d586590d2219242e14019809a00641b183ab0ece17dc32c86910d0610ac6e783dd041e00b40f185951d7e3212215c6590bee0eac348804d00320d8c215871b8d4a373c04d442b8cb217dc1d58691009a00641b18767012a083c01681e3203a10ac364850d120e19345d8816303923d72215c64d0756154c5d883d707ba3d7464280bf039a2f1a00cc01908551be621085a50b851ab617582ab07b20b5616a827c8d3f3bac47e442b8bee31141d5876700e6064432c86910c921aa430785c7167200c41e886a70c1a3e6c21581a508de05240d7860b01d2075c37986f91f0a1ab40ba8589091209fc04482ab05c221645ec869e89130864602442b967200c447a901d1dba025413d8c0480330eac3b385f70cb210ac34884890d5224dc00c426b8bd609aa215c7670856122659c83ab0bee196434886a91e4600c2215d02707561d9c2fb8659207a1c6c0cf86910d5219e434186410c9611bc1d5819106de055c8408f5b0d92182c31c850d09123fe429081cd08551c6e3b380188a730b746bb4019a04e01341d585f70cb21a4434186ab0d5219e429c8041203e083c13f809505d62b4435380310d6e0adc7e383e10c7206947cd88f505c2038c00c871aa03f0eac0d2901d805a00a43418f1f11ea02fc80dd0650061404606e8dfe9ea719647a986591d8e42ea403c0b1100d401609e8bb1162e3e2e16c822a9eff0b743104f67897610fa7a9c2fb10dd3d1e090901f14a93c9e0be856898c331844664f138ce6369c32a4a9987c6380a44eca9918b622746ed4ef383f2400a775c93f04ca25e2763c6751a353a6e2e18651064d3a2e2a185989c070bfc180802e9b4f0c146d34dff9a5618a2614c1cb02c52d9e5b38278953330a454c4da7860e00ba67dc2db04553206412832d05fe00ba614c249046631aa5f3cc8d1cb208f47154bb18cea3c4a5d6c09509412bde08b832e9533385c44e8c80952f2ec412c8255048631a2541c0ef01e219524f8c9f11c2e09146404a7185ee0bd44c04a6b84422a82527c4e30ad127c611f825718d5231e1df88c688f712844f8847b1d7d28f633885e094730444045893d8a46166248ecacb0fed21de0c0856c8f4b24b40ff89748e730f8c22045ed8b3e17b22f1c5e31569022e04581110b32150c08846038ae21652139c6730bc1022e088808b0ca60bcc31f82fd060621dc301869d04e61ce43d2891d125e292454889c503fe0ff47938a390efd24762cf891d099e24f4833855d09d6369c0ff8663120915761fe855c927b133c2cf893d14da369a49ec3fd07f61b844fe491d923e28dc4d781ff14791e964a789791272258c1fe859f099e198c6d3427382220e9448c8a65146225544ce81ff0b3e1ce452a846d0f4a419c50183f9149a20ac07f82728f4b293c090893c8e732fdc1d2818115ee15ec2bc87d91469180e04588770c7e0e94342860305fa1ce45338ab702221e94833897b152628ac1fd84eb03fe24c239cc3030c7e0bcc32983a50d0a1a44533891d156e04441d2859f14da2a4c09086a30e721ddc3c884ed01fe06940b38c290b2924761d28181212a15b2301c6030d211e962bb8bac811718d4045478f926207fc4bd4635a0d20442275d0cb1e4d05ee22c8ac48117022c43b878f0c6a05ec53d8a49152213341fe857309d61ddc77c855b02ce1e920bdc3a50b3e217c48e8cfb07fa247c535817b12c524761d28a371466253c09085730cc22a0c4cc83bd14591f6656985988c6b044404583a5030218d23c7c08b10ee293c5328a310b3e1e940b3818114aa04842368e9b0f1a1e3c3d18ac304be227c4ce90c910be25523d2c111074a18d68238ed11d8e069c00f8bbf126e0f720bdc4cd03fe1e92045c3a50fb2044443b8635123a17e42ca817b0b1e12dc25081110bf216540bd808b1d7505ee1d2817b1de5247655b8a71024229f42cf83a50cc215cc533893110be25ec0ff8a83138e227c7c683bd04be059c1ec855b05be24743c74a83a1920bd43c687390ab61df40b390a909d929c631a8a9294db198433189a4947f1afc3b6454b8cd6152a43bcf01022120ee2cf81ff05ea422a2a5c54b1ded204e2a58598900f02d42c747638a9e3bda31ac3a503020e5c1df83c1074a1f6408881811dd6030c23e8579107515761fd89fc86f30fe42f488768243133c2688a4e822304840888379153509ce03d81aa82430de40908aa48353433c18941219026167c139830305fa0bcc3298379074a24a444c896d137207fc3c387630f1a1ecc5538663208618d45208807150e13442368a750bda40d434a81210aba13ec0b383f5147e06a2403c37904e60bf44b68653102624a4179859f03fe1e1c3d98899074a060457b90870ada16042348807024240d2526c1ff1efe2eaa51aceef07b904861858309024210e4017480789f606a424b880684e709cc1bc8aa484e7204c7858a3506f224a40ff881304e62a1c2cf8a7509a229344dc86690c6929361bc881304e62a1c53a84d1113e3e3412f8167154e412c821855b14821e3c2368f668c6b0bd431a48c38ce219542d4c5a9118528b61b783d684e709cc5164a3586f2217c4b64273874a1f640c087ad208e3b4437f8272945b1354843485388d21562409c37902222a6c1bc85c5154a24a44b6859f03fe204c329863f060626e4553869d149a42340c088010ad9) (ReplayFast.packedGroup 6 0x34c87745938afe164a8cdc6570cb619745018949232f040446850a78cae196c52f503991d6040452f4fdd8cb2196c3de4a8f8c7e1a346f3833e90af215c29186570b3229d242bc5232336465c2f285e910ae03fc32b868b0cba429c7ee862d086a22a44ba810111de40e4218868d151d429e32c8657086a45aa81cc6370c7a04ec81c852090af03fc32b865d1292215c5128a2b02022344346868b03561d9c0ae813b0c4a429c316519b8a46196432b8599153540e634690390d1645bc0e38ebaa333166450a51978cb2195c32d8a610cae196c2f285e914c610d450151958ce60d828c9c2f7232309941c3508f8cce423a380d1311eca189a375c3930dd61c028c7c65b1d4d46360fe836505ea20128c5c50b0db5462616c8cdc8ac30fc42b09062a30f2a0c01747d3803e1f4a8c2c04b013d460e17f8326a30317fc2e1517f882e13d2867d0cf005d3fc60e38ff09c3b088417c833a988738746218c629c3b387411e82371bdd38766f082491c3912263448687055612228bec6830d21432e02190caa2f7406c1f2803095f7134c57d46b1899e167c1fe85b308da1ac28bccd0d0a5645de02984f49deb3b7c2668ef4a2eb0ed417c83809b4b13445f84d41897e457266dcd4119b6065c6d251738bfa17228b8c0ed01e215a2408c4d3102145be34681a49a83066466d4cd78332064c66b4d3585b208a25abc2850922244a57ac2d704f90e6612f816706fe0e644ec4af195ea2d5c0cc8af095eb065c0c98af499cb32cc69a81951a81336e672819319b545b60fc81fb12e145ae55785e5156945a62f48aaea2cf271c8b2c36512f5458e451880f03fe20728b0c3a706460f728afc03700c1457616e861c8e3b1bdc38e515b804e108a8acc0e90259455e1d581a6a2ab2f4c13a4d15896e159468a51538aaa06228a8c7fb08dd453e0198060a20b44140ec514d8bf617e4488807f13f9451600e9144a2970be41c15149838e061a8a3c351068e0f6a895c5bd225545160158422a28706c45e188b8a2831d54362513f808e085410785ff0b8144f606b81d2a27707ac1698228a27312d41f58444a26f084413382fb06d20e9c0288328a26b0f94855421d8bf60872899c68f0c5944c616d822ea25f040469c512d827a058a489c9131229130e25484c2a257015410b51298a5e3bda489c37b1225449e112820e92271a042a78912a24b380c017810b0651448e1d0832c86db0db45a451218d1e170a843c36b05f6421c88943f38c9e15a42b683f32155447e32986470a4144761e283daa2330e9c88c511b86de0f6a88cc369121143fe2cf87970f4643fc2da51178d062c3288ac0550e35444e1b590049dfb3bf42ad51118aae36c2887c0d9098542de01a80e70326033c0ba90b700c121ae43584451c2600b41a4822ca21b01dc16980c2a21706d446c49e989d20ffa055c85d13d202aa884c1b30f7d441e35c80608f7f033c3df51059fc20182881c4111bd54406328864306b92d5617b86a28ba72d4c2e9479f8f3e1ec45aa90ffa18207dc12f82aaa1fb3ac42e350fb8bee104441650f98bba33ea87bc21504260eb487ac2fb21e70dac19450e98cda43a257bc3af15ed308e3008c22960b17f458247ff839a1ffa455c0cb115510a62ff84289dd70e84775501d8d0a40726d5c66f06e636aa878c1b1085543be226803900c12f360368bcca1db011c78650eb85d20b8c06150e98a6a3bda873c101201543961d68690a1c7014c21050e18a8613da7edcfdb0c49437e15982b105c609f286ec29307a20e6286dc0bd017e1872251c07300f2128a86cc07500f215b286bc14121ab3d9c29050d182820d72867cda71d8d433616d8626a197036c04d50c78b4a102c2e050bd8e3615b285dc3e30b811be637c85c8a16f3e1435a50b5875606aa854c4cf09dd136626a84d91e3d426e7568030a133412c54350958b4e409a846c675216d0b9615882b305ca09f2845c20f210f078c5d8428984ca0a22840c577168d411e028820ea06b099477988a5914a17ba3f0c6a70fc2121a6f6c40b09ae13ea68dc6711a35379e03a80771da133c66788ded0506379a813c5f70b85407e695862a8e3701e438d4ff1839a0e5a7f4c6831b4e21ba244c6a7006212243074a4f947a1b6a0bfc17f149d3d76165827890df136c4374f23947a10f25b5c69116d6069a568c26507011f867a88ff1050619e23d0c03f0fc100661d580190bee1964568887f0d221e841758f7d07b12c0e0f2827a8f430eac0d381ab203a2c0c3d083d69e3b19440f390bc9dd70bf41944c05838a3c7a5e3c26515992aee0148aba967301542e04ad1875600642fb865910fe1a4432485c710bf069c0d58075203a03b4581805300621c6e1f2802e8dd3088452c46ad825a1a96007860888570394096418f85d60aca00cc019075617dc32c86910c9a217a00cd02f0cb217dc1d580190d221a0c324818f160a2b4432c85f707561a4432485c7009e2c1438d86590bee0eac3488767006219242e3840b0c1e31141e886a709121ab429c901d1fd22b4c78e418f8cb217dc1d586910ece10ac1b186a5204e19e4037804d0d0618346e783dd041e026c01681e3203a122c31c8c8508de017415f9063035e1b1c0c784a70d5d10ae32c85f707561a443b386a908560f4459d442b8cb217dc1d58691006211a437440198bee)) (q (ReplayFast.packedGroup 6 0x32c402381c121ee0dac2d18461227d0d2605e8f2f045e32c4663824f06de32e207dccc7187602f41288259196232e479a8347195632bc61d80fb199209445cc8cb081f730ec07d8257196d03ee61d80cf16da32b40e38cc509662eec0d680bd016e01645768aeb04a209646588cb903c63cd45eb833106920d042ec865501f60fa465e904f0fda1a94359520b85260bc25b6cc3b245a2eec61d91f901d201b40d680bd16d92eee61d82c305920af465a8cbb196e482c38283c9177548169028cc7187648b60f1920b84a232c2902c1e303da0b642d5802d004a007c5768aeb00ce48142198cc711ce057c1e8920aa43f487c65c522b83920512914c34304b232e2913c1b1195d483606f920d00ce0dbc231815ea41b331c1b78047241948961f08474a4470b6c25e861aa437486c0ec522186a20f5a90fc24f198d48761d483d6a41b4834658474999820b4c65a806f059a32dc16d8cc900b60ad406080bd01b212b436890230e923e1430885eb0d3632fc662858f0aaa15946568b8906fe05e23edc1bd00b60ce40088fbd1fae3f9400982228023003c00887daa43706c40d98cab06a232ea90cc251198d485e03280e08d5b1dbc3b58fa70d59485606f80c2a35f017c8d7521384b2331a908c1b305761822907ccb3170b091466343e987d22e12906c24f1971482e6589209849632da903c0df196e092c663520588c647cc21e9203816a019a900c0d9098d36266c48066a003400403351ff87c232f48fec4611e5147ee2b28ed2a3f312b466051f7835e32ba8faccc70486053465c4aff95fe40226afd1a914bd34de66d8d369ab735446ad82811abd47ce28885070ca947c628a851903dd47be5d08b9d09262be20d0c1a10d212f9e1d18be6962f369c58b4143828647b633a8520915b13444564d69a3da35a42488cc0a3db124c2468cbea1f312f487c51eb8cb219740f18214a1f343e42ee802d088947a6010843e82e3124c0b851e7891a47842f591e58eda1afc23a51e380a6049a8f0c48d0985477e0398cf105614776069845723b7131c7fd8060a3b3140408151d7809e3f7262dcc5b1bf638ac11b8c8c98b7475c122823918b5475e6ed825118d531c66388de104b2315a638c24d049e31c25f3c39b038a0e5254bca9713e22f9a8eacf1d0421474e11c824518c9473607c81869887310c8ea91cd23a6310c8ea91cd18b14756621824b04a208e463451d3847e315a8b1c0df1e5143762a7853d0b094366269903a9fab048c7ea506b875201d41b790dd0e613f561d7906a9b4302ec05c86209a7b040469e4d0180f201dc03a839d0ca615b2251c5fd0945210603c807300ee01d403f8d0119b211b40b688409b0f14fc2cc44a3882e128a681c411102133c600d802504292c26107909e915b11b445685588a9717e43124217842e226405d80270046006c012854b1b0e05dc222454b8176009c2a5843d10f719ac7ea454b8aa21b9a10bc0bb004e085c874843d0a96111210bcda1116a208410b880f186a219c03b88b100e601d45fb87eb00fe2c24424826519b205b443d888a961302e401280751f1a47443238651239d085e45a8c3510ce20844078077116201e4039801b004a2fdc3f5807f10f6222c2368d01161209944248b2710fe17dc3119163042e33c243dcc3510ce2fdc3f5807f00f201cc03b807517da420486c856b10e621ec32985710cc2474442482651a063404246893d1de947461cf8de69d4f180475351cf845217826d0c0bb115222d42f288a31a7f17dc7ed4d3380e601dc8e782ae99cf339c6994ce199c236840cb8d3ea39f01cc00d8077004a17fc10a82a8a39b091412b82511bb109a677982690511338e0cb8ce2a39736fc45a51c9996216c465e4c6798ce17ac6394b2780ee01d41d08b2695df17f457751c78d1e103c25285c9134622128e2cb410941470e016802b061947062fe85c0a37f17ec3e851bd821a04dc29881609d63105c7588b04a37700ac27091498ada45242b351b9805e06148414bc58bfe10745e251b78562037404c51b58b4e080c58251b38d1a0f72884c6590cba44228d8c36307b942c614890b10b712a3e5478954a34311348d051ab8c7e1a34345807700e6379c1578332a2df308419950a781ca06fc0964b9983c643e2547c3fd129d22ee31f868d004a01dc00d80731bce2cfc199485783fa29822c0c96503f623e2081c5230b321974081865712d9040e85384e90a4603fc8d5815d02ca215c3468101020646c48d981ab22de16642c08a8f16ba023c32c865d11762e7456b829f042a2f840f1823d177122ee32c868d0cb61a2c32e8427083e00b4223821517320f4445d82aa951f196432e8211174d1606291815d22de2de40e180f30d1a06ac54781650cb246d41ec89210c7e1a3431e90eb052a0e5478f8581096a159a490c1fd03f224828dac3d103ee070c34686570d1622ec155811107960b743148aa6a367429c08085230cae166447551b181fe148c8d591af86de0592884c29f04212e665628b7322122e62853c93d214d46b60678060a357148c8d58599214d46ae29180ff0d1a13a48d5885708c2304a8d5c7670356166432b865d235325b408088eaa34f197432c8047042a0794108868d0d161d9c36782aea34b18dc31e8583028614828d1c657154d468660980551fb9467e7e5885ca33b) (q (ReplayFast.packedGroup 6 0xb3c16c8cb7026708fc659412f80220cc403e8cab0056007401481ad00ce02cc05a8229087a3b2c65984df0a420cdc23840f7998201f46559227005603dc222807d037630ec5b684ff19561874071812f173632fc099920e837700ac07b8445087e111c27f807d1956038c2308caf197a06c409686e50ebe0772097c02b01ee10fc223844509fe01f4655861d01c604b45c38ec90006441a07bc07d1956187407184a7097612d46628cbf198206fc0388b6d170e33045b6807d1956016c25384bb198a06fc30e84b5197e01c430486b3005613fc28084411986117c2318cbd21de30ea008c0110976331403e8cab094e06fc6608b6d01c6187425a8cbf00e23e8a008ccc1005606ec21f85cb087a18745b68011198a142c66181ad18762dbc0978457196e1b8c76480f71e9e1ae46598061000e088a008cb6d005606ec21f85cb087a137c27f807d195618740718aed15d606fc2558fd700da00446568cb301f22e620ddc1bb187609bc65980f706932dbc65b413380fa00a425684ab19923314405830723f6158407e40f7805203dc166813284df12cc0ddc1bb0dca1d7c2238461198232f40eec4c3069106ee03e8cab244e06ea097c07d1956038c27f812e837701f465580e3117103de03e8cab00b61874071802b03760b3416782cb196632ec65a81bd00de03dc5e68fbc837701f4655861d01c6008c05280c3242a03146608c3b195e06c445c8fa31d92000c35c86a4826747e466485dd045503de7d38fe502661f1c601407d80fa03dc65b82cd196647d425940f7970a01f407b8cb305b20b7c0ee40f7847e331a079c55520c501f6011807d16c62eec659407d96c632cc5e6807d196a129c05a80f7197601740798cad00da187425d84b5097a331465f8cc90376155c368848508f247fc61d8241047a32e4094c3d1196d01f60798cad23ee129c07b8cbb16c632cc02e80f3195a01b430e8aed15d601f4376812901c600ac014827d04ee0df41c481790aaa3a7c756412981e632b4036861d094e2d8c659805d00fa1bb40718029197e09f41be889b0976331207bc0f3195a03d40718029076609bc07b86ed209a12fc25c8129198941365b18cb300462eee66380a5047e091465b9215187504a665f889b06fe2eea07bc26f179a03cc65681b916c632cc02e806d01ee03d430e8aed15d601f40948cc5198212a465f851b132e44e2137c26f179b2db46604bbb977632d2385c375157509be66480f3195a06e41d98b631966017403680f50c3a038c0158029177632d40f0837f0e1609bc2f58cbf23f201f437681790aaa3afc34dc69b19891c2e036861d01c61c2c7e286ed204605e425885551da632fa5ddc27d19fe09da5b1c13516c52e662ec85df0ca92d8e01482288c3b187415a8029045218745cc8cc9058632d45b182c9077a32ea5ccc4bd0c3a0ad4826461d856a008c01480a519660b1c15c82bf199232dc65a8b9904ee0bb430e4b9999660b1c25e8cc8971330ec22b8b85196e331c5b68b8922be32c41228bd719652e262558b6d11ab235435d4b8598762dbe12b8cc693ef12b465f8d69069217ac1f091e4801f06f402d8b6d13ee2dbc3598fdf1f3204c445c84ff001e1f6c87c8cc896df2db4352c6a500c127de0de805b16da000c0028037117232c47d38bd70bba33243edc4ad05923ef2261c44716da1324245880086932db465f8d69098509ae25e80a505a2485410b8cc684730b0c13541ad998e06b41f583e3197a008424f8d690472056465c8eb304aa32da11cccc1089616644fb41ad897632bc7b3843d09fe142c28d8cc3195606b465985dd1992331c10b81c3198212b411c41c3814a0ad415e81c2847306c402d8b6d08aa1ab426341c3a42a32da0d6ccc701f708e411f8cb10d9e32da052c0fb196633045b68caf014a33140e581cd038e32ac65d8b890672450a052ccc1195e12ac5b680fb196601740d680a5195607240e18cbb195a0b140368f6a814b33042558b85187632bc052844716da03ec65980bf0692071465d82c506721f6c2e58443168213fc65f807116dd0d265c28c3b014a111c66080b1069232e40ac8cc31e52112465e434981f632cc0528447170a30ec1a482b9196e1b3c11a8cb0869332b40368b89198212ac5c28c3b16da03ec65981ad179a0d247d146a588b2331a052c0fb1966330405284ab198a073465d81cb19560ce465781c717122db48a140a5998206b465780a5197607240e281cd19562e2466286a51986140409686e50ebe1eba352ccc116da32bc5c28c3b014a32ec0e48cab038a2e2407d8cb302b232e419b9142814b33045b686a5170a30ec0528caf01f632cc02e81ad058a3daa3edc0fb196601746608b6d014a06b41628fbd1fca0ce411180131f4502966608b6d01f632cc05f807100da029465f8cad07d6070c0e281c7195632ec66287db09fe140421e846319852e1607d920e96db035c65746a58b9603ec65980bf017a331c2e686a48fdb079414982768d4b188466444b3970a30ea238c15919710d2619b85011972056466141298956330207dc0bd025232ac07d83491e6a32c40a6921e869304a409c8caa82530d2409480fa869344ec65a806f017a08a400f822f00b602c407d8067195e111c2ee92051992330465d82c3095a11c2094c349016208940948cc7241a32dc12a824b1972) (ReplayFast.packedGroup 6 0x23ee47d897692a7180457148fb92f223ec5b8494d8bf63b3247dc8fb12f1251e20b903c91f7153c37388fb0c4a12fc7ed48fb8bee17e42fd896f129a23ec662895912f2204c4a385990a82254c615877b0f2e0de2662d0e912f111c61d48470998704042784cc18ca60c0c1828187217932fe2da8ccd196132f655a8607156d32ee1b5912502363c4265cc019196f103c6f5471980de1c62598c52b166132d655d8f4a9967168c81d4cb185ee0c62657c1fd0bca416c18d4cad86b60d7416c813299570e9c1bb867d864e191c33e4c7b85f63d4a638c3bd06062bf2631c11702c9058609e8f2502c2369c8454c5ba10e446261dc03f07fe45040414a4d87ea03fc5264bdf86e62f7a60dc1cb0b19300e77781ba979b084410a85fb205923fe6a98dc719e6360c7048e0b091e02aa44dc8ff11351a8625f81cd22ae01d41d581ab1a8228d449b84bf05ba07348ab83ab1a8201d451a8fed03021a825ddc02d20ed14162828598975b18fc1b78bb09753163c0c083ca973706c40e946238c461a425c4c40f22e5130e25b84c2970f061c0c681c70acd2e164c1843c96f700a4016909315de10925b7c493092239825b4c10116d12db61ba8c1896c70dd47754b1b88a22c668858fe123591e2e89e878b0f952bb60d3804b034903c60788f3e95d717bc60d8380839f073c7bf839495c310b433a84d30cb6104c2308da7076e46f45d881ef005d2a7e5748209067128ee076818893f3012c04c49f793061102491c65d1c06406c32a48ff98b6090c63848b99456178e2f18aae9137316c6388241046a318a435c57b1e4d16de0fe85b70635213e014801d0425202e4058e3f1c1e08dc654480ba3a631cc1288de2900b15446d947db8bf631ea2d9c3fd0b651f1e1d38b188e930e9c88c805121e91bb617d836b15f916de66685b682c3014402381608dc700bc08590f68d4b383c2f58e088d370bec1b58bb08c3b0d041128fc722f63b1c1f4456183fa2012284c2fb0b463d4c84f44c387ca418a140ce7d072905460a88d0b19e60a0468344b38d1e0f52242c39f07ad11e632c8dba88e30bac1ea42619a820982222c2f703fe464c1328861032e0c621f7c4d322fd0fb62988b0e87bf04046c884f0821f0eb4180810f16350e26341834f8cba43921a4c40d09f90d0e20884f90c9e37aa19cc5ff0b8d0b6e1d78ae085971b54082426f84ca45d2084c10916b909ae0e6858c840f081c092832c844718045d6421f8ca2190c1ac41dd9d46268a0e1c49720e106ee1d583d882a3054472182851bdd054614382831bd104be0e281a28253035c47f40fb874e43d207bc60109490296027871a801f03ec61d800f02a232cc07b80fb18763cdc052401185fa448a007c0fb1876483c0088cb7001e03ec61d8705014b48646584011801e03ec61d8249047a004465881e3196500de0598228802304bc05980fb187608f41148cb2801f32ec0a88cb3198203ec09780e101f630ec0088cab0662003a008c0a5027a06ec05280fb1876004465981290ce200da008c12f195e029428d8cc5036a33042558513198603ec61d84570b2e004406280590386087c21a898b109e077210fc9b3111e077610f86088387330405285131986146c66280fb0b962e2201bc12f014a02cc5768aeb0a2e3372008c1bb014a03ec61d8aed15d6054465981290ce20044661850903de240c0978caf02a232cc37880c524350046052812f01f630ec0dd8151196604a433886b319820314057801115da2bac22b803721de32c465e870503c60d3c1f4415181f612ca052c0fb187602940a89213197106ee0dd8cb6814b03ec61d8011014a46bc0a2412f825e06ee07d8b84825f32dc0978cc6835b0b2c905412f842e03ec61d80a5025e09141288259196632c465c90531f8e32ec66484bb0d3504ce0f7822a825f085c05282d1097a030a07dc12f01f6481c65840fb835a331c07d8cc904d632dc09780b31e5e04ca0d6ccc701f633241358cb70bba04ca097c0fb199209ac65b84bd198e085c05280c305b604ca07dccc7042e004407d85cb0b9a32cc5ec8cb519822db425681ad1962011c0f18f2f005e02cc1ef83e307d604bc65e8cbf088e479a0d6d207198e03ec2e58cc10b9a32cc5ec8cb5042e0294097844708c232f44fb84b520a64822097c06716f647a207dccc7035a02d425a8cc1197e04bc65b80fb08661b3c7948cbd093e2ea485191c9089627e207dc1ad198e12ec0dd8a9f0b2e118c07d8b7b196506ee0d6812f097612d42ca8f790bf617dc2fc8923152a28ec54e81fb0b3e35a4858412f835a0b7c05a80c1198e08fc1258cb3196204bc21981c0835b331c10b801115da2bac0d68cb7047e092c12a8cb3196232e402381e3005e0f8c1f683ef227e0c7c5cc8655045a19d443541ad998e085c0e18caf014a037c589921520a632d41678cb300de07848fa8cbb00ba32ac0d983391982088c5b68fe50fb504be65b822b03c6092c65841299eca2f5c6588cc10252093465c412986620d1c1a18cab001e32ea01bc037235a32ba07bd229198d01f62b2858e802301f46558011025e32cc19b8cb9067232ec09480f7047a30ea097c0f718760044198802912060d2207bc0f70b960044198807d195600a465781b1035a32ec19c8cb3025e08a421a8748835b04bc07b8023014a10cc0328cc70186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc42ec836b100a02ac72c8d171aca36346e8828713c102ae402867f048e2fbc6e68d611b1639747058b6f015520165d38e0b11fd19fe685824719e50dae8518dbf05a50d060228d67015e019a16cc03707b5068e01b8f4f07b6177c01b8f4f034610f42ee834106d60c943b3913b0552176416c8229003e00a40f680671fca306405891b3147a47c428b83cb0b2e057c088812686d7141c1ed91b323110d06006901a8347030405a8d88806f177c2ee8159006e007c0d1836f1e9e08a4060843d0a2a3bdc1b5431d8e2e0a22169d169145507ae6ce8dd51a4e27846b841a3806e007400f81eb03461a3c3448b9906820c7443f830c834707ac01b801f1ee6068c3438b9906823d3c1ec41a383de1d9c0d181eb006e007c7b980310d2107ae01b801f1ee6018c00e801b0ece05640a9832503de428c32e868b0d1a18fc0d581eb05a60ac41ca8ed3031a12944028af1116e2e745d38ba3089e466a169c36f227507ae31f868d0d1607ac169913b0cfe45242b38ff119f119fe25a86db234a44320f5c3952292068e2528800806f068c014836f006d068e0f7815902a6019c05a843d09fe177406f862b016202bc3b3814d0bbe0c9401781ed03d619fc29081a30d0615dc8d18b9883470aa42ee90a31da6127c5928b990d1a3bb40d14b25801a00c20d1c1a30cba20145788103116e2e8a402cb25165e003c5968b57163919fe21e85dd0a2a0dec1b5c62b0b2107be192804908c20f8c0f78067016a054c0ac843f0cde10f20f7c46100920f8c192836b1e9e07bc74a87391ece10fc5a080bb018202fc118802903da2dec61f88bf07b507be230836b1e9e0124192920307c618742ef85dd1fba10f426985310cfe19bc086880503de00bc03b8073042e0aa40a8880e900b00348bd466f961e187621284210bfa31121b5c04908c2019c1f1846100923f7405780b51b4e10fc21e82250bb20daa192c04703c647ac4028067006e02bc05980b51e5e19cc2ec832507c6369c21e861d06d73da46cc43258ce602bc0238cd30cde0bec1b5832519763da44c1466f86d619bc87b4cc39986040481d49738bf218a2140c2811e3d20164b9815303c636044b9804721de099c0a98dcf008e25cc0f1846119a6042c0a990cf100a22d48834d959b8239c46e88d17036e3652883c42f005d43be0f18461207a25cc6698209108a054c19283dca19f05544b94d95807e065442d4d2f87460e524b9c1e31a5e11840f18d9506ea334a042c4a9091e13044b98084a11b14fc27e4d9b9d2e13ea6ccd08d219d365623081e3008e334c87782fb045202e42178e029af7400427c4d2f9f163d6c79c911a89c7064443444e18d06195427184e1005d334e02382150b4644fa0c5cd951b36334c6bd8d2f1b3a062c6cc50efa1de0ca4347882ca1eb166455350ef83c6099c10a83ad0651201633f88051eb53d2e25f858e9b5312b42634d819e723e2c1ed466f9e221a3c2e0426184c200c22c3cf4b23c6171a1b9c3730cde161a6bec96d196227aa1cec39d1b0206bc6be439d836e06c46d4428185020e7237ec6fd04320d626eec4b90905290e03b8ddc945f14046f4438f838a0e3c8e649fb93f628bc1fd8a429d6f15cc4ab4e89873e0e52740cfc915cd35fe7448e4f0bd63a026b9cf671d6d35b60da81bf1afd28f651e867103dd00de01b80669acf01148c345918b222a9a0b8cd6d1ace35cc01f8170999f12b466750e583920f5a86cc62d0942037479550c58fde391427b50bd838e12dc790802b20c93cae2508f2b09390d262a38348968b151c5a250b789a614c427a50b389a614c427a8afb07c63d9a845c4d307da14c480083e309e9421600d915aa10701cc154505b805600840935055885242ca77ec16d099e3bf48a54b178172369c58b4f499dba478a58bc6751e922c5a7ebc4b11fad413e26984f49b233644783504d8ca232b21f9c2f70ac10f7e1fd83de858b1a3c1f985c685830b141608e1089e313c44df8cb0a07726fc18c4b478aee1652287c50f13a22d1a81bc0f524554006086811d005d37be0d78dee9fdb06bc85b4b1b80722c6a7f2c65b21b13f8623f91ba89131a142444fa3895a443a42fc68510bd28e62d78a38811716bc0454b4b847a2d2a209c547082527de31d89f6900b0dcc40243898c020e2214ac29521093d4e2ee92229e9f037c8004207875a081a3f0cf7d0fc13cfe0f4912a8b2714dc2c94f27818e453a10ec2eb04393c361b7911c962b14b458a418f8bf6063a76fc4d322f13b1e25e86831da645740184e9f9e4203b434487fb00ea00ac80d81ab059e411274cc3a921bd0b962fd82e490bf1a2442f4b4b85be2d2a437c68310dd063e1d4818e9cfb0c1482a4e619d3210aa721c6db094138761cf9082987f134c7858c3e9c1712d45a086db0a0e2e647914e0980a23c326f7c0c9206d37a60db9158947f12bc24680a7147e1ed26f1c04f07ca125c2114dc7838a2e326ddc3cf0d2136ce2b28ebe85af0b5c56549f78c86194432489f68f8317f43e04d8385b208ba6b4cefb1dbd341e08f83ec999319b48944cc78bf6463a4b4c6671c3923ee47d8968998b08ac5eb85a70b852f361778b3a95eb079457a4b718bf60bac5e6818e95c7098c1484a2d82ce15b24bcc3ab1459104e08e841309f107d611281f492ef100c27a496f81fe43124acc6db02dd) (ReplayFast.packedGroup 6 0xbbc90b4ce388be148266bcce519ae338c6d14cdf99be2a02180c65105fe0c048a0c8091bd52fc62678bf09abb1b7c17e8d5c9ee301347b8512b871e0714894c8a70651448e2fb86591d45230e40085670c8a230a88ec0b3016202d41e58c02a22f0144017510f8236380a886c62f0b71396675082aa965739645954e15a0020fb22c1c4d30ace15b470a85832399441e0b3807b22ad247605e83c1123943de17b853899870bdc66150f38b521782877c3a706ea0f0451a50d782ae0f5a867c3b108f1430e20491c09f5f2f647d75057809a01440d550558b460f8c83b504f89be3d7a1e4c40b0791410620b91c09667059c8c945f184ca464c59985f0a0770bec08f90f2a0670f0c1ab501f8bfe41527fbc0bd1fbb02c41784faf84560b3415543c98b4610741e44f738af6165278ec8590b2933ee1158cfb20ad185620885471e3904e61b783c502720d5a113c6730c2a089c2f04f71812e268c80f4f6da272127a7afc67521ad3d3e8558fc89d433e0c15742779d4209da78ed0c7042e170432785a71af50d6e328835a9e1b19447864f118cb2085c57483e91bd50d6e321835a9e1b3c742e14eed82163aa21adc35d06b600dc7c54eb78b4e400275ac53107dd35ce2d28d729d3300dc5d848838a9617e444190d899ab1a1466a49858d0a261274ac54b0bf23dc486c48838c0a220a739c02d0042084a736c01d013505f61d5817d10690d6617d8369223244dc1ac4e5989aa4524076856c9c830bbc3164b7187522dc270ac65b0d06135432a4e0b990a1f821e4c65b1d2e3c4a1e3c3c70792030a6eac68b0c5937361f1907489fb135c74b9001083213f26cec58d038e15b26cac2ab1ace0aba6c8d17709ed355630988e68f8b13543e2418d81da06325bdc303077a39047c64abfa1d60f6248dc91b201512161de84849187193c2f047c58cb61a0c81987c48bdb0a2456f87f08bbf0f140614539899a040481d84ec89bb1374461428d9456264429c8a1d1396287c74588d105f20ed4501828d12922dec2f689110bbe0c643908fd30fe2099451445ed8bda21ae1b18dce8bdb21ac50983a90d0617ec348863d051a252417c83b5225e1c847e98ff70fe2059c12f856d043a11a40fb85ed14510a364358a130d060be41da8b0d135645344888a2904ca167c8ba8aeb0e7e18141318faf051921ae17c866302da133c7fb873d0f36167c5144539943a28ac50f85391d162afa3eccfd30fe114e64e58d8106ea25241b183ab13220ed429c8d5502ce1f6229cc68315aa186431e886b0a720f2a55fca03139636041ba894906c6284c55f893d1b212afe5158a1f139636041ba894906c60eac4c883b501fe06940b38d5515aa301455f8f630439363e26789252015362e295904e9b1317e488b4d81865a241c5ad81cd0b2935c65088573140935b61d88095034d359e026821497a72f4c13d45ed86261c9c3d185ed1aed35861778628945b11a45164cc7998e04426aecce70f59246e0b6891a9a271e743ca90c09a2309945614d0f9a263444247848d1a1d344673684931a21344e6898e73092239ba6aac9cb0bbe3e4a6a3cf1f22ad26d682089b49a773db439e4cf99b4e0d722efccf912910c7e18f85de9a4f470c5c24d0b8ca62e1267cc1ff1221339e0c48a3b109e0042670c0dd01391eae3d5908e8f631ec43d549858cba261266ac61901150d3e300834e99a7254c51c499f933e15aa2f6c6050bd932ee32e82fb170931661d590c2989702f405882f11e190c76616831d0f4d301e1d9838296bf10745af84fa9733027c19a804b09f51576501855d143d2dee8cb8a02880f101c27a4b6f87223d7a139c22504e52cbe10485ff1d352b4e0b38ad2865b0eac1ee42db965e0cb211bc123165e0b6a0edc5f9161907566aa8c4b046e3532050c1db014207525abc07f05212cbe32984fa964b17fc8c74af18762025430082b2947b06d40e949e1847631624d5c5fb069d26161d0883892bb1e743d38fd30e2e1cac22248ff8caa0e4c8aa484390862aac2f48a249087179c2f28a1e8cff0dd408f87c70cfe151c49083a71e22210c29888fe92430e9c60348ffa06e0f7445bc6cf02b5201670a824118fd19fe08f88430ca613da2efc055135516063ed82d286d70be417b8934868717f420b8eb4862319142a28af283df196434288951b1d062e2a38342806f169c0f185c2801b00dc00681ef03150a5e022806683df17743158f4f01be10ec16680670036030c4c2834083d714dc2cb418b887a12ec2ca843d016a17740068067008a1d9c4c281ab006e003421e80b5017e062c2ee862b00ce01140f787671e9e36f419289851212428c31285fb11d6028c0d1c9210b01028e0518ce6831717743158067008a00747a787670316061c3128297113d062e4c281aa82e3275c055c16f1f29028e670819903263352006c0370bba0c940f790a30ece068c1988225044e003406f82f100ce44646df827f0752006c00e804505a602ac0a7836b017e12d425d843b11fe07ac6b6921d077a06ac0c3818b1b2a016c74c82970b2a15ac2ec8311001e351c69d8d5d014605c22ecceb712b90dae1d490eb06830f141eb40ab875200dc05542d9827a057a055d22102bd00362ee82d9001a068c11280370bb2177c05591b3068102ae0d182d90ece00dc0f7832506a2057c2ee800d0696)) (q (ReplayFast.packedGroup 6 0x13740174233988e08cc624442588a6109422884491941109664b84571d090bfe0158424835b06b41ba82ff074e300419741ad822e06b25b2d1190dbe0f2a2a9c37518c5114e2a98453089611346524453993e114c74842ff835a045c17f41ad8cfe06b2597c5e912552a8e83880311efa3cf47c14a4f964e0cca513cf3117ae0f52511c2cf05e128664d183dc900b288c51346039cf6329c1208e3c8bb70e9c1bb83dc8aa73a1c741845919290d4e1bb867b0c8e3062150c5dd177906b61d383750c060dd41d382a1035a0bfe1ba83a719160f5a0d6c321021601441ba81ad074e19748b083d706a61a040b188050aa60bfc34085990a190bfe1aa86810d920bfc42182051e21154e2cc835506a2143436485db04e62e121a9c55306a62ddc2ca4353835a042c1ba8dcf22c20e9c1eb855306a60c84028865d1432176e36d90750bb632144c14a198c4a16542fb84bb042600b421e435385de0c84028865d0e0a2f5c1338353078a17dc81e8c4d21b225f48718beb004e414a2a9c1ad06ea373c0288553104e2ef48188213005a110245fc0511d86195470485a50425140e1d38602835b0dd40d683a71856140c0d647ed94f629942928a2885ff0bfc65241ad835a1fb41d3837516ca20120d6c1ad156d20de2a78a188fdb06b455b81ad0a9e2a8a399c37501f60bec89b814b06b91c4e25288cc8c371c1479b83d48c0730ac281c3750c050e761ba8c6c85ff39e41a88c4e835b140c1b181ad074e0cbc08d82ff00ce0e9c79642ff8a0606b41d383630543242460c82ff07ba240c44d41ad835a140c1b183a705422cbc102820d18e60f744908c01059e322c76b82f10642042c05780b1016a031457487ed17ae186c1ce814b0b310e761d383631916197465e839d117e19dc648439d86c60e9c1878331090a319c1b391290e661cd41ce8f990dea076412c87128fdb140c1b182a1165e0e9c1ee8921059e0bc40578c011916042c1068ae91dae081441b8705139e293c3f64837874e02bc8928ae9106e1a1c85d4c73835a2a9a41bc673106d0a860d682d30a060d8c1d3860305420f745eb8cbd0c2e38fc1208ca898cf0d8c1d3830f066212141b38cbd0c2e44ac39a839d1bae32a437a89ac989f090471c473785264292301c3a718010a862818363074e0f740d682d30a060d8c1d386030e0a24841678c8b00a20a8410982f1005a07a405a89cf1e450a861db865d0541180e16983b706c61974187833101f61d2417d867306ce042c40f87370d72313c4908c670c0609cc41b4c67876e0bec32e87490ce603ec0a5835d04ce0a861508ecc989f14342a98e87194a46747484c2b865e01147968066970b260c7628b84906f0bec32e8cbb13063b12402c16321ca20da3f6c805185506b61d3850306c6313c33d8647064e0ca40288dbf104e3d6c30b86810216435c1ee82cf193231cc0d68c4d0fda30aa626cc9d222930ae615824318cd06b636d8443016a06b46158c4d089631e2639c617144632a41218c729933185c64d8ed7193132761f282050849326e1498c998db6201612c8241100a38fc2f58e36989f0e9c6008c4e84a7094c12682411bb132462708a3a99170ca481b815a99130d8c636c3a707b9319e6338c6c98f331e464c85eb192131f60298055065d313e6558155065d31366518c9b0bd631f2615cc9d18fe17ac6544713989a31543898c4e8f03322c3c08459089632223c0cc8d089a39c233eca770ae62a22281cfdd0cfa28ac49083a706ea0f7433e88f314fa299c61584cd0a4a140a301cd410b2d140e07f84ed0eee1e043308a67099a180c281467d874e0dd41ee8dab0a9e19f43678e6e9fbb2a9c7ee83750d013f766df8375104e3f72539ca730ae62a127eec6171b720dd41d3867b1cfe191c5b6832902aa0f746478705048a38b27e8c0c11fa139de0398079093d39be1ba914b124130ae775832f2256268c69b477987f61de46154c8b9cee322c2298e6e9dcb0f741eb8b5b059e3f72758c68308f137b65748da710f1366e75884a3082e17f46f684a5009a366c8da8097016a418c7724b83970645ce2d48f12960b128c7588b05021a047457451698aa6389a89cc62f09dd0ac603b8073056144a64e19128a11f1684303908ea22717ec03b91dea1fb1b8400c4c818d1e43f216dcded05b6107464047c19cd644e43e04be782320e8c6f38be7200113f625191b509fa45fa75fc41716452f9e18482711da22f9c51d420784121044103482583fa3faa3eec5a31fc90eb675f8fc886733cdc89d87f6840f0eb441287dd067219441034d738b4635ca6b0c5f91ac136a606c8da89fab111c8894aefa1862bba091cfd5024509ce2d5827296df07145b750c38b4a430a81bc34d206d02b63448687056602b415846eb87221baa371c6e30429457625491e699830c1c66046ad80b61ab2667c2bd199d0e661d98398998b0b34662515b81aa4842094c1b50251444e22c91a09a0334048dc4a9f85f6444a3eec7dd153d45663228d0a8127024c02984a4a11342d4076915682fb02c40be423785f24642091c123046e422427d51558e4a42428a6c1cd16b52d8614f8b60a297058c915816501d6058a663c685198d450e208909c92ef3a5c2a384f70a8e25dc8004ea183063a842b586531fe13a860c1856c9b470ea42fd8ea104392cbe1d68b2e99cb) (ReplayFast.packedGroup 6 0x36fc64881fd12522a944f5825505ee0994144870f1fa61e541c08697218136962f28aa0992336fc4b68af71b7e0d8c6488c791b9e2f4c0fe82df125227ac18e8aa499232bdc6df83631b9e2f4c49488eb13d625745524c6991e204045324c5794c6040447744d99d3a1362629c3bd16f732443398b7a95ef36fc55348bd9232040445e48f783fa07ec47b4adf8aa206b2129c4d31cfa422a123c24704a527866e1824118a5094e12989e118ad091e1238235049a31a21c1c3ab12f624c44fa81ff05ee280465880ff216a069403d816705222b7c1c14a018e4e1c841318fd30522441c80449fb860e43424eec68f07b9267e2bc847d133d0d061d58340937b434c66b495d83fe2572431c4cd0a4a218a4b7c77913b9217e2d789fb07fa280239dcfbb1e551c8e05e80bf0c410ebe03b9082869f1c8c39d896e812302441d74117812a18041a7885f094902461d5811706ea2bdc0488b5d1379368e7aa83d69b3710f425d85949a8f351c7044c838c82320a048c115012135ee04a91570c0215942504d47805a3d824b7d00b12de402269bc1c70b2920d616c88351e3d34b616f88849a271b8455347c796da443c3e34a2d945a2b0a3fec74b0ff9247648e8b6c9a171bbc0cd491d874e2472673c6e10359247617e891c92bb25746164cdd8fb625ea456c5731159335e1fe84ee94030fe450048258e2e0a4218fc31f0421174e2ce85d28b570d9441244d78056413a0fac5ab03e9101e26b840686230c4478a4cbb8d063b4c01884bb1eb2073483646eb8d1e06aa1c5c38b0dd50c7e190831e91ff3ff447f4cad87c24572655c2eb1b45329e59390ee83bb44240ee4ca58c0a43fa5e9c36f09092c8e19a9185013a2c8c5e94ca3999a38c2650cd4f230a33b264fc2bd0d5d0f2632c868317da13545a18e7d0791324e0a08cac810b03340424af389a6324c2988af2992714c46494c9d89a614c46bd4c9b8c9e19248264c91913e3e345ec8c9099330dbc2384c9589a6102c7af841d081637b2649c4d315f63d9c20584f4906b39b463e42d9875620d20f4c13d05b214dc0f48162843f0f5c34785c3198a087a648ce1906ad2f4e2ca85990a56201a282c5050b2907d618281f484f719cc10c86ff04f609e45e981f10182465428b8d0a8b0719d4269850f209a160a645c4d30a6219d409e8ff886b70d6c2e14c7da112351a63cc3ab1e990b6629b82d898e70dbc8964c6d875645f2633c7db154d318e7458aa6989f0ec47584c4d87ea4272492c101124a44ba571cae30e4d30f60fc8d2c985727440ad41cf839e0bb4315439597a20f441ca4c0b85fa2db25c2ca3100fe24625b2c1bf1cc12d8653b8a89155a36945224a9f95d2138254cc9d508da27922d6c025004e16b24e9ca45151211b455649938216046c017497d9a2630b2493cec313250ebe1d7811706ea1f1c1ee81ab117f01345b045d38cce08842f285d3181d1e7e2f2879e8f5708b47ad91828f3f167c3cf87aa8ccb22fc4d28665138122fe333866914f122de75f8d9a903f042c3f0c20515d245022aeca5f07fa290225ac4b50ab90c9e1938a4a8aa7154c5564733923228c403f88da8e2716e45d5859d156503c601780f101d614822e8c59d0ba11bb6768902914751b8e51489fd08da284a2e7c52511b5154e4f68265125514462678a648a1316742e78b530b69140e8db82aa896b12d453083f707f6291225ac3f907f628c2243c80f04ca2122193c3fd14cd06b61ba81ac83d3011475941ad8a0607a41ba81ad022e12d42a9420186ea2bda0f4c1e920d206b20f4c1ad0e2a0dd40f482011b9e1a141d3864d064e2c0c33c8a19090e4544306819511e222f413288ce840308041d3837503d219341938329035a31241048a190dda042c62d87e1181610e475444258d061a1c018917b0e2508061d3837503d219341938a190d063b4c01886b70fc21c1409541e9835a1c540f491190a1208241008425035a19d417d87490cba19fc40f8e77210e0bec32e89270dc514260d681e92232421c0f481ad0e924464553832f11321422197c2670d3507a61ce8aa7084a0dd41d382eb149e07a45a08733065e0ca44d185108e6707a455382eb084a17e48288b41170a127a288ca99093d07a655382eb149e0dd40d683a708763bbc8728511154e0dd41d382eb149e06b421d8eef21ca19c4212865d20a222dc02883210e66084c0f48162916f0bac52785f9074e306454c84a48e670c8432e8eab021622fa21bc4371a6d10960d68715084912d6289815a886f30f41208cd6884b2a9c0d6871506ea06b432e839d05d6109488c80fb0e920bec33a843712fa12d433a9119225a316c2848732896b0094109903d153d10de33a82fb0cba134c0898ec3117e084c05d85f70fba3f6a212c375074e0f5c21280bf073a06b41758a4f05ce0dd41d38b5b16ca3bac02884b5086e042c8928ea91db6274c6734425873a0bac52782ef05ce0dd41d380c321ca1094288c8b7065d10961ba83a707ae0e7417782eb149e19fc1ba81ad074e197446388150c460a3420f84250a22141c08d810b185643cc21f8e7311352a6663e8a988c1706bc0d8846f1f56182a624c2d3076d30ae1668cdc970b0f8c3e1843f0c4a35d2229c57f0afa3bba0f4c1e923e51096212845308b6113c22a8c92923b1eb448e8ce696ef216431444dd9a36))) (q (q (ReplayFast.packedGroup 6 0x212440e88b10fd6203c03f826503f233aa13dc05715ee36ac5fb8e8b04f5028e02b80bb004e028c4518f0f0e2a154421e427b8046006c09380bb017218840398075103a21cc65e8d3d0fd5093605b8bed191507d61268051040a07d463d424d85f619741958329040a083434481f51b3108968b583b682a3210c0a8421f99ce2a6a02bc2c5049a015c13d821f041a207c1128d13058b06b402b427ba232015a126c05706c60bec585422586da015a10fc057035a1b8402b80a306da2a6a02bc057043e08941d484791976165210fc22506c6015c6e78dab01462aba09cc415080a04e440441df8cb2077a084d0c30212087a112c05706c6373c57b41f58cb2193c32485a503e9087e214802f04162bba0fac6751b4e324c0174139828204d458b822a826b19d44fd40e1944a1494531406395762ba202bc3830cb204d41b1833106b6015c0c88599065a241c1d58341090a148c1e1859500c643f437085431aea0bc40fa858f01ba1a0c85a9157081203fc08a856316ea2dfc73e834b041e093405086f50e6a0d9c4988a67145627d420d8a4a80c715dc2be904518f9015e09a90690dc204d41c1835b02720d8c3588e8b043e018c0708d75189616642ca81f500ae416c21e41f5908a48540a7903280af1ac4625858f0a1e12140ad89d100ae3c9421e40578d0612142d186730cb2015c162827b07ae07d41a684e081c31ac41b184851e92458c0b2852307ea25ec4988a6713ea23cc0fc8cc280c70e0c09c86b106b6087c1b181350a1e3a2c62584850ce6277403185c91e4a2aec65a818701c20c94222859881c3056c8a3843711e5018e7a68689223619641b18edd1e92424c031815b01c20d341f440639e5202d403140e1a2360d8c0b2835102b5018e32c859501c2163c0318cc1153d087e09a838302721ac42fe8c4b06c612142ca8225133e3f8421e4139826a41a410f8135070617dc22183c90b0604e422e45838bee331222ec5950bee3aea1e4c3c92235110e1c1821f0bee0d5e1778dfe843f04d43708363026a0e0c745835b08ba312c24288f30a1e110c2c18d7505e2414c1e18357043e27443678cb5086d160e4ee84f08a1f33847d8833513ba1722221c0b5088511761c187c10bfa13c21e4cb770b290e0e09a9069026a1b8409a80a306c60d6c4b8892b03f212144f68aad0aa60e0c196890705be0ecc2f6438381460d8c24289ed05ee287c53b8e8b11da2984292853886b736ac09a4225900e1cea0b0ca2514f2298c7708a46826b2bdc09a867507920d8c09e853b02c2117432c82251936409a113c1f90a71062e7ca8382826b2bdc1e48dbf06c6117432c85f7179a062c28782252062181452f8a4115422a944b6892914ea16844568a8718da23ac04e810100fe003c65a909d06b604d48f14225979a10cc84f903d0b462aec11388090186089409c450f8bee39ac2078b89196e221432481dd1ed9062e2fb91030316431c75b43c9879236fc50e43c99b7e028c54d8aa7125225b42238363003223ac28785a91542160c1e481f914be16bc638810113d635f439387290f461df42768aa50c5e181c60b45a99b7e028c54d85f706c640f484f805523aa16a22c1cdbf150e028c54d801911d624a44b6836318a607e45798a5f0b5e040478389bf1af9143e6df8aa701462a6c22386b11542179c53a86610cb217dc494887f13d62a9430382650b423fbc3d885ee8793136c33a85f70cb21a0c1e4887f0b06143c7c38c9b16be3fa2358c673207a427c82a8055224d094e32d82528b5f17dc2918161027a427c6b984d70b0e057a2d4ce99041d11766df80a315350f263418b4307923252129c25321650906120845c89e327dc39c85c0888b011c0a78cf888370fdc0fc84f0881317f45b5424d93c208d41268c5486a30d440a7824683d3102420d8da68147028c2d781e9004a006c6df91191042084a1acc9b104e7414444241e98146339c0f4423b84763992133c617197a399a0f4c0a303d20d8c05181ad074e2bdc6df826707ae0f146d284331469099e57b80a301f60e9c0d6874922320bec2d783630ed2042c22286730fb616a41ac821304ce286411382731fb233946aa444595ee0d8c6e780a30ed236fc88c85af0e922bdc1b183a701f628647398a270cfe03fc0fb88eb1252297c2228d89084e290403f83fd0b7633dc3d3823b1049111652f90991e8e2a1c2228a410d622a92222caa5186621543ce83f51df2214c24f41e9835a10d462d40a39b7e16bc0f480750036008c039881d19e207f46488bf70fd6028c7458126870746140b241e999221b841c18dbf03d20d8c6e7897a870736fc0f488fd192207ec4a485e91d162554834877912b507a66488dbf0b5e0d8c1c183a91b9e3a2c1ee8a6703fa1b841698a2b03d21de453e4383992236fc1b1838310c62374370906903fa2f4c2d78e8b0fda167c4ae8883096a16e422287a692bb1ee4222c5e9088923766df85af0dc20b4a1c1cbd3065a241c1d5834105be0ecc1c1859505de28d442c85790a9620d2431d0690dc207f45e98e8b10c61fb63f68a7a90c730b43d3844510c623744b789d891bb167c65f895d1179218e46e886311b529ee4f988f114f643dc5324dd9896a107c7024c919b7e32444b64dc388da381a648cbd3192111163a1872b0e2e23444888a29088a272a648cdbf18ce) (ReplayFast.packedGroup 6 0xc4e6868a4d1b1508de2cf866909a2432441d87b31106178a0a8c0e115562acc2cf8ce70f4a05844e0897505ea24b40d388ef148e01fc0a88a8d08da20ac1fa83f9079e289453c8665211a134407f82ac82a324b40d388ef148e01fc0708aab1566167c67387a502c227044ba82f5166213545cc87870e2219dc7cb82910f8a097c16f8d8702a1089e2dc82258efa44e2070cab301c22a340b089c119ce25d40d388ef125a08944f7816d046e455439e42259fc617dc55a40e19d1624b45a38a7902c22704673897505ea069c4778a630dc2038411341a7834e0f144ba41a7954224b41bf83130e423f4c550892d156608940d389ee862705844e082f506250dfe550859906fe11c453c840914c62aac5238161138224b42918f750efe1cac8484471861e0dfc55587a5125a2a841e784710e4e1e5c389447182c242444e044099d162a821e7c3f51b163d0a1bfc92d06fe2a84559892d07561cf40d389ef0d0a205455a437f82c245544e0421d925a09944ba82f509aa167c3d287870e7a1ecc516823682c32f4c4f781610ed225d41b783ab00ae0f7416f8ab505d624b42228ab282c32ad45e989ef11de087452383c512ea0bdc1e784090e423f4c39486ef06fe05b454681670efa2a8484086e11d1605821e7cbd311de0f144ba821d079e015c07f8c5706de2a8459190e109b2336a204c3cf125a2f4c4f783c512ea0bdc02b907c879f0ea455a82eb1e990dfe603837e878b339c550421d88e22f4c4f78ab3081224b413288ef043a0f144ba83cf00ae07e47799035156a2b3439387210b3e05b43d18fd315562a348e38fe11ece17c2238c409125a08741e2897515660dbc5e989ef00ae0f5416f84448813087464c8ab4879f2acc65e83cf193224b21e7cbd313de015c13281f920061c8434b87d8878b0da41d383d7043b2ad42048ab317a627bc02b85f9043a24b413283c51ac218a41e883cf17922f2c4e643c59a563dfc25c8f2a843b0f1445483c3076623bc5e989ef00ae0ea45be821d1aee030c0fb8859097211c47c989750cba0da480b883888e3059c0b6856b151910265598bd313de015c12f838112ea2ad420483b304321fc439e873f1aee1c943d186052016430407f8c57116e2aaa204cab506de17e45e984711eba2d9a1c0c3692232079439b82d507b50dfe0cd807f15aa24b2189c1f90626424402b8408834f0bdc13291930702059c1d981a6831f0eac0c7905716e108968398a391555069e0dd89070756069407f81a700f60d8c16f822505d624b40fc8746844b06ec48383ab034a054c07f81a701ba01ec576836305be0894496809b06fe2aac0ff874795c60c6a1bfd07303be27bc237874706fe19e2112c1bb120e0eac0d28153034e025414f82a3044a433c627803121721652112caab22d608940fe8ba71d451cee32c85c70d0e195239cc44703590eee1dd81ac8e6b3f7c793471f919204044ce471986ca256a07ec64f0ca203f2350c7ff0d411c3e42c80730d411b2e3798f850dea3e9c0748de902ea13fc353c5550b0919ce45e88fc8c730844313c2c7174d182e0fe8026858f009c8b681fd11f907861de836f16f5009e8b6892a802f00840158027005a1a143418017084a0784339863900ba3f3c01886b7190a3cf47e882d5180a01c435381ad18ea1224792827f058e0b7442c88e70d963e847cd84af0e3d0b1e343862683c33b1c39a8021084a1a0c3878021084a1cd431c86cd058e0174342802d0d4e3f3c01886b705aa12c40d68679091218347cd81e10bd63c94305827f0e311cd6341802d1a6a3b4c018470f9da63212339c6871206433411444258d0a1d9c03380b51e7610922f6c6411dee0edc0ac867a8b93015c1b2898a8b6b3c2480545838b0628aa2d7c4d10ae6257a2d4c3710909160e1bd86810a9e286a270c5a30cd641dc79a80c10879121e56c882c88bb11740d6894088bb160c486845d090e28240fc84e11392400c390872d0b5226246df8a0e8b530ed44b444e1941a13848178a068b071f6c506450f876a2baa27cc265114a402a270c1fd08ba13844e484871412167480184eb8e4e1e5c2f285b489c3121c504859d1416181c0fe85e50b6a25f43ce825f0f12423c44f8988890f283c8078a0488bb015c1b28988888b07e4134420b80ae26441b289488407082c101802e8887035c0ec4247848e227221bc1e510a1106e6bc8624882b09941448b072181102620485f9138d10267748415081232e44e34415882a180404a847b0b29105620a8d7b0b2910561d5868303be10264dd8905082a2674204865d127226e42cc83ab03f6271451c89871b0209941b18ad31599105674589b888130eac0fd8cd31372271c4e28987107216642ca85f904ca1a0c29189af08f613ac03d83f5051e127438784690f2a2b0a202c4cd169d048e208812287df07fc46543c99a4e10f21c1c4d309ea0fd41f78b0f107e2a6c50e85e901fe341c4b681fd0b761e9c39585ab06360d9e02b89b886b7146428a8ec286a312a424687b4869b146c5bc434b817e2ac2195c03900c246740678dca85ff007417f43298bce17a455442c59d2e13e213dc7390f01015e1628ce700ad028e24388b080af015c051827b2396006c0128c2116110b166df889900ad09ee02b80751f1a01cc00d8077004a0d8c13d8c211692083c5fb8c3510ce)) (q (ReplayFast.packedGroup 6 0x1bdc4d64003892620f43d04001834e0dfc0018dc902ca0004710800718d600e43df82d7000238841bf800718d60cac359874b00be37240d38e25016206540a28db11c4603e40c48555014d001e02f80011b92069c05880db19ea001c0ca81991b62355c07c89c30312011409381551685017e0008e2106fe38940c8805f01be036c70b8cf509261e84362875f1f4638b435083da80bf06440008e21034e000c6e4816506fe31ac01c87be800f000471081a7000637240b28e25018a036c67a8f810f41000602f8c6b01b633d406f8e17034e000c6e4816506fe389406280b101ea06440ca81451b62388c11b91cd095202141be83930002001c3868e1081eb017c635824707c603d2123ce251b92069c0018165227a1bcc7e5805f18d6036c67a80df1c2e031442d80830506123c1f28e2282cb06cc0d88e1f206e361207ac0db19ea069c3238653015e2ecc5da803d0076376c6ab80ef21d9017e02f80f515b2058a0a2c199097103d602f80f515b2059207ac1a7000602c407a814505f60c1418190371c3e3724712814b1996388c03884a9048e06448f18b2b100d091e0d98e25227a034437a8e17048e037467a4283834e02cc057827f050e0a0c6ed8e1103ce015483c8274846f069c32886470ca602cc5d9827f05061362001ce250006388411b8c6b233a1acc7cc851b079e361211bc0031c4213fc0d3837f1c4a031405880df01b6385c67a8dc900d6124c285851b1c4e361402d81b1046e333c6ab8e2d008a0aec36086c31f4e1d6437b8de90a4e2e6c6d884e50322270c5a642bb834e191c7128bb30f4226a40c8819504fe0a0c6d88e1107163912001c4ff1c4a000c05484a91c46146c6c28471078a0aec6e444d991fe384215dcc6b05761acc35c8f990dee1ea46f488d901c6138c6d842bb98d60dfc79382ba8007000c238c471034e02bc02483e320f2369c79d447198d611c428d8d8488e3372406281b117860f3e6e481b109fe0dfc06287a9000a4412001cdc91c3e000c63583c581be0f6a001c1b3000633d41bf80c5071b00cc882400386fe031406d80dd18d6385c6e481b3220a000c068c0590366456c06841a788e2069c15dc2bb19e9069e6e4847118d600cc0d3837f1c4a46b435a86b90d763f2c37b875f1bde36c41e78e21071a122c24783c4871b0dfc71280c50162217404184c11aae12a41c643cf88e231ac019837f235a1aec3af86b51f9638940d380b109261e841a8885d079d12e610e8d5688e3069c1bf8e25018a02c406d8cf51b9211c47108493097206440cc81951aae36c410e8a3b1c46155425487fd014d12e606d8cf51c4a11c471084931b920dfc06287a10d861b1437b875f098202a489e447181be069c1bf80b517662ed41f184611ece10f428a89970c56160a225cdb1078b345471142d799ea036c15dc0dd152d0ade8f08e22848f0dfc39a41a79c520f140d38e2307d6070c67a80db01ba385c15e82b71c5a38446ee808d05ae091a0e1ce291c4a12ac1bf82bb0d821b147ef875f0896385c06f81c2857738a41e281a71c460fac05782bb18d6037c70b8dc9057a0adc7168e111bba122c76988ab10ba376c6ab917103ca445a15dce2509560dfc06288d506fe3c9a0d3ce2509560dfc238876f0eda3f7c35f8fcb034e385c06e80df038633d20d3ce2517662ed415d82bd056e387c7168e11097233d424788ab1bb607942838e2100aa2d2c63584d9034e3722283c0a70f4215542ab819116de36c226cc0b5015e0f8c230802f087e3b2c2eb8a828973036c63582571c5511c61bf8e25018a13042478cf501ba480470b43c59c4a38a425583c519ea036c06e8e17089631ac6e48e2506fe031402c876f0ed63f7c094800300c1112e1bf92011c490f167128e2909560dfc06280b500d60f146c2805b037e1824368876b0eea13042458493091e38847118ed50aaa15d427f85011562389a1e2cdc900d6389471484ab06fe02cc1e284ff089604a402c800118d6037c70b84711c46021413f82870506376c5658e1088e3016463580650db5112e1bf8e25018a1acc3b584c10926123c7108e230db611848a78c6a878b38a40da806b1c4a12ac1bf80c508961824824876b0aaa1304245848f0789112e1bf805918d60194425884d0a26165a1bfce2506fe389c204c4551c550f3e6ab838d843a388a1bfc4471c4a02d40578bb3176a38ac22c844b18d6388406f80db00920f8c5588ad91c2e33d46e4843f09fe144c2838e29036a361402d83cf05760af415b8e1f1c5a38442eb8997071a3c4c1bf43cf9c4a12ac03580c50d5e4124245848f0aaa0f1676a8e2286ff0aec79d8e1e846f06647ab90f08447053c6c2421d832206546d880ed17f9070e7938c6a834f21746ab40d18de203440ec4173966e2cd4348416195e22bd440c41098c92308c08487fb0d061a142ff9181208217040fb820907ea103c0b089a303861d9c59d86c7076e160c22a86c915b2162452989e311c6330c4b041618d1205840339163016605cc15741618d063b4c0188e0b1e6e3f1c02b86a88213042403c822282a3148c66a40e1956a1f6c55081a711de339c4ba80e115561e94559815114c640341fd86e1144905465598ce701c22aac3d2892d02c227044ba82f5034e05446c38a25062629e411b8a8d043a27bc82188b9197a185c33b87c51c1d) (q (ReplayFast.packedGroup 6 0x3f2c076403f888e462c01f8e2681df146c36d40d381aa0742055cb3b0d9e409a030c001015647f405583e31c4a000c6ab8c6b006a034c030843d094e38ac22c91da81db21746e440619c4a31ac06980031aae00d4000844708be018471586b90d76085c37b875f01da131c25384ad018638b41688a9681db165c068c0031aae072c0e38d851b9236c40c98b9a815716647108e251b9202ac635807d1c46153436d40ab88c61b6c1118e211c4a388c24684a901ae000c6ab81b1104633d40b8819117363c6437d407da33a3fec1a84039897601f2004c0392359000e0048599000502167948c6a80a700045da84611c5603e44f8403f88ae3892004c00917662ed40558085007e388402984f307c604643de90e301de17f472191c50b46346a01fce25010a0554635803f095612a4714918b1c4502ae7128003000200244fc906f015614fc29584f312b102ae0018001001227e4837815518d602ac710816f007e12ac714854d231502ae0558001001227e4245804b07c6117c08c802901c603ac0768d851b62187409340ab8002002483780a997662ed415240858a9a000a01fc009015646747fd87b4801306440048cf5033e37246d881af010a388471280d703a61bd47ef919d007e31aa042c085000500260018009010a3882053c0c71e4e04c435c8e290dee28f2042c59915b2165202fce2518d6115c2898e26807f000c0aa8598801300240648dc8801300247138155032231ac4368e24801300246c2803f02ca36c42288f270d721bdc6f78dc8807f372403a80091b0a03ac01f819100022ecc5da805f0916020c36186f703a606d40d98e291c3e146c25d834d206e0d541e381151c26260c3f7917280bf372403a803f0322000405380830d7a1b0c3a586f703a602a40da81b31c52387c25d8c0d1b8e216471188292449002601f8191014e020c36186f717363722002cf27018e235a001c0031c42017c2308e251b92035c0968e29000638840a5805f088e31ac002800919ea3c9c09881630d76072c3af821d1c4612a4042400981ae0004039906f13f2122c24b8e2300e212a4260876f0eda3f7c35f91ad22be00246ed847513460a644148e1710b2034470f400598d638946e4812d1c52000c710814b00be111c0c8813119ea00140b1413181ae00cc79386b50d723f2c37b8083174a37bc245844a800b0644635812d1c52389402f8447033e36c40d7913d0dea1bcc7ef8f85235a00140ba85551d9d04b6712805f088e12ac0988191025a36140a38c6b01a6372488586f50df63f7c3af8f2722be130467a8ddb091622fc54b412d82620644712814b1c4e017c22381bf0a0205e463581451f3204b46e48005163105e60018e2108c2017a098c1311b91051622380d30956401a098c14b0006388402f813108c2058a098c1b51c4a035c25580031c42017c2238001028e31ac00384c109162a2c1c68cf4800f06d400387708007052c7138e2500be111c0a28e29095637240018d85028e31ac8ce8b1b0d7606443af80ab0f69000e0da80d7095614040bc85750aaa000c6d880e9145e1f3c37281910ebe02ac260400381da000c0558189098207143b786ad1c3e3e9c1dc8130800706440cf800319e905e606b875b0eea1dc437d84c1030e2e6a0a2cdc9028a36140e584bb11a505160bc81451c4905e671281790156017c06b84470df61d7c2644179836238940c8913d0de63f2c3d08cf5033e1b2c6d8414b9c4a017c0aa814b1b9231ac6c2845f02f238820c3c191015505e68ce86b90dee05160d8844281f3226c15381dc81570004245849313f233d202fc05f1b91029e2498e2480bf029c055853d02aa31ac02f8e211c4a05147108e25233a1aec3af80cf0db60ada055ca1d014e017c71081451c49029e02f8e211c4e061c6358451143a017c710800101562fd471282970b0a1554635919d0d661d2c0538e23096e30a42c640ab9c522fd4713805f1c421b6c71180ab18d611446b88555147e3892055c05f1c42051c6c28e250a02112422e405f80a602ac5d98bb50f7a0f8c210848b00be36c407c81190052038c07780eb1b0a049c2d18d1b150619ac2869168824f06dc1f18b41088210fc7b387c31c4613fc06084a71c5237a42ab86dd1f0a1afc0bc847706fa09f44144119835a478a07cc0ab00a61ef41f184210bfa2ecc5da8ea280bf02ac02987bd07c610842fe8bb3176a03b407c8e2700be0684093405f80ea2ba41f18e031d5247cc1a5805e81f3000405580530f7a0f8c21085fd00ea03b4574852301f204642c389d11d521b7a08cc0ab00a61ef41f184210bfa2ecc5da81a081f33ca40b140ab81f204640b180ab030f000414b411981f2389c712811908ae05960a38c6a823303e405581a70232051c0c38c6b02ca1b6a0d3c7f316863b3a0c3ce231c522b9c5088e192221059607c8e271c4a115c27284ff0a3638a429387591b921bd40da89ac815703e4340811901f205942338b43030e3b4c055849e830f275c76a8d0f1481059608c80f900021034545846119ea111c6358f270d721d3c71384e50a5103e62a3853101f10516226815518d503e62798e211c4a13940aa86db18d6388c2268039233a12341f08db70d6903d66788d46808b033402240c5892630ea042c48f0981017e4bf86df030d000616b80010385011641e8082800f) (ReplayFast.packedGroup 6 0x1c71280d7036a00d470b80391c5a2f0c0018d570016388400480128073017c67a800b1c42013c5d98bb505920b0c70f8e11177e126c6dd40358006355c0058e210012001c71280d7000a388c25781b500e2327c71684c50ede3e9c009d0f109fe3732005c00900be33d471280051c4601f401d4009800e389406b80051c4612bc0018d57088e0024710804107c2123403e84c118d61dbc231875113d2389a004c05f00a633d2003c0051c46001c2548e24800f001c7148061001238b401f8e1f036638a40028e2300e2000c6ab8001001631ac01a80cf235a011435c82c10dee00e2005c0091c5a00fc70f80071c52000c00080430016020c16080a51485002e0038e271c52001471180031aae016c0058d851c4a004c71084e9091a029a052c1cb02bd020e01f8e1f0366001471180711ed5011602c80448013001c714800900c301847124009807e387c16481b3000a388c03880031aae00246358059006a033c022cf89235900260048e21000e38a4001801388c20112004c03f1c3e0b240d980071c4e001471180710006355c274800918d6004c02d800b1b0a029467a8083014e123471240a7800a388c1f080031aae01041ff874d0ea61d2c36b8473020a15540c881931c3236c2052c4910ff1004e0028e2300e2001c713803f1c3e06cc164800918d6000c6ab8013010633d40648491233e408a041c4470ecd004e0038e27007e387c009804381ae3892009c0051c4601c40d982c9001231ac1f080031aae13a40208fbd20462af436a87511f8a1bc41ff848b092233d402189d72196064413f80d30f96385c0098bbf04723842004c05908a2033c7c48008807f001c71380031aae389401f8c6b006a477201fc0071c4a38a402f8cf500c2035c000807310b238b40e680051c4612ec01f80c3171a0ad41678e111c2e36a43b98cad0eba388430883e308c220ca030ce270006111c2248e21008b1fcc0af4007800e38a201fc00500021ffc0e68b8d105100ee3b38c6a807303445214007800a388c56c8e211c4a035c003844708c631ac8ce86bb0ebe4782003c50b00c2142c25d843d0042001a00acd9d0b09001e001800100ce306c0ad40058006355c6e48007000a33d2003cdc9007238a40da80a71c4a126401d8e2117662ed40528191000e00fc359919d18d63b347ca4007814e38946e480391c5212ac06b848b002a020c36d84c108c6001c63540399b9200540018d57231600e422384631b6231ac7f68555008902966e480d7014a074a01cc50b038e00e2053c015014e142c0538dc9002a000c6ab80831daa1b6c606855508c636c47f68c6a814f372471280d71c5206d40ec80a58076388400a86f50de23f7c01f919d18d6118c36d4083888e1b6a01fc0151f32142c0768e288077000c6ab803b010633d201dc3e5002a125c027803b007e151c213403f8002125c5ea8429014a00fc0278001092e026425b817f20e100fe24b87828077013c000849701322f541f28bb508422c946f140158006029c67a803b008600fc710849708c2005201fc0c5014e33d401d8043007e36c471380031aae000404c84971c4a388422484e90a52000c6ab80e70f0a1b4c07287ca807702a401d8e28815303340538cf50006355c71384971c4213a40208e250892122c01f8db101ce02a46ed80ef0f961b643aa8e2b0b621002077c0031aae03960c98dc88153029c67a80a90006355c0538cf5019a125c7108e25091600fc6d880e700020394062809681cb000c6ab8e2709d201042248043009a31ac6ed919d0d6a1d14369840103fa041a066c0031aae44d471084b7007e36c40538cf51c4e03340108043090231ac2aa84511fda3722066d1351c42029c67a8001013203160c88dc90006355c713803f1b62039c0d7878b1c4900fe01f91fb1c5100fe7128e27018a37240da80d703a61bec3af80cd1c4200fc3d740cd81ae06d40e986fb0ebe11243d740c5814e33d4712803b1c4e12ac0018d570322275c24584971c4213a422480c509821dbc3ac8528818b389406b8dc8814f000c6ab8083800a372202fc0031aae00160cc8004808b12ec1f590628077389c0018d5718d600d471284ab23b900561f28ed91da9001671280cd0006355c01d80051c4e0114710844909d21e8406286c1002a0b2a022c0051c4e38940018d570076017c711848f09521024022405f87c600147138e250006355c01d803f00be38a4255804523ba122c6358ed50092118476c405f807e001471280031b92029c635846101de057a002ce25000a017c06680031aae00ec231850b0a2638a46c280ed01ca1b747e586d30f42020c0828e210916139402487d480bf001471280cd0006355c01d84630db6388c24784a901063c6436240059c4a000c6ab803b18d621b471080f9000a123c711805f08be1b6a07cce2518d6116471540ed8006355c27f8513214e3612042cae90b85017e042844708ca31ac02f8e24810b0f9427f80031aae00fc8c585131c5236140df842b0dba3b247e586b91e4e31ac0248dc90a623b8c42e405f9b92000c6ab8199014d00fe223800100be00fc042405f9c52111c1f286db01da3b542aa8e2509fe000c6ab84ab00be2d946c2405f888e000c289805f161e012421040ed888e1b6c27f80010916125c67a80ed1b0a3ca402f40ed8006355c0df842b0dba))))) (q (q (q (ReplayFast.packedGroup 6 0x8840008f6507b503e61bd8f0f1dee1b9c4c0864713ce2c2c110893b06ca000407bcf651b060f6a077c113024a1f848a140e580f20eb2067c05701ca23ea01fc6e1007e17dc06780f701de03e432c917d01fa00ac01090c722921be41d0905d1e4903f601f85f7019e03dc07785670af23f6c84f903d00aa3a2c21040ef8bee3b0407740f98cb217dc636803e81ef13541f340ef819e42ac2ca40ed91e211ac472403f807e1652073cb390b8500fe01f80e720d200fc7a58d7681cf073456a40bb9e9618a201fd03120d2201c7a58723213e00fc37081c0807f41a47a581c70e46033c85c803f100e216401882d91d1617dc31681cb213e17dc32c8b0d11c232d40ad403f819e42e405d90e9007e006405780771956039a01fc5f7007e1892073c073003600940d6820f1116219c458881d0fd630f440740bb817602dc2c740e586ca2712067c595019e43a44099031218612fc21e40cfa1fa16542fb865901ca427c073917d0d22320c32586490c9a042439d84c3019d039e072909f01ce3a52074c71f1271039e3448659129903962ca8c350bee0394250847b096e3dcc7e040e58bee268c31640e3953227ca066c5a50b8d013638e82e080970f046c9401180960134008408d8cb232ca03cc079011a17e434180cd1fc60842063c1e504ed02362fc808d018e3f2423f8db32031035e1638b9481a7231c74440d1858e37ea063c5f9094201e404680c70e123caa067c5f90942404479540c783023344054c68d0c7e3b42046c08d018e02a2066c65d1b5d031e2b28fc88153023423e80771f9202a42bd8fc0815301e404685f908fe3f2413b801f08fa18b47ed80a9086a09ac70e40a983e607c400f868301522c4c2c680dd1fca18744d840a9873e3fc2046c5f910fe17e4250863d10ee15b403c83910bf23cac06e868d07b101e62fc83a3018e01e475082eb01520acc155808d148618a2054c0790bf20e8c3418691102a0e2406380a905321282054c2eb0c7e0e8c88985f9055e34bc0468b7680f3031c1d185f90d06159423e80790d220e8c31f82eb1fe233fc7688b8d011a02a203cc0c708fe11f42b28079074617e4014801d061634047f88ed1171a0bb404682b30d0620541c48f62818f3f2434183a30bf23e742b340a9874617e415782b3136209c488a40a780ae24e402b8ce71371000e1d582af22ae09c40014013802610b47544097839a2ea2041c4a5012e3dbc24e40698c9e16f427d405b94be36fc02d89170752020c0538a57015225440fe8a5d05d601a2062c7011bc102a602f8a5e814f016c48b8a5f014e25441048352814f266c1b2899b01061ba402d891714be0dec0008429045902964168c4500aa1f52041cfff14bd01a652c8a5f0bb60f641ee895107660d8c1b8899b0cce1ba417a87ba80c3185c73f405b94ba297c02d8dbf1335016e02d8a57202627fc2f4805f12a2463452d405b94be016c4a8805fa02606b202dca5f2026016c1878a5f1b7e17dc13f89ff0bce2964373903d213e121c02280551e4a2aec3418beb2036419421288f50b12294202dc30f14be09fc02d85ed0089016e52f8dbf13360d942fb86e90e02014e1bd8000808b36fc2fb86590cd61b9c2d1909f00863c948ea91f309c1010e77b845f207900ee13282f90a1d001e09e803b00ae001c35484350026010c0fa81350cea44041ae901f060a083c028815a808700ec02b80010662001c27f807500ee01a40398079042e345c6468e4b1cea370406382bf027a00fc6c68e7f036e03a47eb403f817602e421a8620807710d40098f5b1e5e02e40f181391e622f5c01d84b30b8100ee0098f5b1e62194457e40138026427c2fb84311fb5004e21a8177197a001c0098c431ea600e2009c1770026001c32c8d751d5e202c3668f65059a19d40998505154d00e601c803b19520924707403b84ae092c63240399cce321c1288df0802705dc00385ff08520ea48c085a31f5e32f430b880a800f05dc003853b21e9002634789dd14460f5a003c00708c24272003c435002636840048007008e2ba42308dea806b25b41b289b8802740c4004c461086a00240238325004a004c1d482091a6644fc83586511762474412d4013804a083c593869b04b5002632c8177008e001c57485c10d0e14ec216802f06b61642003c461000e10d40bb804700162aec3ed8325026a459c55d87db197a185c1928001001239fc14f823f1cb5002e01580230052380c4c98b0a80132aec07b87db1002343c52540078a7604dc21884351a7e137c00485210862038c015802300520c9421a804702ee13fc3858209227e3274032815301fa001c0618db321d60ad430b8cbd006a004c0058e3b047e398a009cd631a6235bc6a480131ad500d665e861704ce3a3c6cf8dd71d26004e06a807103622e4a005ca6709d238cc11f8e5e801305dc32185191bd61642003c0b7038e03f40174005875211e2000c0011b91000e1c882d48003017c67a800b1c420004001848b1516013c04d83b100122ed41f184790845000e02f8cf50012000c02c803a8007001c71280d7000a388c0da8071000604a482c400380be33d40058e21009e002403980070ae2000c0008bb3176a0ad40098d85006a38b415e80391c2d00d61f187c3097a41d433885d70186239c2898517124619540a1813f0cde41e40f3830c8027) (ReplayFast.packedGroup 6 0x1c600187e900da01c403586ef0f222b6c560881b111219748be4003915e043c40d815d027a01140bb88a1158e1ee43a18881108e22cc2fd82eb000602242ca870f0c5105de0bb8044821f057409e8045075601c4035865d0cfe045c4388865115e073c3b0849507fa165445081cd000a043c790880282bb0114457880d02ba339c40d41cf80da01c477c879515822b1c44488b3114217dc8be415d808a06dc035806f102d04f602281bb05be04f440688af02ba06de4508177807e22ca0aec06b00de07ec5638b07051504f656a88b2808b01140368071112e21f438a887509a2017c029829b0abe3e443c980f90e862202022c897008a017c14d8f90808b417c09e889315be01b4038806b00de014c07c88910fc6220439f87410f461bbc2fa8ac715b6223c446805b0e0e3e946df8044827b224c1d5865722fa0a6c3418c59075646fc0be836d06ee368a09cc4cf137904de88c8749065d02e61e185de815b0f8c81f404fa05a0aca01cc8110752008c01c804f015a07ac2bf857d157d02b601c852d20be2b54553404f836e0f5a01cc4030822134c2098f0b0a5a20fc011880108c200e40278593039a07240b1815d15ce447c671832317ce19b40bb8aa6809f00e4230841109a6104c201804f0046196c05680b91d8619b47458c668173134c209852d200200bc09b815c815b009405c83cb164e085201cc461086a008c01c802501720ebc11883d1113500e6011883f1e1610c401c80ad086a3dfc269841312ee10c421a883f09a6104c1d4840320f2073c2308801009e196c0148271073630fc66491f1197a202a056cf3b16b62a2c5c682a8807310c421a8f7f08c2134c01181cd0392338c33687db197a00e2027c52d107e008c1d484d30d0e1a0c2cd84f710223644201907100623cf47858e15015a27e428182b32276013a056c68320e204e40f1804f88c23212011c02303a6013c1d4853115f640ec25d80ad216610e40ea84390cea134c32d8ec319e23d8c1f48c9c815b2bec25d85310046074c027867509a6196c21a842d03aa249a011c1d317be42dc0118435015a1f6c8b540ada16e134c01184350cb619d402781d3015a0dbc5704023804614c409e81d30fa6451484283e3200200bc024815c804714c409e84d3107e180485b84f70832008a056c02500e616b4056865480470ea4158804f09a613cc8f683e309763d9c01181d58d0607c480d402389a6196c0118b8283a7013c0e988791a0604f42988d7283a714c46818649178a0424341805709a613d48388031216605041a2843b03e247b20a0c6a91ed2019a027d0b720d2013c1828307049a0f8c017404f860a0c0c1d48edf00aa013c0a082e50a5e2a9a0a0c4d31b21042e6648aa681e317e455340238056007401180290cea042c80081dd02823b7417f81d303aa055c0f380f083ab137c183802900ae2e5c0ec41d3803a008c01481d302122aea0a0c10b09be0504183801d005219d46a1853b086207540f48eb91ec6277c2de886f03e316647ac41e9805210d41838f8b214107561b781d483bb0dbc0ee41e789be0c1c17f84d719762dfa0eec1f703a90766046900483ab0c1c015801d0052008c8009005086a18720e9c65903d216f46cc41d183c6359a0e5c8c7072d00e64058f650071070e6519014837f16cc3178cd6837307f41fe83170e4e1ca43cb822680973fdc02541b7a0f61cc20dac3a9237d06ce1d58ef0834f14947d441a19b063d941ea419f8e423be45b0419790b20f62041c407116e105c2fe811d1686020a0c4c36f1b9d061e01f8ab682ff07541198249047a352a0adc22102b505e6139918482ef2b545b88f3b013105d66dc8a9c82e3015c4d2416f85ea0d7a0b2c0250036083a0afc59d0b5607f4275415b8f5600020a5c1fd063616dc1128728828f40f422f8044826318f409840e581ca3d3a069d1d101a50516187820a8287196c766400b86ea002a09fc36f18e104e63418aa2826b0f4c1ca413382a63002098c64b22b103f610687e0815f02bc88e40a58d06005c84d40458bee011481e80fd08160292096c583007e1722094c03f1439049e50f8a150a9e4662092ca6b1371014e4b587db0085011684f90c309c1010e4b5804300ae24d41b1896d11f2209c4b387152026174c4b285f709e1010e0298967008636f44b6404380a6259c4b686e70086152402d4043808a03e41b5893511f6014c4b388f904ca25b40928957099a19a402189650b3e1e6c39e9174808719ac84f85f700863c9407e412580a6259c43d896c808b014c4b3812512ca25b43428044824b25b402989670dce23e40fd85510e2a15244a1895700b617a43bc40cb87f217a467983351c09014e2e5896d019625942fb8dbf126a1c041108052819725b40658dbf1269032e47d88f90bca303c5a9908e808307fc2cf82f704ca400c56681a90e4e1c8402082630f463f4c43082890bde17cc3f880cb032e124416484b103723f0a08cc2f703fe400c39387210f463f4c612869715a1045602b8365138d03e64f580f920bd044e1fc85e903fa39a42d541078c0a152a07ec4e1188903e638a89db0a92016c2668551035a24ec2918dbf130203e41b280ff1f9903e61bd80f901fa15440d6893b104e279c6df89811b0604161b28221000103f61bd88271b7e03e42a881ad127626041b2837b13ce)) (q (ReplayFast.packedGroup 6 0x3b434280a91426050c50184cf1452167c351879d0b0230b2087c129024e24444c886630152284c0d6894905ea07fc514859f021e27f437185af08ba05145018313143905162cf84cf0fad043e0948127122228a42cf81ad129207fc4c882f50cc603b40548a13208628e450188d1099e040415640ed821e03b40c4891081db272c0d6894901da04a40f88126821f04a414640a983d21f6c488814503da049c0ff81f3143a060403c8151096a107c0fa810f015107d649e8cd482a301e432d8151136907ce3ed891103da049c18780ed03e507b60a286832245051609488d1028a015c3ed8911024e07b40f9c9cb03e3046451441ed97a605163ed8911024e07fc4c8828d05ea198c03c89fd073e05147f587270e42098c3968b5705be0f641d9833b047e158451441e9835a2522068c21101a1079e029900301f1051e6df87150fb6404c0d685f703ce051c22040a58d520f440524147828e1b9a0f3c0211e4a431c86186f883bb393c72a8e5300fa31fa0edca6f1e0203820ecc053154a24a413480f8819b102c06641098b4e411a020c1090009000e001804083ab000c64f41d38006333a0dcca49122a09944ea418d8b2a21644b9417789ba168c109412d87fa07f4095c0a7037218c431985b91df6335a091c1f9178d03b602b8949025a0a32053c18d014e0d8c8098b5903a5029e05380c5014e0452062cd130359029e06281ad2026029a071d0631b12120a053c05703b245bc09180c519ce02441d3836303b60bac17382ef03ba0f5c8a68fd12256239c09585f9014e38bc46683f10ad1029e0628123014e02440ed82ef05d60d8c67383a700ae0b9c0ee81d907ae45347e8916f11ce04ac2fc809d22560ecc33f81ad0ad62a6c0719099086a075407040e382ee029c1b188310e66079c0718efd01d9079e6cb83371c6904ae1d381ad0cba1a44641864b0c9a1a0c0958d431832426473990631839077679a822903da2db20edcc8901890766062836316c61b7c8b08363018a05d465384bb018a0e9c3428123014e0d8c0ba865d0c461b7c4d581db01220f046ae80570672339c46180e1153607562e9892882eb0e9c0ea83d48197361c4b640c5814e06340918363018a209c4b887db04220b1c47e81d9041605d447d85e9185a1e747e9826f127e01e40ae8dd91d16331c03780ca83b31b841b180c5104e073a062c0a7031a048c02b836303b21f7c4b880e10fb617941108211058e03146f0868f0341076602b836303b2360c8988f651e0a0f5a0ecc0a7031a048c1b187db0422076410582c701c23fcc7fa41d996b2014a091c123035a063401f8052824700fc0c6901312da0d8c3ed85f700ae0e9c0058a4f01fa3a6a053c18d014e404c0d6812283ab1b7c39b87f68247048c0c680571266404c49c412383aa3c0439c8057024624e20eac18d088e074e0d68052831b048c187818d202605d20c6d05f06ca015c38a901320c2153c02d818d120226dc0fc836500ae262c4d0868320be148c1b188271366074c4ca807918b229c429c88c483a7179c33083f71dc23bd43bd86950eae1e6412085d4831b417c2a7836500ae1f6c4db4123861e04541b28057024621ac482412380ae0c3c01a836500ae271c0fc830f007e26ec0c6899d0dc2082c2f4877920d2048a0c6c67f00ae3a2c01a417582ea417c02b80350b3205d60c681d90fb605d410582c703aa25c42f481cf0a8614dc0e9895483ab06340ec87db02ea0b1c105805706ca26ec2f481d502ea073e02b803482eb05dc02b83630e2a153c41390dd02ea17641b281ce83b30d8c08a87150a9e209c86e8a7302eb015c1b180f702e907562a18537133a074e3bc8122831b015c0c6853d0a6e00d20c6c1d3031a015c1b3803f138d074e0c68057006a063401f9164831b05dc02b83630a9e209c86e818d02ea337c2ec8105039f15cc4d04175839e090c11a81751c19073e71e824f04b209546ef8c6f0d9e386a0c6c3630cf6190c41380571eb644840d0417782ee0d940c681710393417c2a7805280170074005418d831a16640e4418d835a404c0c641c9835a404c54341b78276368a0c6c54d150d05de02b89af00ae0d8c5ac89a682eb0d8c3018e3d0d9e08ea0a7c3a50fa101863ed83a90cf6209c321806107ba0ba40a79013038246041948582829f0ea41ee88271b7e3d9403087db16b200041228617191e17340ba40618cf6191c3368dbf20be209c1d4806116f2053c1ee83d71eca07246d18f4511350186809905f04fe36346e881b100c21d9c0aa8d17176e3b9c6b24061904e404c33d866d0fb6018413d880482e3015c4d7836512c5058602b898706ca24fa0aec057129e0d944cc4115822a25ea091c71902e1028e103812302ba2fb459384a3101e1fac4458867014621020aec11f08220574102820d0a8e0b120aecc8105b504f68ab8d3718f9043e21b8b9c81cb17947bb407185d61a740b08d768023004404f406f929e230403f88fc80db19043248ec70bc232f4366406b9f0e0392022c1f904d9000e0228f01008a06dc03588af158e1ee43db874300da20341d4800300e2211c4388685028501b656387b90e2e2cf2035c045036e22bc56387b90e2e2cf440685fb1165000e1d4800300da01ac037837d11020e141c3881b07660be432e882f22fa0da448480fb031a0f544d1829319b1) (q (ReplayFast.packedGroup 6 0xb451b85f9130a27947bc8414805b01fc85883fd1b0e2952012c02500be2a4a012c147004300fc543401b8bee2e24735840f1ee21292006c01b0a461664010800d0d1618a48d1401b804200343458629004a195c617865922d600840068be9185e006c31d86370bc20c941258ba2804300d4016801b00421a2c346815302b205340b98c2f16a2476461840358036008434580490cb219741088153001a0c9401a86570cb618b4533897b097a1184023880116ba043c0808b21047e2ca2023c02d001a1a2c32c865d0092006c108868d008e277c027849d00aa275a016c01b00421a2c34680490cb21974108804713be0034027814d01b633c419280350c6e18fc42c836100590156024801b008e00844ef81e50d161a3432c865d0422054c0d2800d009e036c7b18cf10c7e18f42b390db01860b7414040498042006c0ac8049006a006c32c86570cb6197402a805908c22e9c60984e910ae255202ccc2f00ab012401a801b08c2015408184ff00ca43e402c4065801a1a2c31686570cb613a45334059801a2ee411f8be080ab0034345862d0cb2195c5d18c110b622aba024c02100360034346868b02a62c74594824b02e500d600d800d0d1a1a2c02480350ece0aca024d1a7003500d600d8767003600840a9815900861a3432b865b035600d4024805516e62be45d181990b9e040a02ac6590cae19741634049801a2c745948287001d00d6021801b0cb2195c32d865d1256246433983fb165a01243de402d80360194006868d2356065a012c02102b2006a010c00d2365006e00d800d1ba9006e00d8025005a095c0104025801a006c5d7802517dd00b6564802515c9008611e8bc08037003432c8657004245ac5ec8ae517de01f400686590d1a1a2c32e81e30035008601a802d0cb219742ee8ae5184e30dc02c80a704922fec5d38fd500aa07447e3802118262c446048b51092606f40e9407d84922e9a01ac02d001a2fba016c00d0cb21a2c32e803517ca01f402a81d117c212940168b0080fb003401a8acf04a22e4202ac05523d500d612b8add0cb21a2c32e824b158a47ac0e88055094a2ae456b802d892602a2012c00d048a08fc5674021801a1964346868b0cba078c1a3913b00373654108400d801a009400d80430cb2195c16982eb165d003600d802d001a0a8401a801b005a18ec31b807d20ee2b940108eb280fb003400d802d1779003601a801b005a196432b800d10862b9406f806700421102006c0350036196431d86370cae19742f0800d15ca0b4c1758211058e2b12006c0df00ce00840064035805a006c36d868b006a035c7214035806a00b400d86db004a196432b865b083e01f416982eb122501f660f8c2700fa304a01ac02d00361b6c32c86570cb6122c20f803505d60b4c60f8c27091a304a01ac65b0036195c32c848b083e1974108803500f60b1c8f740258cb2197413f82110049035e8eb849c804b009413f80358036010c01a8c2716221d9c57291d701c900d600d80430cb2195c32e82c715f22e843b3817a804b09fc01280ed003600b432c863b0c6e195c4218bd10dfe2eea012c01b005a1a2c03d86590cb60094721841e804b009403d868b094a006c32c86570cb612d2012cb9d050a2f3a00dc0350d1a18fc6f38073003601dc0128b3f06660dbc00d8077004a01cc59f868d0c7e379c199805701ad049e2f280e0806b049c370803502a2197432c865705d60b1c108865b0d16014c02d8a9b154a04048068b1d07ea157482884a482a3195c47540358cba196432b82eb058e1b8416f811102a2044434680d707ae00d451a80571fa100d606b86570cba0d0401a41518cae19741b181d8824f1b848d1410f8cae23ca054c657149500b605380a906de00b432c865717f6035c175812681af196432b865d0422035a054c6590cba043c10880a90cae189c01686590cae049e21a82d2821f22ec0548657021e43ac2c98aa6821f10ec01640a98cb2197417582110cae035c01684350cb2197417582110cae0b1c0768ba10086116422a8ac502b22e8a016c02d0cb2195c8b5802d015103b632c86570cba18e2054c6570c2e32f461b402d85d6196432b865d042200b44218626805b196432e82eb042202a401686570dc20b1c0928b8a81cb113460940a9975a00b607280a9059a08ac016853b0d16106a072c2cd1e72037c00f802500ce08bc78d8431017102a61668c73045d010e0548f0101523ffc50b80a90086051c2c14043835a02a482f80ed01ca153c02140e5824e03b405388f701ca057c3d3872b200602a482f854f01f216a44c540ed8b0603b417581511f66043a0a8c0a9106e417a087c12705d60ea407680a90bca1e7c053905f021e014c4c583f30b5203e20a7c685029d03b63478687015203b40da410f8a9e02a2076c151021e03b4054898f02be3ffc5104151821e06b447d4145814e3bcc3908fd304dd043e0a2868f0d0e02a40a881e103d2043c8df858283d317e42c1410f921e03b44c681ad128a07e417a80a70152417c3478687021e02a409381a910be150450b41e18d1e1a1c05485e5036b043c09341519ffe02a20a2c1ad0152160c0a381270d0e06d447b821106f604a60538dfa821f41fc2c140ed9b7e02a62c180ed021e0ef44bc80ed021e02a40f0410f83d204a409381fd13220bd408785fb0cc6) (ReplayFast.packedGroup 6 0x61c552408b954a061c55b808b11e2009c47d892f154a0e7c34280e5149201fc04980431b0e2994634812c8127044c1fc85e9138a3efc85f408b804e2a9449e808a811f28e4839802681131354010402b805603f473940819b120082031c4111bd601440778062807b159c010403387ee010a00bcf011d161b8400b8025096a005c3708e8b004a107c0d68f0104fe0eac0c8808905a6374c60a80a1012a1bcc7e5808f216a34740648081007a00cc7028133192d023e60a876701260a8c64b8e050492397200bc6e10bfe00146278047027a023c05780170b3214dc6cd40af80ae0dbc0a0408981da063c3b386aa80e31494021404d9a762b42013c0a7153605ec54d80bd004e27b404489bb076a01c41d5804d015e008417b84cf021e3bfc0b381a50aa602ea087ca9b017a02bc2b881eb0cf902f6038802713da23b405e8a610202043c010816d099e029c0b986991235043e54d810f168e29da087c0a711da01c405e8a6102022a6c01389ed21ce01e6394877d0dc2069c0214071843e25c2017c331014e056c0704027804e01c41cf8685114604fc4dd807905fa17140058b6306ea2db4376811b014e0ce40f28001005e0884087407980e20e7c4518971153606640f58aaf032e114c1ec4071833201e44768071022101e605e807912e2009c33e839f0d0a29840808aaf17a6029c07289bb033e34e205ece8b153501e6013819905fa171448e402795363a2c0cc8aaf014e01e453080af11da2d1c3708a77008606b425a80270a4a2da44b840af953602f4341807113da02bc55740bd809a2a6a05dc0ff0b6901c62e28971009a022449589bb21221ca43be8177155d01360cc89ed011226ec038897105ea029c012827f0756064455781430bf62b541758119076631844e98663069e2f8c5c0872f01aa0cf419d81b1057201340eb40898112015c1d5892b0176011c0818c8313da2ab42a980bd06d225c40138211088a2e3c16f8f51037502f632680570dfa2f2a057c3ab01ca02ba05dc68707562abc07280af17a627b2044c189155d01c60388119155d01c603881ad0ae214cc33e4025822e0092038caaf028617ec56a82eb1efa01c4047808913a6318460e86b7039a02ec8338066815f02bc556892b04ca0df405e80b1017e05f413c82d913a623340e281c71c9a1a6472840af86fa0eac0d082ef1e9a02ba0d0c37d114620d42ca85791dde300c387862a821f043c070419981ae2aba0cbc3bd137624ac54d90910e521df40bb417b9d1629820bbc685073e03945228e8b0dc229840218ee120d229da0bac37502e905ce0808afe82330ea42fd811882e3180404a4161938a0ed44f9415183fe0c6a006c00d02ed053600683c8828700344a640f5801a03d208cc00d22f9043e006894a8207003475140f1801a3352076c00d0c310396006883881bf003487640db801a2a0a06bc00d20b902a600688e0812b00347664093801a0a92041c00d1d8501960068690807700ec2a2905e8077361c0788349023e361c029803b168a10341a48083093a11a4032811f0a8e13d426580ff0042182c04985590f1a1c9418d8cb102c1024e6c38b45107e426201dd02b0a8e00ea041c40d0a8e13d4325814280cb361c0788047801a21fa01dc4fd010500de3828037227608a410780b30752396201ad1d10665009600683a90c0200b45ae8ea7012a35b4049901d042a437a010c0a7004200ec01a89a6804300841bd803b004200941d58035104e06840008221150100ee7808020806b36fc010c06502e200d40108a8900ca07f44b1403580ca258c01d8a3700422a2401a83f91526011c4f282f703522a42023c00d0d0a011c30c8024806b00d45434047950e247c05489e500ca258c0108a89008e01940b840a995260034012802103ea2a2203ec3f900a9019603285c500490196032820100490196012876900422a2401d8a3700ca29541fe81f713ca26bc33182f9150e01f43ce81ad1522167c3519067204101f60108a8917562a42032ce8b150d00860108a9280772a4c032807d13ca02a44d78a93004a2a442cf8071123e041c01d4071801a01c2054c00d152617e401283ab0d2202a448f809505d63df488d40a9801a009454983ab152217e4348805700fa279444382650006258c1c083691795000e2cf81ff000609a47da84f880fb00340128cd320e62a22024c3fb008500960128048805b00344a94025804a01f4029807d20c2404c021802d20be148c2d4805711be016c54280f9028e0f7c53f407d9b5600b2024c04915260624016406580422a22024ca93123e00944b1802d00ae2f4c4f28a87007e2a24023c119152100d63708042805b00b45498047006a00b40248a89150e00b44728a55020226bc17a806500fa247c0ff83190e4e1e5c6168a9080fb00b44728101135e00941d485fb05d605c489787270e521e5c3be81bf146e25cc6528a9080cb1b8402cc5e90085013e1fe910d19ad01260238035005a2a243ed802d135e009448f81ff009205c47f587270f2e013c02acd870085013e2f48c33152101260168a86808f00b4549802d004100d60128963005b417c2a790610e2a404c021802500a6237c4d3805b14d20bd408081a70efe1cac0538314804b06b48098a87004a0b7c1ce4025804a1f6c549402591ca009454481ad123e07ec5498a910b3e)))) (q (q (ReplayFast.packedGroup 6 0x3c347db8fb10a6201b404680e1033203446208d250322348a035cb3b00723ad485b80350b7e011c05385bd0156008c20580a50106106a01ac0a300d600e429887db09a617dc066909f21aa191c0118047006a400476580c10e0209e475e406b9e16047458280eb1992015403585a715d201d4039406b810a42dc205813b023a047c29880eb1992134c03b807503de147461f806b0b2101de6648055010a047458280eb09a601cc28f889480e742dc2058cc909a6385438d807710ce1fac0c1846d00e6203c2ff83a90a0501ce10b807300fe3482042c11d0109028e6648c62810b008c051868f067e03ac04240a38292008c0db40838046134c33887dd01b6020c190830c805300a41848edb03ca40a48a94039807202dc06580a3162a440c0849142819710d406540fd83f624a2065c67f014e332407080230072009c16380cb01fa057c4dc40fd9992362c00183f51fce015205bc10b0a5a1662056c0a70635008e85b8531004641a457d84bb1e1604fc862836f1d6a104420e840b215602b405b80fc8047341c1b98022815b015c0a082528047008c1f690b70a6202b42cc83828047009c1f680ff0046015c40883f5086a03846c3896d034224a20a6d19300a904861fe8026823311b40dc40f1802e0442074cb271039005e00b8c66812b04f404a40dd8dc203840cc80970bfe32f430b8c390129025e06e916b012e05c465e8617187103765258027012e038406e867f014e000c6578cdc81bb009c8b58097014e000c06e8cdd197a185c1ba8e7e81bb04b45334097997a029c04b916b004e038406e859d1262271c3f28c0e81bb24841b48e7f0f920eea04bc003004e03842ce916b014e24c404b897a80e3000c53e8071099a27d427687771fa609bc02a40d1810e23ca05ec31b0e52021c685409b8fb6271a04bc1ff1a8a0542043c93100fe292a001c6e1000500265f8805480073a2c7808009010e04040018a66810f06b4780800312f500260048f01000623ca021c16103d5000e780803f004e01642cc85370a4606b401f8f010fb608440048e8b0ce60b1c0138003014e010c072841f096a37d4043836f01d1010e05381ad1e021f6c01f8211058e03441cf85370a4600240d68f011d161f6c339803f004e05641b783cd01d2021c02480bd1bfa010c62e4087838616ec4aa8d6912b5000e001808700121fec32080ff0ec6242c47940038dc206b401f808700121fec3208e8b01fe1d8c3ed80271216000c33940878c82021c01f86e1035a1d9c3b187db04220b1c307400380aa1a1c34288cf0fce23040538002810f1b843b380090ff611bc320860d03261d8c47940098b2a03fc85a800901ba06ec05a80b30b320eac0d2853718f2025a004c0ff010e16641d581a5216a3a2c04d8f010a9a059c00b83ab0ece03c400483d10a6e31e400b8bf7035a15c408c817b024225ec49889c70ab645543c6411980aa06b4463897b126204644fa40f19ffa42f413086790d6e17ac02a409b8b32241c0ac8f01010e0eac07f81a5216a166400b83ab07b20bc40e38d751d3e0b441668295120e1b8429b837512f2026c0c6817501e2190c33b80551e463ccc79290a305a60b1c35281dc81e3005c6ba814c8137071c0c6815a810f0eac07f90b50b2a01941ee81bb17ee166404d808710b23c0a04dc3ab01fe42d400b81a50b2a01940dd818701ca026c05a81ab0a46071c01f80f102b6009c29a818c83570eac07f90b5002e06942ca806507ba06ec0c380e501360dbc79d4187838e00fc3438f211ffa42f442784890ffe18a2032c3ab034a071c5fb8eef097e2f741d581a50b32148c0e38bf71dde05ec177803f002e42d4072809b003a061c078854f004d00261ee806501ba0a8c00441a7804e07f466e82c68343054466683ee80fb253c01f802700fa2a3a021c44d0085067e22880428333179c0214197889e010a0c8c4570085063e22d8042831b15542c741898aaa3ab20c3c5551e3d00862b48020830b15ac01041838ada00820c0c56f004105f60c1802082f715e401041778af600820bac565004105ce2b1802082c315dc010415d830a00820adc1810041050e26d8020827b1a0c010412380ae079a07ac39f0395036606c80f48237029c1f94119814e048a035c7db00d5045e053825c8227029c83e410f814e3bca051c311014503f62c68bf90b1503d625681d481df3d8c07a40ed835a1ac2067c94f02ba34e2064c1ad19ca05d421988c6817b26741da89d881770fe402140af97aa06aa03dc1ff1fce05441fa87271362098c03d8d2d052102867bd90a90b721dfc3188f8e8127184c312408b8ae23a0484c405580aa1f6c55b4055954a3a2c04589f3125e028447d8093004e07fc02a8aa50176008405790030e521df43938797116229946348ab7009e29247b9899f1f8102ee05088fb125e024c01381ff011627cc05790030e423be402a8aa511e205b47c986990ab63a2c28840af8142033a02acaa5015e2adc1d580a111f624bc049802703fe022c4f988b1014e400c7c987271402059c3cb82df034a03fc05d8055149102ee0dd8f17031902be55b83ab014223ec4978093004e07fc04589f30766058402b90030e4e1e5c1318211154a06ec16f829100f642d407f8055120e054c524860f01c90156096837900aa2992045c08b014306b43708aa48127) (ReplayFast.packedGroup 6 0xe9c004861b014e000409283a70012186c0d68433014e000400587db194e2c0c02a80110027099407c4011814e3924725824508c631da005c1ad0fb60024527802b074e001c53681f7137224a4005802f1d5210cc01383d70766329c4f582f900aa0134568859f14be1cf4273879a801307dc1d381ad0fb6015c07d8749113200ac49487691dda28644758027226e2fcc7a08ce500020ef489580b900ba27ac219805501c209942f28e4719fa36d44be831d00fe05a406c40078fb600340d6800b0012004c003916e801306b43ed800d026e0ccc004842d0f8d00263ed800d026e0ccc0d6853b00160e9c73980090ca61934323831f01be119a004c1ad074e02445858a1901fe14ec00480bf02760f5c0b181c5039a11840088081028620040c040118fb639cc0fb802700aa038c24f8a5f02722902004c3a70fb604dc0068da2800b2a9c0028a670006339c4bd8009008217f4498804713ea00841d581df0b2a3ba475280551906193409e8265022a00446c785b514fa0fd41d9857d0e7600c479280f2804317f402389f5008224c4673897b0006299c479802100ae1b8401680250eee24f4783402d938e24c4533804300e100862fe804713ea0104498800320161c847e9801114fa00940a1816100aa2ccc01040259fa605b40a64011800601e48054009800a339c4bd8a67004e002400888f3004a27d4016878f00aa40343708048804b29f4013897b022a1334001900b0e521df4370804909dd0046013897b000600941d5808f014e24c43c789f500aa09941348c510b6900260138ce712f6000c533801113ea165405381611b1e419c0244005954e339c0028aa70006299c4bd800901ba17fc08a8095099e311441681f707ea3422004c0090c6218bc498897b154e000c5338a4b02261ca43be84ef0dc200ca004c93112f607e44bd8aa70006002417b82f513ea271c84b80571f1a23cc0b380bc8013292c533897b154e000c18c87211df2011453e800d008627d42678b550d260022022c4cd0cc21a8a002caa70006299c5258027064e0014062897b0f1e04aa002caa7012e009c0018a4b14ce04b44bd81ad008a335c3bd87770f463be400280550b3e11b47d68bf0800b009c0018097035a011466b8777116a10d453e866100aa26f42cf81f70d46446400289c705f227d2022c4cd086a29f201cc107082900d6022810e80532e1c0c140178fb603745534005800a05f405880bf01ea194c63381770041001600282e3077e364a002c3a318ce00d47a68c67181600a401a80550d0a00140b887db1b2600e400b8183007a0e446a08e8b0dc20b4c25a841f1afd005e00b846900960e6c0ae88690b29012e1d18685000a46c402a80270006337412f8ac30f66026c3928d3880731a140b8880118ce00a401a8d930fb600e44e78f1c8073050c04a8d930fb61a14002809702e20e8c01c80c30b2a05cc768829d242e04c201cc64f0c8a005c05a817b030a0e441548099003e473a01ad0eb02f61652014c68502e2194c01490eb02f6200401e40298ca61a140b880171b260e3c00e83eb030500760c190ab0041004600680550d0a0014013800302e2035c01181eb0ae2058419390a90eee0044525400d8c6a0032008cef917e10036008800d0bf2011a006c011003a00fc013813f001a0c3c011839f0006010c01a89991462033c17a84cf0cc61c8401486a2806b000c01f8027004600d40968918806b000c013802303fe00d417a899d07fa028201ac02703fe000c01184ff006a0c6446d899d170a1c9c39087290cc6098c39686ef1f2e2d5c0ce819b05be06bc06a839902d646c43e6833c806b0ff418c8f7b0e521df4027401d803a008c342800d00220e7c1878a5f102a009c1639039015a1c9c39487970efa013c520401d8d0a00441cf80e480370bd418788eb00b6073c33184cf1a722f6c49287270e421c0c351801d0036009c014c59f00a900761fa80491252065c0cf802703f2045c81e8124802304fc4e38aa70cc6008c5338043099e0e7c00682f511e62e7c187868500aa045469c89250e421a8c2d0859f01c2009c0ef8a4b086a00ca006c03505fa03a401c800d002217e444280931c82302c39b80d280230044064400d807200d41d082fd01d21a1455380430096302c3d68029001a00748a94039806a0e843428039154e23cc04b80a70006077c0438011001e32f430b8c0b0646346201cc035004600e4673802700aa03845e9865f07421a1452f892911d603f42f28c0f0f3a1e9c3c4871701ca290403f83fd1f720a3c2f581250ba100e61d090ac806b1a1401188fd118225541cf897b12da000c0728043129e01f4854877b0eca01447cf4023999200d4013803900b2332403687db154e01b41d48023006a00e466484d31a1a06b43ed80970ce204cc62480ee80db00d4011867f0421008e0518cc90cfe00d40138e8b00da332433f80350fb63a2c29880270072008c094836300a601cc2fc8b0f02a6183c054862c80e733245204053937202ec02981c3125101b64b68aa703fe01ae3ed892880a311b402a40358a622c3c01a8cc9021a42dc205806b00a222d4101405189a6332401c803500a23c2c75a90b700d616fc08f80231f623c3403681c1084a02cc05a808d0c3e038465e819901a234a2036c035216e16fc08f84d3199200e47858eb500d6)) (q (ReplayFast.packedGroup 5 0x7e000909d00d237aa00dc18920961a9c74681191cad004e07080010bee18540cc401198c60002007c089007900360068097154d0036013812700061f6c0708027058e015432f86070a11001e00085470076015c3ed836f1b0e062c0048cec800b097c44f8122800719fc000c00f00060004003836f000a1f6c494805501e2002e4dc814501f100060018007000200143ed800d01fe0dbc65a800f1252297c0059185148200240fc812d004e425484f822d024a33a2007c001000625b2006c0010006357c006800f0017001400385f9002204f40054011800a0004001896d0fb6006c4dc400f86de001a006c00d0022000400287db0006001c1b1896d0012004c007839f219633847d883d907660ef453689b902de086c0bf400d8002000c6af80050fb60034009c003000a1f6c4948a5f14820024007833519c2027c04e8fb1003e02cc13a8d5b189a0482008c0030002357a004c92911d601fc5204003800a00fc00087db000e0844163800300120eac00880e50b32055c58f40118012001401f80010fb608441638003002242d48658c471aa6000c12b8d4d00ca1652008c937000d00263708005007e00043ed800704220b1c00180090bf224dc58f800b81ca02a48994009800a00fc00087db000e0844163802700060d8c25a841f1aa246140a9815719de317c700873300de063c0a54007800200143ed80070422002481780048013001c00080050fb6002465a803f14be46a4053892900aa2c0c0098d588013001c0fb8001000a1f6c1d58211007e42bc1ee82df014e0762003c001000e25b400380050fb600240fc89288013029c0028b970012002c1d580e48017001400485f9000e029c00087db14be23ac8d48d4f04e633b40238dc5032a36b44538e45038a37e434c8df28013001c0538001000a1f6c004892914be290447591a900fe3282004c0a7172e00148918005000e290452f83ab014e1f6c013812d07fa03fc1ee8df505de02ba003d06900aa001c0008005007e069c05380031a9e2e5c004895b099a1f6c47e8027137a253c2fc8047127e1a7c01c8de505be08641ed40098002001401f81a70fb6009c00180a7025a01547f3800907ea244c2fc810306b100260008005007e069c053800306361c84013812d00f6167c519804505ee0bd44ea84851331001e0008005007e069c05380031a9e1f6c013895512320544393826300aa01ec7f38a311bee001c24987f50659001e3ed81790e6633b2000c00506ea339c00081ad0fb644645278c190602009c179800714da002421787c680130e9c070802f0bca26744d2890503f61012000c00506ea339c5f987db1252) (q (ReplayFast.packedGroup 4 0x2600080030391001e8098000800b4184000400380be00060008e8b154e00340018001000a251c01d904300aa009c02c896d023603e2002c0010fb6000c0118011058e084400280550116290440080070d4e022425d8014800f370c0074005800a000c035896d00160152002c00300221f6c10882c70012001c002400980aa03c4001806b0012002c4b6400994821f6c0018011058e009c02a80f100d625b402b80f9021e0bdc1328727035200d43d184911a210016008802700b2000c00887db000a03c400982c700aa009c61687a70e56048a002ca410022009c00187db00b20b1c009806b017616ec3d3896d00121cac00290be8027000c3ed8011004e029c02c80531481004600685f700021f6c84f90fb004603b40638003003240f419a85a301ce00dc55d90550c4a011c32286130f0600a482586a70035003600b800d00060004011801100260074792816500c6110200ec011001a00048a180230bee0334220401b8012015468281191a3d004e00d8003001a004400085f7003e104420e8f0d204e169c1ab827719f6019c316889b026a004a00dc011001a000400185f7003e104420e8f3f204a02ac02380138022003400085f70026007c20880190c5a0edc00083430bee431c01f801b011200740548c2a8037015400080230035) (ReplayFast.packedGroup 3 0x106f60004002800b0006051c78089b6800b00040078007014e00147808715001a002482f8523020a076c02d8bff1a71003e005800d01ed001e00780030002051c7808006801f00040018147000a3c04004810114b9001e00388e8800700040538f012026003400880610006003c0cc8a948007000478080030345004600080a72026002402c81fd001f00040018061042237ea006c8270001001e0008007014e0182003c001000e002e6df8000800f0eac0038f0102223b92003c0011b7e06cc3ed8147104e360c0018211113600041d581b31b7e001c82f876702aa04bc375814f1b45)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34166 : (runProg 6 (evenMask 217) (s34166,get4 s34166 0) p34166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h96 h99 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u35 := (R u99 Z1765 99)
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
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4227 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z895,Z5667,Z895,Z895⟩,⟨Z1738,Z6580,Z1738,Z1738⟩,⟨(R u126 Z2818 126),Z7542,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z268,(R Z4635 u117 117),Z268,Z268⟩,⟨Z1077,(R Z5818 u48 48),Z1077,Z1077⟩,⟨Z1919,Z6829,Z1919,Z1919⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7806 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z459,(R Z5215 u48 48),Z459,Z459⟩,⟨(R u121 Z1271 121),Z6058,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6976,Z2196,Z2196⟩,Z3505⟩,⟨⟨Z635,(R Z5424 u48 48),Z635,Z635⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6328 u80 80),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2438,(R Z7201 u80 80),Z2438,Z2438⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4316,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z926 20),(R Z5698 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1760,(R Z6668 u116 116),Z1760,Z1760⟩,⟨(R (R Z2877 u117 117) u127 127),Z7589,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4687 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1115,(R (R Z5845 u48 48) u60 60),Z1115,Z1115⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6876 u104 104) u116 116),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3318⟩,⟨⟨Z484,(R Z5292 u48 48),Z484,Z484⟩,⟨Z1322,Z6118,Z1322,Z1322⟩,⟨Z2238,(R Z7025 u116 116),Z2238,Z2238⟩,Z3563⟩,⟨⟨Z684,(R Z5474 u48 48),Z684,Z684⟩,⟨(R u126 Z1533 126),(R Z6382 u104 104),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2518 57),(R Z7293 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4408 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z978 20),(R (R Z5736 u48 48) u60 60),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6729 u116 116),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u121 Z2954 121),Z7637,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4950 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5968,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2052 u48 48),(R Z6896 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3375⟩,⟨⟨Z535,Z5354,Z535,Z535⟩,⟨Z1369,Z6184,Z1369,Z1369⟩,⟨Z2280,(R Z7069 u80 80),Z2280,Z2280⟩,Z3595⟩,⟨⟨(R u7 Z725 7),(R Z5501 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 Z1582 96),(R Z6442 u116 116),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2607 u116 116),(R Z7360 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4543 u56 56),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1025,(R Z5777 u60 60),Z1025,Z1025⟩,⟨(R u99 Z1848 99),Z6800,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7718 u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5032 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6016,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2126 121),(R Z6932 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3427⟩,⟨⟨(R u76 Z596 76),(R Z5394 u56 56),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1393,Z6252,Z1393,Z1393⟩,⟨Z2332,(R Z7126 u116 116),Z2332,Z2332⟩,Z3671⟩,⟨⟨(R u1 Z823 1),(R Z5562 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z6502,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),(R Z7499 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4240 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,Z5675,Z908,Z908⟩,⟨Z1744,(R Z6594 u116 116),Z1744,Z1744⟩,⟨Z2837,(R Z7555 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z287,(R Z4643 u60 60),Z287,Z287⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5826 u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1923 u117 117),Z6840,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3199 126),(R Z7817 u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z467 76),(R Z5231 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1279 121),Z6078,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,Z6986,Z2219,Z2219⟩,Z3521⟩,⟨⟨Z647,Z5445,Z647,Z647⟩,⟨Z1475,(R Z6348 u80 80),Z1475,Z1475⟩,⟨(R Z2450 u127 127),Z7229,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4344 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5703 u60 60) u117 117),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1764,(R (R Z6684 u104 104) u116 116),Z1764,Z1764⟩,⟨(R (R Z2928 u104 104) u128 128),Z7594,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4704 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1123,(R Z5854 u56 56),Z1123,Z1123⟩,⟨(R u7 Z1981 7),(R Z6883 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3323⟩,⟨⟨Z493,(R (R Z5296 u48 48) u60 60),Z493,Z493⟩,⟨Z1337,Z6126,Z1337,Z1337⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z7036 u116 116),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,Z3569⟩,⟨⟨(R Z703 u110 110),Z5483,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z6396 u116 116),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u121 Z2547 121),(R Z7306 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4416 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z982 20),(R (R Z5748 u60 60) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1829,Z6735,Z1829,Z1829⟩,⟨(R u121 Z2958 121),Z7648,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4964 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z5978,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6900,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3384⟩,⟨⟨(R u76 Z575 76),(R Z5361 u60 60),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1376,Z6200,Z1376,Z1376⟩,⟨(R u76 Z2284 76),(R Z7081 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3613⟩,⟨⟨(R u71 Z748 71),Z5523,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1591,Z6454,Z1591,Z1591⟩,⟨(R Z2612 u116 116),(R Z7413 u80 80),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3841⟩⟩,⟨⟨⟨Z194,(R Z4563 u48 48),Z194,Z194⟩,⟨Z1044,(R Z5789 u48 48),Z1044,Z1044⟩,⟨Z1871,Z6807,Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z7738,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5039 u48 48) u56 56),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1222 96),Z6028,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2151,Z6946,Z2151,Z2151⟩,Z3443⟩,⟨⟨Z602,(R (R Z5399 u48 48) u117 117),Z602,Z602⟩,⟨(R u96 Z1421 96),(R Z6276 u104 104),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R Z2344 u110 110),(R Z7158 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3679⟩,⟨⟨(R u65 Z847 65),(R (R Z5568 u48 48) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),Z6518,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u20 Z2682 20),(R Z7510 u116 116),(R u20 Z2682 20),(R u20 Z2682 20)⟩,(R Z4115 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4271,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z912 u84 84),(R Z5680 u48 48),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1752,Z6614,Z1752,Z1752⟩,⟨(R Z2848 u56 56),Z7568,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z291,(R (R Z4659 u48 48) u117 117),Z291,Z291⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5833 u60 60) u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1931,Z6857,Z1931,Z1931⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R Z7844 u104 104) u116 116),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z473,(R Z5256 u60 60),Z473,Z473⟩,⟨Z1302,(R Z6094 u116 116),Z1302,Z1302⟩,⟨(R u99 Z2223 99),Z6995,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3530⟩,⟨⟨Z652,(R Z5452 u60 60),Z652,Z652⟩,⟨Z1487,Z6358,Z1487,Z1487⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7262,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3739⟩⟩,⟨⟨⟨Z35,(R Z4364 u60 60),Z35,Z35⟩,⟨(R Z969 u67 67),(R Z5715 u60 60),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1796 99),(R Z6702 u116 116),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u57 Z2946 57),Z7604,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4716 u60 60) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,(R (R Z5863 u56 56) u117 117),Z1127,Z1127⟩,⟨(R u7 Z1993 7),Z6887,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3341⟩,⟨⟨(R Z518 u12 12),(R (R Z5310 u56 56) u60 60),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1341,Z6148,Z1341,Z1341⟩,⟨(R u76 Z2272 76),Z7052,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3575⟩,⟨⟨(R u7 Z710 7),(R Z5488 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1546 126),Z6408,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2576,Z7322,Z2576,Z2576⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4499 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z986 20),(R Z5761 u48 48),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1833,Z6770,Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z7675,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5000 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),Z5988,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z6914,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3390⟩,⟨⟨(R u76 Z582 76),(R Z5375 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1384,(R Z6226 u116 116),Z1384,Z1384⟩,⟨(R u76 Z2288 76),Z7087,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3635⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5537,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u96 Z1637 96),Z6472,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2635,(R (R Z7451 u80 80) u116 116),Z2635,Z2635⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4583 u60 60),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R Z5798 u48 48) u117 117),Z1054,Z1054⟩,⟨Z1888,(R Z6816 u116 116),Z1888,Z1888⟩,⟨(R u121 Z3058 121),(R Z7746 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5052 u60 60) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u84 84),Z6038,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6953,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3469⟩,⟨⟨Z618,(R Z5406 u60 60),Z618,Z618⟩,⟨(R u96 Z1427 96),Z6292,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,(R Z7170 u116 116),Z2401,Z2401⟩,Z3692⟩,⟨⟨(R u65 Z854 65),(R (R Z5581 u56 56) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R Z6528 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7521,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4304 u56 56),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z916 u84 84),(R (R Z5689 u48 48) u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1756,(R Z6656 u104 104),Z1756,Z1756⟩,⟨(R (R Z2873 u117 117) u127 127),Z7582,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z295,(R (R Z4668 u48 48) u60 60),Z295,Z295⟩,⟨Z1108,(R (R Z5840 u48 48) u56 56),Z1108,Z1108⟩,⟨Z1960,Z6862,Z1960,Z1960⟩,(R u64 (R u63 Z3221 63) 64)⟩,⟨⟨(R u76 Z479 76),(R Z5275 u60 60),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6108,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u99 Z2232 99),Z7000,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3545⟩,⟨⟨Z663,(R Z5462 u60 60),Z663,Z663⟩,⟨Z1497,Z6366,Z1497,Z1497⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R Z7281 u116 116),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4396 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z974 20),(R Z5732 u48 48),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u99 Z1805 99),(R Z6712 u116 116),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u121 Z2950 121),(R Z7628 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4929,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z5954,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z6891,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨(R u76 Z525 76),(R Z5325 u60 60),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,Z6168,Z1358,Z1358⟩,⟨Z2276,Z7059,Z2276,Z2276⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R (R Z5492 u48 48) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 Z1571 63),Z6418,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7335,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4524,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z990 20),(R Z5769 u48 48),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1837,Z6795,Z1837,Z1837⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7695 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z5010 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),Z6000,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3420⟩,⟨⟨(R u76 Z592 76),(R Z5386 u117 117),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1389,(R Z6236 u80 80),Z1389,Z1389⟩,⟨(R (R Z2316 u46 46) u61 61),Z7108,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R Z5549 u60 60),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),(R Z6488 u116 116),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨(R u99 Z2655 99),Z7490,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4608 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1073 u117 117),(R Z5809 u60 60),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1897,Z6821,Z1897,Z1897⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7764 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5201 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z6046,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2186,Z6965,Z2186,Z2186⟩,Z3473⟩,⟨⟨Z625,(R (R Z5413 u60 60) u117 117),Z625,Z625⟩,⟨(R u76 Z1436 76),(R Z6304 u80 80),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2429,Z7185,Z2429,Z2429⟩,Z3710⟩,⟨⟨(R u20 Z875 20),Z5657,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1724,Z6560,Z1724,Z1724⟩,⟨(R u126 Z2812 126),Z7528,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4231,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5670 u60 60),Z897,Z897⟩,⟨Z1740,(R Z6584 u104 104),Z1740,Z1740⟩,⟨(R Z2821 u117 117),Z7543,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z269,(R Z4636 u117 117),Z269,Z269⟩,⟨Z1079,(R (R Z5819 u48 48) u117 117),Z1079,Z1079⟩,⟨(R Z1920 u117 117),Z6833,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7808 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z460,(R Z5218 u117 117),Z460,Z460⟩,⟨(R u121 Z1274 121),Z6060,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2210 u35 35),(R Z6977 u104 104),(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3512⟩,⟨⟨Z641,(R Z5427 u117 117),Z641,Z641⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z6332 u80 80) u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2440,(R Z7213 u116 116),Z2440,Z2440⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5699 u56 56),Z943,Z943⟩,⟨Z1761,Z6672,Z1761,Z1761⟩,⟨Z2908,Z7591,Z2908,Z2908⟩⟩,⟨⟨(R u7 Z305 7),(R Z4688 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1118,(R (R (R Z5847 u48 48) u56 56) u117 117),Z1118,Z1118⟩,⟨(R Z1975 u110 110),(R Z6877 u104 104),(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3319⟩,⟨⟨Z485,(R Z5293 u48 48),Z485,Z485⟩,⟨Z1328,Z6120,Z1328,Z1328⟩,⟨Z2242,(R (R Z7029 u104 104) u116 116),Z2242,Z2242⟩,Z3564⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5477 u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u126 Z1535 126),Z6386,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2535 121),(R Z7294 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4411 u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z979 20),Z5738,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6732,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u121 Z2955 121),(R Z7641 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4955,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1145 7),(R Z5972 u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),Z6897,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3376⟩,⟨⟨Z538,(R Z5356 u48 48),Z538,Z538⟩,⟨Z1372,Z6188,Z1372,Z1372⟩,⟨(R u76 Z2281 76),(R Z7072 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3596⟩,⟨⟨(R u71 Z742 71),(R (R Z5503 u56 56) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u96 Z1584 96),(R Z6444 u116 116),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2608 u116 116),(R Z7398 u80 80),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4544 u56 56),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1027,(R Z5781 u60 60),Z1027,Z1027⟩,⟨(R u99 Z1853 99),(R Z6804 u116 116),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7729,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z387,(R Z5033 u56 56),Z387,Z387⟩,⟨(R u96 Z1210 96),Z6020,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2128 121),(R Z6933 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5395 u60 60),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1394,Z6256,Z1394,Z1394⟩,⟨Z2334,Z7127,Z2334,Z2334⟩,Z3674⟩,⟨⟨(R u65 Z840 65),(R Z5563 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6512,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2669,Z7500,Z2669,Z2669⟩,(R Z4095 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4243 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z909,(R Z5676 u117 117),Z909,Z909⟩,⟨Z1746,(R Z6596 u116 116),Z1746,Z1746⟩,⟨(R u63 Z2839 63),(R (R Z7559 u104 104) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z288,(R Z4644 u60 60),Z288,Z288⟩,⟨(R Z1099 u54 54),(R Z5829 u56 56),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1924,(R Z6843 u104 104),Z1924,Z1924⟩,⟨(R u126 Z3204 126),(R Z7834 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z5233 u60 60),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1280 121),Z6080,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u99 Z2220 99),(R Z6990 u116 116),(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3522⟩,⟨⟨Z649,(R Z5447 u48 48),Z649,Z649⟩,⟨Z1481,Z6350,Z1481,Z1481⟩,⟨(R Z2451 u127 127),(R Z7246 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4356 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5705 u56 56) u60 60),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u99 Z1792 99),(R Z6688 u104 104),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7595 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4711 u56 56) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1124,(R Z5855 u60 60),Z1124,Z1124⟩,⟨(R u7 Z1986 7),Z6884,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3324⟩,⟨⟨(R Z514 u12 12),(R Z5301 u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,Z6136,Z1338,Z1338⟩,⟨Z2269,Z7037,Z2269,Z2269⟩,Z3570⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z5484 u117 117),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6400,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u121 Z2548 121),Z7307,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4477,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z983 20),(R (R Z5750 u56 56) u60 60),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1830,Z6737,Z1830,Z1830⟩,⟨(R u121 Z2959 121),(R Z7650 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4968,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z5980,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z6901,Z2083,Z2083⟩,Z3385⟩,⟨⟨(R u76 Z576 76),(R Z5366 u48 48),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1378,Z6212,Z1378,Z1378⟩,⟨Z2285,Z7082,Z2285,Z2285⟩,Z3620⟩,⟨⟨(R u71 Z749 71),(R Z5530 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u127 127),Z6456,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2613,(R (R Z7418 u80 80) u104 104),Z2613,Z2613⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1046,(R Z5794 u60 60),Z1046,Z1046⟩,⟨Z1877,Z6808,Z1877,Z1877⟩,⟨(R u121 Z3046 121),Z7740,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5040 u48 48) u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1223 96),Z6030,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6947,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3445⟩,⟨⟨Z606,(R (R Z5400 u48 48) u56 56),Z606,Z606⟩,⟨(R u76 Z1423 76),Z6280,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2345 u110 110),Z7162,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3689⟩,⟨⟨(R u65 Z849 65),(R (R Z5570 u48 48) u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6520,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2735,Z7512,Z2735,Z2735⟩,(R Z4116 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4291,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R Z5685 u60 60),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1753,(R Z6622 u116 116),Z1753,Z1753⟩,⟨Z2857,Z7569,Z2857,Z2857⟩⟩,⟨⟨Z292,(R (R Z4663 u48 48) u56 56),Z292,Z292⟩,⟨Z1103,(R (R Z5835 u56 56) u60 60),Z1103,Z1103⟩,⟨Z1937,(R Z6858 u104 104),Z1937,Z1937⟩,⟨(R u64 (R u63 Z3217 63) 64),(R (R Z7848 u104 104) u116 116),(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨Z476,(R Z5261 u48 48),Z476,Z476⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z6096 u116 116),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u99 Z2224 99),(R Z6996 u104 104),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3531⟩,⟨⟨Z653,Z5456,Z653,Z653⟩,⟨Z1490,Z6360,Z1490,Z1490⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7264,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4380,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z971 20),(R Z5723 u60 60),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u99 Z1797 99),(R Z6704 u116 116),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u57 Z2947 57),Z7611,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4723 u56 56) u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R (R Z5864 u60 60) u117 117),Z1128,Z1128⟩,⟨(R u7 Z1997 7),Z6888,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨Z519,Z5315,Z519,Z519⟩,⟨Z1346,Z6160,Z1346,Z1346⟩,⟨Z2273,Z7054,Z2273,Z2273⟩,Z3581⟩,⟨⟨(R u7 Z713 7),(R Z5489 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,Z6410,Z1553,Z1553⟩,⟨(R (R Z2581 u54 54) u58 58),Z7329,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4503 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z987 20),(R Z5765 u56 56),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1834,(R Z6779 u80 80),Z1834,Z1834⟩,⟨(R u121 Z2963 121),(R Z7676 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z5004,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),Z5992,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R Z6915 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3413⟩,⟨⟨(R u76 Z586 76),(R Z5378 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1385,(R Z6228 u116 116),Z1385,Z1385⟩,⟨Z2289,(R Z7093 u116 116),Z2289,Z2289⟩,Z3637⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5538 u117 117),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u96 Z1643 96),(R Z6476 u104 104),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2637 u35 35),(R (R Z7466 u80 80) u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4584 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1060,(R (R Z5799 u48 48) u56 56),Z1060,Z1060⟩,⟨Z1893,Z6817,Z1893,Z1893⟩,⟨(R u121 Z3059 121),(R Z7754 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5054 u56 56) u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6040,Z1235,Z1235⟩,⟨Z2177,(R Z6957 u116 116),Z2177,Z2177⟩,Z3470⟩,⟨⟨Z620,(R Z5408 u117 117),Z620,Z620⟩,⟨(R u76 Z1430 76),(R Z6294 u80 80),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u63 Z2413 63),(R Z7172 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3694⟩,⟨⟨(R u65 Z856 65),(R (R Z5582 u60 60) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6532,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7522,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4307 u60 60),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R (R Z5690 u48 48) u56 56),Z917,Z917⟩,⟨Z1757,Z6660,Z1757,Z1757⟩,⟨(R Z2874 u117 117),Z7585,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z296,(R Z4679 u117 117),Z296,Z296⟩,⟨Z1109,(R (R Z5841 u48 48) u60 60),Z1109,Z1109⟩,⟨Z1969,(R Z6869 u104 104),Z1969,Z1969⟩,(R u63 Z3231 63)⟩,⟨⟨(R u76 Z480 76),(R Z5285 u48 48),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6112 u80 80),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u99 Z2233 99),Z7003,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3546⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5466 u48 48),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1498,Z6368,Z1498,Z1498⟩,⟨Z2507,(R (R Z7285 u104 104) u116 116),Z2507,Z2507⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4399,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z975 20),(R Z5733 u48 48),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u99 Z1808 99),Z6713,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u121 Z2951 121),Z7629,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4931,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z5956,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6892,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,Z3359⟩,⟨⟨(R u76 Z526 76),(R Z5333 u48 48),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1363,Z6172,Z1363,Z1363⟩,⟨(R u76 Z2277 76),(R Z7066 u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),(R Z5497 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1574 u32 32),Z6428,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7340,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4528 u48 48),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z992 20),(R (R Z5770 u48 48) u117 117),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1838,Z6796,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7696,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5019 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z6008,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z6922,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3422⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5388 u60 60),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1390,Z6240,Z1390,Z1390⟩,⟨(R (R Z2318 u46 46) u61 61),Z7110,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R Z5552 u48 48),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z6492,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R u99 Z2656 99),Z7491,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z4056⟩⟩,⟨⟨⟨Z247,(R Z4616 u60 60),Z247,Z247⟩,⟨(R Z1074 u117 117),(R (R Z5812 u60 60) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1898,Z6823,Z1898,Z1898⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7766 u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5204 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6048,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u110 110),Z6968,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3475⟩,⟨⟨Z628,(R (R Z5415 u56 56) u60 60),Z628,Z628⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z6308 u80 80),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2431,(R Z7186 u116 116),Z2431,Z2431⟩,Z3712⟩,⟨⟨(R u20 Z877 20),Z5658,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1726,(R Z6562 u116 116),Z1726,Z1726⟩,⟨(R u126 Z2813 126),(R Z7529 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4236,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,(R Z5673 u48 48),Z899,Z899⟩,⟨Z1741,Z6588,Z1741,Z1741⟩,⟨Z2825,(R Z7544 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z270,(R Z4639 u56 56),Z270,Z270⟩,⟨Z1082,(R (R Z5820 u48 48) u56 56),Z1082,Z1082⟩,⟨(R Z1921 u117 117),(R Z6837 u116 116),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7810 u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z5220 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),Z6064,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2216,Z6979,Z2216,Z2216⟩,Z3517⟩,⟨⟨Z644,(R Z5428 u56 56),Z644,Z644⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6340 u80 80),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2448 u127 127),Z7217,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3726⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4336,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z5700 u60 60),Z958,Z958⟩,⟨Z1762,(R Z6680 u104 104),Z1762,Z1762⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7592 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4700 u56 56),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1119,(R (R (R Z5848 u48 48) u60 60) u117 117),Z1119,Z1119⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6879 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3320⟩,⟨⟨Z486,(R (R Z5294 u48 48) u117 117),Z486,Z486⟩,⟨Z1331,Z6122,Z1331,Z1331⟩,⟨Z2244,(R Z7032 u116 116),Z2244,Z2244⟩,Z3566⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5479 u60 60),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u126 Z1536 126),Z6392,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2541 121),(R Z7297 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4412 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),(R Z5741 u60 60),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6733 u80 80),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u121 Z2956 121),Z7643,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z334,(R Z4959 u48 48),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5974,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6898,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3380⟩,⟨⟨(R Z545 u67 67),Z5358,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1373,Z6192,Z1373,Z1373⟩,⟨Z2282,(R Z7073 u80 80),Z2282,Z2282⟩,Z3609⟩,⟨⟨(R u71 Z745 71),(R (R Z5504 u60 60) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u96 Z1585 96),Z6448,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R Z2610 u116 116),(R Z7401 u80 80),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4547 u60 60),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1032,(R (R Z5784 u60 60) u117 117),Z1032,Z1032⟩,⟨Z1859,Z6805,Z1859,Z1859⟩,⟨(R u57 Z3032 57),(R Z7730 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5034 u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1212,(R Z6022 u116 116),Z1212,Z1212⟩,⟨Z2136,(R Z6936 u80 80),Z2136,Z2136⟩,Z3430⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5397 u48 48),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u20 Z1396 20),Z6260,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2336,(R Z7135 u116 116),Z2336,Z2336⟩,Z3675⟩,⟨⟨(R u65 Z843 65),(R Z5564 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z6514 u104 104),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u20 Z2670 20),Z7502,(R u20 Z2670 20),(R u20 Z2670 20)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4247 u60 60),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z910,(R Z5677 u56 56),Z910,Z910⟩,⟨Z1749,Z6600,Z1749,Z1749⟩,⟨(R u63 Z2840 63),(R Z7564 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z289,(R Z4651 u48 48),Z289,Z289⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5830 u60 60),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1925,(R Z6846 u116 116),Z1925,Z1925⟩,⟨(R u126 Z3206 126),(R Z7840 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z470 76),Z5249,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1282,(R Z6084 u104 104),Z1282,Z1282⟩,⟨Z2221,Z6992,Z2221,Z2221⟩,Z3524⟩,⟨⟨Z650,Z5449,Z650,Z650⟩,⟨Z1484,Z6352,Z1484,Z1484⟩,⟨(R Z2452 u127 127),(R Z7255 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4360 u56 56),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5710 u48 48),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1793 99),Z6692,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z7596,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4712 u56 56) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1125,(R (R Z5858 u60 60) u117 117),Z1125,Z1125⟩,⟨(R u7 Z1987 7),Z6885,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3326⟩,⟨⟨(R Z515 u12 12),(R Z5305 u60 60),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,Z6138,Z1339,Z1339⟩,⟨Z2270,(R Z7038 u80 80),Z2270,Z2270⟩,Z3572⟩,⟨⟨Z705,(R Z5485 u56 56),Z705,Z705⟩,⟨(R u126 Z1544 126),Z6404,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2556 u117 117),Z7310,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4485 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z984 20),(R Z5754 u48 48),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1831,(R Z6749 u80 80),Z1831,Z1831⟩,⟨(R u121 Z2960 121),Z7654,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4975 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),Z5984,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z6902 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3386⟩,⟨⟨(R u76 Z580 76),(R Z5369 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1379,(R Z6216 u104 104),Z1379,Z1379⟩,⟨(R u76 Z2286 76),Z7084,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3632⟩,⟨⟨(R u71 Z751 71),Z5533,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u96 Z1633 96),Z6460,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2620,(R (R Z7442 u80 80) u116 116),Z2620,Z2620⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4579 u56 56),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1047,(R Z5796 u48 48),Z1047,Z1047⟩,⟨Z1879,Z6812,Z1879,Z1879⟩,⟨(R u121 Z3047 121),Z7742,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z5045 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1224,Z6032,Z1224,Z1224⟩,⟨(R (R Z2159 u46 46) u58 58),Z6949,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3446⟩,⟨⟨Z609,(R (R Z5401 u48 48) u60 60),Z609,Z609⟩,⟨Z1424,Z6284,Z1424,Z1424⟩,⟨(R Z2346 u110 110),(R (R Z7165 u104 104) u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3690⟩,⟨⟨(R u65 Z851 65),(R Z5575 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6524,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7516,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4189⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4299 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z914 u84 84),(R Z5687 u48 48),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1754,(R Z6624 u116 116),Z1754,Z1754⟩,⟨Z2858,(R Z7576 u116 116),Z2858,Z2858⟩⟩,⟨⟨Z293,(R (R Z4664 u48 48) u56 56),Z293,Z293⟩,⟨Z1105,(R Z5838 u48 48),Z1105,Z1105⟩,⟨(R (R Z1949 u46 46) u54 54),Z6859,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u64 (R u63 Z3219 63) 64)⟩,⟨⟨(R u76 Z477 76),(R Z5266 u60 60),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6100,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u99 Z2226 99),Z6998,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3533⟩,⟨⟨Z654,(R Z5457 u48 48),Z654,Z654⟩,⟨Z1495,Z6362,Z1495,Z1495⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z7270 u116 116),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4388,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z972 20),(R Z5725 u48 48),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u99 Z1799 99),Z6708,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7620,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4724 u56 56) u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R (R Z5866 u56 56) u60 60),Z1129,Z1129⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6889,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,Z3352⟩,⟨⟨(R u76 Z522 76),(R Z5320 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1347,(R Z6162 u116 116),Z1347,Z1347⟩,⟨Z2274,Z7055,Z2274,Z2274⟩,Z3583⟩,⟨⟨(R u7 Z714 7),(R (R Z5490 u48 48) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u63 Z1566 63),Z6412,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7333,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4504 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z988 20),(R Z5766 u60 60),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1835,(R Z6780 u80 80),Z1835,Z1835⟩,⟨(R u121 Z2964 121),(R (R Z7680 u104 104) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5005 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),Z5996,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),Z6918,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3415⟩,⟨⟨(R u76 Z587 76),(R Z5380 u60 60),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1386,Z6232,Z1386,Z1386⟩,⟨Z2295,Z7096,Z2295,Z2295⟩,Z3641⟩,⟨⟨(R (R (R Z781 u12 12) u32 32) u48 48),(R Z5540 u60 60),(R (R (R Z781 u12 12) u32 32) u48 48),(R (R (R Z781 u12 12) u32 32) u48 48)⟩,⟨(R (R u96 Z1654 96) u128 128),Z6480,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2638 u35 35),(R (R Z7486 u80 80) u116 116),(R Z2638 u35 35),(R Z2638 u35 35)⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4595 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R (R Z5800 u48 48) u60 60),Z1070,Z1070⟩,⟨Z1894,Z6818,Z1894,Z1894⟩,⟨(R u121 Z3060 121),(R Z7757 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z427 65),Z5194,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),(R Z6042 u80 80),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u110 110),Z6961,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3471⟩,⟨⟨Z621,(R Z5410 u60 60),Z621,Z621⟩,⟨(R u96 (R u76 Z1432 76) 96),(R Z6296 u80 80),(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨(R Z2423 u48 48),(R Z7173 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3696⟩,⟨⟨Z859,(R (R Z5584 u56 56) u60 60),Z859,Z859⟩,⟨Z1712,Z6536,Z1712,Z1712⟩,⟨(R Z2745 u61 61),Z7523,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4308 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z919 20),(R (R Z5691 u48 48) u60 60),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1758,Z6664,Z1758,Z1758⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7586 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z297,(R Z4683 u56 56),Z297,Z297⟩,⟨Z1112,(R (R Z5843 u48 48) u117 117),Z1112,Z1112⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6872 u116 116),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u76 Z481 76),(R Z5288 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1315,Z6114,Z1315,Z1315⟩,⟨Z2234,(R Z7014 u116 116),Z2234,Z2234⟩,Z3548⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5471 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1499,Z6370,Z1499,Z1499⟩,⟨(R u57 Z2509 57),(R Z7290 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4404,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z976 20),(R (R Z5734 u48 48) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z6715,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u121 Z2952 121),(R Z7630 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4935 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5960,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6893,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3372⟩,⟨⟨(R u76 Z529 76),(R Z5336 u117 117),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1364,(R Z6176 u80 80),Z1364,Z1364⟩,⟨(R u76 Z2278 76),Z7067,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),(R Z5499 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1580 96),(R Z6432 u104 104),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2596,Z7353,Z2596,Z2596⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4531,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z994 20),(R (R Z5771 u48 48) u56 56),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R Z1842 u35 35),Z6797,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7710 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5027 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),(R Z6010 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),Z6923,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3424⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5390 u48 48),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1391,Z6244,Z1391,Z1391⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7116 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3666⟩,⟨⟨Z811,(R Z5557 u60 60),Z811,Z811⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6496,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R u99 Z2658 99),Z7495,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z4064⟩⟩,⟨⟨⟨Z259,(R Z4623 u48 48),Z259,Z259⟩,⟨(R Z1075 u117 117),(R (R Z5814 u56 56) u60 60),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1899,(R Z6824 u104 104),Z1899,Z1899⟩,⟨(R Z3120 u128 128),Z7767,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z436,(R Z5206 u60 60),Z436,Z436⟩,⟨(R u121 Z1268 121),Z6052,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u110 110),Z6972,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3501⟩,⟨⟨Z629,Z5420,Z629,Z629⟩,⟨Z1447,(R Z6312 u80 80),Z1447,Z1447⟩,⟨Z2432,Z7187,Z2432,Z2432⟩,Z3713⟩,⟨⟨(R u20 Z879 20),(R Z5661 u60 60),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1729,Z6568,Z1729,Z1729⟩,⟨(R u126 Z2815 126),(R Z7534 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4221⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4239 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z907,Z5674,Z907,Z907⟩,⟨Z1743,Z6592,Z1743,Z1743⟩,⟨(R u63 Z2836 63),Z7554,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z284,(R Z4641 u60 60),Z284,Z284⟩,⟨Z1088,(R (R Z5821 u48 48) u60 60),Z1088,Z1088⟩,⟨(R Z1922 u117 117),Z6838,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3197 126),(R Z7813 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z464 u12 12),Z5227,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1277 121),Z6068,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u99 Z2217 99),(R Z6980 u116 116),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3519⟩,⟨⟨Z646,(R Z5429 u60 60),Z646,Z646⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z6344 u80 80) u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2449,Z7226,Z2449,Z2449⟩,Z3727⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4340,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z961,(R (R Z5702 u56 56) u117 117),Z961,Z961⟩,⟨Z1763,(R (R Z6682 u104 104) u116 116),Z1763,Z1763⟩,⟨(R (R Z2926 u116 116) u128 128),Z7593,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4703 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1121,(R (R (R Z5850 u48 48) u56 56) u60 60),Z1121,Z1121⟩,⟨Z1977,(R Z6881 u116 116),Z1977,Z1977⟩,Z3321⟩,⟨⟨Z491,(R (R Z5295 u48 48) u56 56),Z491,Z491⟩,⟨Z1336,Z6124,Z1336,Z1336⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z7034 u116 116),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,Z3568⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5481 u48 48),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z6394 u116 116),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R u121 Z2542 121),(R Z7298 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4415 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z981 20),(R Z5745 u60 60),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨(R u121 Z2957 121),(R Z7647 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4962 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5976,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6899 u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3382⟩,⟨⟨(R u76 Z574 76),(R Z5359 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1375,Z6196,Z1375,Z1375⟩,⟨(R u76 Z2283 76),(R (R Z7080 u80 80) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3610⟩,⟨⟨(R u71 Z746 71),(R (R Z5506 u56 56) u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1590,Z6452,Z1590,Z1590⟩,⟨Z2611,(R (R Z7409 u80 80) u116 116),Z2611,Z2611⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4548 u60 60),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1038,(R (R Z5786 u56 56) u60 60),Z1038,Z1038⟩,⟨(R (R Z1870 u104 104) u116 116),Z6806,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z3033 57),(R Z7732 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5038 u48 48) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1217 96),(R Z6024 u116 116),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2138,(R Z6937 u80 80),Z2138,Z2138⟩,Z3441⟩,⟨⟨Z599,(R Z5398 u48 48),Z599,Z599⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),Z6272,(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R Z2342 u110 110),(R Z7150 u116 116),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3677⟩,⟨⟨(R u65 Z845 65),(R Z5567 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R Z6516 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u20 Z2676 20),Z7506,(R u20 Z2676 20),(R u20 Z2676 20)⟩,(R Z4113 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4248 u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z911 u84 84),(R Z5678 u60 60),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1750,Z6608,Z1750,Z1750⟩,⟨(R u63 Z2842 63),(R Z7566 u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z290,(R Z4655 u48 48),Z290,Z290⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5832 u56 56) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1928,Z6847,Z1928,Z1928⟩,⟨(R u126 Z3208 126),(R Z7842 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z472,Z5253,Z472,Z472⟩,⟨Z1288,Z6092,Z1288,Z1288⟩,⟨Z2222,Z6993,Z2222,Z2222⟩,Z3527⟩,⟨⟨Z651,(R Z5450 u117 117),Z651,Z651⟩,⟨Z1485,Z6356,Z1485,Z1485⟩,⟨(R Z2453 u127 127),Z7256,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3738⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4363 u60 60),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R Z968 u67 67) u84 84),Z5712,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u99 Z1794 99),(R Z6694 u116 116),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u57 Z2945 57),Z7602,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4715 u60 60) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1126,(R (R Z5860 u56 56) u60 60),Z1126,Z1126⟩,⟨(R u7 Z1992 7),(R Z6886 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3328⟩,⟨⟨(R Z517 u12 12),(R (R Z5308 u60 60) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1340,Z6146,Z1340,Z1340⟩,⟨Z2271,(R Z7051 u116 116),Z2271,Z2271⟩,Z3574⟩,⟨⟨(R u7 Z707 7),(R Z5486 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1545 126),Z6406,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2560,Z7320,Z2560,Z2560⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4487 u48 48),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z985 20),(R Z5759 u60 60),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1832,(R Z6764 u80 80),Z1832,Z1832⟩,⟨(R u121 Z2961 121),(R Z7665 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4977 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),Z5986,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),Z6905,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3388⟩,⟨⟨(R u76 Z581 76),(R Z5371 u60 60),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1381,Z6224,Z1381,Z1381⟩,⟨(R u76 Z2287 76),Z7085,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3633⟩,⟨⟨(R Z754 u80 80),Z5534,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u96 Z1634 96),Z6462,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R Z2634 u35 35),(R Z7444 u80 80),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4580 u56 56),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1049,(R Z5797 u48 48),Z1049,Z1049⟩,⟨Z1885,Z6815,Z1885,Z1885⟩,⟨(R u121 Z3048 121),(R Z7743 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5049 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1228 96),Z6036,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6951,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3456⟩,⟨⟨Z615,(R Z5404 u117 117),Z615,Z615⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z6288 u116 116),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2347,(R Z7166 u104 104),Z2347,Z2347⟩,Z3691⟩,⟨⟨(R u65 Z853 65),(R Z5579 u60 60),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6526 u116 116),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7520 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4191⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4303 u56 56),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z915,(R Z5688 u48 48),Z915,Z915⟩,⟨Z1755,Z6628,Z1755,Z1755⟩,⟨(R (R Z2872 u117 117) u127 127),Z7578,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4667 u48 48) u60 60),Z294,Z294⟩,⟨Z1106,(R (R Z5839 u48 48) u117 117),Z1106,Z1106⟩,⟨Z1957,(R Z6861 u116 116),Z1957,Z1957⟩,(R u64 (R u63 Z3220 63) 64)⟩,⟨⟨(R u76 Z478 76),(R Z5270 u48 48),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1312 u58 58),Z6104,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u99 Z2230 99),(R Z6999 u116 116),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3534⟩,⟨⟨Z657,Z5459,Z657,Z657⟩,⟨Z1496,Z6364,Z1496,Z1496⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z7280,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4392,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z973 20),(R Z5730 u60 60),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u99 Z1802 99),(R Z6710 u116 116),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u121 Z2949 121),(R Z7621 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4921,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5869 u56 56) u60 60) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z6890,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨(R u76 Z523 76),(R Z5323 u117 117),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1349,(R Z6164 u116 116),Z1349,Z1349⟩,⟨(R u76 Z2275 76),Z7058,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3585⟩,⟨⟨(R u7 Z716 7),(R (R Z5491 u48 48) u56 56),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u63 Z1568 63),Z6416,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2584 u58 58),Z7334,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3808⟩⟩,⟨⟨⟨Z87,(R Z4508 u60 60),Z87,Z87⟩,⟨(R u20 Z989 20),(R Z5768 u48 48),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1836,Z6793,Z1836,Z1836⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7685 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5008 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),Z5998,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z6919,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3417⟩,⟨⟨(R u76 Z588 76),(R Z5383 u48 48),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1388,(R Z6234 u80 80),Z1388,Z1388⟩,⟨Z2310,Z7097,Z2310,Z2310⟩,Z3656⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z5547 u117 117),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z6484,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨(R u99 Z2651 99),(R (R Z7488 u80 80) u116 116),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4596 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5805 u60 60),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1895,Z6819,Z1895,Z1895⟩,⟨(R Z3069 u127 127),(R (R Z7761 u104 104) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z428 65),Z5196,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),(R Z6044 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u110 110),Z6963,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3472⟩,⟨⟨Z623,(R (R Z5412 u56 56) u117 117),Z623,Z623⟩,⟨(R u96 Z1433 96),(R Z6300 u80 80),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2428,Z7174,Z2428,Z2428⟩,Z3707⟩,⟨⟨Z864,(R Z5656 u48 48),Z864,Z864⟩,⟨Z1723,Z6548,Z1723,Z1723⟩,⟨(R u126 Z2809 126),(R Z7526 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4313,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z922 20),(R Z5696 u60 60),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1759,(R Z6666 u116 116),Z1759,Z1759⟩,⟨(R Z2876 u127 127),Z7588,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z298,(R Z4684 u56 56),Z298,Z298⟩,⟨Z1114,(R (R Z5844 u48 48) u56 56),Z1114,Z1114⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6874 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3317⟩,⟨⟨(R u76 Z482 76),(R Z5290 u60 60),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1316,Z6116,Z1316,Z1316⟩,⟨(R u99 Z2235 99),Z7024,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3550⟩,⟨⟨Z683,Z5473,Z683,Z683⟩,⟨(R u126 (R u96 Z1530 96) 126),Z6380,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R u57 Z2512 57),(R Z7292 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4405 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z977 20),(R (R Z5735 u48 48) u56 56),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6716 u80 80),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u121 Z2953 121),(R Z7632 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4946,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5964,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z6895,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨Z532,(R Z5338 u60 60),Z532,Z532⟩,⟨Z1367,Z6180,Z1367,Z1367⟩,⟨Z2279,(R Z7068 u80 80),Z2279,Z2279⟩,Z3594⟩,⟨⟨(R u7 Z723 7),(R Z5500 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 Z1581 96),Z6440,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2605,Z7359,Z2605,Z2605⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4539 u117 117),Z141,Z141⟩,⟨Z1023,(R (R Z5772 u48 48) u60 60),Z1023,Z1023⟩,⟨(R u99 Z1846 99),Z6798,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7711,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5029 u48 48),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z6012 u104 104),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6926,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3425⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5393 u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1392,Z6248,Z1392,Z1392⟩,⟨(R (R Z2320 u46 46) u61 61),Z7120,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3670⟩,⟨⟨(R u1 Z817 1),(R Z5559 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z6500,Z1659,Z1659⟩,⟨(R u99 Z2659 99),Z7498,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z4068⟩⟩,⟨⟨⟨Z267,(R Z4624 u48 48),Z267,Z267⟩,⟨Z1076,(R Z5817 u48 48),Z1076,Z1076⟩,⟨Z1902,(R Z6827 u116 116),Z1902,Z1902⟩,⟨(R Z3121 u116 116),(R Z7768 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z440,Z5214,Z440,Z440⟩,⟨(R u121 Z1270 121),Z6056,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6973,Z2189,Z2189⟩,Z3503⟩,⟨⟨Z632,Z5423,Z632,Z632⟩,⟨Z1461,(R Z6316 u80 80),Z1461,Z1461⟩,⟨Z2434,(R (R Z7200 u80 80) u116 116),Z2434,Z2434⟩,Z3715⟩,⟨⟨Z882,(R Z5665 u48 48),Z882,Z882⟩,⟨Z1734,Z6572,Z1734,Z1734⟩,⟨(R u126 Z2816 126),Z7540,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4224⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34166 ok34166)
