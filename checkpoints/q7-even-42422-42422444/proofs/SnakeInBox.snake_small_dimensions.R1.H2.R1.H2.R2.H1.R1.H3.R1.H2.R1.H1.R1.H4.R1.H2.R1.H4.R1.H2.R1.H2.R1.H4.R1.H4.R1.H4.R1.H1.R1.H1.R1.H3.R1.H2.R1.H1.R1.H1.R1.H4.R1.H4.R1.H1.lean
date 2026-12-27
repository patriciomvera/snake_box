import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s34243 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059182235659) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 918834391621746740) (lf 11476967587) (lf 11476967587)) (node (lf 14430101699) (lf 1103489671180615706) (lf 14430101699) (lf 14430101699)) (node (lf 15235375275) (lf 8191102054232423186464) (lf 15235375275) (lf 15235375275))) (node (node (lf 1269899) (lf 963886877818667092) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 13691699254) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 1103509466953613406) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 8191264189316566958122) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 1008908581313708090) (lf 12013707411) (lf 12013707411)) (node (lf 169328347856916) (lf 8265096213702441074752) (lf 169328347856916) (lf 169328347856916)) (node (lf 16577716439) (lf 8781316788803793485836) (lf 16577716439) (lf 16577716439)) (lf 3293467)) (node (node (lf 102815008776339) (lf 12482723868) (lf 102815008776339) (lf 102815008776339)) (node (lf 69823350956091) (lf 9150593986731289870426) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 936830092259754004) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342673))) (node (node (node (lf 1335443) (lf 116559775957003) (lf 1335443) (lf 1335443)) (node (lf 12148056197) (lf 7379562419573154644020) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 1103478676735262756) (lf 48933703852041) (lf 48933703852041)) (node (lf 909361) (lf 7674755349754201849888) (lf 909361) (lf 909361))) (node (node (lf 253969) (lf 123153758814219) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (node (lf 123709085556937) (lf 720650713075810312) (lf 123709085556937) (lf 123709085556937)) (node (lf 1720444884563509310) (lf 936845485422542896) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 117108257235091) (lf 1117002668952191048) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544503578662) (lf 1116998269160849472) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691792317210438565960) (lf 765688908372852748) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211559)) (node (node (lf 1302559) (lf 13691240476) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 1103466580228128776) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709890896033) (lf 747680007421476886) (lf 123709890896033) (lf 123709890896033)) (lf 3277151))) (node (node (node (lf 10000343173) (lf 837769590141796363) (lf 10000343173) (lf 10000343173)) (node (lf 1368229) (lf 8265096207105371308084) (lf 1368229) (lf 1368229)) (node (lf 1486237360290619402) (lf 1103512761730449446) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 2007251) (lf 855774095059959844) (lf 2007251) (lf 2007251))) (node (node (lf 1433759) (lf 1245212) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 954875283671515194) (lf 12819226795) (lf 12819226795)) (node (lf 6107586627) (lf 7453340364479616499720) (lf 6107586627) (lf 6107586627)) (node (lf 3547567) (lf 1071961172301512766) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 14630977626) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2039991) (lf 1117009269511618644) (lf 2039991) (lf 2039991)) (node (lf 999920078253801626) (lf 675621313871790100) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424565)) (node (node (lf 12819095707) (lf 15435874332) (lf 12819095707) (lf 12819095707)) (node (lf 9445602264933595480224) (lf 1103469879031496716) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029942616103) (lf 936831191771381782) (lf 61029942616103) (lf 61029942616103)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 112163071459339) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1044931881714614408) (lf 7822257256844736544822) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 121510062301325) (lf 1103509464806129726) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 7674755353052736733222) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715085) (lf 1116991673835913268) (lf 10805715085) (lf 10805715085)) (node (lf 864788446912544912) (lf 136351925076026) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 999873890375893000) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 10268893321) (lf 1116991671687872540) (lf 10268893321) (lf 10268893321)) (node (lf 1414162721943142426) (lf 9150566961834990714964) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451415) (lf 7453277320681902964756) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 123705863905425) (lf 954873083708735560) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 1103496267847827476) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781927) (lf 7453340374375221149722) (lf 16577781927) (lf 16577781927)) (lf 10200776715)))) (node (node (node (node (lf 155659) (lf 109960491499548) (lf 155659) (lf 155659)) (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 126457663258818) (lf 1103503964831989786) (lf 126457663258818) (lf 126457663258818)) (node (lf 15168258218) (lf 7674638256163890004000) (lf 15168258218) (lf 15168258218))) (node (node (lf 9887580933094851559428) (lf 1117009265149542484) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 95119232770189) (lf 8486457137089800208438) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827023) (lf 7453115184498247565320) (lf 1827023) (lf 1827023)) (node (lf 17249018089) (lf 1071950177185234986) (lf 17249018089) (lf 17249018089))) (node (node (lf 14161207443) (lf 954868684320047168) (lf 14161207443) (lf 14161207443)) (node (lf 12148170917) (lf 117660629778496) (lf 12148170917) (lf 12148170917)) (node (lf 1108007568553951382) (lf 7010456379322219577356) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3440925)) (node (node (lf 981871590588432522) (lf 112163071459356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216705591) (lf 1117012562812010586) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 1071938082557329428) (lf 53332690018385) (lf 53332690018385)) (lf 3490133))) (node (node (node (lf 1089541) (lf 819754091852234763) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 105565196386356) (lf 56628540203047) (lf 56628540203047)) (node (lf 15638012101) (lf 134701180977188) (lf 15638012101) (lf 15638012101)) (node (lf 860241) (lf 936836689329520672) (lf 860241) (lf 860241))) (node (node (lf 385035) (lf 16644137080) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 1116992771602710582) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 7231871349203642138632) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17248821441) (lf 7453367415764194721854) (lf 17248821441) (lf 17248821441))) (node (node (lf 117110136283269) (lf 963886878691082324) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282388631) (lf 8265096218100487585864) (lf 12282388631) (lf 12282388631)) (node (lf 52232909905947) (lf 855760900920426508) (lf 52232909905947) (lf 52232909905947)) (lf 3162411)) (node (node (lf 6375612447) (lf 14227767324) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 1103475376321282056) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 792716003695263766) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3440993))) (node (node (node (lf 11074117765) (lf 12214255627) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 117659824472116) (lf 1368201) (lf 1368201)) (node (lf 13758980291) (lf 1103492970789290026) (lf 13758980291) (lf 13758980291)) (node (lf 2023603) (lf 8191264186018032074788) (lf 2023603) (lf 2023603))) (node (node (lf 1187857) (lf 105564660236352) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 8043735281518988918842) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 7453367386077380771848) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 1044942872669519940) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 1117015863091724384) (lf 118209782145171) (lf 118209782145171)) (node (lf 2039989) (lf 14631403610) (lf 2039989) (lf 2039989)) (node (lf 14832853205) (lf 693635712381304852) (lf 14832853205) (lf 14832853205)) (lf 3408183)) (node (node (lf 14966841503) (lf 864790096044884020) (lf 14966841503) (lf 14966841503)) (node (lf 1614019) (lf 134699570364428) (lf 1614019) (lf 1614019)) (node (lf 131407277777123) (lf 7010483408616565243930) (lf 131407277777123) (lf 131407277777123)) (lf 3449251))) (node (node (node (lf 10268778629) (lf 981890277923356683) (lf 10268778629) (lf 10268778629)) (node (lf 1342104577880973322) (lf 9150422830154240180278) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 990904631520952460) (lf 1103503967650562116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 8781559997477323096102) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456905) (lf 900819991233364022) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 7822320312737077985344) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 5903624713299868942348) (lf 121510330671253) (lf 121510330671253)) (lf 3227925)) (node (node (lf 10805780617) (lf 900819985864507420) (lf 10805780617) (lf 10805780617)) (node (lf 855787295844221082) (lf 126458065109076) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424395685918) (lf 7453340371076686266388) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3506497)) (node (node (lf 1008911880453079192) (lf 14228488276) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 117111747289221) (lf 1103512760522489876) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274569) (lf 7674755346455666966554) (lf 7047274569) (lf 7047274569)) (lf 98966248185908)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117653515763723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 7379535397975390371892) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1103478676466827296) (lf 1646665) (lf 1646665)) (node (lf 7449927759) (lf 7453340377673756033056) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552868493) (lf 14362435670) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 9150548930943806783542) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412361) (lf 666607517547266056) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105533) (lf 7453367408067613327408) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 1116998270905679936) (lf 1220629) (lf 1220629)) (node (lf 12148056213) (lf 9150566950839874437184) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348809) (lf 7453205258689818394636) (lf 53332287348809) (lf 53332287348809)) (lf 3211553)) (node (node (lf 18143888236565) (lf 12885426204) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691405487) (lf 1035951068054077536) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401457315920) (lf 693636811892932630) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342681))) (node (node (node (lf 4630585349) (lf 864790093830291508) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 8265042163909842763828) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15638012041) (lf 1103478676869480486) (lf 15638012041) (lf 15638012041)) (node (lf 974947) (lf 1044923081460219936) (lf 974947) (lf 974947))) (node (node (lf 81605370723245044590002182) (lf 100065759117340) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 7896071256936496496698) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322158224) (lf 7453250292487068925960) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3195139) (lf 909831584239665214) (lf 3195139) (lf 3195139))) (node (node (lf 7822230218758660702340) (lf 1117009266021957716) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16577388711) (lf 119860189937736) (lf 16577388711) (lf 16577388711)) (node (lf 1558297154224209946) (lf 909804096448970764) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309867)) (node (node (lf 4228112407) (lf 1117010363385823260) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 1103492968507588616) (lf 12953575601) (lf 12953575601)) (node (lf 6913024067) (lf 8560145016600784257046) (lf 6913024067) (lf 6913024067)) (lf 3424615))) (node (node (node (lf 13221798021) (lf 864793387331960843) (lf 13221798021) (lf 13221798021)) (node (lf 15637815461) (lf 981883683269722164) (lf 15637815461) (lf 15637815461)) (node (lf 8043708269824413548682) (lf 1103492971191943216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1108019663920054450) (lf 765703202024013862) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5435957261) (lf 1409176) (lf 5435957261) (lf 5435957261)) (node (lf 4362477585) (lf 954865384040333370) (lf 4362477585) (lf 4362477585)) (node (lf 14698569923) (lf 7674755336560062316552) (lf 14698569923) (lf 14698569923)) (node (lf 3178765) (lf 1044946171204403274) (lf 3178765) (lf 3178765))) (node (node (lf 963870386017198226) (lf 1245310) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2039961) (lf 123158993551456) (lf 2039961) (lf 2039961)) (node (lf 14832804045) (lf 8560009907512451268628) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 53330676293663) (lf 864791195556511798) (lf 53330676293663) (lf 53330676293663)) (node (lf 1663171) (lf 1103464382010146836) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 738675007189975066) (lf 16577798375) (lf 16577798375)) (lf 3219847))) (node (node (node (lf 13490135177) (lf 105561572507659) (lf 13490135177) (lf 13490135177)) (node (lf 11745468587) (lf 8043645207327418089526) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 1103509465611436106) (lf 6376005711) (lf 6376005711)) (node (lf 16712130743) (lf 7453277332776530870314) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027202705) (lf 12215058486) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 900825487046672448) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 6493920523659648335884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227927)) (node (node (lf 50029725442067) (lf 1008906378532012060) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559227) (lf 119861129461846) (lf 12953559227) (lf 12953559227)) (node (lf 123710025195679) (lf 8781505944386189901844) (lf 123710025195679) (lf 123710025195679)) (lf 3227973)) (node (node (lf 1335331) (lf 15033794656) (lf 1335331) (lf 1335331)) (node (lf 954875284410613892) (lf 1103486372377247766) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136904835915977) (lf 999883785980543002) (lf 136904835915977) (lf 136904835915977)) (lf 116558433779723)))) (node (node (node (node (lf 1597573) (lf 123151744991243) (lf 1597573) (lf 1597573)) (node (lf 11611185315) (lf 8264979113515059462196) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 1103496268653133856) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911023) (lf 8560145022098342395936) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046280383705464964) (lf 119855223881739) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792728653582860428) (lf 981884782781349942) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396644407632502259728) (lf 693629115311538184) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140753864720572) (lf 909823887658270768) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 46732801122309) (lf 963880281621315656) (lf 46732801122309) (lf 46732801122309)) (node (lf 30239992635415) (lf 1008911878103760960) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 738667310608580620) (lf 66526963769429) (lf 66526963769429)) (lf 3195173)) (node (node (lf 1279039888305635348) (lf 13422362652) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7084410014100092207262) (lf 16644030584) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025212113) (lf 720658409657204758) (lf 123710025212113) (lf 123710025212113)) (lf 3490139))) (node (node (node (lf 2483200005) (lf 981883680853491723) (lf 2483200005) (lf 2483200005)) (node (lf 12282355879) (lf 13691682868) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035209) (lf 1103496269055787046) (lf 128107132035209) (lf 128107132035209)) (node (lf 679987) (lf 7453250307880231714852) (lf 679987) (lf 679987))) (node (node (lf 1695889) (lf 116558433779740) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 8486367067296275890234) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7453277314084833198088) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 8191291221909447508030) (lf 3293443) (lf 3293443))) (node (node (lf 10256632915856606773254) (lf 14362542166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499317) (lf 13422805064) (lf 1499317) (lf 1499317)) (node (lf 122610245066907) (lf 1044912086343942156) (lf 122610245066907) (lf 122610245066907)) (lf 3260721)) (node (node (lf 10805829783) (lf 119855223881756) (lf 10805829783) (lf 10805829783)) (node (lf 12953559201) (lf 1103509461182251016) (lf 12953559201) (lf 12953559201)) (node (lf 1859779) (lf 909809594007109654) (lf 1859779) (lf 1859779)) (lf 3359091))) (node (node (node (lf 319495) (lf 981886979388424203) (lf 319495) (lf 319495)) (node (lf 1450121) (lf 136351522422836) (lf 1450121) (lf 1450121)) (node (lf 121509793849541) (lf 1103512762401538096) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523817079) (lf 8560145025396877279270) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 954862087250280500) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 9150566947541339553850) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369477) (lf 8781559980984648679432) (lf 48933972369477) (lf 48933972369477)) (node (lf 3326221) (lf 1071971067906162768) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 819754091852234780) (lf 84122774184073) (lf 84122774184073)) (node (lf 32439015923739) (lf 126457528434790) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701915) (lf 747678907909849108) (lf 69825498701915) (lf 69825498701915)) (lf 3162431)) (node (node (lf 10625756950164884652048) (lf 102266125140026) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11953868501719538221060) (lf 1103475377126588436) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15504007335) (lf 765696604954247194) (lf 15504007335) (lf 15504007335)) (lf 3408255))) (node (node (node (lf 221195) (lf 119860458373131) (lf 221195) (lf 221195)) (node (lf 102816082649251) (lf 864791192469504054) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449862223) (lf 1103512764549021776) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 8560145027595900534826) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1812111379) (lf 900822190256619578) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 13691781184) (lf 12550824083) (lf 12550824083)) (node (lf 65427317923927) (lf 7674512144379207122956) (lf 65427317923927) (lf 65427317923927)) (lf 3162395)) (node (node (lf 85231410240267290920763402) (lf 864793387331960860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685058221) (lf 136353804124246) (lf 12685058221) (lf 12685058221)) (node (lf 122610245099679) (lf 909808494495481876) (lf 122610245099679) (lf 122610245099679)) (lf 3342667)) (node (node (lf 2886000675) (lf 1409150) (lf 2886000675) (lf 2886000675)) (node (lf 15503794371) (lf 1103503964563554326) (lf 15503794371) (lf 15503794371)) (node (lf 136355080093896) (lf 738678305724858400) (lf 136355080093896) (lf 136355080093896)) (lf 10201579531))))) (node (node (node (node (node (lf 155653) (lf 102258473926667) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 7822239241346715402292) (lf 12013838499) (lf 12013838499)) (node (lf 15503909059) (lf 1103492969715548186) (lf 15503909059) (lf 15503909059)) (node (lf 15973761226) (lf 7453250305681208459296) (lf 15973761226) (lf 15973761226))) (node (node (lf 1400971) (lf 1008922874092453972) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 112162400878646) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695947) (lf 1103512766159634536) (lf 1695947) (lf 1695947)) (node (lf 206716307046488) (lf 8560199070791429079082) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 14161191059) (lf 12483493946) (lf 14161191059) (lf 14161191059)) (node (lf 1387137825643986964) (lf 116561118134336) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14967038103) (lf 7453160222693544607756) (lf 14967038103) (lf 14967038103)) (lf 3326235)) (node (node (lf 120409073901723) (lf 1116994970222805020) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356211759) (lf 126458467762266) (lf 35738356211759) (lf 35738356211759)) (node (lf 1008928926440472734) (lf 8781587009179482718228) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375445))) (node (node (node (lf 1597587) (lf 1409035) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 918839889179967540) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1103486373316771876) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944145) (lf 909815091565248544) (lf 7449944145) (lf 7449944145))) (node (node (lf 385041) (lf 15435874315) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 8191075019440519381000) (lf 114912724066449) (lf 114912724066449)) (node (lf 1720444884026638398) (lf 999895880608448560) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 117110136283283) (lf 109961364357192) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 981896882375311432) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12691900403601495457864) (lf 7453277316283856453644) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3227943)) (node (node (lf 2214846491) (lf 963886874261880860) (lf 2214846491) (lf 2214846491)) (node (lf 860289795624386718) (lf 1103469878763061256) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 141302345375905) (lf 7453250300183650320406) (lf 141302345375905) (lf 141302345375905)) (lf 3318163))) (node (node (node (lf 11074084997) (lf 864791188308672523) (lf 11074084997) (lf 11074084997)) (node (lf 15637733541) (lf 116560312827956) (lf 15637733541) (lf 15637733541)) (node (lf 12175256455500754599946) (lf 1103478677137915946) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007219) (lf 8560145024297365651492) (lf 2007219) (lf 2007219))) (node (node (lf 1695903) (lf 136349643374620) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1008918479200059450) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 855758701897170952) (lf 14430150867) (lf 14430150867)) (node (lf 3383707) (lf 936856480538820676) (lf 3383707) (lf 3383707))) (node (node (lf 118207768879251) (lf 1117012564556841050) (lf 118207768879251) (lf 118207768879251)) (node (lf 16711606425) (lf 116561923784788) (lf 16711606425) (lf 16711606425)) (node (lf 990912328639266970) (lf 5903651739295679725588) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506485)) (node (node (lf 14966579355) (lf 16643981340) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 1103478675124649996) (lf 1597507) (lf 1597507)) (node (lf 61029808365607) (lf 999881586957287446) (lf 61029808365607) (lf 61029808365607)) (lf 3375481))) (node (node (node (lf 1188989884648439812) (lf 954868679756480523) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1400875) (lf 7896044233139708969014) (lf 1400875) (lf 1400875)) (node (lf 990906280989769924) (lf 1103512763341062206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800663) (lf 909818390100131878) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456909) (lf 98966248079412) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 12483280954) (lf 1466419) (lf 1466419)) (node (lf 1531272257522401300) (lf 1044909887320686600) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293455)) (node (node (lf 88520954912905) (lf 98964502642716) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911276699) (lf 981901275455766612) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451407) (lf 7674638249566820237332) (lf 69825364451407) (lf 69825364451407)) (lf 3375425)) (node (node (lf 123708011454617) (lf 13423181896) (lf 123708011454617) (lf 123708011454617)) (node (lf 117111747322053) (lf 134700107235348) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870068535266394278) (lf 855768597501820954) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 10201686044)))) (node (node (node (node (lf 286731) (lf 13690437643) (lf 286731) (lf 286731)) (node (lf 15235080355) (lf 9150404814656219037748) (lf 15235080355) (lf 15235080355)) (node (lf 126458200129730) (lf 1103509462390210586) (lf 126458200129730) (lf 126458200129730)) (node (lf 130857051963562) (lf 792721501253402656) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 9887580933094851559428) (lf 116556688949259) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915460059277) (lf 9150539923744552026166) (lf 103915460059277) (lf 103915460059277)) (node (lf 1958095) (lf 630578720528236552) (lf 1958095) (lf 1958095)) (node (lf 1153058410315284712) (lf 7453340386469849055280) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12013756563) (lf 963875883574804544) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 963875881829974080) (lf 12148170901) (lf 12148170901)) (node (lf 53332287348821) (lf 7453178237092054122508) (lf 53332287348821) (lf 53332287348821)) (lf 3490077)) (node (node (lf 981886983952621706) (lf 954868679756480540) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96111964126363120197550110) (lf 126458870415456) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 5903651740395191353366) (lf 53332690018337) (lf 53332690018337)) (lf 3539285))) (node (node (node (lf 872488965) (lf 837768490630152203) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 9150449850652492824628) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13490495625) (lf 1103503965503078436) (lf 13490495625) (lf 13490495625)) (node (lf 860209) (lf 8560226086891635212320) (lf 860209) (lf 860209))) (node (node (lf 385055) (lf 1032203) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 7379562422871689527354) (lf 3154468903) (lf 3154468903)) (node (lf 8265082710607389065360) (lf 7453232278088559411208) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 141303889002688) (lf 882809986475393086) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 810731505810817156) (lf 981901277200597076) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819292327) (lf 116561655005256) (lf 12819292327) (lf 12819292327)) (node (lf 52232909840411) (lf 8560145011103226118156) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 2080595991) (lf 1117009263874179100) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 1103478674856214536) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 7453340372176197894166) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3490145))) (node (node (node (lf 13221601413) (lf 12214951990) (lf 13221601413) (lf 13221601413)) (node (lf 1908903) (lf 9150548929844295155764) (lf 1908903) (lf 1908903)) (node (lf 14698520779) (lf 1103509463463952426) (lf 14698520779) (lf 14698520779)) (node (lf 1859795) (lf 8560199067492894195748) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 109962706747464) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 8265096210403906191418) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698602707) (lf 7674728314962298044424) (lf 14698602707) (lf 14698602707)) (node (lf 3260681) (lf 936859779073704010) (lf 3260681) (lf 3260681))) (node (node (lf 118209782210711) (lf 123155503890528) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711590041) (lf 119860458668122) (lf 16711590041) (lf 16711590041)) (node (lf 14832853197) (lf 7010483405318030360596) (lf 14832853197) (lf 14832853197)) (lf 3424567)) (node (node (lf 8191210140627843104918) (lf 1008905284121002036) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 1103503963892465676) (lf 13624713411) (lf 13624713411)) (node (lf 15638257891) (lf 7453205266386399789082) (lf 15638257891) (lf 15638257891)) (lf 3506553))) (node (node (node (lf 13490004101) (lf 1008911876090232843) (lf 13490004101) (lf 13490004101)) (node (lf 1342104577679573002) (lf 837769594705231926) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 990906280989720716) (lf 1103509465208782916) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986667575) (lf 936839987864404006) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940553) (lf 954863186761908278) (lf 14026940553) (lf 14026940553)) (node (lf 12550840499) (lf 8043681241621995257920) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269653364932) (lf 6051198665889813790732) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3277077)) (node (node (lf 720660063086346376) (lf 112162400288796) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 855787295844155546) (lf 136353669906516) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 105785658223678075989245982) (lf 855765298966937620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522881)) (node (node (lf 1008911880453079184) (lf 1117009267364134996) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 954875284611965122) (lf 1103469879702585366) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 66527500755017) (lf 909811793030365210) (lf 66527500755017) (lf 66527500755017)) (lf 102264782405643)))) (node (node (node (node (lf 1138821) (lf 119852807454727) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 918836590645035060) (lf 1351717) (lf 1351717)) (node (lf 48933703852101) (lf 1103486373048336416) (lf 48933703852101) (lf 48933703852101)) (node (lf 8523735087) (lf 7674701306558673305632) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552835717) (lf 1117010364661170262) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915460010125) (lf 963870384271835190) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 7453160220494521352200) (lf 5436465225) (lf 5436465225)) (node (lf 2007261) (lf 7674728336952530599984) (lf 2007261) (lf 2007261))) (node (node (lf 46732801122323) (lf 105563317846080) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 981890280339488832) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769431) (lf 720652912099065868) (lf 66526963769431) (lf 66526963769431)) (lf 3244321)) (node (node (lf 18143888236557) (lf 1116998268757737500) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405471) (lf 1117015861346893920) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315872) (lf 8191048005539336503318) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3359067))) (node (node (node (lf 1409392645) (lf 112162266054667) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 109963242962996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 1103486373450989606) (lf 128107132035269) (lf 128107132035269)) (node (lf 974931) (lf 1071944679627096096) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 102264782405660) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8043645209526441345082) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229187940496) (lf 765686709349597192) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3219847) (lf 8191264200311683235902) (lf 3219847) (lf 3219847))) (node (node (lf 954862087049461892) (lf 116558434123860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16577388695) (lf 123158724870216) (lf 16577388695) (lf 16577388695)) (node (lf 1558295504352788506) (lf 8560199054298754662412) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3178801)) (node (node (lf 6375596055) (lf 1008926169741606940) (lf 6375596055) (lf 6375596055)) (node (lf 12953575585) (lf 1103496267042521096) (lf 12953575585) (lf 12953575585)) (node (lf 1892579) (lf 7453367393773962166294) (lf 1892579) (lf 1892579)) (lf 3309929))) (node (node (node (lf 7231862348606289805445) (lf 864793392365174842) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351817) (lf 123157382692916) (lf 1351817) (lf 1351817)) (node (lf 114912724082885) (lf 1103496269726875696) (lf 114912724082885) (lf 114912724082885)) (node (lf 2040053) (lf 7453277330577507614758) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 136350985814136) (lf 2214731785) (lf 2214731785)) (node (lf 1369129474381430800) (lf 117660227125306) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569875) (lf 909801897425715208) (lf 14698569875) (lf 14698569875)) (node (lf 3195149) (lf 1071967769371279434) (lf 3195149) (lf 3195149))) (node (node (lf 963870386419859607) (lf 136349643423864) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1116998272919437464) (lf 15436709990) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1826911) (lf 7453223277486374420500) (lf 1826911) (lf 1826911)) (lf 3440955)) (node (node (lf 53330676293661) (lf 12215222326) (lf 53330676293661) (lf 53330676293661)) (node (lf 1728707) (lf 1103469879568367636) (lf 1728707) (lf 1728707)) (node (lf 15638257831) (lf 7453232287984164061210) (lf 15638257831) (lf 15638257831)) (lf 3416479))) (node (node (node (lf 900803498022609028) (lf 13422911560) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 102815948431523) (lf 8265006136212335362102) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 134704133767248) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 792726998811541546) (lf 16577781975) (lf 16577781975))) (node (node (lf 7674638256168252833928) (lf 1116992773347541046) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 954875284074168384) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653250196) (lf 7010429357724455305228) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3277079)) (node (node (lf 50031738724379) (lf 12214255644) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 9150566962934502342742) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 7453367392674450538516) (lf 123710025162959) (lf 123710025162959)) (lf 3162443)) (node (node (lf 2617548835) (lf 1117015864433901664) (lf 2617548835) (lf 2617548835)) (node (lf 954875284611965060) (lf 1103489670912180246) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16712016103) (lf 1044919782925336602) (lf 16712016103) (lf 16712016103)) (lf 116558434230356)))) (node (node (node (node (lf 1204363) (lf 1138716) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 102266661453876) (lf 12148056227) (lf 12148056227)) (node (lf 48933166948361) (lf 134700912541728) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407076245678) (lf 7453367399271520305184) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 918828891648401546) (lf 15033171979) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 846773498580123788) (lf 123157516910646) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912858317001) (lf 7231844327605877866504) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438225983) (lf 8191264192615101841456) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10182836931262867980292) (lf 981894680130830408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638307581975) (lf 126456722931776) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 7453232280287582666764) (lf 66526426865737) (lf 66526426865737)) (lf 3227941)) (node (node (lf 1279039888305635340) (lf 116561923440668) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 864796144299327662) (lf 1103458883646619656) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345490641) (lf 7453223278585886048278) (lf 141302345490641) (lf 141302345490641)) (lf 3539291))) (node (node (node (lf 4630683653) (lf 12080021515) (lf 4630683653) (lf 4630683653)) (node (lf 15503581351) (lf 1117004869854494772) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249731208) (lf 134701315194918) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1666396739890462770) (lf 7453277329477995986980) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302667) (lf 117657945423900) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 9150449853951027707962) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 7674638242969750470664) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 8560226103384309628990) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 1117010365533585494) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581239) (lf 1117002667207360584) (lf 1581239) (lf 1581239)) (node (lf 122610245001371) (lf 1071933684510818316) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 12819112095) (lf 15033171996) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 1103512759717183496) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859747) (lf 8191264178321450680342) (lf 1859747) (lf 1859747)) (lf 3391859))) (node (node (node (lf 1122313) (lf 12482723851) (lf 1122313) (lf 1122313)) (node (lf 1908913) (lf 12080627764) (lf 1908913) (lf 1908913)) (node (lf 112713566560397) (lf 1103489673596534846) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7453367402570055188518) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 981883685014552628) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 123157785346106) (lf 11879686289) (lf 11879686289)) (node (lf 48933972254741) (lf 936823495189987336) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 8560289163674697580624) (lf 3162383) (lf 3162383))) (node (node (lf 10268893333) (lf 112162266054684) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371814629418) (lf 136353133084792) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701911) (lf 7453250299084138692628) (lf 69825498701911) (lf 69825498701911)) (lf 3211583)) (node (node (lf 10625756967207516225564) (lf 12886310976) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1459205866317692932) (lf 1103478675661520916) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16577847527) (lf 7453277323980437848090) (lf 16577847527) (lf 16577847527)) (lf 3441023))) (node (node (node (lf 352267) (lf 123158993305611) (lf 352267) (lf 352267)) (node (lf 11745452195) (lf 109963377180726) (lf 11745452195) (lf 11745452195)) (node (lf 14027448523) (lf 134705073340504) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7453367404769078444074) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 112162669527098) (lf 1812127763) (lf 1812127763)) (node (lf 6863008549520194945170) (lf 1117004870659801152) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 666609716570521612) (lf 52232775720983) (lf 52232775720983)) (lf 3195163)) (node (node (lf 85232590831888008332066826) (lf 900822184887795740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787683500) (lf 14362329174) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1008928926708973774) (lf 8191264177221939052564) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3178833)) (node (node (lf 6644097059) (lf 6863008549512073887796) (lf 6644097059) (lf 6644097059)) (node (lf 14430101705) (lf 1103509462121775126) (lf 14430101705) (lf 14430101705)) (node (lf 16040878283) (lf 8191093047033168429088) (lf 16040878283) (lf 16040878283)) (lf 11542953995))))) (node (node (node (node (node (lf 286725) (lf 102263909990428) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 8043600170231632674868) (lf 15235063971) (lf 15235063971)) (node (lf 15503909071) (lf 1103496268250480666) (lf 15503909071) (lf 15503909071)) (node (lf 15973761194) (lf 765699903489130528) (lf 15973761194) (lf 15973761194))) (node (node (lf 1663115) (lf 14227767307) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 8043735279319965663286) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 5460866824533992112136) (lf 14966972619) (lf 14966972619)) (node (lf 17249018103) (lf 8781559999676346351658) (lf 17249018103) (lf 17249018103))) (node (node (lf 10403111059) (lf 1116994972370796602) (lf 10403111059) (lf 10403111059)) (node (lf 169328347742228) (lf 9150539929242110165056) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804653068439) (lf 675616915825278988) (lf 135804653068439) (lf 135804653068439)) (lf 3375389)) (node (node (lf 120409073868947) (lf 102263037575196) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (node (lf 1004422578034032798) (lf 999880487445659668) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391829))) (node (node (node (lf 1597603) (lf 1409163) (lf 1597603) (lf 1597603)) (node (lf 810742502000967812) (lf 7822284277342989189172) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333745161) (lf 1103489671851704356) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944113) (lf 8191264183819008819232) (lf 7449944113) (lf 7449944113))) (node (node (lf 647185) (lf 15436177510) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 12214845494) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 7453223270889304653832) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249018081) (lf 1044931877553242160) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235077) (lf 123158993764448) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819292339) (lf 13691846728) (lf 12819292339) (lf 12819292339)) (node (lf 12691900407449987481672) (lf 792710506137124876) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3260711)) (node (node (lf 2214846487) (lf 981901273039798300) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 1103472077786349576) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 765694405930991638) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342687))) (node (node (node (lf 13221568645) (lf 112162400288779) (lf 13221568645) (lf 13221568645)) (node (lf 1450151) (lf 9150539922645040398388) (lf 1450151) (lf 1450151)) (node (lf 13893214411) (lf 1103486373719425066) (lf 13893214411) (lf 13893214411)) (node (lf 2023651) (lf 7674755351953225105444) (lf 2023651) (lf 2023651))) (node (node (lf 1695919) (lf 10201579548) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 13691732026) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 8560145008904202862600) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 8560226106682844512324) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 119856969007194) (lf 118208171548823) (lf 118208171548823)) (node (lf 1581237) (lf 1008923977966157910) (lf 1581237) (lf 1581237)) (node (lf 999919527894007962) (lf 7010456383720266088468) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522869)) (node (node (lf 12819095703) (lf 1032220) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 1103489670241091596) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012188368994) (lf 1044917583902081046) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3408249))) (node (node (node (lf 1188989885118226438) (lf 954868683447631936) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 10994520702000933650442) (lf 8264979114614571089974) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 936861435992506508) (lf 1103496271069052996) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 8191264187117543702566) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940557) (lf 837769596450062390) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 1035930177333149754) (lf 3691421747) (lf 3691421747)) (node (lf 121510330785989) (lf 5534689831825006821388) (lf 121510330785989) (lf 121510330785989)) (lf 3326223)) (node (node (lf 10805780629) (lf 837769590141796380) (lf 10805780629) (lf 10805780629)) (node (lf 105015911211163) (lf 123159530176596) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451359) (lf 792714904183635988) (lf 69825364451359) (lf 69825364451359)) (lf 3408193)) (node (node (lf 864779649745617040) (lf 1117002670294368328) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 112713432342661) (lf 1103503964429336596) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 8191210137324945391642) (lf 1908841) (lf 1908841)) (lf 11543969803)))) (node (node (node (node (lf 286739) (lf 116553869918219) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 819754096684089396) (lf 12013887651) (lf 12013887651)) (node (lf 126458200178888) (lf 1103472079396962336) (lf 126458200178888) (lf 126458200178888)) (node (lf 1957999) (lf 8560081971703559094304) (lf 1957999) (lf 1957999))) (node (node (lf 1206973497100812292) (lf 1008923973604081750) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 103915728511141) (lf 954863185017077814) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 7010429355525432049672) (lf 16040845519) (lf 16040845519)) (node (lf 2105589) (lf 855780692129726512) (lf 2105589) (lf 2105589))) (node (node (lf 14161240211) (lf 981890282084319296) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 8265123235300205346880) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603593) (lf 693631314334793740) (lf 48934106603593) (lf 48934106603593)) (lf 3522845)) (node (node (lf 981886983751221386) (lf 981890277923356700) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96114251527134608856825886) (lf 136354475212896) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332689952801) (lf 7010456384819777716246) (lf 53332689952801) (lf 53332689952801)) (lf 3178841))) (node (node (node (lf 1409359877) (lf 837768496066019380) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 864790092957876276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15638077641) (lf 1103509463061299236) (lf 15638077641) (lf 15638077641)) (node (lf 663601) (lf 8781587015776552484896) (lf 663601) (lf 663601))) (node (node (lf 647199) (lf 1138814) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 918839889582620730) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 7674593206973476683784) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3162371) (lf 8560172060188781084734) (lf 3162371) (lf 3162371))) (node (node (lf 954846693886673028) (lf 1008922874964869204) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292311) (lf 954873080621727816) (lf 12819292311) (lf 12819292311)) (node (lf 1558297154224275530) (lf 7453367388276404027404) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244331)) (node (node (lf 4228112411) (lf 1008923970718318620) (lf 4228112411) (lf 4228112411)) (node (lf 1441187619047604256) (lf 1103486371437723656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1153045214430625952) (lf 855766398478565398) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3514795))) (node (node (node (lf 11074183301) (lf 100064014286859) (lf 11074183301) (lf 11074183301)) (node (lf 1450149) (lf 119858847760436) (lf 1450149) (lf 1450149)) (node (lf 14698537163) (lf 1103486374122078256) (lf 14698537163) (lf 14698537163)) (node (lf 1859763) (lf 999889283538681892) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 116559776514132) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 116560715481146) (lf 1450033) (lf 1450033)) (node (lf 14430134467) (lf 882780299661443080) (lf 14430134467) (lf 14430134467)) (node (lf 3293449) (lf 8191291228506517274698) (lf 3293449) (lf 3293449))) (node (node (lf 819742003801809042) (lf 15436284006) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1581209) (lf 15034056800) (lf 1581209) (lf 1581209)) (node (lf 15101305045) (lf 7453205263087864905748) (lf 15101305045) (lf 15101305045)) (lf 3522871)) (node (node (lf 1318945) (lf 12081004596) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1103509461450686476) (lf 14161584323) (lf 14161584323)) (node (lf 135805726957799) (lf 720660608680460314) (lf 135805726957799) (lf 135805726957799)) (lf 3539321))) (node (node (node (lf 10268844169) (lf 12885426187) (lf 10268844169) (lf 10268844169)) (node (lf 10994520702000933650442) (lf 7822284278442500816950) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1695823) (lf 1103512763743715396) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 999890383050309670) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 963870386016665654) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 109964048269376) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364884) (lf 6124985642184786214924) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162391)) (node (node (lf 1269787) (lf 954863182198259740) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 14228111444) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025195735) (lf 8191210134026410508308) (lf 123710025195735) (lf 123710025195735)) (lf 3547567)) (node (node (lf 8265006124671624741008) (lf 14362706006) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 918844288368394372) (lf 1103473178237517846) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8121032777) (lf 8560199061995336056858) (lf 8121032777) (lf 8121032777)) (lf 105563317338123)))) (node (node (node (node (lf 1204357) (lf 119852807454731) (lf 1204357) (lf 1204357)) (node (lf 1315079680977813508) (lf 7822257255745224917044) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 57729796874309) (lf 1103489671583268896) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 855771896036704288) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774698310208405636) (lf 117656200593419) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 119858981978166) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 675614716802023432) (lf 6510223439) (lf 6510223439)) (node (lf 2007229) (lf 882802289893998640) (lf 2007229) (lf 2007229))) (node (node (lf 46731190509573) (lf 112163609051208) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 8191075021639542636556) (lf 66526426882121) (lf 66526426882121)) (lf 3277089)) (node (node (lf 15944730714125) (lf 105561572507676) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 136354877866086) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457250336) (lf 7010483406417541988374) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3391835))) (node (node (node (lf 2483134469) (lf 954862082686615563) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 9150485879449511854132) (lf 12282290339) (lf 12282290339)) (node (lf 114912455598217) (lf 1103489671985922086) (lf 114912455598217) (lf 114912455598217)) (node (lf 974899) (lf 8781695102167609573408) (lf 974899) (lf 974899))) (node (node (lf 1302673) (lf 105563317338140) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 8265006138411358617658) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 7010555456314998652936) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 8560199081786545356862) (lf 3227907) (lf 3227907))) (node (node (lf 954862087250813060) (lf 981902376712224854) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015642841255) (lf 126457259802696) (lf 105015642841255) (lf 105015642841255)) (node (lf 12765570287405265141786) (lf 936825694213242892) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211569)) (node (node (lf 6375858207) (lf 14630469660) (lf 6375858207) (lf 6375858207)) (node (lf 17248559295) (lf 134699301928968) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 882787996242837526) (lf 15504007363) (lf 15504007363)) (lf 3285391))) (node (node (node (lf 73735) (lf 954865381221548043) (lf 73735) (lf 73735)) (node (lf 1908901) (lf 9150593965840568942644) (lf 1908901) (lf 1908901)) (node (lf 121510062301387) (lf 134701986283568) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007253) (lf 7453340380972290916390) (lf 2007253) (lf 2007253))) (node (node (lf 3288473609) (lf 837768496938434612) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 963872583295090746) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 8191264170624869285896) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244301) (lf 999913472794493008) (lf 3244301) (lf 3244301))) (node (node (lf 963870386419851410) (lf 98967589650460) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1531963) (lf 16644669560) (lf 1531963) (lf 1531963)) (node (lf 53332690034775) (lf 738671708655091732) (lf 53332690034775) (lf 53332690034775)) (lf 3506491)) (node (node (lf 53330676293649) (lf 100067101884470) (lf 53330676293649) (lf 53330676293649)) (node (lf 1859779) (lf 1103472078591655956) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 747682206444732442) (lf 16040911075) (lf 16040911075)) (lf 3359103))) (node (node (node (lf 1138699) (lf 109959619084299) (lf 1138699) (lf 1138699)) (node (lf 11611234467) (lf 105565330604086) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1103503968455868496) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 7453340383171314171946) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 100065759707190) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 981896881838440512) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 7231790286609372577804) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 50031738740763) (lf 1116992771199516700) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 123159664394326) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162911) (lf 882786896731209748) (lf 123710025162911) (lf 123710025162911)) (lf 3195211)) (node (node (lf 2885984291) (lf 15436447846) (lf 2885984291) (lf 2885984291)) (node (lf 13893181635) (lf 1103496267982045206) (lf 13893181635) (lf 13893181635)) (node (lf 15638257865) (lf 1071941381092212762) (lf 15638257865) (lf 15638257865)) (lf 1245195)))) (node (node (node (node (lf 1335435) (lf 8455946251) (lf 1335435) (lf 1335435)) (node (lf 12148121765) (lf 9150422829054728552500) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 1103503965234642976) (lf 57729259970569) (lf 57729259970569)) (node (lf 909417) (lf 7674728328156437577760) (lf 909417) (lf 909417))) (node (node (lf 918828891447050372) (lf 1117015860944044043) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846771849111306380) (lf 9150593966940080570422) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 123709085573325) (lf 7453205256490795139080) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640414) (lf 8560199074089963962416) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10182981046450943836164) (lf 1008916277895102536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 65425170161687) (lf 136352327729216) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769417) (lf 747674509863337996) (lf 66526963769417) (lf 66526963769417)) (lf 3309861)) (node (node (lf 1279038238836817932) (lf 1671196) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 864796144299327646) (lf 1103463281693196296) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025113761) (lf 738672808166719510) (lf 123710025113761) (lf 123710025113761)) (lf 3162463))) (node (node (node (lf 4630814725) (lf 1116991671687872519) (lf 4630814725) (lf 4630814725)) (node (lf 15503646887) (lf 112162266660916) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1103503965637296166) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 792723700276658212) (lf 2023669) (lf 2023669))) (node (node (lf 1433739) (lf 119856968712220) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 864793391492759610) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 792708307113869320) (lf 5704933395) (lf 5704933395)) (node (lf 3449251) (lf 999903577189843006) (lf 3449251) (lf 3449251))) (node (node (lf 10256777044238822162438) (lf 117657945751638) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12953510041) (lf 981901280690258004) (lf 12953510041) (lf 12953510041)) (node (lf 999920078253867210) (lf 7010438369321756573716) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375413)) (node (node (lf 14966595743) (lf 1117015860944044060) (lf 14966595743) (lf 14966595743)) (node (lf 12953460897) (lf 1103463281961631756) (lf 12953460897) (lf 12953460897)) (node (lf 1892455) (lf 8560199059796312801302) (lf 1892455) (lf 1892455)) (lf 3424627))) (node (node (node (lf 1188959098322862084) (lf 1116994971498381370) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15637815433) (lf 1116991672091082804) (lf 15637815433) (lf 15637815433)) (node (lf 121510062301381) (lf 134702925807678) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121147479) (lf 7674728331454972461094) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 1008905282778824756) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 9150593969139103825978) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522516036) (lf 8191291192222633558024) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211535) (lf 1044957166320730200) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 981883680853491740) (lf 88520954929289) (lf 88520954929289)) (node (lf 1414164371814629402) (lf 117661971955796) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701903) (lf 765693306419363860) (lf 69825498701903) (lf 69825498701903)) (lf 3244351)) (node (node (lf 10625756967207516225552) (lf 1116998272247857216) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112713432342723) (lf 1103486372243030036) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 792718202718519322) (lf 135805726941351) (lf 135805726941351)) (lf 3506559))) (node (node (node (lf 614411) (lf 1671179) (lf 614411) (lf 614411)) (node (lf 12550758563) (lf 9150485880549023481910) (lf 12550758563) (lf 12550758563)) (node (lf 1712335) (lf 134705744511064) (lf 1712335) (lf 1712335)) (node (lf 1693419988264484952) (lf 7674755355251759988778) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 10134659219) (lf 954865385785163834) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 112163071967296) (lf 1482805) (lf 1482805)) (node (lf 14967038163) (lf 8191020978444014092300) (lf 14967038163) (lf 14967038163)) (lf 3244315)) (node (node (lf 85232590957989897477251082) (lf 112162668757020) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 1117010363788755030) (lf 1564735) (lf 1564735)) (node (lf 8265145767599913156766) (lf 8560199058696801173524) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3211601)) (node (node (lf 6644129827) (lf 7084369478396991160372) (lf 6644129827) (lf 6644129827)) (node (lf 15503843529) (lf 1103469879971020826) (lf 15503843529) (lf 15503843529)) (node (lf 16040878251) (lf 7453232291282698944544) (lf 16040878251) (lf 16040878251)) (lf 98959536390155))))) (node (node (node (node (node (lf 548869) (lf 105557411463179) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 8264961099116549947444) (lf 11476983971) (lf 11476983971)) (node (lf 117661570236610) (lf 134700509888538) (lf 117661570236610) (lf 117661570236610)) (node (lf 15973564586) (lf 7453277327278972731424) (lf 15973564586) (lf 15973564586))) (node (node (lf 1155085) (lf 14228217940) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 116560447045686) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714443) (lf 5903588682303826657288) (lf 16040714443) (lf 16040714443)) (node (lf 16712130793) (lf 999892582073565226) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013723795) (lf 102264782962746) (lf 12013723795) (lf 12013723795)) (node (lf 12685058227) (lf 954868682575216704) (lf 12685058227) (lf 12685058227)) (node (lf 16577650839) (lf 6272586616372495335436) (lf 16577650839) (lf 16577650839)) (lf 3391773)) (node (node (lf 837756402512576650) (lf 900825483422728220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956079) (lf 14630764634) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843297) (lf 1044916484390453268) (lf 1843297) (lf 1843297)) (lf 3424597))) (node (node (node (lf 873787397950750852) (lf 11543756811) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1368103) (lf 8043645206227906461748) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 1103496268921569316) (lf 14027399365) (lf 14027399365)) (node (lf 7449747505) (lf 8560199065293870940192) (lf 7449747505) (lf 7449747505))) (node (node (lf 253963) (lf 16643981323) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1035927978309894198) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 738665111585325064) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018049) (lf 1071953475720118320) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136316053) (lf 1671320) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388647) (lf 1117004871196672072) (lf 12282388647) (lf 12282388647)) (node (lf 1794139) (lf 7453340366678639755276) (lf 1794139) (lf 1794139)) (lf 3309863)) (node (node (lf 4228128799) (lf 1008922871206674460) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 1103473177297993736) (lf 35738356162593) (lf 35738356162593)) (node (lf 1013431976714698912) (lf 7453277321781414592534) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408225))) (node (node (node (lf 10000375941) (lf 954863182198259723) (lf 10000375941) (lf 10000375941)) (node (lf 15637815463) (lf 954862085505450036) (lf 15637815463) (lf 15637815463)) (node (lf 120410282221763) (lf 1103489672254357546) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 909817290588504100) (lf 2023635) (lf 2023635))) (node (node (lf 927837191354318986) (lf 102266125353018) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452263) (lf 1117004870257147962) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 8781505937789120135176) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 999906875724726340) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 15033630816) (lf 118209782161559) (lf 118209782161559)) (node (lf 1482905) (lf 14362968150) (lf 1482905) (lf 1482905)) (node (lf 15101305051) (lf 7453178241490100633620) (lf 15101305051) (lf 15101305051)) (lf 3359031)) (node (node (lf 14966579351) (lf 136347898544156) (lf 14966579351) (lf 14966579351)) (node (lf 6644392003) (lf 1103496267310956556) (lf 6644392003) (lf 6644392003)) (node (lf 108203214782563847118798886) (lf 1071939182068957206) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424633))) (node (node (node (lf 9731907717) (lf 963875879145439243) (lf 9731907717) (lf 9731907717)) (node (lf 1342097980609806346) (lf 102266795671606) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 990906280989769868) (lf 134703328460868) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798679) (lf 8560199068592405823526) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715081) (lf 864791194214334518) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 1116994970625966138) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 5682263784414951669772) (lf 117112149942421) (lf 117112149942421)) (lf 3195157)) (node (node (lf 10268876937) (lf 864791188308672540) (lf 10268876937) (lf 10268876937)) (node (lf 855787295844221098) (lf 9150593983432754987092) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 105784551419033653416149022) (lf 8781442893991406600212) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3440961)) (node (node (lf 1008894837821472912) (lf 1671340) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 117111478853765) (lf 1103509461987557396) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032807) (lf 8560145018799807512602) (lf 8121032807) (lf 8121032807)) (lf 11543969931)))) (node (node (node (node (lf 548899) (lf 116557561364508) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 7084387492795500675124) (lf 15235113123) (lf 15235113123)) (node (lf 126458200178882) (lf 1103473178908606496) (lf 126458200178882) (lf 126458200178882)) (node (lf 8523735143) (lf 8781442900588476366880) (lf 8523735143) (lf 8523735143))) (node (node (lf 112709673787525) (lf 14362001419) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 117659958689846) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 7453151213295266594824) (lf 1712209) (lf 1712209)) (node (lf 2105565) (lf 8560145030894435418160) (lf 2105565) (lf 2105565))) (node (node (lf 7748434236364146507923) (lf 12886147136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685058197) (lf 119859653066816) (lf 12685058197) (lf 12685058197)) (node (lf 66526426882133) (lf 7010483400919983849484) (lf 66526426882133) (lf 66526426882133)) (lf 3178785)) (node (node (lf 8043618172539877081226) (lf 1008911876090232860) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96114251522628260181950494) (lf 15033417824) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287299617) (lf 7453178242589612261398) (lf 53332287299617) (lf 53332287299617)) (lf 3277145))) (node (node (node (lf 2483101701) (lf 864790088797028363) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 7822320306140008218676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399305) (lf 1103512761596231716) (lf 14027399305) (lf 14027399305)) (node (lf 7047094321) (lf 999887084515426336) (lf 7047094321) (lf 7047094321))) (node (node (lf 647215) (lf 98966247473180) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 7822284280641524072506) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 747672310840082440) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3187075) (lf 7674755366246876266558) (lf 3187075) (lf 3187075))) (node (node (lf 954862087250813074) (lf 14228324436) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282290327) (lf 117661166649416) (lf 12282290327) (lf 12282290327)) (node (lf 1558297154224275482) (lf 7674755338759085572108) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260715)) (node (node (lf 6375596059) (lf 14362001436) (lf 6375596059) (lf 6375596059)) (node (lf 175926222913568) (lf 1103489669972656136) (lf 175926222913568) (lf 175926222913568)) (node (lf 1859683) (lf 8191210135125922136086) (lf 1859683) (lf 1859683)) (lf 3539297))) (node (node (node (lf 13221666949) (lf 100064887291958) (lf 13221666949) (lf 13221666949)) (node (lf 11879620745) (lf 9150566944242804670516) (lf 11879620745) (lf 11879620745)) (node (lf 14698504387) (lf 1103489672657010736) (lf 14698504387) (lf 14698504387)) (node (lf 1728691) (lf 7453250308979743342630) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 117659288141910) (lf 3288473613) (lf 3288473613)) (node (lf 4362477615) (lf 9150539925943575281722) (lf 4362477615) (lf 4362477615)) (node (lf 14430134419) (lf 8560172030501967134728) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 999910174259609674) (lf 3326217) (lf 3326217))) (node (node (lf 963857191877664914) (lf 16644243576) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 2040001) (lf 1117015866581385312) (lf 2040001) (lf 2040001)) (node (lf 15101305037) (lf 720657310145576980) (lf 15101305037) (lf 15101305037)) (lf 3359035)) (node (node (lf 35736342749213) (lf 837769597792239670) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235326147) (lf 1103512759985618956) (lf 15235326147) (lf 15235326147)) (node (lf 16040927463) (lf 7453223280784909303834) (lf 16040927463) (lf 16040927463)) (lf 3187075))) (node (node (node (lf 13490069641) (lf 12886040640) (lf 13490069641) (lf 13490069641)) (node (lf 102816082665643) (lf 7896071254737473241142) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465227) (lf 134703731114058) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 1044926379995103270) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027071633) (lf 981884784526180406) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 9150485886046581620800) (lf 12148170899) (lf 12148170899)) (node (lf 1098995421161226388) (lf 6272559594774731063308) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3211543)) (node (node (lf 50029859676187) (lf 981884780365135900) (lf 50029859676187) (lf 50029859676187)) (node (lf 855786745484361882) (lf 1117009264277127252) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025195727) (lf 8560145015501272629268) (lf 123710025195727) (lf 123710025195727)) (lf 3195205)) (node (node (lf 1008911880453030032) (lf 14631141466) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 954873085387358340) (lf 1103478675795738646) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1621361843598311496) (lf 936833390794637338) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 13691453451)))) (node (node (node (node (lf 1335429) (lf 123151744991239) (lf 1335429) (lf 1335429)) (node (lf 160531180961796) (lf 8043618184630142189620) (lf 160531180961796) (lf 160531180961796)) (node (lf 44535120437257) (lf 1103492970118201376) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911055) (lf 8191210140623480274976) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 14630469643) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846773498580123812) (lf 9150566945342316298294) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510223433) (lf 7453178234893030866952) (lf 6510223433) (lf 6510223433)) (node (lf 1810621) (lf 7674755358550294872112) (lf 1810621) (lf 1810621))) (node (node (lf 46732801187861) (lf 954873082366558280) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638307680279) (lf 9150593972437638709312) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287332425) (lf 7453223273088327909388) (lf 53332287332425) (lf 53332287332425)) (lf 3178789)) (node (node (lf 18143888187405) (lf 1008916274136809500) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 15436071014) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401054597152) (lf 7453205264187376533526) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3440987))) (node (node (node (lf 4630618117) (lf 963869282075574283) (lf 4630618117) (lf 4630618117)) (node (lf 15503515811) (lf 963882482523619380) (lf 15503515811) (lf 15503515811)) (node (lf 128106595131529) (lf 1103492970520854566) (lf 128106595131529) (lf 128106595131529)) (node (lf 811059) (lf 7453232293481722200100) (lf 811059) (lf 811059))) (node (node (lf 1433745) (lf 109961363914780) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 105565599039546) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 7231916385199915925512) (lf 5839167571) (lf 5839167571)) (node (lf 3260675) (lf 936853182003937342) (lf 3260675) (lf 3260675))) (node (node (lf 1237015) (lf 1008923974476496982) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 136352864600136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610379350171) (lf 999876089399148556) (lf 122610379350171) (lf 122610379350171)) (lf 3244337)) (node (node (lf 10805829787) (lf 1117012562409111580) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 1103503963624030216) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 7674755344256643710998) (lf 15504007331) (lf 15504007331)) (lf 3309935))) (node (node (node (lf 188423) (lf 963872580610506763) (lf 188423) (lf 188423)) (node (lf 15637717129) (lf 126455917625396) (lf 15637717129) (lf 15637717129)) (node (lf 114912724082829) (lf 1103509463866605616) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007221) (lf 855775194571587622) (lf 2007221) (lf 2007221))) (node (node (lf 5435957257) (lf 864790094702706740) (lf 5435957257) (lf 5435957257)) (node (lf 12953460911) (lf 119859250413626) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 8560199052099731406856) (lf 1744981) (lf 1744981)) (node (lf 3293453) (lf 1044949469739286608) (lf 3293453) (lf 3293453))) (node (node (lf 88520954929301) (lf 1409052) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 1671294) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034767) (lf 7453232284685629177876) (lf 53332690034767) (lf 53332690034767)) (lf 3522875)) (node (node (lf 10625612834976808796176) (lf 864793394579767354) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1613893) (lf 1103473178103300116) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 7453250302382673575962) (lf 131407143526567) (lf 131407143526567)) (lf 3383707))) (node (node (node (lf 106507) (lf 116561923440651) (lf 106507) (lf 106507)) (node (lf 12550774955) (lf 9150449851752004452406) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 1103509466014089296) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 855777393594843178) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 864793393237590074) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1008918479602712640) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587159) (lf 7453151215494289850380) (lf 48934106587159) (lf 48934106587159)) (lf 3326231)) (node (node (lf 50031738707987) (lf 100064014286876) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559213) (lf 9150593984532266614870) (lf 12953559213) (lf 12953559213)) (node (lf 122610245099727) (lf 7674755343157132083220) (lf 122610245099727) (lf 122610245099727)) (lf 3244363)) (node (node (lf 6644080675) (lf 16644407416) (lf 6644080675) (lf 6644080675)) (node (lf 14430052547) (lf 134700241453078) (lf 14430052547) (lf 14430052547)) (node (lf 16712016073) (lf 7453223284083444187168) (lf 16712016073) (lf 16712016073)) (lf 1245323)))) (node (node (node (node (lf 1597579) (lf 98967589650443) (lf 1597579) (lf 1597579)) (node (lf 11611185285) (lf 837768495193604148) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 1103509462792863776) (lf 57730333810761) (lf 57730333810761)) (node (lf 909393) (lf 882793493800976416) (lf 909393) (lf 909393))) (node (node (lf 139275) (lf 1117015862219309152) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 1008906380545622070) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 123709085573321) (lf 7674566185375712411656) (lf 123709085573321) (lf 123709085573321)) (node (lf 1720444884563640382) (lf 8781560002974881234992) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10182981059645083369476) (lf 13423018056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 65424633159703) (lf 12885934144) (lf 65424633159703) (lf 65424633159703)) (node (lf 103972048137830297584173128) (lf 7453250294686092181516) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3162407)) (node (node (lf 1279039888305586188) (lf 136353133035548) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 864796144299262110) (lf 1103464381204840456) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490593) (lf 7453232285785140805654) (lf 141302345490593) (lf 141302345490593)) (lf 3244383))) (node (node (node (lf 9463472261) (lf 98964502642699) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531652258) (lf 8043735278220454035508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1486230763019452426) (lf 1103509463195516966) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2007267) (lf 7453340379872779288612) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 123155503644700) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 109963645616186) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 8781442887394336833544) (lf 6107619411) (lf 6107619411)) (node (lf 3514795) (lf 1044939574134636606) (lf 3514795) (lf 3514795))) (node (node (lf 10256777044239291965446) (lf 1008926173499752538) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1499289) (lf 14228750420) (lf 1499289) (lf 1499289)) (node (lf 999920078253867162) (lf 7453160227091591118868) (lf 999920078253867162) (lf 999920078253867162)) (lf 3391797)) (node (node (lf 10671579287) (lf 123153758814236) (lf 10671579287) (lf 10671579287)) (node (lf 141300197630113) (lf 1103466580496564236) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731273482279) (lf 8781559988681230073878) (lf 57731273482279) (lf 57731273482279)) (lf 3539315))) (node (node (node (lf 9740205138888510980100) (lf 102263037575179) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1908873) (lf 7084387493895012302902) (lf 1908873) (lf 1908873)) (node (lf 114912724033677) (lf 1103503967247908926) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 882796792335859750) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 12080840756) (lf 9731940489) (lf 9731940489)) (node (lf 12953460881) (lf 1008908579568877626) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257522515988) (lf 8560226073697495678984) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244303) (lf 1071984262045827160) (lf 3244303) (lf 3244303))) (node (node (lf 10805780631) (lf 12080021532) (lf 10805780631) (lf 10805780631)) (node (lf 1414164371814563866) (lf 9150548947436481200212) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 52232909938767) (lf 7010555462912068419604) (lf 52232909938767) (lf 52232909938767)) (lf 3277119)) (node (node (lf 123705863954585) (lf 105564660023360) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111478853827) (lf 1103489670777962516) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911015) (lf 7231979445490303877146) (lf 16040911015) (lf 16040911015)) (lf 3539327))) (node (node (node (lf 1155211) (lf 13691240459) (lf 1155211) (lf 1155211)) (node (lf 6862972516324592599178) (lf 900819989488533558) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966989007) (lf 134706147213400) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161192) (lf 909820589123387434) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10403094675) (lf 963872585039921210) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856932) (lf 8043735284817523802176) (lf 169328347856932) (lf 169328347856932)) (node (lf 14430134423) (lf 8559955859918876213260) (lf 14430134423) (lf 14430134423)) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 954865381221548060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 123159932829786) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008928926708973726) (lf 8781559987581718446100) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244369)) (node (node (lf 11208532131) (lf 7379517383576880857140) (lf 11208532131) (lf 11208532131)) (node (lf 15503909065) (lf 1103486372645683226) (lf 15503909065) (lf 15503909065)) (node (lf 16040681643) (lf 747685504979615776) (lf 16040681643) (lf 16040681643)) (lf 100059182235655))))))
set_option maxRecDepth 524288 in
private def p34243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77284bc47f0b09425618d8fb6a12711f40635091810a11ec07880c6a11f00ac046508d8b0e15a2828c07920a1422e809872ca073015401781f5207209b2372c6e50161422634d838ea10f02c436d87cf0d8a0182842c179001a0992841c055027541de05a80bb20ed4206809877ea0ff1b6c0584fa99f5208b283ec409082201823ddc7d30f7618ea83dc5bd081941e615282d2a0d70154835507788be025a83ac3c9080d41ce069907180aa0192837c4f50b0e15ea836c50b03b141ae017805ca0d3034c833c2a51f6d419602a8031083a017a7dbc0551fd21e8c393822b001a00147db4fe980aa1b3437a8fe89fb73f6c118475f8f6a1d7a831c0fb035601ec1ab831b02f2414c830cfdf0df9417e3d187308ee31f043b8501d81fa40727facff50161417636e80b0a0b740ec1d75059a02a075a82bc0550196022402f9055a0261b52829c0fb027141461ab8264a09f12fc2aa852ea09b0aec1cf504b80f60992824c3810751411e3ec87518fa61d42822cfdf0e25410e3da872ea083099c81fc089207b1cc43d186d69f7b01fc071828f1f7940ee3e38766a0731cc400890378f461ae235fc6bf0f1112ce2598592a06b196433f50338fb21e563e987949ef33f7c396474f9ef21d3a3e3c7c90f8d1b8e37180b08f0b1f4c3c24f4385ce0c02394c7291e860b4a818c0e103c940be06481e49f030ea47c0874ea05b3e3417f502b8cc6156c350502985ce0bfa813c2e907120d72812c0e11fb11f563eb87d51f211b9e37387d10d8d408e173835d0e9e1f5c3e1867ea0431204063501f81be3fca7d0c0b501763e8280ec1c5065a053280dc1690766039c0f2500f85ce403a7e0c26701623f0439550198f9e1ca280bc7c10e45405638990138f821b22801c0592005404602b80b11fba0502807c2ff04160d72806c7d70e9d402e05b81e4a01307e47f65007867e0e6a802cf8d0cfd3cd60208f34a00700b402e50019f1e19fa7ffc7d10da53fae03d80591fd53ff63908ffb8fa21caa7edcfdb0e453fe602c8ff09fef01fc07280949fd707e47f58ff09feb1b6c3e786d09fe701fc01f80948dbf1b7c0584ff183f208b27f7c3b303c91ace35986dc9fdb08ac7f5c7210d671acc39582669fd3017400181389fcf022416986d31fcb1f4439a4fe3810a11ec0634fe19fba02c239dc73b01613f7e3e086f09fbb1bc47edc7c10dbd1cee3708f3302711aee35d873a9fb301fc7d04fd78f9e1bb27eac057005e034c7e9c05d1f4702c47d186c49fa30b4c39986af8d5e1ca41334fcf8f6a1bfa7e6c42707d93d167a282d29f670c541cd471f9f661c7a7e5c1ab02713f263e7871e9f8f0ec41cf4fc58fa21bea7e1c0b10df63f063e886dc9f7f0edc1cf4fbd809202527ddc0fd02993ee637987b50e493ede09c805d1f6b1bb47d9c7cf0d893ec63888faf8fa21b9a7d6c42f00e53eae35d87269f531c9c05886bb0dc5062e040818a9f4f07e41154fa585a602c43998fa38f9e1b6a7d0c04701293e7e779867c831f02040c74ef78cb23bda1cec4890b490e6e1ce80c107353e7628e84970bda3d4a7b7c65507c61d362a884ea8d831b043a6420b9ede1d3a104c209041619427cdc6530be21a2a7ccc4df0f121a0435fc6bf0f953e267bd8f779f121f52361cf770d861d3c3c98f9786ba18e42974f9582e606627c9c78905ce1afc3a183009f2319643504f5d9eba1d3a7c7c3011f1b1f1439fc7d30e7d1af63e386bd1f171d9c1d44f898d861f0c3404f87859a0ea27c2c63906013e0e32c86809f031b0c3b14f7f8f0e137a7bec4b90a5d3dee33286a09ef31b0c7bbc76307553dd61d583230ec61d1e3eb87469ee7074c1d547418e820eac35e87669ee31f547b7c7d70e793db617283009ed7152c34c4f698f7a18ea3c3c7c90f0d3d9e3c987d70e093d960868f63821619423c1c7831ec31f5c3c94f5f8f263d763eb87c29eb71af43a583229eb31c247abc7c90e813d56160827e9ea719f47a8c59109671f1c3e487a8895312a405c84b289bb12dc26e4f4f840608041b64f4d8a0613f4087430d861a040409545a187a216827a5c15701fa04aa7a4c5cb0ca13d1e5aa85e716a53d1638f8f438f9e1cca7a0c37506d93cfe05a80b90b013cf624481c70a0615f23acc7cf0eb13cee1bb86989e7302e406181e69e6f102433984069e6b039c0b180729e671ed43794f3188123cbe2e58f2d8ba21942795c1bd0b013ca605f8026840b080c10286509e4f19cc24184089e4b120c2034f238d1619b4337840e9e43039c0dc815d03c93c7e24680c689ab040c26a4f1d8a9e119a78dc6450c96142278cc47f1e2f06f42be4f1581ce06e40ae81e68f3b1f3c3ce41ef8a9e11aa0f4c1ef016a07a24eec9dd06ea2aea789c59d08fe12c2788c0ed05c1168e15e861a8b43021424184508b37168c2d086988b33166c2cc86989e1f14243398f0c9e0b02141e58f049e1b11f4213857f879210222bdc57f018615ea780c47d1e013c2e0de859d08fe1602784c47d085e1022783c0eb086a01ca782c45308f61142781c47d085e101a780c42f09613bfe103827e9dfb153c34c4efb8bbe3b9277cc49f094e031a77bc67f1deb1a7c779c7c31de31f5c3ea4eef821a0622776c65f0d013bae26384c9004d3ba631a82fe9dcf0ba41bf835a9dcb081c15f823e9dc71554770c4bf0a59) (ReplayFast.packedGroup 6 0x3f409582fd062237dc837c0350429231e0fc807b054e231c133503f81b243ba463c72b0fa21cd401f80df02c201cc12f903f01ba0364463503f854e0b4c1d38e270c5e231e2178e20852b07e403d82a701ce06e40ae814d020e0dbc7f282951a16033c133872b0fa21cd416983b9874a079214ac15d06ae3c8412983b9052a231a132c07b035a0d5c13281789fcb039c7908ff306ee4312378c2a71c9e374c1ab86f11bfa3c561d380d906ae0a9c78a4fa78b1a399237dc07b0e2a1c443da87d10e5e1bec8424f1580f6094c71b81f50e531ca41364eb59fca1caa378c07b037205740a6801b002a03f46ab86f11a36033c01981951b5740fc13446f181ce30dc7908f151fe6025c35483771df9067e0cf8fa71caa3a2c73a8dab1bc241bc70880fb035601e406c81f9054a01641338feb0e5a1cac2de87c10fa21bc436e813b016213d4236840d08623ad2837d0531a4e41bc854c2531c7d41be152807903f2099c7f6c72d0f821c6c7f65053807e039c0b4825f00e63ad675a842f0c5e3aba7d3cfa71bb6394c7388da7208701e41ab82b103f209b439687c10de20c727d3c2a70de6058c7d38dd71b46347c03c831b0e4f1c9c7fec2531c711c9e067805903e600d411590e50e4d3e9e153807b03f23e9c6c78d0306ae09b439687c10e3607e41298d9b1fdb00d410b4fa7863607e403d8059054e3fb20b1c2a71c9e374c6cf8d1b00f606b41ab805701f6033c134872b0e621f443d186dd0e6a1c040bc8193032a37f46ab80e702c63cd416983a503ca06f473290d10f7b10bc73046f3862e1ef46eb86f31b453c662178e7c8de70c6c18e86f30f6a1c94153805904a642f471c47bd854e1ef46c7831b1e2f07e46ddc07b00b23fb23dec1f900f60164153835704da1cb439587c10fa21c8c39a87bd01ba036485c803f01be36dc8668d968f7b01641538fa7063643c406f8ff3007e01fc04b825302d2097c14b80731b7a0ddc0f4862f094236da18ec1ad00b20c6c82943179c9e374c6cf807b06ae06b418b80dd01b239846fe8e63063a0d5c78b431d81f6015c39687310f821e8c3788701027605fc27a84fb0a4e39942ce8f18862f367c07d8057035a393c1ab807b054e4024396872b0e621f043e887a30de21b743809053027602c40bf831d062e12fc2af852d0f2e1f243de863b0b5e18223c9c2531c6d067e0cf8e551d16378473a8cc10f2636aa357c6af0d891e4e0d580d503f201e415280591fd6099c2de872d0e561f043e886c90dba017403280b1006243ca116c0792195067e873822d1ca6393c6558dd31b3e0a9c03d835700aa03540d680fb1b7605fc0bc8527033e37f41d387931cca3c5c396872b0f821f443788711210641bc0ee4f17854e40223c9c0fb00f63ff4134419f8a4e035402a807b054e021c0e690090e5a1cac3e087d10d921bc436e904301623994236813b09ea12fc78b852d0b3a1e4c7318e610fae1084382805f005a067a821c72b0fa21b7439687c10de243e2804c07b04d13ff6396872b0f821f4437886dd21e936ee1ab807b054e410a376c1ad01aa01541ab82a720a61bb43e786c500aa01ec7f487a30e6242a4136422da1ce01641588ffd0636363c6d38c931b4601e40d680d506ae07e4136872d0e561f043e886c90e461b7439a822d0b7a40246dd90e921e3365c877c3a705a543a606a80e1037a43a41d281e502ca400c69f50e981aa0ac4169500981aa43446db8f0d1b6600c4030841b1b713ff615880591ffa375c03d90089ffb0ac402c80791ffa06b415890ef1ce1439e87390f121d2394c7278cab1ba6346c153807b06ae035413487310f461b5c84750f981aa015415390f58162157c09d50e9863643a46c750f1a1ce43c48738079035a43d47298e4f1956367c153835700aa09a439687c10de2414a87ac1ad00f2016415890f5197239c46d38d2306ae07e407d80cb005609b4396872b0f821f4435a86f10e461b740088141046602c487bc3c309ea16f4236840ea1eb0ac402c80791ffa0ac40d690efa1de368a873ce551d16378473a8cc11a4e0a9403c81f901aa00ac8738266a1e7124c7548f0d1d5d43c66e98d0b1bae01641588077201143be65880d51f6d43b62c0858321d7132c2a14ffd86ae3e9c7fe8268a08709a437fd0430dfd43a603c82b10636369c6498da31a0603541ab81f9005609b4873c73121cb1e8c36b808c871f0ac40d683571f4e0e3c3aec7230f821d723bcc7610ef11be63e786f8a1c701dc0678035011143863e0871b042d40de00890370e4d437e07b8138a1bb008c1f850db83724366197814ca1af06e40634f07808a3c1a86ac0cf1f49434e02c822ca1a3037423880b0a19f00fc07790cd82d23eb2865c17f04cb1bfc3da872f04c9432601f8faca18f1b8405850c584a60a5a831c05920c5430e02c831b1fb543060789092a17f03c48504ff59fea023285ec1f304550b5e16b80c68dd71ed437550bb874e075a85cc31b1f4d42de1649020a16b096c2f150b382be0792858c48b018d42be0f285a8a15b10b42e9840ca15741140ee50a9800a01727edcfdb0161429e1558fa6a14b03c485147758fa21dd2851c083056e031a36dc05501621b6c3e786c500c200147d4456b8d3615aa850c47f018d3f760588fdd0275427e3bd8498a13b0ae4063509b882e126284cc065202a)) (q (ReplayFast.packedGroup 6 0x3e6a357c0831ea90c36026830c8d1703ac78044f381de3c4a228c08508a1027603f809c813301fc04c43138cae0c4a13fc08304fd13c60418efe89df194c34544ed8caa13b204bc07f012d025603f8094813701fc04d44eb8caa13ca14ac65509dd09b632a84ea84d31954278419f81023bba0c4c0810311061e0408186831b02040c640b182b64072044c3d11e490196312862f1cd242dc7304061833e019472a8e8b1bc239d4152807903f202c470880d900c2349c0c982670e621e8c36b8089005600d48548cc080c33a2c0588e111bc2068c73a807904d233040be8d6902b603f406c814d038e3acc0fc82a500b2099c7f5872d0e5616f43e087d10d921b748688eaf1e1a3aa40308eb082fb03640be426982c200fc06f8e8b016238446f081a31cea07e403c82a500b201cc13680b1052a00fc06f8073029a054c0838e111cea3a2c6f081a303f201e4152805904ce1cac3e886dd04d23d347594295807e037c0398e8b1c2237840d18e7503f201e4152805901fa0534136c1c71d661acc134d0d1085e3aba058ce7503f2378403c8e8b054a38946b480b11a4e033c0198195208102c67128d691bc202c46608e8b1cea03540bec1f900f20a9435740b1a0a63a2a032c19f052a01941348ddb1972394c7388d2300f206b402a82b106ae07e4065826d0e561cc43e887a30dba1c4438080b10de21b4c7038193077205f46b0815b029a071c8748e9a8da706e47f84269854e09a43698dd31a16375c6e5807703f2439a369c1ad0da6016439a8cb11a3e380c06a802b074e064c6d5d05900b91cd603c82a706ae07e487a90f1219609b4396872b0f821f4436487351b563e8406a805920d60174014802b02560c4468b4dab854e32748728c888da701e41538e4f195637f468d835701aa064c0158daa84d309a46eb8d1f1c9e32c47128d5b032a035403c802d20061b1c3e886d3011509a671282a700f609a46a38dd3192e07e413387238e5a1f0436490d484d338940dc82a7035a0d5c13487231fe3057c0a64723854e01ec1ab81f904da1cac3e886dd0e5a1f0439186c900b206b401180f504ca3bf406a80b11fe211b42de90ef005a41f2877c5bd08da33dc015907c9dfb323c0ca8c8884d301ec68d8d5701f2065413486ff02f138960dc81571f7501960cf80651bb6394c7388079035a0d5c15881f904da1cc43d187011dfa381c1dc8d6102b60ee47128d60a1d3155c0ec43b980f203e40c8817880cb0a540cf83b91bae393c6588079035a01648748e03074e43e46ad815b00c942662c7842121311b862dc802680cb03f40a681c71d02030c05a83a701aa019487781dc80cb035415387130e2a1f043da86c90dc2019402e90d1082200c473e8e7b08be12b287cc0d50322416480150e982be06e4624814d002a43323a6c2551d051bee36487c10e6e0b4a1dcc295033e43a41dc86fb21e2325c3a6815b1a8d43c60fc807b054e0d5c87a826d0e561f4439a815b1f4340fc6a646fb854e32ac6e98dfd01aa06b41ab83a70df6056c6ab43b9a1e20ee464b874d1a8e389607e814d01fa011c0958fa106220c3c14b474d81aa07e403d82a70d5f1abc80143b983f2016403d82a7035a0d5c136872d0e561f043e886c90e461b7439a90f5077203f40a68151038e1d3406a8ff10b7a43e41d38e2521a238847868e231c360186018841b00c143e615382d28e9b071c05a80fd008e06b4153807f176233548688cd109fe04b404b90770e9943d6153807b03f20d5c136872b0fa21b7439687c10e461b2435a81ad00b203e41328191193a035401680b11fe20044030846d0b7a0f0c2088408877307e46478d4d01aa0e9c1dc50f180f60a9c6558dd31bfa03540d68357074e1bec6ab80fd029a071c73290f121e71f443959008a1e3015436e87110eb602c41c6855d03b91bee0c886fb03ad43a60cf8efd82be3bf286ac0d520053bf60dc814d002a3bf2866c0e100fe02540f2872906ee0a5a77ec0e100fe025c04a81e703ca1aa42a783770d3218fc304472981c201fc04b809503ce079414986a91df90ee61ab807b054e1ca214ac19f052a376c7298e7100f206b41ab82b103f209b439887a30e020ee469186f11e32381c06690cc9e3306e40ae814c8de301e407a80fd02f206546b043b99ce20ac403c81f906ae09b439587d10dba06b47f28e07007e037c02c816100e610bc74b80db016211c474d81c70a06054a14ac19f054e1bc414a8dd700f206b41dc8e0301b20e9c8748d1f03263c640148fe69e33058468f8dd700f2016487880fd029a02d40e380731d023c6486a50f19a3e356c0198e031bae064c06c80791fcd43a670183a7054e058412990e901fa3fca877c58b1cfd3c662388f189fe700fc06f8ff302560de414b50e984a638e40f98e0301b2356c01c90e887730a9c0dc815d029a03f47f28d1f1ab600cc06780e704a638e40f983b921d30b4c8708736a10b19bc34548c7a1c21cb214ac2a700f607e414a88c7210a372c873c2670e561f4439a903ea1cb033c866c1932171432e07a80fd04ca43168628193032233da862cd11032a3532842c1f9210942f61298d16a10b0584153807b06ae09b439587d10e6a1cb43e0871b207e344406790b9032a42140208d4ca17301ec1ab826d0e621e8c36b82650006022281fc2a7207d421668881951a9a) (ReplayFast.packedGroup 6 0x5940f24ea980ca3aa464e8d4d2006414e1298df6a00707e4151900304cd40761d28f549d530194030901d1d5141061e4842907dd40f602480e105260252754c3b3037607e402c82a300f61edc133872d20be405c11583151d52057c64981ab0dc6184461b8cd8a0731cc47dc872aa0470b24063501d80ca07e41518267007e0384129816904be01cc37490032037392c317842f1c89400e0fc872d0e3600e410b46e99afa18bc2178d7683fb0d541d2839880cb01946fe80d900c21ba465581fd1a363f460c98e5b80563c5a3c9d01320e113de0d18191005a36aa0fec0d905460df43c98d57008e02c46cf8e6303463f440fe86c500ba41c401884110842396c730845f06b30f241f641fd81f63f5c80c87c12012099c33584f706b207f419086c10c753ff61e483ee9fd3011c095802104490ed61da839a8f2703640d18191005a01746d586c5074a3f5c37c8fe907720d541cd46e980ca37f406c82a30dd2346c0c987931feb00d40fa87bd811640f413346e99bfa1ef40d1816102ce367c6ab8e6301f606443c980d9054607d401c82670e5a1cbc3748fdf0e2a0474836813a8f7b00fc06f87bd00e53fc603d81f51ea91ef612f8e670c5e1ef27f3c1f500723f52032c06100ca3f9a7f4c315065a1cac6cf4fe79a36033c7f38e371fd2355c0ca803301161b54809825300ba32aa7f4cd1b1fce38dc06781bb05460ecc058816504a6367c655802b03ca02dc0778e611fd20c547924feb9f6a01727f4c2551cce0e641aa84232012422c02f4fe785463f9601a8fdb83ea3f564638266879f1dac1d543cd879e0f343284fd19fd21cac82f8f3304ce1b2c002805c9e4b01747da872a986f0b241d0406580ca32ac06a8061037630dc3ad8f251aae3ea60b28fa89e4b38dc02483b301c206ec61b80f9005a3c540af805d1b3e398c36281ab1fae04ec04a809703d613ec149854f1cca167c34c4f1587663aa607081bb03c93a2e3a3873c8eb703541518727805e07d4379c2670e5a058e809805c80cb0184070807f0376097c0328e6680c301840b186f31bb639c474581f9055a0d5c18a8ea88e0306547d046f38de6058c380875b0e4e39d22c8c7a50b211c9e68f8e03074e375c0c981ad0e4e32c40158daa8e4f347c70183a71bae064c7fe82a5019e00d4792470180c2058c3ad8dd70de6347c39383151e2a1c046584f459f464352380c02b019e3d143908fff1fa238e4380808a9fa300ac3908fcb8e3207cc10b4f45854a0c5411581f31c721c0401580cf1e2f01743638fff01151c060ca87011ab53c567fe8733819e0a940f9822b1f921ccc16983a51e411c9e73a8da3062a01e40d687271962033c833472989ea1032393c2a50e4d1c0607e87008de7058c03083151e2a1bcc0b180610eb6375c65887291c060c5473a80d5054a3c5c115800500ba1b3435d903e9e2f39d47e48733207d1ca606a82a51e2e057c15280d51e2e06e462483151e8a07cc71c80490e513d160dc82a504563eac3668f449f53011c8664f4581aa312402e802921993c5e73a81ad062a3edc6d14dbb862a36ea379c16300c20c5478a86f302c6018418a8f171c0639d406c83a7054a094c71c81f31e8a08aa7d0c0f904c93c5e0fc82a51b751bce0b18061062a1bcc78ace8b1bb639c4156835703f23aa6825872d202e08aa379c75b1cea3f94379475b82c60a9403083151e2d1bb639083179ff6099a0b1c061062a374c72a8e4f1ca60d5c15683171a36033c804872f20be1d7c36b8ea9074a0e9c6fe81630f7232aa0b1cf2102c50c5e6e98e55035a393c15683571ca6018418a831719561bb46fe83a7071643cc3ad46ed9ba61bb46cf815f1ba61bb46cf81b9035a0d5c07082ad03ca40241d2872f0ebe0e2a18bcdd31caa393c72983171e2a3f946fe4f6980aa42627aac2a31fa13c9e15690b89e4b01dc7f34f2380ee3fd2789c0591f513c0602c8fda9dff197c8114eef80f640e2759c1a51fa91f5e793850884cb0ab4132438f80b20e3a3e9c0d7213515ae23c856a8fa301dc82b47cf8ca63c8a3e4c1a521bd1f060d290828f7f069483447b980ee423a3dbc2ab1fd5017602a805c80c70154031405f80aa017a0bcc07902f108ae02c822a811b01dc046426b80f609aa133c07b04cd05ee03c817a82ff01e40bf443f80fa10fa117c059045d08ce02c823284630164118414180ae050209dc057027504f602b813c827f015c09f413980ae04e2220c07d0881022e03b808a888701f422147b58ca642123d8c15f21b51eb63e48f688f571f243d8474b8f921d2a383c7d30e0d1ad63e086b48e371f0438d46e98f821ba23b9c7cf20fd1ab63e786ac8edb1f3c3b9476b8eda1daa3abc76d0ead1d163b687448e1b1db438647a58f5a1eaa3ccc7ad0f311e263d687888e171eb438546b98fae1ae23b0c7610f491e463b087908f031d843c047a38f461eda3d9c7a30f651c763d1871c8f431ed43d0478f8f6a1e3a38ac7b50e291ac63e886b08edf1f443b747198fa21c6231dc7bf0c751ae63dc863a80231ae400846b78d6e004235ac6b500211ac635880108d5b1ab40084dab81a601546d54ea986ae06b4156838a8e6b01540d180d5005a06446d5473180b2429a395c0fb00ae3f2a380c311009a059409543b983460ee2378c04b20ed1b7623e90ac8d9306ec80d46b38cda))) (q (q (ReplayFast.packedGroup 6 0xc366df830d192e37a43ad862f1bda373a186c30d01c235ec2494e9b804a0fb2249c2d11b950c361868f5503f201646df80611ae6036474d8c971bd23a0c6a380b11b1e06942494e9b861a35cc6bdcf5500c2095c6bd80b11d353c0e21290709d9f10848384e9b834603640fc8059054601ec13387b709261cb47fd85bd1b6e1bfe8098fdf20ba03ec83886ff0f8135ee0d180d903f20164249817d1aed35ce7aa8dbf05a2325c6b98dca861b3d546df80611c9235ec6018c971d06351c0588d8f0f7e1d6c18a830d1b9d37b612a8dec9d0707e4151907e9af739247aa806104ae35ec0fc805904aa1d6c0d180d91c8a124e151807b04ce1cb47fd901320ba124c8384d7b854635f480e8c710eb635ec7254d7da03a05f46be4e4980c20b447f78dca9b7f01847248dbf1ca639c412f8e9d1bb63a0c0b38d6101f21b2470381611b4e3a640d180df00fe0aac0fc82670f6e1cb47678fdf039204ec27d8e9a9d0700fc06f8fac9b7f392401f80df00fe01846df8dd70d92380c0d180d91f5a059c0b08d5b1cfe368c0c880f904be3a0c7818e81039211fc06382c90c4a3a12781c58b09f60764822813a9b7f392401f80df00f60a8c7aa805903f236fc8678dcb1f5a059c0b08d471b1e03dc13381a50e5a417c7ef813b09ea3c0c12983c31b9e00e40084f5580ca374a724c0611c92394c74b807f01be376c03c8e7104be3a743648e070346036c7aa4f1588e23c540e48e9a9eab0aac0fc805904ce1edc7fd8ecf20ba07242388e9a9e2b11b423980c705923a7a767c5c120ce3a7a724ce491d9e39f2766c4711d993b3e12f862f1d053b3676681c91d013b362368473018e0b247424e499b7e37a412f862f1bd936fe02d82569b77136c08e4495892a07626bfc2eb05f204aa12bc06100ca0b4412b80d9034607e402c82a300f63fcc7e0846d0f6e16f47aa4d7b83f236ec18646e988da11c42398cd5204633622bec1c9186d095e0d181f90546426c37481a303f20a8c12b8c8f207a064407c83b506aa15f20ebc1a303ad15f606c82a304ce075e39787151e2a075a12bc07f03f20a8c0b0826701b2068c02c82a300f61cb43978ffb1fbe405c7e7871520ba3fe423685bd0afa35fc0c880f903b205ec2ab900304ae07241298e4884af16f406382c91af6366c6df82570b8236f26bfcd3f01f635ee09d84f5085e10322bec1a31af6064407c81d902f6149c2ab857d03923b342c78ece8afb161c23680c7059215f4239858f1da515f66db8ecd027613d42be4d7b88da35dc23884731af635fc811c1c920451ba60d181f905461ba484dc0df191e064407c83b506aa02d405b83a3207b0c54196903919251ba60fc82a304ce03640d181f905461cb439790171f9e1c5411583150dd2432481e46e983f20a8c396901704560c5406c81a30e5e1c547e786e9207b323c0c883b903ae0d5478ac3a507351ba601f807304be094c151805901b201ec0d18ffb20ba1cbc38a86e90322076424a903c8ddb0f2420742d180ca07e415182d101aa3c5437690a71a211bb678a82d100ca018437680b701de426a853c26720be1b5c3dc509b8376035415183b321321b1402e9071005634bc2108d30a13307e47e490191fd308ac825831506aa0e62376c2d100ca0184376816503f23fa2845c4251a61407606a81f905461edc133872d0bd21e4a376c2d100ca07e415186ec9fd306ec06a901c9e2b3c54168806500c2422c06a82a30162365c0d580fb1fd1423e27a85bd081d3fa60fc805900f61edc13385bd0e5a3fec8098fdf20ba41c409d86ff88da104439443b582f21bfc825430d862201247f48097061a04d4149836d0aa20ed434c508b9e2a0b4403281f9054641fc6a64f1585a2019478a8060a10b08141125083a026017a2bfc48b0afd3c566b98f14a0ff41fc86a4d7383f20a8c0b286ed8dda07e41518ff90b7a35cc83fc6c520fb40641334d7381aa43548388d731af210847868d769ae7035486a805d006235ca7f7c1bb1fdd41de32b865306a5414e35c873c8e4703540fc82a30e4e099c3918d52a07b35dc8018e44918f00f4463501b84be34ca7aac61119b23aa6164861a919334bc7fa8e4485a3018475480cf1eaa3444644825305320ecc0b482d111913d5675480dd014203240328f55193a388482981f9054601ec133872d1fbe0164864816702c235346cb80f9007204ec35a84f507863c0a7aac06100ca3d5480d80dd19a2028406481f90546099c3968fdf176206ec1d98fa9191e03e481e815f1926334c09d84fb19aa41b62ce81eaa07b40f42cd81eca0372ec40dd81f900b21edc80d8fa9191d406e1518ca504ce1cb47ef85bd01ba3344050807b01f200e435a83c32036057c649813b09ea40be23e840ea0370ecc0dd902e9eab1b240304ea980ca07e415180611d523d546888c9d2036414a834c1c51f753d560fc8059054601ec3648c890f6e099c2de872d20be3f7c80b86d704560c547aa8e25192606ac07d813b0dc613d4236840f07860f24008803719913d566448efd1eaa323a80dcfed04cd34b60fc82a304ce406c7fa8d33118e18bc01e8d2f1e0e34b280ec07b203a0792833c2c921613d56019808a9d5301940308ea91eaa32747f9c167203e094c14b837901be011c04b80731fe604d482cc1031edd3d560fc807b037603847aa83a520af) (ReplayFast.packedGroup 6 0x1cd465582651a3609ac6ab8d738196396a249c0cb0925355e0c981951bfa355c0768d2f876e12560dd905684d7374c72787351956099468d80cb0056017472a8357055a1b1480c900884cb0184071807f0e6a32ac6e98e4f1a5e37f4069826b04ca395415d8495005e3ef471b449581a6068c02a80791b5601741d286c50d96404c7eb86f90e2a076424a8d9f01f61f04395817902f6155418a83551cca07241cc4495838a031c23686df055e39a439484951f4e39826b0c5510d31099639386c500ba000c00282648e4f0d5c15686f92032354c006904a84d7034c07181911f7a355c71b804703ea00bc04a805d0d8a1c9c7eb901905420ab41358e5506aa0b641cf81c51b3e3ecc3954d5b876e0aec071828f05c1354e1ab81ad02f134be0308dd31c9e1cd46978e55076e06ec15d8cab1f7a38dc017807f08c2367c6a980d7218239826a9cf25062a0e82697ccab1f7a38dc01782ad06ae4024396901300c634bc12d8e669a5f10947314d2d87420bc41b643938726031a691c2bb039242fa68bc1c9092932e60ec87150d6d23266be861a8f7b16cc304475b89863dba39ac25900c11ca60e290b68dff0c5439846f383b2022c7ff87108daf0f341f746c9891a3aa224ac2c91e3d095e7dc823083f7420424c417d8842163c838811ba02a0762032c489080d0186030825700ca394c7388d2302fa046c6918e530556376c7038193019a3fd41298e3a82fb39c469186c9023732e401580cb03f20aac379406584ae018403282a5023603640be8dd71a1607e4133872d202607ec64b8493805601720fdcdd703f20a94685826704a63fb46e7417d83f605f468f802b0326036478b41ed85ce0d6a0bec2a503f205f401581ec82fb05f467b80b10eb6345c12a86fe83f703640fd8d1f1962064c1298493006a38e2249c2531c7207cc04590e10da90b462a884ec83f707e406c81cd054a016424a81fb00521b5c24980eb04be0b4405881671a0601cc0c982531a591b5e6448c93006602c4647449381b2124c0588d0303263fd41298d9a892703640e68492892b07e406c81cd054a07ec01486d7092a03ac16881671f590b4615290c505a242f401982531aa51b5e07d81a301b232240c981d784ce0ed41aa81d6892b0364152825304be12540c98ff5119218bc72544959a5e18bc80d4493a18a0b4424980332179124e0e690c5034601e406c8d7704ce1cbc7fd8715092a4172168cff5007233da0fdc1f9054a07b464490bd03f20a947ea41ed81b2064c3de411b80ca0a9412b80610236375c6858dcb03f2033c133905f0dae1b243dc8c968237019412b806105a2347c70186c9196200ac06782a500ba1b1c7ff811b1b4602c46ad81950115046e015805d0d8e3ebc3628fd7076606ec03c8059035603ec792813b0ee60c5418f8319092639f40778d7b03f607cc08d8d5b02ca07b42ce8e7f09f63a0208dc1950236047417f84b720a5124e2398c371d0901966e980651c9d095e0308dbf04ae394c6ed8e7119721ca470384930e6a3a5a628c47d080d312617f873f0eca0ea239ac0e501a6068c03c82ab03f2016403f837d1892017436286c70df23f2480c87731f5e1cc47fc904b08da0ba433487351b4e0c8c0e280b10e92031c6b08795059203e40c8811d1d3e1ab40bd84bb08f214b239ac07901f61cd2624c0311d221edc2de8f0c8927034c0d1807f1892369c0e280b10926358227bc58f03b1124e01680d3034601e415584f700ba0e943628493016e4262624c0fb00f21cd401780311c763a4462486c520e2108c12a8e9c98930aac02c8fd71f921dcc09d8ff908da13d42de86ec8e6b0aac0fc805900ba1b147eb8fc90ee61ab409d90f71ff11ca66ed8e7118a211843948da71ac200b439a474d9e661ada39ac07903561cd407d83b303760aac0fc80590e9a018c3628fd71f924264356813b1ff203141e1908e8e9b3124025874c9893038404b845f0e9b3a6420d8e908e6b038403f8e970927035c155805900ba1b1478a877284af36fc03082571c9e31246eb8cb1054a01e406a84931ab602c46d181ab01f61ca470187351c721d3406a82a500b235cc362877308da18947428ea91afb17543044d7b89ea11b47e4805921a616f42078f0d078639ec01886ac9ae741c42128e7e8e6b01640f9906b005e3acc36286c70d6211b47eb8fc9078604ec84790d28e5306ec7d4449381aa375c03c82a500b20df407c802d0926380c0d1819121aa1b1436386cb0df21dcc7d78715077205ec08d811d03b20b9c1ad84b90aae1d543cc852c8927124c73e80e5005a375c06a8079054a01640dd83b308c2368c0d58f2521aa0c543628773186e3a1423c906d1d01124e06a8dd700f20a9402c807f0926380c0d1873521aa0e9436286f90ee60ee476683550e4702dc05a839e892703546eb8079054a016403f80e11d9a11846d181ab1e8911861d980e1037642ca186c0e508c2025a0ebc72d03ae3f7c18a872a84af0c340728f551b7e01842498257192e3a0c6a380b11b1e06943944257861a03942498f5500c2095c39180b103461ca606c80e503f20164151807b04ce1edc3968ffb0b7a404c7ef905d00ba41c4236800300621044256845f1b661ca43e046ff834603640fc8059054601ec133901d0f6e1cb47fd8dbd0b7a1bfa391c72304aa35f2249cd731c91)) (q (ReplayFast.packedGroup 6 0x36aa378c14f0dd30cfc0aa46e183620c6c09c46b58996151c2b6853c898303fc0db818688c30f242818064877f00dc04643bd830e062c086853c877713ec0a043b9805e017a1dbc5bb0dc10ed601181010206103c18ec5d50bb61942132c0c103c908b67fc8357013e1c820acc2bb05c1028e1ea83d30ca1027e7fd904a80c3018413281590192028c04f87351962034c06b80cb1c0639f468f8dd7045a093471c422d80fe0edc116430d8e3e434a116c1f31cea075c6ab8da283af0c6c18e8fb90455027e0ac80a101920994030822d01a6035c065809f1806372c6f48d0b03ae351c0239025061a0a442cd83b502ca07a20ebc07f03ae0ede15d81bb2181075e6f081d71aae363a0ebc31b01ee1cc47dc8138813f056411680cb01a6028c064826500c2027c68881d7076e34bc69343b783f20d5c825872d1fbe405c18e8e3b1a05075e67b81d71a4e06ec1db82bb005a4264362806304b6422c69941d783f20d5c825872d1fbe0c746ab8700813f056411680d701a6027c05080a30192099403081d7077234bc71080b1049a365c6fb80fb005e0eea1dcc1d702b208b406b80d304ca07e40518061077238441ab904b0e5a3f7c38d831d1b2e03f40ad80471f7a04ac6fb82fd005e08521dcc1f9204a0a44133872d1fbe405c39883151c4a0ee41de816503d241dc2cd43b99d5e0c746db41d782b208b4132806103ae035c069809f0142028c1dc8d4d1c4200b407c83bb85760ec412d8e27077e018c1dd86c51b2e071484c43bf80fe107470d86f121810eee0fc805900c61edc36285bd1fae1ab484c813b0786030c27a840e8773035c05080a3076e0aec0dd90990d8a01fc1dc80f9005a018c860841108c206ec1db82bb03f236fc6db9039062a0e641aa904b1dde1cb41e18fdf202e04ec7fc84f50b7a102a1dcc1bb057643046bb41d782b208b406b80d304ca07e404f80a300b2075c7088d4d1c420d5c07c802d0981075e0ac822d04ca075c03043b5877e0eec34c41d78192355c06480a301ae0ed404f83b901f200b435a81d701463f6a35ac1f900b20d5c260d04b0e5a404c80b86b500c63fe41e184110b7a125623e8408877335a48218d3e876b07e4757835720961cb47ef831d1aae36da116c061045a32aa135c31b0f9108b60ac80c904ca0184660822d04d6096464480cd193a02c43748c928633130c136426b845a096402380c90762125464e80db19a2093465281f90146032404b845f04ce231c664422d83f2028c064822d04b23bf464480cd193a09ac393422d813e02840518259191e08b46f680c90146028404f822d193a03e40fc83b506aa0aec1d883b919261f2418a83990392335418c8fdf027613ec669431981463362116cd5b194a00e40dd80f908c2324c66981f900b240e468d831f06320d54825822d0e5a3f7c80b86b502763fe42d884c109f61eb43cb852c99b31cb41334cd78b7a3c22660cd9b04ca0564051806104b207e4660835720961cb480b8e3701fa056c3988ff9062a053406080c319b2096c66b4cd98b7a170430d8cd89c771cc418a8e249b3709940fc806102b203246cd825919823e846474e3783f233046498357063a3de48254d9b9b3609646f6cc8f032232726cdcd5704b233048218c9282b305641328d9b1bda0182703c1f320d637f638f822a9bdb093471c81f3005e41ac6edc6c71ba71c6410b4d9b82b2018412c8cb082b309940308d9b02b1373e244840e9b7f356c7224dbd885210226d9c4710ee5366e1558d9b0d8a07e483e4da781c63f626cfc1c5018d366e8359071049a096c72584251c8d35f60ad812a9aaf06e46ab47019a061c0469f4d57877a42ca64bc2bd05c1075e1268e3e82b30994030815919560aac0fc81d7016a03a407180ed191232740c981a31aae324c0588c97191e0d5407c83b49aaf068c15d82ab03f203ec1da83551f8d346e15d9039062a0ec41cc41d7855607e412c81d70e4f324c1dcc1c5076202c464b8c8f06aa412c3978fcf077242cc64e41d78556075c64486e9193a064c7fa824d19491ba61d881bb04d6415c77e41d7876203ec0d582ab03f21c9c64e81d707621c9c64e807f03560aac0fc807b00b206447de8c8f194a099c0238ffb012e41743748cd108be355c664472783560aec0dd8727037601fc15d846d018d325e0e282bb07620cb41cc4727855607e403d80590dbe1b8c80b905f1fd109ae0dd83b705760aac0fc81ab01f60ed41aa8399062a40e20acc265055607e4030815901d2038c0768c9719823274644826b06ae064c1da872700061b44045415980c20564655c259192d1f2602c87c90dea3eac398415984ca07e40308cab1a36056412c8f271981056604382ab03f2064c8628c9d1c2201041ab904b0e5a3f7c38d831d1b2e432c0ac824f025637dc17e906e9a370aac0fc8d7d04b233041ab870120c6412c6478c930e5a346c7124d7d810e0aac0fc825919823bf41ab904b0e5a3f7c18e83bd192606e46bdc15703c9346e80b86fe9957018413282ab03f201ec02c8cab1a3609ac12c8cc119120d5c03f904b0e5a3fec7ef905d063a11b464980c7038e335423c88c919b1355e01e8fda9a3732ac13282ab03f201ec02c8735198232241ab81ad00fe412c3968ffb1fbe417418e846d21ae324a655c061057a181a135c1ad03463842132c0611ba6) (q (ReplayFast.packedGroup 6 0x1f2606f87c8a2d7131429f5169838604d2068c0d108e63c8a8b3c651079a45962db80269f3f19647cf869ca2c70f246285161878a110a8afc5cf21d135ee0dc80e11af5457601e841507b5456e242853b0b0145662dc84490c053a0e0168e82a2af07fc11f515584ee0a5a2e3c60f0d3e1f6c3a587ab064218dc2e35061a0c205fa8a9c7190e414546025809483cf079c79d81e4a29f15441344f779eee1a7289bc033226d453639090d2a2971af434151498a7606228a3c1a501b239c28a2c3151c9d450e0cb81911a191c7638e8216a24b0a9489251418362445a89fc54b08cd44ee0cb913aa27b01ec0fc86b0a277033404551398cee0cda89bc1970de544d618d87bea2671b1402e51318ace1d8437b512f83e608aa896c65d0d013f460698fd0a257035415287731ce21b14001805ca25307e47894fcb9f961b1a893c5c121e93fe61558ff8a24b06c484a51238faa40d2890c1a503b9447e32f911da00a3db208dc11b20d5446e3e291198e7e3db288bc2b121294456307869ca22715446d551118cb21a72887c44b0c05443618d82b11ca5442e0f990faa2130e047c84fb383563eca829d0530d05441e3a08f4298930b94624510584663ee40a045918b221f72881c3851ef644061d490ff8ed61f7a87ec73f060143ee1528f129eeb06ac0d68f74a1f3192c3278210a1ef0dd41b450f583e60acc86950838932420c3bf403f807e037c03950f38032007c0128eeb052943c63b88776a1df3ca420450e989161022873c5b30c15439622d90e18796114229cc539031d437e295817ea11306d415a9088a1bb06ac07d8140a1b702cc1e5804f004d055e0ab814ea1a314ec2d050cf855608ca866c1b10281432e77c85a4a19303bc2d44f679ece1d52862c8df118242f608b892e9ecf1e64297419b9ece066a85cc3710d3142de26190ad8cee194279dc6a91e7540be817843aa15319dc284501d8c6618d480e50a783763a1284dc6590cf9422e2258468a1030bbc0918312a0ff009c77584ed0242079283ec5590a5941be00a90dca0db0e141d55067810a020c3de5063819600ac791430d861a017a7fac0bf0166021403f8ff4a0bf12842d65045810a01fc00f80132089415e306869ea0a71f1439f8f42a09f07340cc504588d2119c25083eea07b0c043a287cd0d0140e62a68daaa0470e2477b500b8f8a1cfc81447f38972137a3f4c0850102152480547e38fc61fa408b87f2a03b137c180901b8e8a1e2a80ac07f01060a6a805c4c50a85400e03f8083053917262e486509fc30de410e829c9a1f343c7f04fdd8cbe400a6a5cd6b032a34a2687cfdd1a96065468750099eb61f6a7f0cfe11b91400e19186810d821f327fac4b108cd3fce2ac852e9d17197c17483011d160c8a7f7c65f05d20dfc7ba4fed8d7e137a7f5c0bf017a02140418fe99192181a7f0cd45032e34227eec191032633ca7edc1951a250836106820f0ca13f563ca87a70b253f1e2c180b5095d3ef607884ae8d5b01640f986ac9b7b0f246de4fb381f639c27d6c07d08ea1dca7d4c2b1036a1b7a643c0cf01b2321a59ec4db16793e9e0f982149f4316242b44f9983820d940c34f898cc21a7a7bfc0ed1ef306ec0634f5581da06f40634f4589161032793c47d09593c5e15b82811e2b080413f4043808601ca3eac7d50f853bf677282609ddf349c7764ecda06614ba3c8c7910d9d3ad607780e119f13ace21084171b6904c602681309d5f177c11f4e9f8d4a1a6274ec3b30376402c1d04e9781f606ac7f5813a9d23035c2378e709b7700ec6dd4e8581060b040634e8381aa0172373c41b09b61b9c02f4e8181ee03ec6734e7d85760e82373c6e7023939ee1e28e758d621b1a738c0571fb905e60d5817920c204ea734c5b50cea1942733c2dd06ee024414d4e6585460b4c75a904a9cc30a8c0fa82669cb706fc08281549cab122420643f389060fca729c1a51fc204fa727c1c106ca0b041cc4e4b86ca1aba724cf570ecd39161c48f889c7f12342d14e3b896e142c26f4e39896e142c81584df0f0e1f6a353c6a70d3138de2a6826c9c4f132c29f413581fe061a097c135002a04ba710c4c51edd386e16083a09c2313141364e0381ca12ba1f9c3d108110fae1f5801907e5026607280989bef15642c94ded8a9213142764de988961ad26f0c2eb06d914d62b085349baf13141344dcb87020d7a6dfc4c3052936de35485a49b5f0b941c283229b57130c2764da38b76009a6cdc7531eae3d0a6cbc2771e81364e2878f989b1f152c225853c9aef19dc0a385089ad315642984d5b80e210ea6abcf7f0f2d353631c83609a8f0b041cf47a98f4e1ea43c287c709be18cc3404d3f843a0c4a699c3010c6a1a02697c3750d31349e81d83aa9a3f045c0ce4d1ba01a1c12688c2770c09340e13b836699b30b9c1b04cd580f201dc668c1d3033533268278797198f1f1c3404cc1897214ca65fc07d08ee1dca65ac07f01c2031a658c54b0a8532ae0258096993b32ac0d58c9c995732ac6c681b31bc932ae0d881ad036a364a652c0ef20d932760d781ad1b5d324e0db85aa918f231c65a82b5197d323e0de80ef2141322601880d5083a017a601c5b30c050efe06783be918f0aa41538cc68f9300fc04b47358aee132c29e4727837e04140c345ab8a72067a2d3c5ab0d1e169a380c3a7034e) (ReplayFast.packedGroup 6 0xd7e1c086a1208e0d7a946d28d12214aa633b84cf05ea19428d0c38123420d7a531c381070a298a94dd1e525361a7a953c38106b54a961bf8906926b24d449f8561126d4a8e4a292a18aaa24f294fcaaf071229b294ec38525370e0453452999622156458b52978202040c3284a918cb22a4294ac1bd0b054a4e17382e514c94a468059034a36f0e047c44393a36e44421c8c39107254a36484850f1215233694689309197233428d88ca9253146c49448cf919a143c467528f8ce6178a946c9210a1a24ea945c0b7016a0e82944c3c908154a1e2a99190a50b0e141d44a918cc619945485283a1fe1a7a7cdc66d0d4a3e6a766c6630ac212fc766869ca50302e42c2527f894a1274063527d8a2624e293dc51316b949e63259243898e490a93bc6730ca245962da9164a4eb0f84134527394461d6c51051c78cb2471a663d02b198e1f6a664c513199149c610d8221004d49be7b08f7ca4db143c49b5257a4ae1cf2935d0c70f42159a934c663097e158476686a0926b15642ad89349c933924180526785c209828f5c49b23d549962fb87b4a4c7028c20752618a12497e2448580a4bb02e42c14ef59dea1a02664c65d199112ae06184aaa4b702d470d5259899a194292bcf610a5d386e1b68e1b06d1466e1be8f88a2730adc1b34f519ea21a027f9c1472271389625c8ff29513146428d891c8ebb197c32d8a8887171d741c545c78cca171a51ac2e50cbe0c82518ce251e1d28be5178a3514aa145c5224a2f9462466c28e8a2e946328c428d8a40a4ab252449085171261494e924836684f3084413c80c6954f196432f865b154d4946040808306d5493e289851d1231493648e8515126d384e7098eb90b1e385a709c58b0b12384a925ce151d6e163475e524985ee0be40134e9180fa3a42923c0e509613e167c2852e8b23156c28985912221491632384eea203440434f52438bc649062458406a47f47941c291009f3f156c2898f9ea2cf009c17b91669c231524708523d83a6164a5b8c55916e148ee1c2902a8b6f19d42db865096ef15842ac8b76a393074c8e452398ac22dd291bc64d06cd48d62598680a4671524262826d1bda0f2c02783ec96b3196432d8b58a46319cc328522f8cea459a916c549098a48ae028804d04d11af635e867ea4530e841b352279ea2426a912c05107dd488e0e98740a443146454d4d2d831234b41b5466985ca19a435c4f8786fa3e1a816d02d1dd9413e385904ea43f18348f241e383c616a290ec2e505fd486e287851916e9486690a8b8ea42f121c06352158a32484e08b91daa423012404b520f859a0a5a906c51923b740748ed4741870a1d02668c70d0ed6074c1ba8f4106ce05b41be8cd1075a021c166829aa4172e342858b78a4130f3c3ef4d2d831234b24d6c50f1359198632c86611729481e1b381c1031140b6172902ca40b021c66852039e860c041728a66a403074c4a351c186ee47028ffc173133147f631083a8a3f7251c28e891ea3f3030c1d051f78c661a825b8c55b16e147d63a98cc78cb2331a8f9c3770d4d47c607f812a898313042d451ef892e165a8f6c2e5060547ae25180c6a3d307341d54e9f8ca63a7a8f3c4cd004d416e82d8680a3cb19941c2869ea3c7082c0f64f5d870240d47ae81ec9f1b3d0c7c69034a22b179c88a91b7a36e1f6a8f0cf6d1ee21a7a8efc1bf23bb04140c451db8d02467e3e2873f0f0a467a8ecc62b07511d063a08f6ca3af1e248eb51158cc244528ebc51709bd47561298259053d360e31686211b05474e08b88c4a3a3009c17c91cf899e19428e6c1171169472e2ac9122a3930ebc81d867e9b2712dc6c946a78ca61a9a8e3c7d50d0147161c08ae0a3871e243e5909aa3830b6414f51bf894216926c9c1170cba364a8dec4a307ca11aa8ddc50f1f1d446e88d8eec9f1f0b9408b8f8f1dd946e630e869ea36f1f1c81a4f898c1e3e228dac1b7018d46ce7ab8f6ca363014414f51af8bd62e2a729c0571ca546b608b88bea357074c0cc51a980e205aa8d3c0ff026546962898928a3470b6c14f51a1a08e1a7a8ced19d0b12163c60e519f9f0a137a8cecc1b0b1a31ea8cdc5170a3228d28ccc51911c1420e06b90829c8b199472246f3819a1bca0bec0d702f93da606b8f68a30300ec8c05137819a44da7d4c0591f51465e06981d89f8f11fc7e34fa188e23e820ebc2b103ad0ed624583b4a32b00d4046513d80b244f286fc1af21bd422e2a5908aa16f195485b43bb83660eea7d3c02f1f4d3c9e0788f269eff0aec7bf417981f605e229ac4bf0a69464e15690508ad706d42b547d180561f428b0c46f22c1456e0e1915aa293070c8a4513b806644ea822c54f2089055e0dc8156990f03546434eaf858e3aba8c8c3851ef5463e0728096994b06f465247b981961ee28c1c2eb230514e60e185388b57070c2d544f1857e13c28c6c0490449462e42d918980f201ec66c5187891a461616180c684df09bc063487990f237b443b518386e60d9a8c0c4db023d45fe07e801500460fbc88983eca2fb3ed402f4701805a1c0204dc0e5013545ee246917983921602867c1f9219d450e02681329a97352c6f14fdba2863f6c6e651778a9a13b28bac0f101da169a2f4c5e90bda2e528b9ca331656045c4cc5171966e179c59a4539821a14e28b7cfb9027d45b60f982b10455))))) (q (q (q (ReplayFast.packedGroup 6 0x18642f14a4b8ca6195c52553c18d261a342d284270d261a342d293bb2782136c9f3c42d18d54f06349868d0b4a161c0388411277614843c786cb085a31ac5dc803b00c5203e0ef93bb0d261a3432a93c127ce169424f8ef9085a32d40408c6b179a302c26d8195101d4f9e0ef92a30c7e122406393e58106021430453c183be4a8c349868d084e0f242d28489196a4f0406353e38d261a349f0c1df27bf15d42d44b5f8d261a340ef81c90b51292e52586530caa2d7c08b89b0a7bb197c69353d7a7a2424a4f2c6530caa27929ddd3bb27ad4f6e0228ffca7b319547fe53d7a7864f5c2f693d4a7af195432b851b22e54f5632a8b2aa7a7194c32a8b6aa7a318f432081bd037214229e7c57321954f362f3894c8fc7195432b87e2a7774eec1ff93cd279e194c5ca53cf8cae4f2452b811713814f362f393c2a797140c2d453618bce4d829e4c655278f179c5b453c58c7a19040a28509037a05aa9e1c6530caa195c5b58a59022e270a9e0c6930caa004c042846707e14eee9dd93bf8cae4ef65248117135d4eee32a8b5ca5471a4c34684a703c216b249ac9352546252a1c5c2b106360e2c11853b98cea0cda9dbc5b30c091a9e2a886a6a41f0dfc77383a904c6483a9dad297004d4ece65893b1a2d214f29d7c2731e813a6e00b8e9aa75b035483552e5882e3a5284dc1111b55272e97280269393123484d4955939225540e989caa75709840388352a75312342428c02a59b070c96653a780aa03549d2c2a3218d4e8e37d906aa623195498853a18ab244427a9c65d0aaa3d4a878c54703110f6e1e2843f21e20f6a9cfc4c31b5609b40278d7c9aef130c6bb539da07215349cdc04f04d94e6600780071ba7374c390539781060b0c97b5395856208c29c9c47d08193e06773837f1f014e462a884eaa71f43fc83650c9a19216929c6d38d17fa065c5df538d832a06445e0538b99f635240c98d4ea71333fc9c3c6251a011ce638a8738a70b00840955383803e0fb29c0c0fb02754dfe94b812aa6fb083413f537b83820d941de53798a4e06229bbc47b095936360d38d8ca6eb082497853738b6619429b8c42722c535f607e8d7ca6df02d406184aca6d300549b4536d85d20d729b5c1c3030d341e03d80791a0d39960fa8e64a27b0aac89e4ff199e233ac7f88ceea6d3008c1f65367804a008c17d83cca15706948558138a6cb16f49b1c1f321a5492e22984ac89ef036c27b4e139c26492a960c10525814d865c58b690a322e52485c48307a2103a45dc90b03a622ea8a6c4790c2944f689e914ca6bf112c658535d82b64d6e07e8150a6b307140a944dd89ba1afc896535780a208929aac6a50f694d4e3159102a6a308ec0634cc78a26331a9a7c37306254d360889176a38712dc28791c309bd4d2e2428450a693193c3248508919f233c46953478aa211aa9a2c2d922a9380e22b8e02a6871a942775235962a48d458150098cca40247bd46b7878a00f435b4fbf83763efa843c055210d4d062e98dbca67f06cc27d9280a1430724850533d81060afc063533b81f2068c0bd420f84fe083c30153398b1606a48cb5337820a4522373c02d0dcd4cd60d5813aa667136c1ec533181ca11ec22b80970032114298dd31b0ec945ae2a4916aa65f035402f532d8d96017a995c5b31a21446688c87d8a6531c2c8d553279ee23d0a992d191264743fc959532186fe4c5a98fc7cb0f4a18b42cb531d887a180a98dc751262d4c6608b8f6ca62f0b9c1ae53158aa209b291ac51924694c4e001813aa623152434c530f9cea017a7f6cfed0cf94c36174837f0641340e1ba8d02a617344413b9236a06f07cc81b916ca37f153c8df515586ea45528cac0cf23294c262168f26a5af151c96b415781fa055a886c05922191cee02b873a9eeb068c7ba50998556426208dc0d302354c1e0d29280a60b105c018805ea6071c94365805d000a434a7d9c0791f654c062a685aca5ff010403952fd8476178a97dc1171e854be61bc8698a5ef03bc81052f59f2a3d667ac8f429a4f349c33f509b857a3d52724ce4925651f563ea909aa5e715647bd52f19932378c6ea91171b214bbe03f808508d14bb604080850a854bae1f9849508c54ba60a492b70a114b9e1208336a5cb27ac95552e38c8e192408752e1848a0cda96fc23504214b767e286c68bbb177432852db8aa616a296cc38111c92dde26284c9031d2dce5bb8b7317014ad695a8b20a4b319dc92c52d78ada389a7d8cfb102394b562b685a8a5a7131c13452d18c6a1a828e7c673239d4b3e040808306d94af604292bca59b07241b449cf870a0e044e752cb87020d72856c4cb21594b269478406a58f43b42a052c5856e0af430244ab816a12aa961c37d1ded4b060df814ea57f06fc082814ca57b0f2c01352bb818a09fa940c0f702751eee05a92808a531d443dd852906b94ae66ee83a71b994ade24484089cdf38c46718ea51b8a1efc7374daf8cca36ba95acae706fe2aa2959c381075538be7178ebd074e3a8a8a3c0fb228d4a7633a89eb0ca12aee94e8abaa5630ae42f152af879243ba927c3c913e54936927924ca55719dc8e749f385da0bbc01349eb85e64aaa4f2c9e513e6145c4f552ad81861022955c2f5004d247648b851912393bd632c8ef49eef19647bb512b80b244aa55dcabb071229da5b9c55b16e5) (ReplayFast.packedGroup 6 0x94c0b08c6b18ae307c61f8c2d17f6104c15280d903e64c1c63b86ef0dea3f7c3458fff1f561c4c2c385a9232a434c8908bcd0b7a02540458e548237003c9dd811b04be31aa08dc09d0caa09e2045c06d0c7a1a54320825f04b205a40b08c57052e307c28483a7091231840e48e84801f02749dd8655023a022c00789e10a42047404e811b0116003c4f080630d8a3f2432986550bf2092c12a825b04f216f461a8c250b9e265c9b149e188361084632400f813a047404593bb0ca6003c20d8c6b0bf2174c2e7825504b616f461a8c6d184a313c87a871f1d05003e04e811d01164eec32a800f0a4331ac13cc4db1655003e08e809d0236018c365878f0d8e1dbc3628fc908fa022c34a86530caa17e42e985cf04aa096c2de800f186a136c290858704f1003e4cb90d3001e07cc9998c24932f0acc1528c588dd707cc0bec2a521a5022e08d863d0c8205f4045815f09e614248b146b18d8e3ffc89d408b8caa0fac22f81110d2605ac229868d0c8211f48b18461278a16a429e84b123ba03249c6805d0d8e1b2c7ff871501162f0499c8bca82fb19541f5811b02221a4c34686530cae4f6400b801300960144233808907e605f40b585ad08c228bc13786b1084230645e38c75035244da358cb29022e265a0bec33f277618f4320815f0a1205f421080630d8a1b1c7e48fff0d6230b42e7825b185e189c61046b18dd609142e98eaf0d62315a375c63f0c7a1bac13089c90bc51bae2de85cf04b61ac461890f518b11ac68ca8627179d05f62de805518ee2fd46138bc70ba6173c07b8077019630e463c805d03e643d49cc8e74823b027408e817d175e136c5d2865327762ee42fc85bd02360cfc125825b174e2eac02c82a503e6434c3908fff27aa104c5d986b1232a2e6a358c47d0d261a3407284b1095a115c5d8807d078a1ac407b80f9173e2e840af93cb1cb509e64f084b10952024414f417d823a2e9404e865327762ee42fc85bd0caa092c12d8ba717560a940f990d30e423ffc8ca8b9b0096410208ed3bb04aa2ee208dd3bb0caa00a4016803b177241045d7409d80e20474088816b067e05f413c8255013a10b49dd85f516ea1a4c34685ad08522cf43758c15184a31a413781a902352dd6349868d0b5a04440b5865509b62cf44aacb6504df46745ba8c18813b01c408e817d04f2096c12a85f5067e04440b58feb08221a4c34a868d085210b42d68b3d013a118c4858483278a2ff44aa8bbf052e0244137872697fb307460a8ba3183200ec6554b3d8d2619042818f3d1cb6242c2a1409d8d26190404e853d23be2cf45dfc19116ea2e846028c09005a2efa59ec6930c8214f432a8c1d182a305c5fe852b1679027634986410b4214fc3939155013a00a44aa8c1d17463064655d19d177f11c484149558d261a342d6865512aa2d945bac58b0b1e31d24aac6930d1a16b432b811712a909e60388111067e05ac9dd86930d1a19543208c1f04f2064460581bf1cb647741fd850307ee16a429e8e030876012c525c45b07e109e620893bb00e22ee401680630d961c54088816b16ea140c13c475d88be32aa13cd3bb183e2ee4088833f02d6195472d8a4b1346302c28c81a3232d05f6038811d08224eec13c802d00c61b1c7ff817d183e44ec5e6417d88224eec038811d02220cfc13c802d00c61b1c7ff817d0d2605ac320875d271a06fc72d91dd0a0614f23aec02d0caa1d7426d89a88ebb1d74065808a8ebb10a45e242798d2a2ee45d18b9b04aa096c0cb829f12ad05f60388111023a0cfc0b58411277600b403186c70d963ffc7d7871504f24e343ae80f91b762efc7b98c1f101e068c0be8c769ee717d4281890a977f00b420880630d8e3ebc07c8dbb0d961c545ba8429177d09e60888feb037e396c99b8727020a0fec1fb8279183e2f340cb8b7484f318fc32184290496095412d8053085a03cc13c8026977f31a499c8c1496eb320499c8c1e901f109c9f3475d97fa44ec5df411da77e2dd419f807108224eec2448503023a136c375802d00c61b147eb875d18d62fec21380f7266a2ea463b8c0b18c202042be8f7f1906189c62b475d882200b403186c51fae4064214825504b62fcc6128c4f01ee4cd45d48c0118b6393c7308c468dd72ee42148bae823b1bac01686550cae290c5ba93bf0a0619541ff833f08221bac03186cb0f1e148c3ae880f277619fc3e6876b0f861d1c3638faf0d8a3f5c9e085531ee603dc09e8ba902393dce5fd842d04b62fd43168bee975306c4940411d85ca073432a832301ee04747b992348dd701c45ba93bf0a060cfc0e6841127762ee45cf8429085a092c12a825b01ee2ebc5d98ba7174a2eac06e93e90dd63ccc3c791810dc24cd409e8523175a3bfc5d093dd1c9e39945d453e983e60a94392822b06364fa45d653c18caa2d929dfcb750c7a19040af850896eb19545ae880f0ca62dd428c8b78901f104432a85872782167440793bf0a421e343c78fd70d962d74038843b08220cfc281825b27d62fcc5fa8b9f27db035c98253eba50206c4050907117662eb45d593e98afa189c5dd53bf80e24f042ce880f0b0e104426d8baf18ca00b403186c51fae4efc28193eb17e5203e9e0859d101e161c0388411277610a45dc8c77005a018c3628fd727d2140c5fd93eba50202b484153e9818a18fc31e86ed0476)) (q (ReplayFast.packedGroup 6 0x17fc67781f920a1091ea1982470df3036406a855f99d24f2c6424383a07e33a2123c2490abe33cc1538c85048e1b3435d943d19fa404c02a94390df23f5ca178ce907060b4a2afd4391fae3c940d081c503823394740943702763404a0f8eae870706840dc81b703764f046728ce71d0233cc1c1837f027601e40bf855f0dbd50e63629439048f512467f8247048633c49d68ceaa89350cc06a9447a0e251162128cfa9e4b0904792544380ba018c06b841d19f250c67868cf49e4b33ac7929432a78306e40db94309e4b0924642802f062a035402e86c51fae51041978ce51e4a50bc9e08ce6a88307140e09431a8623392a1fc32b19e550f60e481bd285e33a2a1dc24b19d950e61248c84a86f09141258cf1286b189467f5433848a33c2a17c245285d50c63958ce6a85f33c46428cf3074e0a9c069942d84824e8c675542b848a5082a14d4250f81509e7d9942589f633eaa11c7e7018e0aeca10c62519e1507e2ef84f5004a5076245840ea83707140aa50d781da435aa0cc3c5087d505e2188cfea82b189c67853cb84920eee9e58cf9085e0eea9e5c25f279633fa1ddcced282a0eec67781f901ce05a4021807319d6006401490e90b7a374c7fc54159a02097c67f86252789504e12d8cf084af095c09f43bb8916039c04190a7058633cc06390d7056206f40db8ce519fa0c6c74083bb0dea3eac89793f687770eec67d54118c4e3402a07c1b100ae0c6c88286df2022405c0068232a20b00240059104a1f701ec0fc90faa81b1c7c02f540b89ea498aa04c6c91a01501e5de846f08e233dc67e92a5121550161d8857c83fb0a8c9d181fd2095500e2818cfca8033be49ffc62719f14fee0e485ff18db31b42c24f63848233aa29dc3650a7207245de93fb19ee022429d8501031e18047b153fba7f60d9429c848903923a145de8cfb0192015c237807d218e1c54041858f03ba0e947cc8e4f002a008c9fec5b325394fee95b80231f314fe627a82b301d611f492a93f90b824fa292ac7210e4a3fec38c8f33027e04ec18d800301f63a04679825303823a14675925519dd4fe687a93f784a633aa9fac00d21a54fce2de861aa7d703a4063538b82c24faa4e4c46f08e211cc67b8cfd1a02021448589c9271633c29f8c71f04614fbe15282ab19e2429467753eb865e33b46428147062a02942368cfb177a0ccc194832d19e64fbc67c842120e2498c36285bd27d54fbe0a38315014a11b45de8161190a0cbc199832919da498c05185bd18a2109c2168cf519fe419436293eb9f924e529f4c25f19fd4f9e2398d00a7b3003411553d581ae017a9e7c62f19e14f2e31793c584b233c29e0c1b719d10a0605c82c105020b82894c07b22514efe6778e4f19cd44ce1188f011f92000489953bb839211fc0758e850592345c04288c8a73317041869196a71f33a407981a71a2e33ca186c00100160c329c5c5cf19fe4e3c279938aa71f06f424483ff0b0616749c5415d814206c46728503258205748388c84a71718bc67c5095a12a33929bbc3a719e53a769bb8ce90da6057c0828ce7035a3a746795377834606a46738cfd26d7140c72d53638fce188c3128cf919e20aec860508d89ea140c67e84b108f21a6c0da908ca4ab07d410a904b0b9b366c98b45c98b9a1722544c42922bd247692a891d151214744965339917222fc28c88c2a38b01ac21d49dfa38a2c724eccb0307022b324ebcaa5163e0dfc57149d593a229d41c48ab693a30e141c08a66939f273c4e889d70712277a4e7c9cf13aa0dfc4ec52a589fa140410448f591ce4a9448948e791ce23d295acabb25694cde7768aa494e729cc1c48ab49e830dd47a0531b960a264c08b8a2aa5ff448449952d98a0e1942967c14b21514b1e06a8f24a5073ccc35b52358dde3fec8c951dd808e04ca525c04b0caa292a8e9c775087d292e1e58a4aa32f0acc36d518180964f627a0cf4103820d9a89dc1df0b5144de0e185370315239e96c88e6a243474c4714d578972355c2964a6587020e145324e758b0239d406350e78216061a82ac0eb25fd2c2e5468ad106fe2c1a56acad515260dfc585500583261bca446c1d31f29220e26192308dd31ba40b548819102143c28c888c910322042898882914b12dc28784de8fcf419c3f385e711493f8603f80831fc13f6e7ed938a9ee74e3c8c847e78fce22a273ac0bf0176021404092c68fcf0d442f2801f20ce02fc20787b50d22020c03f87e70536093414e4e5580fe020c348829c9c93090414c4de1810a020c8734dbb85ce3922658c2f1259d32ae1788f4098eb02f405982e098db160c2a3854298d3064c0ec4c658d1e1ed260cc08301020dcc6f04c1787e612542334c15804a008c17d44d180461344658936b0a7930261ba828505760db40e080c6980b09dc1ba915517fb0a745fac0e3012d2f3e1c0928325652f2e1c0931b25652f06349868d0b592efe82a87b880d3105c0344b758bce295a59ec3b30af92ca606b80d518a51cce84e85e28a4303dc09e422f83e608ba242c485091a180a13cc65f200a487208ec45701ca4dda08dcc57185a2f343998c3e801f003c04ec6550cae4312045c63d0c8215e40a5850880db1a4c34693cf018d003e1a6800e80d331ac02893d8801f003c04e806927b2003c034806d013a4eec349868d0236097c12c81690492) (q (ReplayFast.packedGroup 6 0x9449e58ce919f6163c24c877f0ee24574675824f279d06fe033801901d601cc0df816119c906fe03383c919ea010c67d841921e6122400f80eb018e0a8400c8073279633a412c834d06a233c45768b3716560e9c679850f277634049e58ce9034a09241298ced19d6495489340678912010c95b806719da177c2e98d0119fe1f9c3118cf901d64d42033d2b7279633a40df8cf900ce08a467f85cf1a020acc0fd422980ce06fc67c8489279633a402187e703f60a8415293eb19e107ee95b85bd0912101c27a850319ca06940eb8cf304a244a47d98cef0a76339a033c1bf19f24f2c6748489080e140c67281a509fa13d495b85bd00862ef4057847308de340467b831d010a075c6798d170592095c18a83a300ce49220ebc31b22de4e520dfd3cb19d21224203850319ca069427a92b70b7a010c07581bf1a02457c9dd8cff19e61f9c18d80c7027e0b0c37a8cef1f56433a0dfd3cb19d233940d293f8808706841238ced008633e412881d7045232149e58ce9037e33f40e381c9038633946798ce71d020ac418d80790e7612440fd41bf808633e41148c85279633a42c6847104a2091c676805903420eec67281c5037e33cc67382b100f2431c38a8b228777010c67c8471045232149e58ce903ae1044128824719da030c1dd81c119e60ac418d855f0b7a10341f984f519ee01f472943bb845232141238ced07760a949e243bb99ce010c67c847104a2509a114c1d7008633e42108cfa83af010c67c825103ae11c467e822928723212114ccfb048e33b40218cf903ae11c467e81c919e6071c672831b037a33a40e18e8104a2163c0fdc77d2155075e0218cf904a206841dd8ce903f633cc0e281c1039233947408cfd0b1a33ec27d81d7027507ee0218cf904a208a40fd8c850a8a0eec674824719da01640d082b1218e1c542af8ce5038e33f42c68b2383ba1df61d393c48abf091c676804319f209442a281a10562430a2a2c04319f209441238ced00f202a467381bf0382070c6728cf319fa5094a0741fb808633e4128824719da07ec03c80010012339c0df81c119ca33cc8be86e083f7010c67c81fb095718a467f41fb877633a40218cf904a2091c67680c3095634042e78dbd19ea15141588cf3039233f4982858d03f515160218cf904a208a41238ced03421b6a255c04319f20944114824719da06848cb43bb808633e41288229048e33b40d083bb036e06ec6428ce719e601e415886da84a3035c06d855e845316f40218cf9048e33b41148c85279633a42558431085633fc67a8cfb0b82163c6808251008633e41238ced00b206842a2877d0ee6427a3bec247289633b22a2c04319f233dc1e2849923a61df2255d3cb19d2010c1238ced018602d4204840d07e600641e483d309ea33dc232807300fa0514672910d19e607040e48ce70a8a33f42958b22845312ac1238ced056208a46799051288112ae2de80c319f612ac67a8dbd19fe4cd40009428895700c4a14425180f601f4a0f8cee83af1bdc3c084988087010c67881d704b23212021c1d7190a10bc0eb8c8504a233fc06180b50962161c02186251a0212ac1238ced054a091c67680c30182094c67581f327e6434a255d3cb19d203641238ced054a068406180b50e4a1c540ee8cfb074e33cc0b081c919ca33f427d9254808702d41238ced054a075c6428073008600640148ceb03e6335c6e990d284a3075c12f8c8483af091c67680590342075c67f84ab19e606ec0e281c1039233a46728ce71d0233f40698079085a3c941288f330f8213d412d916319e233d415280311fa509460eb8cff095633cc0e48cfd038206ec67480d3085a3c946738079048e33b402c81a10d9641ac6758251218d3c9623c84751a023c9467b4251848e33b415282508957075c67f84ab28253c961e8915e895712ac67281b919d2034c0e38cfd03420e9c79281dd0b1633ea792c4ab19ca06e467480d3037e339c03c81c719fa091c67682b100b20684388870f1ff61dcca178f251a0112ae1238ced06360ac40eb8cff28864f0467480d3226a381c25554438dea3eac1238ced0636075c67f81a1222e45b406a84ab99d609461288cf083af091c67684ab01a633a40dc81b7037633946738cf306364f040eb86f51e6600147d586cb288616f49ca50519f6a41c2255c4ab19ee01f48288cfb266b091c676943919fa109483886c520263f5c7d48cf3038a07046728ce709f63a0499a44ab848e33b482881a1095610442138cf500625124680942928970aac2ff8ceea853091c676805903423f4c03c8ce7037e0704a14544985664e62255c3d1048e33b42f280c307e63cdc2de84ab19ea00c420e805f0d8a3f247fc8cef287b16cc2ff85e28957022422984ab20720faa828c0c3016a0294a1c8cfd08ea33dc8288411083a492c67a5051a85e340405290510d8a41c2a1cc24719da06840e381c919ca50de88b8cf2a85f0294057824719da068423c8cfd038e0724a14d09519e541467e48fd7015e091c67690510b7a3fe4869823119de0034a178ce5063633cc0dd81c919d250a467e542f838e33f423a941f8bfe33da828cfd7203202941238ced034241446798f2519fa071c88b8ce4a0a306ec0e281c1039233a46728e8119fa1f0423a84f5121633da792c0a5015e091c67681a108ea33dc84a81bf19ce) (ReplayFast.packedGroup 6 0x3d427a813c8bb305046788023177a103c18e94108a77027c67280f5027110e604f8ce501ea06c409c42b5861a3c020a0c09f19ca015c00380f500460ad415e82b905760adc6808ced19e633bc0d8807b02821b7c1288cf9087210b467f85c1219e3eac37a86e08873101c20484f50b7a43347dc90ce856b027c672800701ea008c00d8043177a031c86093eb019203b467c8c8519d2069409c873b1e6601e400086cb19ce017c085810d0822108c7988cfe845b0914676417f88de34042828cf682833f7c80b8141211e433a084c2c70bbe041e11f840f062a13d486e4105863608aa04fc00701ea008c5de8105020e0424673807902fe14ec04f8d01057a0b2416182c719e233cc6778ced0df20d5c02c822d0d5e33f43678cf721be11d47e1422d82fe027c68082c719da0b0c67782c919e6041467385bd0459027e0bf82b519e20adc15c8cef19da027c39084390b7a3fe221cc17f056a33c415c8ced00b214ec0828ce700f2001c04f85d920ba094467c82bb19e60adc6778357020e0dbc0628023081e10247a6842d19fa33fc34d85c115c9027e0828ce702fe0ad467882bb19e60adc6778357057233b40fc8007013d0ad621c8ced020a339c0bf82c519e60afc6778357016e010c15a83a5074e42cc67442b58df2399431282b488731be429d817f018a04146738079004610e467e84790dca321437e85bd0b82505c20446fd8df2442c9fb46e58a7604146738079000e05fc0628109020e008c5de85d70c2b104479885dda88a33fa2ebc6db210e51242de803119fe36f467a4439804610e42398cf90a061244a1a44398df205fc0628109020e008c5de85d7190a18943138cff19f210e479845d78a7604146738079000e05fc06280230a06103c20385bd08221b6a29dc17f018a02dc0828ce70212041c011801b035e06b467e8cf31a2e34040218bbd2846140c67f8f2f081d05fe00d80430bba031c0bf8ce91d6a1bf468090d7282905fe37e8d010036010c011817f08f211cc1dd8cfd19f233c42818c51280247ac7e3417f820a339c0d1853b0dfa340400d80430bba031c06485d719da016403c80070dc61e8c0bf86148a771b9467b86fd1a0217742eb8ced020a339c03c8107000e008c2de85c11216102467f8f4d1b7a10b42188cfb19fa33d467c853b190905fe0828ce703461bf4680860f0bae33b4003801b0086177406380c90dca33dc37e8d0102fe33cc084810700462ef48948cef0c0219449b1850719fe174420746e58dfa340423b801b0086177406380c902fe33cc2eb8ced00b204146738079020e001c07a86e502923d341d18cfd06aa06bc7e190de8dcb1bf46808477087a006c02185dd018e03240bf8cf30bae33b40828ce70212001c07a8023081e16f43728c6d19f91bf62ee861b177a041c084831c8dcb016403c81af1e02431c18a8fcf07460d5486f45dd8dca09442ee46e582fe33cc372832d1d391b96241810519ce175c6768cf708da01e400380590dca1de437e852b091233f237ec46d088105fe0bf848b02fe04240838bbd063a1bf2116c00703f208b237ec61b02fd1b3ea0e85fb25b11abe281941c82ff006c021817f0192094406385dd88fa33e20bfcd01020a339c0d685d719da016403c800702fe176486387a10bba13d40828ce7035a008c00d80430a0633f467d869b0ad63e84293852b19f233dc24a91eb0b4117760828ce700f2001c0d685d719da01642ec86e50ef21b8c3d180230bba33f435785c119fe242c205849119ee10a467c852b22c233d2357c69b000e45322eec0231b9d1766083810508f211dc67e8cf71e9a242a0bfcd010bae33b402c81050046006c02185d90ce619d40a9817f08da11e42398cfd19f2160c77c8c5082ff16f46808ce7035a01e400386e3218e1e8c7e787150c2a1a6c67e93a9035a03d400d8043018e16142c185270b0e07840bf8ce9070207722ecc109020e2ef49b945d7865e04240838021177a08fc16ec5d90bc2194215accff048633aa003c007177a0ad467b850505ba3402282c02300423abc2ef85fb05ea175a16ec2dd000d0ad60038505287e0bd40038023177a0ad41568d0119de177c2fe85d7a55650722c6c01b01d6424a282c43d000e0a84010823f1d5e300a16ec2a9286502ae2eb85dc800f33b41558cef056233cc16e83650046006c00a92490d9e0acc680802100862ef42fe800719fa02ac26791d10a0a043a055d3fb09a61612003cced055633bc1598d010bfe33dc1588cf305ba0d946738355054a33c4021801b05421b3c9f58c851efe33a42af8cf9015e02ac07a80230b1a14ac86f86fd0e06404c3bc87610886159c00384f5248210440df42dd99da0a94678804300360a8436782b119e6031c1558cef00421abc16e8d468d9f33b4159848b1a01157e1598d01008612049f74545836a3a741968cf28a7701542c4847104a21dcc3bd87d2892310b462843bb88e611dc67c909119ed097623982b50dbd091e208858f04a2091c67e84710931091e12782472821093e3178cfe848f10442c781cd04a2123c24582cd0862173c6de8c8501e633d498286cb0d9e1c543c08247010a4e3c68b937703b9091e1288cf708de1262114c48b00860af49f587e704ba33fa0fdc2bd204106fe069805e80cf4fa403383d119ee0f2467a83c3037e33e42378cf9082a)))) (q (q (ReplayFast.packedGroup 6 0xadc67886f91912175c36281b11f9233941188233862a3a72114cced190a109c67a8031085a33fc20882291a021704119943519e20adc67782819ff23f243628062846710b467f87e700864304a10422987a210b467f87e7084e33d4642847d008607ec6788c890d8a3f2411485ff19de4fcc7fc4229990a10b467f842719ea010c3f381fb19e232243628fc920261be416482c319e633bc03d8ff90e6216f418d8ce50d5e33f47d480a5990a02942138cf50062104402f86cb0e2a1b147e480ad015e10b467f87e719f6001c02184791a0207ec6788229048233b411982c9058633cc67790950e620c54369825799d2162c1d381dc8467010c2168cff0fce11e468081fb19e211d467b80a5084e33d4018841100be1b2c38a86c5015a33ec97b8ce90b1617fc0ee8cef074a0e9c84c8cf2845307ec216847d04c20b1c09e41fb81e207ea0bfd11719d9019e04f804300ce0af485f409f800e0074009801f0fce33fc2e7842d21dd019e6748c8519e2019c676809f19e60e9c64280a5015e50b209ec5df0c35027e6748c8500ce33b423685df1d51019e03380a5015a02bc02187bf226a0c54679857d07460e941aa809f1d02339c09e858703ba1b240a0c7150b7a4c0a09ec0ad08da160c8bd84f50a4e41843e0409f977a0d8c36485ab0639019e16382c919da44d467940078282001c67685df0ba63404a158cfe800f05fc64281410b7a04f418a809f19ca008c5de831b000e33cc05081b3034a06ac67e8ce919ce12241d9810b021a393c6778ff91f921b1430a9070800f008c00d8015013e339409e831b19e6001c0a085bd00ce05fc6428229062a010c1198cf107620e6492490c119f209448948cef1c9e339c0878079099e3c4c36d81f3082233ac14084068467027c672817f190a019c0a085bd000e03d401186f90466122c9818f33027613d42038411061a1b6a119c00700ce05042de809f19ca04f418d8cf3045234043128cff028217442e58d01027a0c540118015003600840218bbd0c4e33e424891d1074508a615d82c119e233bc37c912882ff04f404f8ce5046608a4021814100ce027c67293cb19d206940bf858d19f209442de8bbd04b2094c12f8cf119d633fc885862500f2340467385db0baa3d920bfc5bd057608ec1608cf119da33bc37c90fa80cf05fc642813d013e3394033823399e60c6c114c24919d9019e0bf8c8508da050400d804300ce031c74282c9276d019e03780eb00ce33e42388cfc82ff05fc05280ad08da05042de809f19ca001c07a802320e2104420384f502763ccc9818ced0ba617720bfc05b015a11b409e8315013e339407a86c51fae3f2409d84f5045233e4237847308e2272467b8d0119fa05fc676831b046633cca0280f28453008c23680f5015a027c67286c51fae04ec27a8407027a010c2168cfb19fe13ec67e822919e2095c253858284af1b147e4846d028208cc67685df270d08ce0a085bd027a027c672804306363fe46798e8519dd08a604f8ce50036010c12b4141813e339407a80230282103c20484f5045233e42178c85046602b4052813b1f6a1412119c023028210241148cf9085e32142138cf50062027c208840f09ea339407a823319fa06cc09d8f330d96018a119c22919f2050409e809f19ca006c021823319e2095e69180f119e6427418d8cec8467008c0a08409045233e42178c85085a33fc04f8ce50036010c37c8233034a06c46748cf31d6a345ca118d008453050404f8ce50036095c67e8229034a06c46748cf31efe33c421cc627281108a60118141081e027c1148c8504a2102420884f519ca03d4123d051027508a60118141081e33ec20484f5013e339407a93cb086233a467f81a50c4604ec68086f704521e041238cf084af094424780230282102420784cf09ea027c672800701ea154c0d98471046632149e5843119d233fc67d85090b4e39c42c5866f1146179c44e4233804605042048411081e13d404f8ce5000e03d409d8e711e6600049964141813e339400380f508da1224241847d19fa33dc67c81b300fa0944738809f19ca1224a128cfc827b027c672800701ea04f42368489090611f467e8cf719f206cc03e8251284a404209ec09f19ca001c01180430872101c20484f50b7a050467c813d190a4f2c2c68ce9034a08ec12b8cec827b08cc67886f9004610e420485bd080e001c67d813d1e661b2c9818ced0ba63c0c67f4233828233e401184390812006c02180f103f6428c9db4141804610e420485bd080e001c128853b19fa33ec0338c850d9e04f42108cf10dea3ccc0a08fab0d9633b402f800504651b3e0118439080e33ec09e8f3308421b2c2ec453b84a2008c21c84090b7a101c26784f5013e339400380f5177a06cc238901100f244146738ced02160b7221cc41108723ccc36586cf190a14ec676814119e2176637c90708a0b10b42138cff20ca33d20bfcbbd08e6141468041418036010c5de8141057243041dd817f19f114ee3678c8508723ccc36586f51f56104400385d90a7633c405281408d9f10e437b8781279610bc6748cf919f6091c678814104524f9a29dc411000e14ec02f45d9a65e14ee002822a8873027c672802300862ef421c8cf30a7602b40d281ab19d2339c085810d027a103c2ec831d19f23ad4680842d284633fa09ec09f19ca) (ReplayFast.packedGroup 6 0x50420c7c15d19f20284245941082c7057467c809f01420d8c67682a5049e321437c805500f644a436f85bd20264fb467a83c902c643a4a084163849e321405084110745057604f80a106c633b4152824f190a1be402a804308fa058c12187e7018e0b0c677807b02ba1b7c89490130b7a3224a18415d82c611f402182430fce031c1648cf3058633bc1b18ced059606d40d681a70466104467e8ce719d21cc438f815c82c7093c64280a10df2063c2de8f0d19ea00c40eb81630eed075e12b847d031e16f420483c303ae33dc04f843e88670694674418f83ae33dc23e804304ae10cc1658e8519de0d8c67681f9013e028415280071ff21c847fd877520960d54220852702ea063a219c1d719ee01f423680a106c633b415286f903ae33dc03e824f190a027c680847d0bae10cc67f85bd058233ea236c09f01420d8c67682a5049e321437c80551e2600147e944339a02189405042cb99e606d40d38cfd09e633a212bcd01014210b4a1a41d79a02027c050836319da0a941278c850df2075c679825712160fcc208842d19fe0e3c9cc8503036a33f212bc36300863f8c05082cd1a02075c1658cf319da0a941278c850df2001c2de825707fe10b41c781550cea50f212bcd0103ae33cc044809f01421be41b18ced054a13d4a078ce508fa093c64293030f4242320ebc47d049e3214050836319da010c742942319de33fc21683f30b7a075c7fc8cf51f9200c4362932f083633ea04fc0a106c633b4152824f190a1be4021846d04ae0e3c6798e8519de10cc67c809f09223404786847719ea33dc01883f300ba10b43628cff1f9214de2e08ff8886710cc67e80a106c633b415286f9049e321412b838f19e611cc2378d0119ee021468b44918086027c23680a106c633b415286f9049e321412b838f19e63a149db409f886633f4050836319da0a9437c824f190a095c1c78cf3013e345a219c0a106c633b415286f9049e321412b838f19e6010c238847908ea33e46808cf705923f8a12bc24f190a02841b18ced000e010c5de8257029a053c18a84ff0a0633ec67e847108f211d467c8d0119ee090c04f83d11fc610941618cef0e623f24362932f191200a467a89eb245e3c3212bc0ad049e321405086f9000e010c9c581550a0633ec67e847108f233e46808243013e109439483a319e61c4c0af8256876714dc0c44233836208cc6724383805e017c36290191cc10d8e1b182c71a020284125943486c70d8c67c804308fa031c00f87e719fe174c216849486c70284198c2cd04964f3c67f430d8a8a06cc67240a1814233c20ebc4332495028605081d6857f105c1e293d50d8a1db421f42b983e600bc6ed93d4814308b405087e70086170415f8d00845f08bc017940c81430c3468087e7049e321402182b919da0d8c85180c719de02847fc8fc90d8a511a15cc30d1a020ae43f3804306610d8e3f38043018a0cc6860862319f10c363f38043057f0af48584251a8063392127d3c5049e0944680424f84be33fc3f3824f19f203ac021847d018e1be416693cb19d20b0c1648cf3074e094c7f8425184be50d2127c25f049d041e1228cfb0842122402a8043177a33c4198840f0a064a9467285d90d8a404c7eb8251020e339c040830d018d094612882c5057e0b1c6798cef1a0206c403d825c86630f2467a803107a233dc67d84210912094402f862f06c633fa186c3b319e21b3435d86c52032001c2488cf30662339419787b1061a069c67443318d8a40642488cf30d9a1aec7eb80b9177a06c4186831506620c9ca05813e861b032405b830d047e501c75a8382892302dc1208ceb0192010c195823f1dca07c40fe8cee87673d8c01780c900bd0e8e37c8792873333fc2e78d00871f33940d8909486c71b143b6846f1b7a506467a42c1883633d423e8dbc848733fca1d8cff03ae33c41218ce90df2010c02c82a504be09546428ceb03e6381c83583150d8a1b3480c8fc90d76434c1b1903f0b7a33cc36481fd19fa33bc160941e86c70b2481f8cf2848733ec07786f909020d8c1cc8cef0d8a40641c7824319d90e669e58c85090241c420d8cf50b9e36f21c7c00700863f2439883150da6339418d8cf305920ecc84c436380864e5a121c043267a090c6778e6119d50ade1e48a8883af096c67f4139895a153c25840a1990a1be467882b919da0af468085c1056e33bc7fc87250f421d7c15d8cf301a633a4050815f000e010c0a7814d09ea140c18a8cfd0d3642242b5838f06aa149c0c740a199ca1be467882b919da0aec679831b057a34042e082b719de3fe47e486c50e4a3ccc1288cf90142075c09c84f50006018c208841d22c633d2186c0551dca455c6778ceb00f60ab40178fd285033e64673418f831e339a114c42d19fe1f9c2138cf5190a0154003804319da157c1148cf7050234040fd8cf119121b147e4830d19e60d8c674939719de1cc418a831b0da633921b1c6f900aa001c02181a70582425467e85030de10c36021842d19fe1f9c0fd8cf10df20b2497b91eb1df233a41608cfd0d920ffc7e342c183523eb2140c22919ee01f4676855f190a109c67a842d19fe1f9c208847d091e010c23b8281018e032475a85d719d2069c0d481a5034633cc67e8ce519ce0cb49b5428199fe33b42e0847700fa32140188043016e508c679828119de)) (q (ReplayFast.packedGroup 6 0x197c54c833f128908a614c829f0d2e17fc23342238046006409541ff810a0b1c90b41fd894207ba0ebc1d7129224c4285893a83af075c936892c83af14648d2418f822e3e4c271417f8a96057632b92f882ab0f8c9c84153864613ec7bd414182a64b8a09fc1c90b05041e13b860881b7422c1f080270b7609f4056c44b0c11029611181290625028634784631fee11a204fc2c91ef1019e07f81888087239c47a8385071223da005c31b206d002606d8db2800f186c2438608800711146014001800233b41228002800300042af8cf9054a33c412d84aa800733c400082a719e60a8c67782a91a020a94676832b1df50006050809f0192093c642800100ce000c75a847108e6002467e8d0119da0e3c59e8cf28007000412780a5013e03cc0038cf719d202846728c85008633b400186c51fae3f24114808907e613d42de93f50f81001e0508ce5049e11dc23a8006800733a40218ced014233941278c85014a027c07980c900ba002c282800319ea3c348b185bd09ea4c0c79987c080873d8c1278c85014a33c4033809f019202dc021906b0d8a1b3480c86bb015a33bc81f818f19e502b60528cf100ce3b9477d8154814b019c00080ad0142339404f80c9016e093c642804301e20eec67c8d0108e2002467e8ced280a50da033c001062a019c67680ad0142339404f80c9049e3edc6424067862a02b40508ce5013e03241278c85048233ac0048cf91d6a41ac3628fd7027e13d436e8cff020e34042ef80671e8a029467e4107813e002467c80f1284100261278c8508e211cc67e8d010bbe041a003cd0100ce33f2002c2eb269d00060508ce502fe10cc0bf8009000233b40028335013e3ad40508ce5036633f40d58ce7049e32145de810719260b72002c09f02fe05743629019014233940d58ce7001200046768005028233c406480b7049e321400380431f3233bc7b1818f83ea07f20bfc009000233b4002809f0192093c64280551fa600a4018802f031e33d2002c00700f601e41408cee8003027c064817f19e2075c1d286fb013e03241278c8500ba0574000800483af05fc678800903ae001404f80a119ca06946748eb5036633f4004862f0c4e0e6421c415d813e028467281a519d2057475a400582fe33c40508ce5013e032405c824f190a01543b986df1fa644ac3629017000a13d483890d3082241ea0ebc0a119ca027c064824f190a01ec03c80a719de339c8a28fb682ff00240508ce5013e03241278c8501da33a40d28fb7062a0ec40a0807b00f24efa0a0c0a119ca027c0768ce9034a03c467c80c9049e321402a8773048500260508ce5013e03241278c8519e606c40bf9433013e03241278c8500aa02846728cf30362002436f90171fbe1dcc36280b9001633d40a08ced06363c0408285bd001a433427a86ec828302846728cf30362093c6428055013e032400487730d8a002c67a8141005200bc0c7cceb03fe027c059800702c70f2401341418142339467981b1049e321402a809f019200247e9400b849e32140188140801333cc0508ce50002002c0048ceb02821b147e48105048233b20a0c09f0192093c02e8c8480130284679809f0192093c6428009071e33b2004c09f19e6002467483311d6900261278c8500f2339c03e8cf70012028467281b1013e03240038043074e41ac36286cb030e45243ac8fd70e2a0d5467e87c103ba156c1c640a182c63f2404f814101422ef40c783150cee075c67682df0e6208ac67782f1045a0acc68085fd09fe1942116c1d719da063c18a809f028203241278c851c0e0934675422b83ae33b40b18fc9031e0c543988cef013e050478b8ceb22da1c8c67941d7865e063e0a0822d0086001c0a681630f3a027c0a080ed19d203c467c80a109ea032405b824f190a140c67d8cfd03523e841a6824d07423da46758cf3070e0e1470341638d8a027c0a080f119f20576064824f046632120a0ccfb19e2057467682a5049e321404f80c9031e10842128cf919fe058c0a082c0831f02842818cfd19f6093c6428cf1013e03241d187130efe058c67c84710b1212620b1c0a10a0633f467d8cf1013e03240778ce90352162c0ee83a5074e33cc196928a82bb001c02190d919e2028404f80b7177a051c27f8507041208fc75781558ba64e22050c007008605540a7938b062a027c06480b9049e32145de80a119f23ad40788ce919e20cbc1968333065233b46799263054a069c2de9132814333ec003804302aa053c9c58315013e032405c824f190a2ef421080a119e203b46748245065a0ccc1948ced19e6498c15881a70b7a0ad2050c24f091e001c021814f013e0b340af80f2813f058c04f8489061a33f204fc0a102c6027c67281b119e606ac6738081036633f468b8d0102ba4ffa04fc18f02ba33e404f80a106c633b4152824f190a001c0218155062a075c3628fc9045608c400285bd12161bb467b82bf19e9075e0c7815d19f2093c64280a10df24fb48388cf5082241d20c7c15d19f2093c64280a106c633b437c8043031e33cc7428cef03ae16f47fc8fc904871b14119cecf19f5075e0c78cf302c6057467c80a103ae33940d9843919f9075e0ae8cf9013e028437c824f190a140c67d8cfd084216241d1877f0931063e0b181b1036a09420b1c16319de020c0ae8cf90142010c0c780c70586) (q (ReplayFast.packedGroup 6 0x34c8a049899cb21edc73c495b86fe4db23ebc38106fe25da3eac9870a2e263a393d2b316160eaa35ac1d325651a2e3458e090c4a38b2345c62f0c46383a2bbc01505f5130626587d6888f1ad41a084470e4e15b42a9837509820de41bb868b0aee1f5451d83ff16b226244ad8af30a322bda4adc5e50cfe1f0c778895b2212288a4c4cac10a322b0a4adca13221228f23eaca3b0bca1f544c4895b15e62b044cd81d31685262657b89891585256e2f287d5242a256a4c4cac719fe288a2bbc68b0e4e15dc2b686b509820ddc4c48ca5095e03ac28189270bb205aa4c4c44707ee1a2c2608989043e0fc4129843a93131a5c393856d0af215dc691868b088e262421d87c900de393a4c4c6970e4e15b42bc83750d6a15dc691844707ee1a2c26084cb07e241bc025804519da0a6419f8afa8d17111c39385790aee15b41ba86b50d2e1a54729844b1312267c3458463227e10ac14582930122181c13082c71ce91a2e35a84cb0d2e4bb4393856d0aee15e4223844b1312267c78691eb0d1626824cfc44b133d26868458239052609824cfc6971b7a10b423149898506168c30344478d6a132c223837706ea1304393898906860de42b6855326be2cfc5928cf316aa2d345ab8af90a2e33fa4c4c5790cee1a5487390ad014616cc95b495b92fa26244ad89a116a2267a223c6b5088e1c9c2b684c11c052d461738b509c070de41a0891d1c05111e39383750d6a15e434a8e530d2e0dd422387270aee1022729c4cb0b664d7c87390ac9c9f0a641388e7496a3196467f903d1582045c4be4ac7942633fc51e4a3b933e2d0451d8117158d2d0e37c8a2396a2268490a8b428fab288c5098a3d14760e043ea4e27a3ea33d2703c69505ba0cda701d0c516aa2cfc8ed8a388e4f1ad426583750d2e389c39390a89bb711e457246f98df23e0a6e9cf590dc933ee08b890899ef2614568921515cd2d6e459811711f91f5e3eb853c8d6b13041bc837506ee1a5c3488b5b0d6a2a044ce8af914722cfc08b92230e822d340e692d48d6b33ec22584cb0a7a150c35a855302da374c5048a8712e6299c67b8a9a9ba746443ec873f0ea2409c50d8acd2632260267dc4cb1606264455b8a751452045c9af816d1b36409a5adcb57163e132c5b689c515c6296c552811726be480c0b6873d201a4c82260c4c12226130426583750d2e0cd62258334969f024c09544c186ea1a5c6f681110d2213041ba8ac5169e0ddc57c899d16ae36ec0e98b4c969f0de451c4afb86f20ddc34a828306a6098433b83270c021942563ca3b133e2b1c57d8b4f19f62d6a6d9c1f30d9e0412691c2d505b639d23ebc4cb1c4e1c9c3eb4325864a0e6a683d327221134060c892b299ff0e048e34cfd9322045c5814cfb83a636ea4ebcb6d243227124eac9d513ad33e68d58d1b19e933de67a811726521d52260d2d70ada130267ac381262d33ce50d8acd15b6260490a8ae099e34db41ad89291f723fe2677c38923c133b60c385428217042c0c64ceb871240aa674c3891ef52a4e32f8659152519ae548866b155128c65b98b889107048409280268e3f068c51847038a9a1c0a158c0ef0e3d0416158810489a319544414447888e1342673c07b274d339606a9070865318fc19441e38d52078a052c3790149325e0788c9699af154493a4c93a7924f4a15dc2bb1f7d321623d8e0298db064499d4c6980ee341a5dec4c327391d76072875c919b153427545e98bd2233259ec54f20bd16de17985b6811f023c8de4b2387924b4a572d13125012a26044916308cd29be301860909164612518c0cd18d12726095812f009e3842494c1ab27012466217891782ce4152370cfdf202e4f6437046e380ae06c437148e7809a04aa44ec04b0796116c1f647d388f6492a3d8c1c11d090ece0e180ff07651e8e2a686a50b490ca6322864d06511e4e1e48fcc8eff1d2c190477d8c3e489a259c4b322591dee2fa843a8ef31bb421d477783a63dca3b8c12507ce0a523b6c54d0abd1d7e3318381209243fc350475987be09b239dc60f1ded1cc62f987b48e4b15342d2471f8902027a381cd770dfb40e426186fb8bae38da0f1c54d03c51be681d92b28de3432425685a48dcb045c0cc46dd87d60fbc0258f1c8db72e240b989c68da7120425846cf8e423ffc8ca46af960e045c4ca44d388964ecc269812d009e011c84546318c12180c30ac2c30c3517a62f48515125117a648b850f1231177603d8fc08bb30cfc19c812e8baf169451885a88bab09f4108458d85ce0c0a2c4c2c5047d15ae0fc913c8abf130c6d5826d0a8b013c1ac453b8b5e18c482b86048a0f02b4325935e8a0b402c7c144e3960a0d0c48444ab8fbe1a82248c51d1f0511b6289912c88830e04815443f896e19747f644399f2210ce3ec87510f2a3e5a0c3c187031a070c29e43bb88ee50621d8c0a3080d0e8e00b80210259099605b8264873300941f74131862204c21c7c6a921710e3606c83a706ae39921c3c0f90dcd0d8e08191e6866b4ec48754333808e463a198c0e1012f011c04b43298146102a186c65713e61942165ca6314dd0b062ac8fd50a5d0afe304829d090e439215acb7317250a062f4917084af009413f82c322b1094613b83750539093e90e8f7123c9090e1bc89f3062508ce1f4914e84631a3c235422d8d221a5c9f0422b8cb2) (ReplayFast.packedGroup 6 0x1adc70f410983b2076c06c87d71d1904060b6837506ee344c7ed81d901b234941418d212326413469440fb835604440b6858701f6344c7ed81d901b23494141828d1a4207d468c40fb822204dc0b581ab0b0e0dd41bb933105160a4c148875d067e09241cd800b01f637e40ca8e3c81f707d40f98e5081a3111c27a810112523f7c799871301a203ec0b38c8b05160a4c65981f5194d03ee000828b052635740fa8d5481a3034408081ab01f6015c03c818f02ce353c084819581b207620c7cc8b26620a4c3ae8cd3194e1adc666410980f205b47ed933105261d746bc8d550d6e35d2068c03302ce00041488d648067322c1488cbc805702bc2c384f501a2064c0d1871f0de61c4c019802b1fbe24a4080c10102b6059c64a41019a82058464840d18b3a13d42c3808702da03444948d9902c2056c6508fdb1ae50346043816d0dde03447ff816704b2094c7ed8e0b21c637e200ec0af06f20dd41bb8697273e393c34887030b3a40e45de858702ce0072064c38912cd00763ae8695003a0322068cfdf1e661c4c365871f0926328200ec4c309ea140478683c926e60484192801d1106082410680d0803b007404182fb064e03460688d051a5234848218d1c81a31e4c0688c951b3200ac80240d192523f7c389871f1c2a38148218dfe81931d748b48121098636446e68d0d034a03342808f0d0792032419280d1003a0bec19392f081a31a549ba88828193130c34a818f1be61f9c93b40af888e13d41bc837506ee1a5c34a869102122ef481c8e4f0256088c010801b01ea03f408080ff015e36440648f070eba09ac64c8d0d1c5a3732064c0571c9e2ef426185a50b5a37bc2ba857304ca41fc65a839f1eaa03240738d0d1bc6377464c82a7036200ac4898deb21c21d6c0688df5063a1022057c10920720de45de812b020203f472788c1088e1a5c348819504d616942b980af1b7a063e2e584d0815f0ddc1bc84471182042481c819504ca1a4434b818f177a04ac07e826b0b4a15cc2ba8cb506ea0e7c0108223003641fc0738f550202393c2618587015e1c8c34d90e10eb6102424cc5b309a102be06484f5087a02bc464861b0bfa1342057c0af1a6a34e43178d24815f148405788c7120e1ee436c87810932108c3098ede920f3adc1538ea091eb1a5c87085b30eb6305a34dce991da6189c76545218f261a6c23785208f2706b40d58dac8a43370466d8ed9035611dc29047238d2a0c7430d469b8a42336c65e862f19c5148603c805500561b7c4898fdf1b823adc75090dd070a3e92135cf0b16b1065681c8bbd0256040407e80f50036393c26184f50d2e1a5434885a90b5a15d47828f070eba3c3418e879324fe0a840ca8d991c463284689805703562bec831419580f2064c0d18d051a6234ec645847701a639c2084c1950a0604220f3c92b022e236a084c375088e06542ba818b06f204bc46083770d2e1a440848723073e351c0f282c90b5a3f6c998860682130dd422381950aea062c2b98379025e063c46084f506ee1a5c34a869104d616b40f380c901ce03840768d4b0a4235246a08c91000204246ac831b1c1e4372290c38d070233ec46b438d96b62352084c6951a9235046b28d81192200040d68057054e00ac4898d7901a21ee46c486d51fbe4a941e8810884d70dd4223818b06f204bc7858fdb00fe4cc4145829305221d7407280c704d60b1c303426b871a002c6e68d911bc637641358dd4801701e40c880f91b3238547118df91c3e37fc02b83c50072002a1c6cd4f1a9235ac1abcd551aba0e346b2419586f204bc0c788c1088e13d41ba83770d2e1a4456085a50b52348c13280c3037206ec47a8079032a36b46a5805701f624a4998828b05261d747998eb11cee390475581f50d6d06561bb8375031e2b0434886970b4a16a41328d23018606e40dd8379088e230447a8f1b269204bc02183150cee0cdc09e83571b0a065469b93310c050d5e22384f50d3636246e3819501ee148469d86ef26620a2c7e28ed31d120d5c86f48f5a69237c46f1869b008637d433b813d066d063e460844706f20dd41bb86970d2234cc0c78ac10b52348c0dc81bb26923c6c4a2890702e6378c47a90b716a224ca0c7c8c1088e13d41bc83750d2e1a442ba818b031e16b45a58e09128a05cc7198e4f025e4bfc6a44e4f898638da719cf070eba32647ed8d0d009e04ac07a80fd1b2238b63e08e0f8dde3ffc3dc4e099696063c1ba84470aea062c4608dcd1c0705cc4a24b4b86ea241a57dc69508ee38cc18e8f0c831f111c1ba85751a6623041bc83770d2e1a5434881e701c2063c483491388de3c8a0f7c1990e121c147ab8f611f09063e2ba8265073e16740c585731226073457d92ff25ea2d8c0c783d703de2d2a57dc1cd098638dc5de9039025604447a581011c06378c0b98afb171219bc9aa8cb90ca1380e81c8111098638dc173837f25ea2a6433b833726821ed45c4822b207934ce1bc88e29a4743248574cb98b9636f25acc4c31e1e38da5a8d121158d2d0e0e692da958703645614afb87561d943b3873f0f8e34ca563cf930fe52b0e1ae835b02ea07d465c4ac18d2e1a5434890c90b5206dc0f349319262230c08b88e0947b283c81389fc933f3d5c4cf4a3b84123fca511d109208e33d24d0d2d12595267e98d8f4314550236066808c9337)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c652f9319141d015e1bb8659088e05c44c8837706f2154c00e805682e30de41ba837712f2297c5078aaf05ca146c08b900115560ffc2f38ab880af015c513816f82e610e202bcf910fb21d4498b805702e62bfa084c995157a28b458986af02e607ba080c09307ca07f2057c6090c0e19341638ff280af045c7a18f8d0e7a3bc430e9110806b138c5158b1126362b1a005c00b067e02ba019c117159d002e05786970d22002c2d681e1039a16942b9855306ea111c116818b09ea0de41bb86950736015c9aa816502be05a481c8035006604046a48c911ad635046c08079035a015406b89291fbe3ccc12e86cb1b124fb42e78dbd1ae904060648f73019b27ec4b2811714c1032650f8985022e2b42019c55309ea00cc064805b06fe378c75b8dad198624a406b802d1e661b2c02f93ed08223aac27e83c91e620fbc00b857681930e049598de31d6e36b466187650ec601e407c879301ae1d4477886a30d4211cc31a8e71055e0d6a02dca0d12ee045c54640339a9235ac019838106fe05cc54c40358316016c01a80c912ce27f45388a6d022e2b1a064c3891bc63adc6b58cc3005a035c1c482e91d2e4022030c0512081016e0c58aaf12f2214c5078ab3022e031c6a48c911a8236046ab82a102e205bc74840578d2208b41cd86970b5a07342d285530316015c030897914be283c4ee8abd05ca197c02d91c680c301845358a690cb23ddc310905a80c33dcc50f8ae7130a0b94777865f207a04440644057839a015c030837f1dde378c99286da80c3015c0e68061153228344bb81731bc607bc0b280c9822e40e4585406199fe0e044ba8a9702e6378a02bc05714f229dc4b389fd0cb2471c173805ba07a044408b9039253d015e0b29039006a0e24722931b1ad500d65898a2d160e1abc563401d86ea0ddc4ea400b815e0cfc1ba8447015e08b40c5800b003a0a44686828d1ba200d42c383770736378c02b8dcd034e1bcc0668fdb02b6059c12292f080af002c0578375088e08b40c5801d050637646f182ad052231a468680f109ea0ddc652816502be05a46f88d491b223c6c64e8c991752015c06880cb1fbe016c6f5401d815e0cfc0578375088e08b40c5800b1bba161c27a83770736378c153801d25720784652816502be05a46f88f1b193a35246c88c9901a24a0402b80d51bd63f7c03e805b88ea1b7a00ec4f5054e00746e6816502be05a46a48d9119323a0c7da8ba8803b069c015400b815e1a5c348800b0b52057c064805b015e1a4434b800b227643240b6801d0b0e111c27a83791e363274068806105aa11f42c384f5018e004c00d87e70266096c76e8d871b8a3b44295847515c9032602d80af0d221a5c005913b0b5243242c3844709ea0dd41bb81091e36034415d80619d463a640648da880b702bc3488697001644ec2d490c902da111c1ba837700b6042478d810108fa0344853839f058a0182084c1470735040623e90a71e3610f430440c9835e05e202dc0af0d2e1a4400585a90b0e111c27a837700b64cc41458293019206b40af8101031e042474381791b49063e7268d9d02f314ac23a91311251042627a81f523261cb48098fdf275a24a40b48c94820339fc7238db903ea48d449440c99d7a3ac473b81af0a5611d42b3879f0f423f7c673892919863c846d6405b815e1a4434b800b227616a48648587088e13d402d8ebd035e057c6d68f1b1252034437b8eb10ec214ac23a856680b702bc3488697001644ec2d490c90192016a07dc219043e009a068c6910211032606782a7035a02bc3488697001644ec2d490c90b0e111c27a815f02d23c6c23e80d101f6032408081099fc60f442d091bf04e2181430c8494820336e466991411cc503ee6e18ce1224a39b2068c2cd267a3922064c0790a5611d49358fb300aa325202dc2a709ea34dc0b2815f02d200046828c8b125203547998fb30d9611d423c90d51a6234ec0ff8d1c80570364169873903b9002e015859d00f20074057844706f2002c02a80c900b6344c6a7933105160a4c14891dd0eba388c7028df91c1603d470f81f5005e39ec9d6405b8b0e02bc2ce802b0016032427a81a301a6034402d8d0512521bd47ef8f331f561c4c36581dd01f63494146906b1a3103ee1ba8377275a0e9c68c8d29050e09041cd8d210dfe347202dc59d015e002c02d802b0b0e15d42b980c901a205ac02a801d088e13d41bc837506ee01fc998828b05260a448ee875d01ca03d406382a1020203ec803805500f236b47588e771c823aac49483c503ea00bc3a6410180f239cc71e8e991d2a36a40fa9283125103ee06981a3074e07749d187131b3a3f7c49440d186ea0ddc0a3815b073600046b5828b05260a441ab40c980b60444281816a80671f5c0648994801700ac2ce80af0b0e13d406880fb00163ccc494803281f7161c057859d0056034407c8079088e13d41ba83770e261c443878fdf1f8a24a407d81910202051c0b0839b1916330c1458d531965040664a8d0526620a4c3ae8db91b3a36d41e280390d5a09246d0400b8b0e02bc2ce802b01a2002c019c0fb034606440ec80d90066058468282911b5103ee65081611b31002e39780f9022200ac2ce857500f202bc2c3844709ea0dd41bb8057026e06ac0b580fb02024cc414982910eba0cfc124839b001605e40848e231bf2) (ReplayFast.packedGroup 6 0x40e402d425d8ae6154c50682e712ee2a640b993551e861cf47b0900d0a5e0d7466c84b904c62c2c72782b719721812114c0a300ae111c1bc825d06a2238c1bf82871e861cf4806822926d90a1e088903925fd09ae174873f0ea20c049b6811102e640e4070425d81460dd457140a386ee1a5c34a869104ba154c051425d80524d5434b869104ba393c37e85730be636f212ec37500ae13d41bc825d070a464433291030fb21f6c3a8874b04d60ba49868ee7204e402415281f912520c5c377426ba3221f6439f8351071a3db446a425d8052015c1ba825d07020d44472425d86ea00a402b844706f209ac12e8351025d09ae066826b140a25645018173097214bc3cd87990eae1f744d0426b85ce09ac4b68a8502e64b2c141c7550eae1e643ef91f70a5d09ae08b8351116109761ba802914ce015c014837904d609744ac426b86ea00a41bb839b088e35b42ba818b1a8a05cc1a888ee846b15d496742299c0623120f0c6970d2211f41ce41bb82e62d8408b8a4e832b0eac81d903481c32d8c08b8a5080530cfc01440bb949e3e544b0402981c219dc02b844706f20ddc34b8691068207840978029045206542d285a91a4602ec061814b03764b3c9a48f1b066e133c266824925ce08d411e80271e1a014c9988630832b154c462894512660654471422986f24bfa014c379088e015c070834103c200a41bc90c48053038402b838106f20ddc223834103c204bc33b83150d2e1a4411485530b522b0469180bb029606ec96793491a8a34f419b84cf099a09241228235004e32346af8029258d09767a1873d0e7e3bc43b286a30c4241220f0c67709862ef481c8111025603f4284855303c208a61148d07129d08a61c088e1115e05bc46d41e1977a40e409582f501fa238c33b8e4f2072044426186970d223d0c39e8743201a1c2c462894502e63e5498b81cd06fa16b47038f0c8373098c9db40e186820382051c0a30b4903867f5833f01c106be01180190265038634b869101c216b40d78bbd1c9e02bc2d98f0c835f0dd4070890506ea23f41ba800b0d2e1a442d6851b11f2128447d40e186ee06e4652844706f20dd434b8695035e078407080ed04ba17641c688fb04d6119c22482290bf64aa407d426b9b06358c30f8d66821f0524087425d8ae62ef481c8e4f044602bc47a8f1d158906be0d7837703b70cfc0f241b9835e0ddc34b8691067e348a0d7c677088e1a5c3488575029616942d490a926923c6c5ac81bb099e133419b80fb0bb2092411a823d004e3c3424a805309421684145860880af0ddc1ba8057156d02be85b83c913d5015e02b903902220ddc1ba8447015e05e47a1873d201a243c587833f02e6275498b417986ee2642057c37906ee28a202bc3770d2e1a5434880570b4a02bc051c66f26aa051c9a480a2828f16a40af81b91a4502be1bb80af00ae1a5c34885a5160e0dd42238aff06f228944c5817915d22c1455781730bda051c94f8eff14d9051e1bb80af00ae1a4434b85a52192111c4328909045a051c78d80d114dd05e62508af2815f015c34b86910b521694223837906ee1a540578d23018606e40dd93491e3606bc0ed84a102f1076e1a9867724b20cdc11e8494835f19bc9aa80a3814610b42f98494815f0d441bb837506f2111c0058057015e1a5c34885a9039a06bc0ed825d13ba28ac98d8f950e123d5c97d425d8a362aac510820982e6045c6e941af888e015c34b86910b5246fc0af81ae83ff186460141af8d221a5c2d2849f1e3605e61ff85a10c6102be34b86910b5216944c68a27121a02bc588851b15d646fc57a40af822e2acc3379355068605940af8169073629c458992fb0a120e243a1842d096a32343c48aeb0836138202bc44706f20dd41bb855300ae243448488b5015e23da084d265155502be25c81730a5e1e5c7ab92fb11ad015e005837700ae04241a180af160e2c8428d8af109422bf2057c377001604241a18057088e02bc5888aff0a362bac2508af4815f05e408483430aa60ddc0d7863909722c144c5817308720df40ff8531087a0ddc432810906862c140bc857500ae154c05783610eae1f7c888860d0c0e180c601827107aa3be424a40af887a15cc1318607015e23220ffc37906ee28940848343160a05e402b84470aa61e6c3cc87570fba336488882630c1a4edc3038f0d266216840fe83f2835f05e41bc81090686154c1bb81af160a28944c5865905ce05cc29787970f361e643d687570fba16bc66c911104c6183430241af82120d0c0d7805683b7264c28d8986835f002c1bb81af03b6146c58e41db86ee2bb20d7c37709422be20bcc10906860ddc1ba800b00ae2774557851b155612845564109888e0dd42a9837906ee04241a88178832b05cc25c92571e85063e0b984b9031d05e61ba837906ee06544c881af14e205e453641af871206bc582816f15fd06be332838902f2289c3508117223106561bc837506ee25e452f8aaf02e21cf4778801d1ef505e625c81730a5e1e5c3cd8f570e1a1d5c51e8cd9262e0b9c08b8d1f055a3f94181410994f2265455e8a2d16262c1c35784b902e614bc8d9879680af154c223837906ea0ddc34b86910b5a0734084869106ee0cfc00586970b5a0734223837900ae0d440bc418f9ece4db20bcc9dd132628ac5888b0514ee05cc3728d1b204d)) (q (ReplayFast.packedGroup 6 0x36ac0148971134e0cfc8d640d181760b9c005844701a2038440b89bf0702196437c8cff1f06158c2828e2703461f143e687510a521dac1ad81f720920a8c06c85dc81c3111c00580bb01a2033c4e240d185ce204c40a89b313720e0437c8cff1f06157471381d103aa1f143e680f902f61d443b58fcf06b64e9482440cf8ab233fa05dc1110d2e36ac05d40cd9bee287a05dc37906ea286c1ba8b5b06f200a419f80cc805302ec01484d706ea0326005867b06f233ca05dc69706ea00a408880bb1b5625fa05dc69706ee0dd41bc802900b6197c088800b088e36ac5658ac903a602ec33f802906f20dd406785590191033e34b837706ea0de4014805b0c5216543d7876b0c560eba05dc02900160dd41bb83790d2e016c56581d30f9a1dac83680c880b704444bc8a0f022e36ac557402986f20ddc014805b02f2045c514405b8052044434b83771b562c0a02bc697213500a6174865f09ea0dfc02b8eed1dde3f743e287c3260e1d443a386ef00523b9a02bc37f05d2197c088800b09ea0de434b8dab01461d44773936d00ae0ba432f837f01461d449b68ee70cf6064499c80bb06461b043a587cd0ece016a05dc1cd0e7e044409b930702d61bbc38c8071145e487401c81f5042d028e1bf865f0eca1f1402dc3a90c5619fa02bc3ab1fde1d9c494874b0dde00a61908ffb055607e4133401d9482156451f400b888e0de41ba83770016015c01480a3003a034405d80cf00b6038208acfd7260d016e1bf86970d22016c0e685a90aa6066202dc65f06fe016c5e740e1819e271427a86910d2e044481c81150cbe0dfc1cd826b050e045c07087490eca1f14116872702e628d41d4867f031607348078227059a17942d68d0f04264eac3ae8b2d0832377a08ac37f0d2e1a4408a896314a2291c0b9818f26da154c3a885a90eca47a208ac37f0b0e0a443a8936d022a257a0ecc48708a10456174865f1eea05cc0c88bcf1ee6376c7f740cf822240e41bf86910d2e0e6c27a8931045a062c0ec8a5d149e258441e8a450cca04540b9818f09b6409c2a985650ac6377c3ab87510b4a16a43ae87df0eca0734684929b075a033c1548f2283b307645b78117138d07661bf82e90cca07649598bcb1ee61d943b181bb0ea23bc44db8ee70a52098c29d41d986fe0ba42c381cd0b52154c8c8910320121f6406c81a5260e1d447ef936d0e2606ec0ec40bb803a015c068837f05d21a4434b83750052028c22384f506f208a405d83010e7a1cfc7788747201a1d94773936d23121b6c3328dbb253646446d7904908f20abc8a340bb94ba293c4b08173204e1d543ab870b0fbe02ec5a191908453007402b80d106fe0ba422386910d2e13d41bc865f02320a2c141828d045207349598bcf0ece1d2c19083ff0b82295a114c65f06fe13d42d485532212179c11442918d2e1a443b287d907562d0c884428d86fe258c528817326da1d443b291d88517197c1bf93dd0cfe07343e287c30b521d44778855326da44244b1817314a10a0e27a8057003a034408c83790bda28ca114c2e90fb21f6c3a8874b064233c419141198cbe0dfc1748e8b0602400439e8747201a28d42f38cf081a300741ba86910d2e00a4051805706f2046411480d115c640e42618e4f0bae154c1c28f910fb21cfc9018a1a81a3015c00e86910d2e0dd41bc80a306ee00a408c822913aa034409782830aa605942d4428386ea2b8c1bc86910d2e0dd402b80a306ee00a400e8119045227540ccd1230c3a0662114cae7143a1d047b681cd0e7a16a4778928681a308a41bc83750232007432f80d10aa61874891911d143d03461bb80a306f200a4348869706a608b4114860d088e169486481471e360344301422981460de41ba84470232015c348869706ee00a400e839b050627546b8822906a6154c11685a5219216a40a393971e360344304428395ce287488c91e484530dd402b801d15c606669a9839282330dd402b80a3003a0de4088903901920e14332803302321a7c77b87df0ed618ac9424119870a04642a991030c4a448a019ca1d0066260a08cc6970d2216a40e6805b8c3a4f7200ec05706f200a41ba8377088e002c051805b14d21a4434b8a6b0cb200742d481cd023206648dc81948333111c1ba802906ee0de400580570146016c4e88a6a82331f7c4e883ce803b015c1bc802906ea0ddc223800b0146016c5348a6b0aa600748918f9102271f7c3b591d880b71a4434b805b070206642a981190226341c4ba8a9702e60a0c67a4113870204642c381112072044a08cca0512b205bc50541138226045c1458a8b0322288a089c2e7070225bc40087ff12ea25b432c91090972044c08c87d90fb61f7c3d6873f0ea21e543b582ff0a5a4acc82483c7158506661c086910d2e16a40e68199022240e4114828b12ea065432c861d179d0a2e08b8a8504bb05cc5e54229822240e43488a0b1406146c4ff91bf140106661c08dbb140a256450581731f2a19643828ef11ec2403434f835d1b96183431c82630a6610f4303405b953225dc506884f00b605cc1738f430e7a1d0c7b0900d0e160d7466c819904c607342d480430aa614bc29884b9087a2c2c5418bbd2072393c090860907c2368a051c029088e0de41ba83770d2e1a44051822914d62a644bb8a0d02e6016c7a1825d0e86413c2d4405b8222) (q (ReplayFast.packedGroup 6 0x74c0468173152e36ac1bf8111220d02366d5811119f20754554408780b600d400e8447006e02bc34b833f1286426c0f3405b86ea00dc00e89050d2e36ac0888375006e007442e8035015e00cc0fa8029898600a46d5817904d900de01a80af0066002c223837906ea0ddc34b86950d22032401b805b010e0d440f4812f0d220d4493281d3011a033408b810911f223a40b980ba821312e40e9851709be1e143d391ee819b0d441a088ea811b074c172808d019a23f2046c4b9022e082418088f923ae1d0a043c3511181016e223805b06a222f202dc6910d2a1a5c1ba837900660324223805b06a224aa02dc691088e49941a8891b06f21a4434a869706ea00cc0648351025e02bc08b8037006a074c1bb800b03d2145c6a74037888e002c1ba8379006600d4057803706a224fa01bc6910d2a1a5c064803706a2240201bc03706a222fa01bc03706a224b201bc17309ea12e408b820925f6073c39e87431ec240343858789198214bc67a8d1f09c211d401b808d0ad21e743684035815e00cc00e800b088e0de41ba83770d2e1a543488035156a2c344c78b1702e6032458092fb022e12e439e87431ec21c2c3c48cc11a3e138421e808707ae11a457b4035888e0ddc5878377003a2c7401a86910d2a1a5c1ba8379006603241bb8b02806b002c1bb80af06ea1a4401a851700b619bc2778109023217dc3ea411982e6082497d858b24de1cf202dc4d7003a002c223837906ee27744c9817303ee3df44cf8796806b02bc00e844706f20dd41bb84d70d2e016c08c8343006a277208cc1190f161d148e68f4311ed04668e687f280b7135c02d8ac702324c6a02dc97900b605c480d87f28233045c1a888b4815f0de408c80ae81931ed406481f882330d4446f40cd82e60332064c3430cde0c640649367023107e66d583190192088c08cc429256d032633784c3023102be1bc801d14b100ce00e800b088e0de4064803314aa293c057855914b902be1bc801d01920dd40198a1d015e111c527817306ee28ac0058a5503a61b0c50e8a2b070229720fbd299164100ce1bb801d019200cc58e41f594d2488c57341e79eb222320eacf6d0416256a0ddc4b90fe63df466084e10a2e155c01e83da806700cc005801d088e0324057837515c23d0c39e87430e7e4034385876500ae05cc5c086b51711015e67a91ab172500ce005801d088e0324057837906ea1a5c088811702f6074c02b8033037607465e58b6e82f736ac5b34119a73e1422066c37f0e9e256a057c01d015e230c064c6910e6102be00e8351138500a6261826d019e35da00ec0c9003a02bc17380290016111c7a1873d1ec2403408c80cd02f63e3480086330cb608ac0b98cd90a66098c21e87bd172105ee2f680c8819b3d0c3a287cd0199046600589bb003a00a40578f430e8a1f3406480cd8a3a17b434140c9803a02bc014844709ea1a5c34a80c902f604640e881d5019a0c646d5875b12d6206c460817987be0f9c0908178819b130c4048969019a22da0eacf430e7e1d943a1870b0d6a22345c341d1803a00a4057817b1e861d0c38580c9088e075444681d083ab00a400e80c9241a26a20e8d20d1e861cfc3b289a50d6a2d8a0bdc0c9003a00a41bb920d15da2c0c3ad837715f103366bb80cd04da0f242db92b68193007405780290016111c1bb8b1513762dfc0b98f430e7a403467a8b8e815f0dd40058adb06ea02bc06440cf87924ada057c37706ea02bc55b40cd898636ac44183c904d902be1ba801d00521a5c34a80af019a14744bd875b12f9033640284c3116636ac090812504da03343e2873f06020b8c17289650cee0f340bc40cd9f062612057c01d0052074c05780cd075e416c3b2863521f9033631581d3263e1a0a057c3750a3a2afc3ad8ac4803b00a4005844706f20dd41bb86970d2a033c0bd801d1432283c50b80cd142a130c6d5826d015e1474508875b142502be0e980af07563bbc3b489fb0f4a07446bb40af905a0df405789fb070a287a0e8c553247903360e985190f52033200ec00b06f2294c2238379149a05ec067800b088e0de41bb802902e600740e981d103aa289428c87f30f063df20eac37706f200a400580cf02f6111c00e81d103a620c434b8695098636ac13681d506fa02bc4fe8389145902be09284c30cee02bc1e4864d1476220a0eac37706f2033c0b78a2c83a3074c0ea401d9f2a1c24386870b0f0e1ebc3b480d1003a28940e881d58ab228b20e8c5930a3a49ca00ec6b507560ebc1bf801d0aa6074200ec01d1aee28320e8c62d0b2905ee067800b088e0de41bb802906ea235446d88dd11ae05cc8d5870b0ed21ad447140bb8176350a068c5190fe5033e1bc895e81770634086802302f500a602b80d1088e0de401480cf0176079c4ae40cf86f2034402b802911b102ee1bc800b01a200a446e80bb0cf60ddc8cc88d7019e238a014c33f005100765238381003a05ba014c0d100520de44ac80571406111c5028377001627f450381d3017605cc28c84b9058228320bdc6770216062c8ef80c30382381c204417993d6009c2dd90b6826f004c9c140d181a20ddc09b84d719f904de02b837716060346068811100521a5c6d58117150e034408886971b560cfc85e40e187020652068c0d102221a5c6d5802901c214644b6833f1171038600581110d2e) (ReplayFast.packedGroup 6 0x18123afc055261d134e2a584d28eb301fc6044399802e0e62053c0a7220900260d4800881b71fa406d4069884601a23a7c54b27650e2e0d8838a8e9b03bc9eb4741a4a2494a396c3750e591a6e34d85190a26268a39cc8fd0a1e23fa39bc09123451cbe1ab85388e5b3d04914472783e63e9c8a990d28e47191c921471f93aa3afa389c51b12650f7632b84c320722ef40919276861b0f741f2830c8e23086c1108311078d1c3e32b924f24ed08ce1768539046627ca156c5ad03ad042615681088e0749f44a346ff8bce270216fc2df1dd51bf61ff852a8df7045c45246f7898e38da37ac95111e20e1448742df84e60b7a379c113150d1bbe0e08c368dcb0e6c0f481ca8dc33bac36d812b004e0f7c14346db89da1d6444141d5822207522d7d21b0b5d188e311829688eb19ec23a46d98a8637b21e7c655079d1b465c3855516f51b0e32c869e8d83145428d8b5c8d7f03bc04046bda4e2001235bc51b125d1ad605c82e08d5f4a5c096432b86560982356ceeb04d91a8e17f8a368d3726b44d346338cee4ba2311d211053507ae05c80c303d50ac6158816a8a5714ac49c42e99bda0ba4708461f928e146449745eb8bd62e5a0f3c1e716fd083e10786068a8713142a48ced01fe150a2fdc64b0a79177605a925c8bb30f9c02945d78aca009a2dac6551dd64a722d7d27b16c916561ca8397018d1646005829c8a7304a429c458d8aa215dc276826d07c2220a2bbc551098e3bac44183e909d515a62a6864b0b6a15941f68e368acf2cbc2878b2a8acb4e6c27645638cb215647a8455d927a143c499455788fa0ec2297c0ff031914861fd80c68227179c29781130a41150619f891e82270ffc08945398246009a089c1130bce14be19f894c82270cec089452b8a1e24ba089c113067e24e2290c33f0bda247a174c3df1105044e19f890f05d20cfc11e865d0cea25444a085610a42240c08982f1066e4b0487b88d08a530bf486291da85d319d419f833905d224bc32a8ded139216cc94b42e989ae143c86282e882270df408986a08a431584315875e8a2f18a430e85908a0b0dd498544e386c648c2266c4cd24ed138607f812c89bb1124050447588ea125404689e3050221cc1b882d9164a09dc8aa932b0b661824733821f0c2e11241c8925288eb023424a84dd13c628cc23a87c50e7e29ec17282ff04264d1226ecb3908ea02344f187c31de209dc26e918323362cd226ec277265618349619182892b023453d8b39092a2bb424fc62b0c3a48fa24acaed070a3bdc306860f08672cd499589e2866b3bdc31086bc83c70e24979855902e610ca0b7c4c30a9a1bec81c40a38a9e16b2046cb37157e29ec59c8389092a2664051816f166213142a4808d1666331c5978b25066a36aa046c549098a247c0f1808d093e150a0b7c3890caa05bc2ac8b3313c612ce2a68f3a814729ec59c8abf092a2bb448f80a3098a15246f6812119da127e22592328147127c8138751014506e60dc81ec892b2cdc55f84951672196453d8a3322e633bc30e8f8c8963153c0ae449fa3fe2cc224ac347123d11d633f90350cbe29fa223c6170c32031a21cc6170906300a1edc0891805066e0cd8532879f130c93b43cd9bda2cc21e3ceeb09d90ef616a82db018d079605c80c303c90eb61bc8d3e85bf08dc87c42d785be0b5a1d5c3b71a210e7e1969358873b0ef42a0438d84ee48dc08340db81b60fa48454365a58a038c170436186c20d949af4361889602b430385b30d910d766c7864b0a96112c056937b0a810d6e03f91dd004e3bac1abc3e126290c9e198812b20b204ba192c5131ea50c8e2a48dd686433f24362932e862f144c25943038a1e1372174d12d0d7e2292160d10f0c96363a15dc27d06d9067e262819e855f180c30482c326f90ab6311862f1d4d0aae7528ed70c4e3b7a040c08123690aa634686930b490a865c2855917190a4e03b807d1a150a465c68b7916d638e45cc428d82e649a2145c65d15250a1e77582688507220c14a41478a8e1a94265866f0ada051c284426b8b5a06f42d2426783fe18c2116c107090e3442115c31b207e0a9c3708736835b31b496e805c835716ec13a86048347068c0d581a5036237220d1c22b034606b46ca422b9b1a362a114cee50c09089e1ba82770535082e0d8831b22de0412104c083230d07e6017908283ef13ec49441f5816a030c25841e7a4722e3a0e8c5b90b76220a0e7c6551ac106ee7768ef323c905ee95b8f1a82f301049da41718996142208cc8eb11e6143c47641099db2189475040cd8736492470d405d805a034c02e40c981e212c205dd24d124102be9048f88811b14e48b4913709d9021e324864d0bc5016e233915108c5015e1099028806f09d42dd92de806b09d410840338896300a014c4c9025500762648b4e801700dc00e89c3001600742238037006a02bc019837500b62b7434b805716ce00a4088817a80532e040b9889f03aa2a74014894880af2e040b9811725f61cf43a1900d0e16015a02dc447006e00745c28037003a0dd402d817315c1016e057805b022e135c01a81d3003a111c01b83750dca1c243828f570f0e3d840438e2519ee06ec2c64087a5f62b6202dc03503a60074223803706ea016c5b08acf02e60dd400e8037006a2b3c0e880ae80b700d400e8447006e02bc34b805b010e)))) (q (q (ReplayFast.packedGroup 6 0xb7c2fc84010aa205fc74d84e507e615fc10788c90f02180a16fc30f05bd17761a483450d5605c41b980a50bba001410e88928bbb0dcc16f44d19202230a16fc1290bf20b7c1ac817e82e30d141a381e90692029414085f9123a1d8c71840a5868a0d241a380a504be094c124810b027205c434b830f071713b46d5864724f105c61a28349068e029412f8253021604e40b883130c9e13b414a8551008a21920b8c10b027242040f4808d07360104185891700e602cc8b284d1017617740b892b51c2625220b8c39b0bda1c7a09cc1e9073624744ea88ea82171aac1b982eb000a010403980b51c3603fc05a818926221382052c345069205c409c8347014a1a5c38740a5868a0d1c1a48171027202940f4808d0d56195c2d98d6102fe3a6c09b936907160f2401384d10a72012c6f6810b0736010c47f890c8717023405d892082e304e4052834902e205fc74d93690792306429c86bc82ff12a420f88da82e30dcc1a483450d56073a09cc0a506920d141a38139123a2484046413986920d1c48e80a510ba0d14355865718320dcc17581390436088434c817108ba236446d41718d56247442e8f6b1196236c41881f518a2008c477413986920d141a3891d014a195c1758373000a201449288ed11b620c43ff81f508fa31441308e1b1e6e0b7407f81890b5605c2053c0671c3502962de8349068a1aac1a3865704b6095412580a511a62474393837305d600144028925027234bc0bf80a7053e0e2c023891b11aa101a09cc6ab0cae16f44698727000a24941b982eb123a1a647b580a707164a2c48d813913c607a4492891d0ec60ece70f8e29082e32821c5c36901fe06240fa88d71119029e0f4892511da0d5448e837d11fa0da427080ff0766062402381a103ea11944098809116e02241528c8706360e2c27a80a71e020e9c71784711c511c9e48e82fd0736275472b8e8d1c82330c152872691a71aac4698373039d234e2a882df0e1f0c3c200cdab1bda02ec47442df8aa21aac32b8698814b095412d834506920d1c25480a5123a0fac47b82df22aa279a16fc39b13aa235a052c40113ce0954840825b06920d141a386570e1e306417580a505be4594796470f89520e6c04689d50e1e02ec4588eb68e1f420426188d3125604dc14f804b0e1d24ae19185cf0b42300a469c4c30cae0c2c4694925900a206a41ec5bb1079227e96282e08d5b04a435646d78dae0fac1f7864504ad083e10783d50b72227a474c39b11d120f641e83b688030de44f343d587e6083c1ea84010c6115762ae92b492430e6c02188ff1d7d246e06291f887eb0fe41fa425784ae23921bfcadf16320dfc54f4913816e02e430d42cb85962b523bfc6650d3e1dfc3ed42cb85960e245318ab087eb0f441fa8630921b379c70c8cc51fa234aa2b6cbfd052d13062b684c092132c2c94f8381070a298241ec083017a20f213fc60904fe180a2aed28d02320e142ae488991122e62372d35b0a5e15ec37249078b0a169a480c94903a6244247fc5ed129d23f624a8aef14fa0e1459d48fb9d56330c20e8ebe91f3153c74f46b5818a1ad246bc8d71985083e20490e907e6031410748f7892a2c9a47ad1fb129d13761f084dd039d23a602188e881b7036c4f348f3818202d417048ef8312386a476d2bf20d20da2475c7631c2923a62bd89351d79227e20692bb0c15224e0e789e6831f063c5b548898bce2e5a440c8811112227c2858892907b16e441e8f290c352396224860891c70c7460143b5876a0422368d01f085611aa0f3c1e716e21b4215acb73056a28c42aa8b7c91c3072428448dd954e19fa46dc475166d23667fe841e917f22fc2844865826e493a404c8651011204e40988d90836108474948d99976104c65b4813902632f246bceb7082e3aaa46ac6730b961aba469c6731e91231e1e48f36883f231c41884250832107c66548cb8b66133242ec4a907d62172266d1cf099a009a464c3590529231e41888c70836104c66f48c7999e108476248c59196234a45fc0c31f7522f61f984629173008c1f7485d9062217245bcdc11d663252418c831116e105420b8ce2916f336c20e8ed6916b43d486982a51d4d22ce32784c70a720c4a458c4971249182e044860a915f2e142b08b788faf24ec4a1856112a502ee05d924d0fad22962a88468911b11d4490460b9e8a182a432c865195a106c72e48658842104c654485d88ea2c9a429c0070c09213e05c863084ff0b0c13f483d8c0a181c04283b690633b247618423199920b602786ae9037013c1f74813a5ca3a82404ccaf1cbe105c73548058046006409647ff88fa03223f9c47f0b511fa624490748faf2524288893a8fab07cc367817c82130424155418f93862b84551818f17091ef63dd85a68f7309ac81847af8f5e2c0a3dac51512711e9e25087a68f5f143c58447ad99ea34047a147a98a36484a3d3cd5b0bea1e8648584628f3f4884543479d96da143c5bd46c181f215aa2b3c6c10acd1e4e1bf895b03224f723c5ca2913224c64581427386ea0bdc139836d1e82019a3c3c621250909961328cb48f073bac13990f88f031934052476391824804487466b88160f4e1e9826c8467193c11940a98cba19aa053c0a9014d01a6208806885d31fa4174438d86ea0e32149c07905251d862638cd682a7198c0a942bf857e) (ReplayFast.packedGroup 6 0x1b941668587014a04649468f810e7205fa053c90905960c0c95a40a599863adc7208ec108e607e2050c087068e201402783f109a6195c2d9882d0ce6191c1d18349061e0c2c188803b0bea0d1413f80ab08b21114130869911e6227c355858522e9026e3bd803a810f0c2c188803b1832021c050809b07be14e2050c5b302e1026e043804f0216306418585b3007617d41a38657100a0e8c41684e107e2138c323935f061e0c2c18883450cae135416e826111e6029a043c10b061e0c2c188803b0bea0d1421d80bb04c208dc60c85b30cae0fe41ff8eaf05ba14e426a910f13cd00ee1a48087050217e41a3834505fa083c04d803f04b2094c124800501b602841cd89cf1c8635bc6958e8f1cb23ab401d81f3042a1c6c36a919481370d24043820f11b6026c052821d06f20c4c32681e187e615fc30140a58692021c10788db013602940f08221047f4a2481c8ffc83c30014050c3d52511026e1078349010e0a042fc8345013608741bc800506260e6c32689d5047e0fcc23e86308137028404380a503c2026c7fb849d003210220f0c9e70a9e22f2050c347069222341a480870bf20294121821d06f202840f0829e848702844f3423f998a3ab420b8eba841f0d2404380a5068e195c188830b061e083c01f80411e6a245c03980b3017208fc49284e721020edc2d386510a0219e211fc3f308121034232876d1009083e04380a5068e083c772823f07e615fc303423f9dca08fc72783290c1508fe40283a30812031411f420f86220d2404385f9014a0d1c130820f00fe369c023828505aa2fd4429854f0b7216ec29c892525d5083e1a480870bf20c44130830f014a0d1c1218fe1053a09d41078925079214e2107c251011a17e410742438bf222341078925009e15341ac84dd182d083e05081e19e4e107a050c54f07e611a2043c0a10492094c12c834704be02941a48345007e021c06dc379053d021e32b80db000a07843278649010e18649be85bd073627544c4815901190786002803f0cae0c4c348869703c201141c586d683c316cc0f0820f0e4609a2107c08d073627542f481591d7d0786046839b0b6616f433986510872275427e86f108d250f44c481598bda27da06dc03f0cae010479a830b061e245c03980b3016a036c09a81590dae139c1ee85a70f76150c9af923282b302e405a80b30cae05641ee8e11120d05662d988051e6e1aba06dce1b09c2019c07f80da806b16cc11b8034817703c40ac913905c1028610780a50176028412181e0815716cc27880ab0c09090e18584990cae0b7a107c0a50176153405083490cae393c107808d055e0c2c155420f8b66029405d854d18320bac27587110d5a05c611b85d482170bac60c85b3043a4554688827705b63d0422340bb82e20d14085839b069202ec4ea80a50cae16cc107824307d611743ae84530c12098c183821d06f20a7c189859b059a193c17781871a1e260c4ba8f8113250c1e2d9839904fd090e0b8834502160e6c1a4834701762cdc4ea80a106be100c4fb821d20ce090c029809316a9083e1a480bb166e0284052820f0c920c1c18489f7083e236400c804b0dba0a7414f82452879083e0b883ad041d05c61a2810b06920d1c05d80a1014a195c188830b061e05c2107c349017627da0b8cb3707362754492835f0ce610142d9841f0d5e194402384cb09fa13fc29789f70b360a7c14e81cb2149042e1a480bb0216001410e89f682170d241a380a101762cdc4028925062205c4122810a8177029405d820f0142078681c854d0cae45dc1c586470c9e09041d881e106250abe13484c70872101a107c34506920d1c0508495041e0e6c4ea86b70bda3afa107c20f017600141108ffc841f02ec1a28349092a02841a382af13aa083a1afc5e911f50abe32b8c1905d6001420f821b0442232c23e80890762176c60140bb8cae0c2c05d8499055e0b7e273808911c50abe1858345017612641a484950142029432b82ab883e38dc23e8647076102ee187830b068a0d1c05d837d13aa0d9c13b88d081770d241a380a1068a125449280bb041f0e6c35b88fa81770d141a38805014224941a48495062205c412280ba82e330641858311068a09840b882bd083e430464b82771e8105c62d992c91a221ad2050c24b04aa096c052834506920d1c050817122ee131c81c915f07b505fe49d80a9041d05c60b885cf000a300c1ed85a1089e151c2604171800a05fc183864d0c92193c2de8657208a05c414f809313e6173c8ac417182e20aba0bfc00506260de42de85b304ae05c48af8c0282e302344ea839b118a395c7468e41054a07cc86986cf1a52115c44e88d681430d1c052825504960c2c187825b02e202842b493e502fe084413a89e682ff153432b88b30a721ab42e483cb0c05028609486570b6612646b0906702fe084413a80a109ce3cb2107c9531186241448889430fae05cc1af40a1811202820bfc8b30e5d05c618786570b961744357804702730a7c468410ba2aa27da05dd15511a102961a38349068a02940b8825904a6042c2fc8139007e0a0432b817f01760c4c840864f0c9219341768295008a4af414f82ae81770e6c34b83791b5602ec4e78ebe82ff010448b807312260a042fc88f5055504e609c837305d60014020807309c2496a0b8c349014a0d141a381710bba)) (q (ReplayFast.packedGroup 6 0x27da01ac0b9088a127402d402982aa00d4014429585a20fb414a436785e2340a1b2c089151211a20bdc5b902f50d8e106856c806f086401b41098aa20424452410f809a089200fc4cf021d004e009801f07de4bba014cf6f005205521b0ceeb0db500762a680050eb60f8c7b7815503fa1e9c00e421b8b76086a085c10b0c050d7e13b8227061a3dfc3a04359976a1f445e44357a2b2181413e8026869315442bb86da868f0dd413b8251014a0c341a340a7814e443c3ab860d06b10d1e17c80fa84a30dd413b915504a20c3403f809324921d0448d80e2863b09441a380932491021e8f280872321014e13e8052845b153c8228f3b0c8618fc11642afa7420abc83e42ef8896041c1c6864b05dd08b613b8d03045a399c1c840a584ee4cac30c80a481c3001451c8b5706be044c18e8af9133a0d245a681d301c22b14178835713cd0d7e18e8af9133a0d245a68a8116ae485459f92230eee04442ac8ded16910d260028a3916ae0c7457c899d06be2a04089903506b60d24562435f86c20e14088811706be2cfc5a38ded1692158493481911ee50d8624f911e86bf044408b9039167d0d76778874702a50d6e3e287cd0e7e1d443b587ac86b31f7c8f2435783a60dd432c9035032a47243e2837d059a1c1c87b829f02da48121a4c2f113ce09446028d971a064554071801503820624878822d0ade11342fd43479a063e1c8aa433984c64a9a193c3bd22a9036e08980da8643476c379431d869a249a189ca431eda2a1a187c5eb167104f6163813c815313d4054430d8b722392185c4c706ad0c260029084860f011c1ad413d891604f2181c047064d0bbe1b0835c81c7038c3ac427f8a3609fa176c107045a1142175c65509650b7e966858285bb0df43068504858319dc0a484cf24c10afe3f985ac855f183498e428389860a0a156c4c31b561594111863302550aae24b856284ff045c80e919f0cf909ee0888dec84af112c887854b020e18c424680c30739090e5df849280570a9c1d3802a846f112c88786311226120402d42218e26248a10ec5470a7d086e13a82be842327dc4f8851913d1083e32882111dd507e61f990e90c0d072e7a08188831f3be42d6418da4162daa0bfcb8d1386074c58e4171937a26ac28589b082a309dc029414189121de2096c9df173104a603780f28247009c1b180fd0a1104664588914821b1314225874f1bd9042e246863082133fdc23140db8bce2a82053c95b014e3b9a002c339000902ae1bf8a6514e5029e131816d0a0d028e5c68aa317322c744e18b850ab21dda029c36d0136019a01dc3e3268d00160298005068a0d2401d821d01462e545cc92b506f23e243ec87df0ea21dac58e8ae1241e2a8a051c03b06f208741a48053000a0d1455380a311122c7c571867f0f9a1dac3e28751241e2a92051c00500a60d141a3894d0bce183c4ea8ef6810f154c30682c080a700ec1758345043a09dc8aa82d50e5900ee1a388d0806b013c02381fc800b0d1c002821d006a0de418982ef00760bb483385b307f2009c035892706f20c4c324864f061a024c0294005807600d400289e70b6617d41a38349068a195c1f185510ec21d6c466832304d2419c11986ab03d215ec32384c91ac205449388373073606340e580a30c32111c8f5808f08c60a1c2ef8086814716cc30284f10bc500164f380a70c320d14002839b006a16f401d8411068e0d241ff85df0146094c1268f15139e233c72b8d6b1d1a330c73b802d06423fe2051c03b0b6600d400280a70c320d142fa80db0b66095c83383ff068a17d41a48347015627cc18986910d2e1b441308f1106ca0ab4233844b0145029e05389e6816703c444f40a7800a16cc01d85f51806181405384f10c9250f2053cde1000a00d42d9803b0bea0d1c12b910f18061814278943d251e029c78a92710182062c0a040a780760d1c1a4834506261a4434b80db014e02ca06dc42f094602ee44f826081671b44051c261258a3c4405188e881570f948e240a586ce026c1d04005800a279a04dc36703820db2002c3470cae16cc1758035000a088460c821b099a0d2446783470cae16cc1758035000a088460c821b099a09341b9803b0bea0d141a4809b0942153c1fc927102120c740868e1b06da02d42ff805a81371aac7b5857b126a3b743158ea2810f17fc10840358076021c04d834906220c2c18780350f9209640554035868a195c1f18551014a118c2359067089200d480f409b810e0964188809b0f9202ae06d89e68137021c48c803b010e10ac32b83470b6600ec043806b0d5e191c270935f0ce604b412c806f0bea0d241a2809b02160ed4053c55d0a562e64457818e813704b404a81fd03ae0ed2043c30f06160c4401d8349068a195c04d8087014a029a01ac0350a71029e2fa834507f20ff405384a720ce14e401a85b3046e084413d9266814f3ef42578261016608dc29c40a589421aac6b040a18d561a62043c09b0cae0d141a4834700760c3c04380a1124e16cc25084d309461aac83386990dca115453740a187fe00ea04dc30b0076195c05081230252026c1ef83e309ce0c746f080270356279a050c345010e0c3c18885b300760d241a38657100a026c1eb804f105a0fc4096867309a6006c0508737057e098c13880a70ce60e6c2fa841107fa176c2f080c704c2) (q (ReplayFast.packedGroup 6 0x109c01083fb07fe05449ab83ca82a319dc002812f0caa006c95480ff25ae052417a800b077a054434c859f0a764b9c14b85fd075914ee3648d470c0d0286010833f0a760014097865509d24d5c00583410676028229dc2ad067e001409783e30a5f03841a08b54855b0cfc17a8005025e13a424c82ac840723fc053404589d601141e34201837a3c7a054ca9101522df20e5c2030402072c7a7440989d60104081406580ca12246e785f10f9d033e06793691d3614bc95740cf898636fc06785088447088c0978409256e130c45f452f802a0064956814c8a274a2420f43d7891618521b9c3d726d106560ca8a0883cb07941b9840687472de41d18b84803b0f8c466801d006914167a18ada89ff001452944e1a78e2daa23ac4e1129910ee1d98c9f08363872219d02915b50fd698b81911e850f5e010801b0b1a0f5a0dbc1e5036d0d4e00283528623044c33f4103820613aa132c31111cd06de0db8264879b199c28240d9834e03620bdc5b302f506fe20d81be8007185c001439d83e622d21c8c5b907e90e262d9883c85bb104446241f998ca36aa0f1c1132069029e053854114f5029e0f1831508ea2cdc0538aed13c62c941bb86a683c70c5423a8b37014e2bb41a28a3303f2078c55f899922e617344f18b2502e60e7459841f996720e2455f81e3814e2bb41b881f9062a11d459b89e3164a078c1ce8391166507e60538aed068a28cc59c8665133207e459593190e7a278c7788ce91ef61a7416e8abe83f3029c576831508ea2cdc0fc8abf06e21a9c59241f9814e2bb41a28a3313322ce41c48ce90fb21cfc3a88f4326da04440b983cc814f029c59981f914f600144cc8a3316721ddc9118391022237b48b940a783f211d459b80a713c60dd40f1c8f91649029e0fc8abf14f6023459c89e3164a26642198b350b66029c598817303c6144c5998b2f001623e2219cb39236e1f7c002844b146507e659c89e3164a07e427f8abe83f30e9459c887305e20dd4177836704ee365c04d8b3106fa0e54219830d02da2cdc9348653165e10ec0108015119607e227fc38109fe2cdc1a1891e88672ce408986590cfe1f0c778837d1dee3e24306843283731d440dc427f84fe2d92294c59506cd145e37c8ada8a270e2493442319eda296a01ac3e30eb6128471b8035046213147ec90250f79129e6c38ea519c634e475f84a71c61142e2f682788a0f151c74f44a7832e1c0224bc11309c22e52029c26d09d6193c263805311050c8e13c88de8333422c262832303324d7a223c311228510fe2538a0a87df0c2c2eb43b5888e4caa01ace21006906ee25c83ee8333011c8f84195822e25ca052c50b000a06540528a09150e04065478d9312e5029619080a516062db427f837d06ce2762052c113000a0c84052837f206a1f143c293bd0a1e125c37d899109fe0df41c083670a0d02960898005064219ec1da81990f5e159c2d7879d0a1e040481a8a49135e0d6c0528ad28333476c21f4195800a142c32f81950d021f143e6873f0ed61e2c0dd8512832b142c3d78199039a1e741c2849f032906662b385af0942142c3d785a70aa61e741c281988a27296c1bf911a8a170d341164507959a045c4c0443f887e2922190c957000a27344f4822d022e476c6c9851b13da278c4fc865907fe27d42f3911d067e274a116c00511be089617e8225120608b48628320845b089448188d105fa249c33d89510d6e187c295854f09ea08b44878f3b001e3e340898629011a12840978be0845b2544112890305fa19ec1d2838109fe0d4a112c8d1124e141c4a886b70c3e1fdc116890f014a040448f40a584ee0c341ba92490e820df427f8251014a084c11245078a5224ba190d11b0642414a27fc11309fd14162d885c4844b2a9c11282790cfe2a843e18ef11f122a92112c5e70c56036c6248b1a804b009400c82248a032dd452c438381aa0e0a27fc3b7206a1f343b591fc857b153c07040b7816e0af439944e580aa106c0698fa3037d0be600a82f91b2e0252271c5271e09036606c90ba837f00c40df446188c2384479e44e18bce253a081c12f0256040c13644dd808e35ec1a28f4a89ab0a2412b44d397ce1a62266c9130b46188a260c4531e0a1f4c74d83eb26d2436c6f644b3a0ce111a258c2c71dca214a253c975022e2a2a24bc9cd145244b43e6876b0376282408984970c423bdc24ac37d0702125224bc9cd075241241be849586ce286a0ddc78703750e862ad8517074111ce0028a5a88cb005c9c2445d8a4e15ea22cc10b0a7911568f18f4288a317cc95b4441a6461102227c37d06cd112e3b587450eae1eb221dc37504ee34b20b8c69b02e1103602882578402001411242378a96095c11b44019b2e193408343398c6e0ce429d43fd8fbe11021f8c08927264a2423140c98016032414f43ef8f8a1f0c3ca8ef1055d0f962e78f4487bb1a9425843d7802a22e21eac4810c350f2e0708b54876f044c77b43b58fce224444388a9238622b21d6c68b1c5638d43138e0c87472e64096828d15c10e867cf85130ef90d8e71082e9098a005c1028362873b152c8f9429981f60a6201ac4a10a9e1c9413580350b09007e17a801e8733120c537439196721564598437f938a296c08b8b6c80671834019437384462c8a094c09102510db61118760806f0bcc01b405b85b2) (ReplayFast.packedGroup 6 0x15340a440f38f32229c3aa818b06ea23e4405404b8066229c085804b100e207440a815110020d0c3f0404b821600cc453807500f201f403b800502422264438883f19aa074c38487050e16066c7ab8f61026e1da425a84b9097e14c41ba888b112a154c33780c90a1221348ef8f6d243a0ebc3fc811104260b346df8143053e0f2402580f28243001403c807d024233543828f611ad200cc44b4121828e00cc085807500f201f403b882f10d235a43cd870d0eae347c0ce918910c61fb4088885110c2021e2c693910042072c10d4033810e00cc42f82ef10fd021e019881d0066229c3298087036e152445086a51bda044409092f9107d06de019807900ee222c0e887550e16347c0db4087810e3354382900d03a3462401981b7800a20fa043c10b00f201dc4038005010d00ce085886d00f201ec01981b719aa1c148068dcb10fa0bbc42d41b78fc205761a888a6828f0de41ba800b028e0574401818b10221d5c1fe415d914e042c03c807b19aa1c14778900d1b96215c815923b029a0d0c3f54147914e042c417885110ce46243ab87df205633ac3f68343029900ce4538653021601e403b8033100e21ac35285471a5e05744288087905e46243aa870b1a3e021c4314033914e00cc1ba82ef0a0e21ea019c03310b5021e13d819c806701e403b807b1b961d543858033010e206468f8b65021a21ea043c07900f6372c3ab87df236e228c453810b028e3e6c04388110cc6468430683da810f01e403d8dcb0eae1f7c3aa870b0a4e229c03b8d1f010e0d0443c81d51089021e08680870fe20d0c423403380f201ec6e587570fbe46dc45188a7021613fc3528547028e057441b8663234200cc419418b821601e403d88031b96201a0c4c8a702162144430886b23120f7441741638a9a4c0446691770eba3c142d485ab052505461c2807900fa35a481992f2829b210c1c088408133115c04c413780f201ec806813710d222646e58858826f40347b0807900fa01ec6b485331a9a217a090cd9b2311042e1a788a6820f09dc1c684010dde181a051ccc91dc605b421e840081432f845ed862717d1025e66a87fc811b14145294085811a0214033830b1bd22ef481c8e4f0192002c2618655012e19cc2d9849902a24a5c8e8823305f5025e046802707e502360339039004e0324046807f0122025c2b98575018e099c0ff864503a20014111409780ce393c22f9039004e130c2d384dd0a123c6c33981e0811b019c005854d0caa119c2cc854d00ce119c5de8e4f004e130c5ac917f07123fac304827507dd019e046811100ce03241a9816702b604940908127012e393c70880a30b42393c01380c901c205ec053824d04aa4f94083818b0736275447d851d15b6294c5c791af1f19025e0db808da072019c01380c9098636fc6f69369011a02840c4810b026e025a085c0271b7e4da46f684c30192019c81c808d014206240858137923607ac1e485a108fa0fb402880e1026e0e3495a41379a1e384c4de410b804e36fc9b484c30192019c04680a1029a3a6c09b83c907da0ef408540a18186025c0a28352812f231c284408d80ce0324005808d038e06f41a991d502d5023681c8ded24bd019e0b180c9012e4a2c05a833306621f24013800b06a6056c0db8e4f1c22019c79f934906d2023420f80a104aa03840bf41b7804e15120b1c07f004e03241a98dbf06e63a6c02581628317032426186550ce60f3c17d8c15041a0a620a8c2050435028605083b3082610ea0a4c00b039e009c2af410b801600648d882828143028464d4027804e1d6c4934027804e130c3b8875b0016042c0a4856d04ea0fdc1414149804e36fc09083f701f5042e80a824d2005009e26187710eb60f7c1a681510a9a1524274810b004e05248d481eb1e55009e0a18feb004d05261ff81510a920f7c3ad8f1b029216841fd82710c36180a085c5bb021505461ef84c30ee21d6c6d58121071205441748027010605220a8c3df0eb6002c32a8275035618240a4844d06c619cc266410b84ea0522079c02724924eba064c01b05e60bd406480f3010a0f4401340f381e6006c32686090106032417982f5004e35dc201810a81e7032400d82f5000a04ac07940c981e6013c0268047177a05443ad8551114a11ac22280c882a30d04079804d0795052630281d90c11006e00d80f389860b4419f8926803742dc00d83890986013c02693150a5d02861d984210875006e05084c3262a008400d80230506249a00fc0f30caa41bc0a48677084e006c00a83fb099e0ffc28480a1003e04a4349863f0d2a1a340e1810b046e292c8ad818b06be16b2094c33f11a103ce0a484cf0142007c33b8509038603cc0a484cf0142007c00a80210036008c4e586770852109c1fd833b0a12070c17a906f02a20c24005833f042605b400292e7077a0df40db812911be16548078902836f06dc0f48f1d0c020a6a0a8c01b07fe007c1fd8005067e0d040a88475045a07a449884d11aa1054619f81c31bd2062c19388d081e740e46f682c081430ab40a48677085202849aa80ff25ae133c11a85090856109c00d83fb07fe0cfc17a8005025e0f8c2d0833b02a2073411c85211fd2279c1de80f305120f2a11cc239066e0e5429d4151829219dc07f80a125ae0ab419f8005025e0f8c2d084e908524d5426782350a12))))) (q (q (q (ReplayFast.packedGroup 6 0x22e005865507fe029c0458113017e2f0409f810b84b631f205fc6930caa03c486080bf002612b2045c00b067e0ffc349868d0caa022c15f85a90b5a03c42568013217d022e3298655123a134460d400b84b6002a036c6930d1a4f449ef405b8caa187a005c6530016016c085863f011606dc12c8bb9005e091461f806d0ca6320c30182b3090605241f9835308220c540ea81d9190a032c5e6414989ea1a4c31f863d0d2a1a34320863107e610440318c7d0d8a003c7eb84d302b62fec284892922b6302a045c06d0ca6002c5ca81cb0c7a190c34a864105022224045824520ee0fec2d18151077a051428492cd0af245e455d8c330b82318a085c48b0b45022e08582d505b601b40e5863d0c8619040a480c70296022c967917925c1052632983fb0501042e329800b13ed01b600581cb0ca619040858281029241dc11a815105b60b5403641518ca627da0a4c65302160a0431f93e325460fec85185a30c09042e27a86930d2a1a340db8245187e07cc085833f27c631f473e800f18c2134c105815b17f5042e27a86930d2a1a3406b84d3001e31f206bc6550cae04ba005c65500160cfc116400b8396002c06b865502921f1439f8b690cae295c55093191381035e31f92c50caa194c14080d7021608b4314861d27c63d1c8f58c788217195c6498b751716485437f40d78caa18fc96281130ca6222464982810d261a3430d8e3f090e030c39a90cb1706035c5c5400b8bce002a06bc1bb02a1002e31f92c510a6072c0e885ff1906091461f82b307e60f4406b80f11fc6203c784874d034231f45dc8c1f0c22002a06bcc77082217fc64182b30cb619fc3e181d503c206dc2e181f30c1e195432b8a5b16da09643348bb9097612f406b802f021507863078aa483ab31dc208831503a907660f98dfd077107560db8259225e2ee47e4802f0d8a4f520e8c63f0c62122c30141cb8c7e4f920dbc24d1859067e63b8bb9014e15fc20b8c6a833b1a548018c7483370e1417284b706021cf43a1835d0f12137a0c5c08914de16cc194401b8ab2006a0c4c2791501058e529827f1375057617b82ba82a32a9c340867b26c104fe28d813e814b02944f340118e3a0042087d18d021e00020a7c0e104261cfc51c9029158905360708213147240b45404149826e23720a3c43314a502660d382a701b21c5404c4137822640d409b83110cba2dea09bc1370192044c81a89f8827f14745b241378622196c0899035172e044c341903507fe0cfc110400b80161392090c00b0dc5002600580088217002c3af40f38016421a04dc00b1f51026600590c6812f002c3b9407f80161b7a008c00b002101f6246813e80f701fc2534079a0ea030c0a74077a76e2e5203ac68d0d2a0f0483b405d80920262019c6b100b9006e681827706fa3344255400b8016006c3e2803303c6209c005801b0f8a00cc188865b11461974089868303c62254064888b0a360ffc43a403380160544424801b0f8a197c33f85e7114600cc3ec88232656487c45540339156006c3e2800b006640d403c807b02a2002c32c91a100361d9431290488067006c3e2800b02a2210481a87d923ca1d94312928480370014019800b00ee084c03a807d012e078c18882f11116197400d8894812f01dc109882300fa002c0708151074a094203ec751029101de03b873f029901de019873f0016078c1888ee9107d01d603e80790f2a330426b8823006605441d2800b02c6042c0a3889903c60942019c005006601d440f403380ee01d401987c31de21c1c0a880050136025c529409b84ee05441d2800b0cf6021441b883f0cba04dc1be838506ce20a203bc00500ea1d440a8807900f6057203ac0750ea2462a03ac82302a200cc3e6876b0e7e01d413b8077061a0c741ba855102a2002c13b83a504260c1417f811105c6365c681809b06fa0ea41668227033e09a422d8607020e183419f83b70ff101de39f803300161f0c778807500ee0384109922d05fe0b8c6cb8d03030a0df41d5860d0d8622aa03bc00b00ee084c07040778e7e1e5417f863900f201f429988968067221401987950e0e01e403e807719820484085800501e6347c40a412180f21c1c03b80051066347c405410b85de0014090883a8067208401980790e0e01dc085416381c2002a0aec82b1b9620fa0a8c86d069a1fd2090c7510e0e01e403b918902410536424921d107505268c5883a828f1e543a8807900fa03cc0a49189028d05263ca875110aa4624079414799822162079c07900fa03ca09bc69f1f1218349db88a28243347c401410b9a3e1fea079c835198220e2025c12f0caa4dfa019c005103d002e005815d0fc9002e01988a700f201f403b800b11322074025888b19821e6c3868d1f0ff20d2c41f404b914e012c00588a10d4a2074019889900f201f403b854d0292225425f853303361e6c0e6870d033a04440b1400b8096226c019889701e6012c453810b00f201f4090886111f20dd4005818910ce1d543cc85348243229c085807900f6051c3cd87990e1a1d5c3ee8dcb026e0dd409089030ac249a41a19191029904de453807900ee23e409b87ef1a3e0d2c419414780f201f46608535026e002c4474137914e1a94329869911f2153443b412186ea002c42b40f38096206407988a70d4a00cc40a807900fa330429a880d1022) (ReplayFast.packedGroup 6 0xac6268bad182630cc62e8c5b17e2035467287bf09b2069418f82470d8a0b948f6800d1f921cf40be85bf0d7100ae329824102d6013419f8c930cae140400586430d2a195422391a701ea0da40d180fd01b2043c08f8bef17e62fac1d3802b242a00c208fc6530636036c551410f801630c45f680d5048d03f600580fc81f3179432b8655205e008c0d780f881fb2eac5d38ba304562e7a06cc00b01b22fbc608899b1861036606a8ce50d961c5406c8beb2282303a07cd1a9038e1ba2066c025003201f43f38095019a17941c8902e819b1a4c31e868d0c820fdc28485a902b6050c5f18bd317ca03ec2c589f0816b006403e8025012a02d40e480cd0bca19548178023088e1ba2066c07d004a006404a83f70a0605ac02681c90d920cfc1a687e70d2a03e407f80cc81f301343f3863f01f6095c30240b5804a194c00c807d0fce0254349863d0d1a195432085a9016a0fdc284814302b603ec1088be2816b009400c833f0bca025432a8657205e008ca0d81af02d501f601280190fce179404a800b0d2618fc31e868d0ca619541ff82410bc602d40ad816501f22eac62a8bef182230c40699141189a01f42d480c080fb1a4c34682c90392063c03e40f98c560062076cc1b06b22f240c98c06816b16f40058657173a2f6c5ef8bd719120a9436286c71f923ffc7fc90d317b207c405a83bf021d02d61448243000100c632980d519121b3435d82d3054e0a8c22a8ae0804b009432a8657013a04bc5f1402580320254329865508ea1bf44a74019812a1044109800b0d261a5434686530caa195c216880f1772315c63e80310032134c99786c51fae009409880fd01fe2fec605872b0646253a012c34d1fae3f24012800b18ae056c5fd8241187e059460f87bf062a03548a08c61034a0a9402a8655016a04ec07a8446816b13d427d890b190231c42be8cbf190500960058c5702b62fec1208c3f02ca307c3df831501aa450463082a50c7e18f42de85e321a600343e0834d09f615f46404019812a10b45dc800b18ae0354407803118fa104410986930c7e18f432986550cae136c007805f09ea1b143638fc91f5e02d40128241205e30fc2f185bd054a3fe400c90d3189607c400685ff231a047c2348279168102d607c8095082210b45dc880f0062002c62b80d518fa017c363876f001e13d426d80b5205e0f0c1ec40b5801610b463e800f09ea203c26d81111772315c06a803108fa10442de83f902661b9c05a8bfb02d613ec640859d252902d60058c5701da057c72d80b5183d04ce34a800b202a03d407d40f9812a10b463e880f09b6195449740ed82be195418a833d065e0cb400c8b0318660e9c607409584aa029c04a81451771025604a80a701d310740a4409584aa029c5d7810b18cd014602880818caa109c7fe4019854a4fc4997400b8102002c00c8259014e02540c1848b20ea05245d7409581da0066040800b0d2618fc31e814b07e2006412290b48033020405380f9083a002c044869302960d948c0846318a2008c320809501d211f41de8643050a3d040c3828f020a195400c865702660f0c1f885bd0d2a1a341f285df187e134c60586c1189503e6040800b01121a4c0a583652302118c62880230c820254074847d077a190c1428f41030e0a3c08286550032195c09983c307e216f40c18c4717be30042ef80f90ad630d204ac08100160224349814b06ca460404a846283070204005808902b318fc301414b84b6195404083eb028a029a0a4c41917690256040800b26e2029c04a814581e2042e212841b18d503c6633841d18f90256005808118a200640788693261202541b24105806200bc61240ed84b609645dc4081810203a634a824d20062092060c5af0319020612d80810cae1a4c34a868d0caa030409790c509a50306329894f022641dc16c88d0816b064460540a58c7e1212040c081018602e431f839881030d3431f80812546227c05280810d1a0ef40ef8b3d049a0382052c08125460d343468653014a0ef40ef8b3d16a9029631f889e8103194c04083bd13ee002c32a80a4811745045ee4081867e0d34038841100161a4c3208245049a02047bf81c9038214fc0f381c9082230745db8c3d185641cc0178fca8103002c32a808b01d216bc62e80b50182190c34a89d505be0da45db8c3d1cb602045fc899b183903a6045800b0caa190c34a865301d206f496681c30af64ad42938bad18262ffc0d6829081d3190c34a865318be2edc61e8c2b256a00bc0f9836900c6396c3628bf91f920412045c0b50182002c34986530c82154c0f3853f0306020404592b502fe304a045cd8f01c101b61b489d48017002c202808b00da3fac16b406d81160d3400583ff01d201b43298655123a042a074c2590016194c32a83ff014e01b40fa891d18e6108c5da40b7801e2f52045c25b00160ffc045800b18ea23cc05b82e101d203b4053814518ee2ee42108c7c828b029c3298158816f18fc31e80c5016d03b64798c750c7e18f407881fb25620b82045c2d50116002c31e864104b6093412c907708060ffc0ce8405077a4f8c0fa81450a12029c00584050caa3d5420f881b02d502fe3298655160a0e145b740bd9a062752045c08b0296002c31e86430c8208f447093b88117002c31f863d011602f4062825b016d022e04580ed03b5)) (q (ReplayFast.packedGroup 6 0x2e540058889027a183c62c405188221f9c349863f0d1a194c32a85bd0bbe0fe41ff823b0bde030477c852b094244ec30185712695013e31f8113096208a201ec62b000100ce6178c230d9230aa016c427004b00042f2800d001618fc32980a70502098401280e9005a114c2ef8602805b2ebc2128c66804b00042f2800d0016194c012834d04c20a0411e86930c7e190c34a868d09524dbc23e85df0de212b4072829f0c0a180c27890d11c35009600086530405004e16383d48003000431f847b0902180a000c001002610b463e4013805a004c0008411004a0034005842d084e315c616801901aa017c36286c71fae3f247ff86eb187e00f41628c2d0016315c34a8207006603bc0728c1f053e2f3472590e30326302a019c0832142367c3d88c8117f607dc605402d80260004208800d00161a4c34a868d0b7a10b4213880f18ae006406a805f0d8e1dbc016840f078600cc99984d28067195432b81ae805b0004208800d084e0064009842d0016315c06a805f0d8e1c643628fd7203216f401284f50d261a54346800f09a630b40058c5706fa0cac1308ee50b1202c462581f117f60a8c82589290b9a0852009cbb9085a0006012800d0016194c01685f90b7a00045d58ba500262ebc2e785d317762e9c37587d50e422e6c3ba811d00b9004e5d28bb500162eac05386930d2a194c32a83eb08be004c14f8b9b0066465424e84a505ba1b545af9017018e1bac1628ba680030034053847d000230a420d8c2520ea020427a804f016d0006329802d001617e42de85d30b9e11f4028806320ea02048c084f5009e003c0008bda80c7029c329802d0bf216f42e785d300a2106c31f809500fa047430140518016315463f8c3b073a1f543908bc90eea04748c08c6f0776319a016cbb9005a31f2015c41100c50096015800d0caa11f4012842d014e01445d28c290836309483a83c9103613d405b405180560034012842d014e174c2e7847d0b7a1954028806d095a0fac072807f012b002c5d5841b189d01b6053802b0b7a002c0368bab18b230c420d90f5189e3f2422f86c509262f0a036c02b014e16f4349865500da0d9427a8403001e000440d807f80fa106c5d387d5173500065eb87d5000101f661a87d5178901b608e815880bb0eec5d84051801600ac0068025085a173c2e985bd176a315462e8c7f1876015406a82a721ea1f5439090171f562f243ba811d230231bc63383c508ee110c04d807f0242149c63d81a117ee140c84b4033814e195409f89e4804b002c32986551772315c6168c6118fa0354017802d0822203c1ff805f0d9a1aec012888104c240fc11d85df183e323c0194025985a00bc0058c5701aa104402f86cb0f1e1c543638fff0d261a5434685870942014401284d309b603842924025804a16740ab8c8109f62fea012c00b18ae318434a868d004901460058c5718c21a4c34a868d001e134c0288331004b0f040128c1e80a330b40058c57232a2f32016c47d0d261a5434680a7021641d404084f5009e003c269402b805a00340158bb9185a002c62b8c7d1e1a042c01983d7007b0e0c625403380162ee462b8c2d18c2320464180d5005e0a9c0da847901e500b6006800b1e1a00640158c6b1772315c61680d5005a13cc2ce841100be1b1c7ff876f232a2f346428c71078a0f6434986950d1a195c63e84db09a600c60b28302805b002c0158c571772003406a8f0d18d6006460f80310d9a1aec016403180be06fc078402d8016315c81f8c608057194c21685f8804b03543298655034e0e9c0ee8b030b0e14640bf4019820a2ebc01e8ba4801b014431f863d0c861a5404a80190bca0094006811100560df4120834d067e00b401880db07fe178c21c8032806300640168025067e0d34120802b06fa003408885e5012a084c31f863d0c861a5423e803107fe178c019c61900da396c35f816a806317941c886530cae140481784f5001e40b2016c025067e0d3401586530caa00b405f8a8a805b0094015800d005a0cfc1a686530caa195c98d843f070a271a016c33f069a194c32a8657022e4c6c21f838514b900ae120800d004a00643f385e5012a1044015815f006201f4649833f013e02d427a83f70a06050c00780fb18f6306c61d81a90016315406a802d00b2018c36282a500663eb45e4805d18dd02d681780232835027e05a8c5a80fb057c005863f0c7a0ffc2f1833f1cb601f46268c5b18ba304c5ff80d503220e1a03ece5b08221a4c34686530caa07141648729031e0394076938d02e100c60af87e70bca1a4c31f863d0d1a194c32a8baf17462eb45da832d038a136c00784e109ea178c72d82c91742063c0c88170805700340128019005604443f385e5186a30cc0188c9309b630ea018c63f0c7a01f2015c00d004a0064018802b17e100c6006802500321f9c2f280950822002c0188c4d175a316c67286c51fae3f2404f8c93016b136c62e409f822218fc31e85bd0bc63fe46228c5d02d60b0c99f80ef0402317a03ec2b10bc500c60068025003200ae08887e70c7e05ac23e80ef013e429c302400d804a00643f380950822002c120800d01de05940af8b9d17b62f5c5e8847d01aa33948a086c517ba3f2404f90a717d214dc5ec400d8ca6006403e82411926195c2808025012a1044109800b016a033407c850309ea) (q (ReplayFast.packedGroup 6 0x1d2c51a40098746270a003c42b251100060008009085e002400080710caa195c0978001001210c4000800900e2001c00586530caa1a3400c800f09ea02843f181d705521a4c135806f0912031c00a84750019003e00c80070016003c0504009800e000431f863d0ca6002400980250501004e0008013122e006400386930c7e18f434a868d09a6003c27a80252725004e00380010c7e18f40048013004b09242f140198012002c62a800718fe189463e4015800e18fc31e92fc8027001c0058653050200366418c570c4e31da004c25f0001001e3298009129e009400086930d2a1a34053801302ce097c0038be309a610640068bde800f00249e98013000200ac005869500320a7c1a6824901be40540b08015014e0024349868d0ca6001c60d8c5517ee30ec1158c5d1a2e16a40bf402b84a6000200cc00902a1004e004801300010056004800102d2004e129803f00161a5414f815080130004009816912a2005400480010026094c0b486550cae006401890c517c5006600586950271005630680091dea0df4000801304a605a407380a700e600fc00a825f0492006478c85ed00162f3462b8c2d187e36cc5fd40198002002c31e8643062a044c08d833680130024000801302d21a4c34a868d003200bc154802d122e029c12f802b09a500be000801302d2016a016c001085e0aa200cc0010d26195408990770c3e1adc6db842f014d0026000801302d2039c3068553037a006400483928033002c34a80010026094c07381bd04120a5c4fc40138caa183432b80130aa60064017839325fe0094016402f805a004c000800b0fce044c0378d1700e201d2016c0a70bda0064053802b0002097c63e402b8a2a003a00cc019014e000434986950d1a00f412f85ed09a50066015803d17c6195400c86fd279900ae01e802b0001006601e80010d261a54346843109a5004e0008019085e004a015c1612351004e01e801900561954306800b0cae004c016802f18aa306c63d8c7301ba11c48ce8b6514a6045c40b89bf01323bd2017c65509b62552016c03d000201c402d8be280271954016826f16ca00bc0098bde807b000432a865702ce04ba017c42b000100b6000800b18aa31cc63384370c5e31f200cc02b0caa0004053813f003200b49ed8c66805b195409f865718e6467420a816280330064000402b8d261a342d4402580e2000200cc0eb0da50036000865527b5002625993cc800f14340074001801618f432986550c8200040068019004a0154594802d20e21b14004815f00560b3c01e80070a1203046398bf718f611c40d98096800f00040038019004a00b41a6800902ca057c01e833f005e002c59490710d8a3f5c05386930c7e19040de80a50b06160427a83ff08b2003c8ad8bf71252301a01ec02b005a00240af8165039a0d3419f8025000e000432a86570552154c017837f1ee600ce0ca8a86805f002c5948bd701422f442be808a805700b40048165069a000432986550cae2c0c0158be118e6004c98d4009801a18b40038019000200240058025165241c436686bb001a41e461c40098032029c0058007007a09842fa8001004a2ca483886c70e321b1402a800d001200bc10b81f30c5a30e2004c2cf181a309c1d38627001200ca01ec001001a0954315862d18ed00b6000802b01ae02745f0402b8c5a0032012c00d000218b45d94019801a001c0058653082200645d38025175e00ac1308ba50bf216f43ea9181173500ae2088655003200945d783c92449009600080191766104c5da40198002006401289e118e5009600c84110caa0fac00080071872003434983c92302489460b8bc7184e16f43ea4019801a001c20b8423003230fc61a82b70c4e310200cc01904aa01a200cc00d08421044003800b0ca609842fc8c290b7a108420b84110dd61c847ff8c67232a46045e4400d800e000400586530caa314c5d58c31165200343628fc90032104420b8423189e315c03082b70bf230844cb936480330064000800b1756001c61886550cae04bc19f81110016314c59486930d1a194c1a6815b02ca31545f78c110b5a45040d28f690b1e0ea452987650e7e05fc7b6879e8033002c32a865717b643140058bdb003200949e14019867e002c00c8bc317b600046298bab165200343628fd70caa195c1bf89a9150e065c608815f069a31545f78b03267e3dca00cc00b17b600649e140258026315200cc00b175600046298b29001a1b147e48007186200642f282610092179c7fc84d5188500660058c5704aa0ae461040138a1e003a006d0710016108462a4007801600040098653000e092c63b82410d2a006414b8ee5067e125a003c24b0482002c00680130ca6001c772832b067e0cbc24b800b00022ca462b8c2d18c22fec01782a70362189c64185ff033e31c4208846f01e5001e125800b00261a541208297000e0066329804f13ed001e005863f18ae189c64182c7000d00361258bb9001600345d540138032004c00085d30bbe31dc3138c828033004c00585d318ad004e0058013000218a462940138002189431785df18f10036000862f17650006005800d0002179400c8bab04c2004c2ef86251775004e006800b0002179400c8bab04c218940098bba803300042f28025005a003400c800b007a315401586cd0f6609840288653009e) (ReplayFast.packedGroup 6 0xec5c680851bda1534010801f001100ee4e1803b022e09ec5b5403b9386074c010803b15c205cc5e58b988077270c08b8b6b129e04444548375010e2d5200fc03b163a007c5aa402393ee0bbc5aa401f9732000e1d2852700a62b841ba854f115209dc011830d009a000c1668297044e084c10f809101f6093c3a082f901fe060455183950b2a05b493f83b5088a3b342318b79003e08fa026c37d070a0d9c551400384ee22a41d491010eca18d433286630cc21cfc17f8aa316f20134001821305e20d9c071859080a70d5401089c307462c741c0808516d605cc0278051822e1732027c00514b101360018367044e02442ca40498f7216b2000c0010aad011e00093fc808b0004797403d80020ec201dc001071d00de0008698806b00048b34031800216da014c0011a5d00760008e68802f001400b40198b9a2b6a00bc01706a2000400b81551ede191c325937f009a132423283070aa20f8c204834f0eb6131c01d88a500321acc2f88691003a091409c401da87a098414e80b2803317dc817401780521d6c00e80190516388400b870300420f8c2a881e7006a1a0200cc94f002f00c4014801d07c605540928019021210f400b855104da12d40888e2100421d6c0f3852d0f2e3d5c901403182aa049c4e680198aa20f8c9778349003a1d6c0148e2107c60554093855104da192c25a811104ea06ac304860d087a079c0108019015214b43cc87dd0d3a2e6200cc021005e14b43cb87991eae1f748888230802f38841f1803102aa006471b830b06ea07f413984c9002e0c1a018ce2100520f8c2a892ef006200dc1a98155069209cc4fb4037800a00da00bc55125de005c29c40378aa20dc401883e3006e0554081804d008e47044fb40378aa20f8c9778e2100a500c600085511c4200a43ad80312172002c0f3897315362a3c53a81d3062d00c634880290aa20f8c9778e210eb6005c1a4828b004215440f38703006200d63e287950e06251c7a8848f08c610f47708938805711b47af80a2805300a409b87cb0f4a1f1439f81130aa20f8c97780050eb600ac24784a30936128419f81990676234401080370a5200d400283e30aa202340a3811104260a1c02280930bb100d619288bb0e06165a015c75b07c61544231844925de00ec01a802b0f4100d632789eb008e453a015c0010aa20f8c97785f51ab60cec33a823d08c650f42d9803b0ca21324015820f00d6023c04980ba805709940aa4029800a0f8c19f8199067e0554014800507c615443ad802b008e040a015c90b08d100a60008005067e0554232836d0eb615441f192ef06760d0418a84110b7a16cc33a823d0b6a05e4014857b056a013402384d103d2328c7008dfb1a2a032c117401b86ca11f49234015805600540058a74802b00d44e9802b0cf6001401e80a7001625cc5048aa5002a299c1ad84911f062a6c28a8085151d00560058aa50cb2212c4b9867b04ee00545478067098602142a8825105de0c349158a9b0042492400d401580162a9428a912d0f8a1e540838015087a2a040b682ef0a6a008201ec02b014e0014005897314121ea45434035801600ae015834d11a100c67c19336805f2a9454d83a1151d00ae0128345014e00ac01780e10426053428e850b153500be0158025068a029c1a691fb12a2251c15580210cb200c4262802e806343144eb80351f061f1439f8785062638ec90a80d1135e00c40104035953626ec7c78b6480631964265802f9f3a154c6c7402b804a029c00085ed0d520ddc34c82bd0426153c0c44025868a0d3446f40138702004c7ae40238c1a183c03b40218042008c5c24021804a00840158137170e26d41ad89ef005a113c56b402d8f861f34778876b23fa1b0a010c02100162a52015c021161d00960028a4c80470d444a04021869a250200cc03502a900360708213026e1f0c77887c50f2a1cfc00689f913e22d241578639097e1a8a006c37506ce09dc1768397072a008c696400b801a002c57c400d800a0c54005899100322c2451491bb160621bc487858d163e00343488017156e2754086828d161d005e2dd802104fa0bdc0ae80ad240d0036005886f132200645848a2923762c0c487858d039e005c306800d06ea276a006c00b062a2c7c51482e5156e27540069022802f16ec010801703560d5c1bd40198016264432f80191606001451482e5022e40f4800851b0bce029c1ff8b1a803315443ad80a70bda00640028a288033426c88f400b8016006401280e1042616f418a867b1112062423940258032002c2de865f0cf6222433f87c5000a006418a8a5b004a271400585bd0cbe1cfc3a8921d1eda084c088837f04a205544ea8ae3061e0fd46934025803227e2005c01913f200ac18a8019004a2e5c3f38005068e002a015c01916ad0096012831504f2084c070911f0cbe19fc3e28751003227143c98ae304a227e2012c4730033197c1c2849f0669005600a837513a5005632c8a7513a609dc6cb836b0c9a0df4688860d1dee18ac88040139dee3e3494886131fcd003e2f3873a801b17b405385e70cb2003458d800f0f6e0ffc0f68b090ea61d5c3e3874b0fbe054c340400f946a1dfc3a4860d037100362f3800d0f6e28d43bf874b0c4a3e2a006c1ed1f021d5c31287df0d85002e4ea8a5b163e2a9457185e70c563e041d487b70ece)))) (q (q (ReplayFast.packedGroup 6 0x14400b89268013384c004401b80a2006c01f8249001e0014347806d00aa0d941c580410a8a040a00dc05100360084007806b00ce022408c80250fd200f2012c06d00d6003c00c80451db63b540128cdc8043003c347806b1fea0084047907480431a3c03580208037003c347806b0035024e02580491df901e6028802b00f600dc2768647009201e203dc3df001e02440b2840f1e1a373c03d8f38812300ec028806100de01ac015407386ea01ca047c0b90186062a045c06b0b51021e030806e807b00dc13684890c9e13f401e40858912019601b800f081e1bb41e9400380ca000a009c0130de9020e009891a8103004c055407f80260b2a03ec01303d501ee3d180028087004c0214079a686000a03bd355000501d6922800280e7004c70d40718d66000a037c4ef000501b6344800280d71a9400140698d0e000a033c6850005018e338800280c319b4001405f80260e6a02ec013121d016e00986b48057004c0f4400b80561e440054047818602e4062847f008d00ce00787e90065015e028895080ab00dc00792890cd5014e46f805186a2000a027c00306a224ba025c341000501262fb8002808f3f8c00c4045808a4a844a540458ac2156449b403b8be6000a01bc00306a215444934035800617dc2f9840a8067022400c40278cc61a842a985610099006600f801880430224231801b803612a2007c00306a2003c6d5868f03f249942f98032801f009c00780210a89003e1a88027000a19bc007831904461a3c3984021898615442b293150cde0d440028027004214248bf812a80430c2c01392b70be619bc18580350aa20d44013846109861594002817b004100d6007866f004e1a949a1845102dd009e01380368067444c6df866f019e003e1a080c9001d00c607f937880270d3c1a680128043012c0fc401d884e00c423f80330bca000c786866d26861f9c27781f509521304347858300420f8487684c303f2007409a4031806617940018f0d0cda4d0c3f383c926e2130c0fc81231e1e07d4018815b1f75007600e8034806717940018f0d0cda4d0c1f383e90951006600c804e805f0444016c01f003213b2015c41100bd0036208800c801710440054029882e029a012c425014d008e28880a68043149c2c0401d830a008200cc5490041005628980a68013006452940038012000a009c009129d003e00489f6801b002428f400b8a460026007800b008e0024094400b93ce00260028009001a002c09b814f0f89002e009800900162a02006c01d001e152401185b90026002400a800f0cf6019c0058005001a00ba011c02100260024070801504ee0dd4007867b00ce002c10f874105da0df42d980db169a00ac8e58b7a803b00541ba80130cf6008a00ac0150012038410f8219001e00142a68feb06c21b841e38d7f01fe365a00ac01d002a04dc3e2873f001200140288a38803b004c00480e1001e005433d8067043e08641ba8cb11dd60074944802504d90076007800901c2087c10c8375002a32c477582f100390096009800f001219ec033854d0a92079c0298b56801300240078017014e011c064803b0f6a087c10c8113062a15440028241049a095412980251cde35f41cf807b078d00960078047002e032401d8551002600140f24009801e1544023801701920d9419f8005001e00b42a88103006600940148047002e004c024889d0db20022019c00f0616011c00b80c918a100b60078047002e03242a8809306c900960078047005a08f472a802507d20f844f58113002e03240538005006600ec3da805509ce35f49dc837d008a004c166914b121d011611e804504c101560078047002e032472a802507d20f844f5802d047a00ec09b87c50ea215440028295078e13243c190f904c601e49dc837d11be07b4481403b801e0cfc0234033801e011c01283e90d2200ec00b833f00e500b60078551002e011c06483f0804b003c02380170192154404484630616314200fc4c50041004e19d8013001e011c4f34013801e0cec0238005069a005401382eb0e060532007c025044a0d34007801300160094002833f002a29d40808033003e0ffc06d401f8cb20c8401290352002007c016401380160cfc552400f869a003c0058a86801f2c0c5b6800f13b20bc402a400f82262db41908025076e003c009860d16d24cac566405596da0c841be8d0313b100960128005139900962398025000a002c5148a09026e12540164053a22a2d4a028c0e100ae2b12004c1370f961e943b1805101921c0c0f38593001101463b180210c3e25446fb8008808f005c00a401d803a011a027c53d004101368b5802080771cdc070401f85c6007a01bc01713cd008e3558036803f0df405e4009962a145c5c7400380062c741a6894e8007013c4fb80030012008c13b89c3003e00841d28b99171a0a840bf877703de2a8c0b68caa80072e6400f802100062d52011cae1003e00841d28b990046270c0bf825c80472b8400f83a51732014c4fb401f80460e945cc8ae1025a007c5bc803b171a05fc220403b8cc6270c0028a5908961f7c3508553009a08740b6803a809b270c52c844b0fbe0b9c25a84c50c762dac97d873d201a0ce200fc01f13ed00ee02885cd269a2daa00fcb99074a2b84096804f074a00242e68dbb02da4b5c0bf4009874a270c088811716d6) (ReplayFast.packedGroup 4 0x1c404240098002000c02f800b005e384a000c01b004e000400185870016017c007803308ba0084709400180d200dc001858700be003c136864f003e097c22e800900fe008c2aa8ce11d8e00a40008ed4801300047094003801202042a6800d00060092006c0090102153400d800d0039002e02880428013002c004801d81220152004c01d00121534001401d804a0026007800900a224da005c00f0012005c005801d004a2d1200ec03700360036007807904da191c263803500dd002e004805f009200dc00d800f09ae01bc32384ed04da4d7403d801d086a3afc6d88cc51c32003406981a50f1a002c7eb931280130024016802f885a00dc00d806f0c8e109c136402d8012008400d802780de018402a4021801e01a401b802104da193c0004021801e4dc2001c08b0036003c9b886f70005002600480210122153400d80850b490086004809100fa0192004c02509fe009456d805f09ae0bf49498021005a0024017817302ea05dc5c78561004e3af470b8eb90fb21cfc0a3808d00723ec427b402f9bc6379498b856109f213ec3a98f5b153d002601b80250036003c0b6800902222c8c27584ed00ea2ddc21480c3080d00b6012804d005a05b40888008804b006c9804021801e11742a982fd171e198c35087d90e7e00bc046401b8036)) (q (ReplayFast.packedGroup 3 0x1c5c1e681148003014400288c10096000446f811712a2017447892230336251c03b89388003013c00d8003010e002c000800f004a00249b88e368003000401b800904da003c003400180aa00340048003001e00dc276801500021de200ac009006e13b400680150003030c0188003003601bc031808301861924004803704da0004039836f00b610340494015801a002401b826d09c6006c001806f0c8a005c42784ae801b003c006890b00310036001800f00ca011c00a8003001e0502005c0910012003c01b826d00f24a22004c003003601d2001c04900760152000c04b00a2000c00085870055000600080090036) (q (ReplayFast.packedGroup 1 0x1444a640038002014c02b85e500960144307805d002623c4057824f070a183c2e38f8900b207cc3ec87db0e7e1d2c3d58f6d1b5e00e407b82170022) (ReplayFast.packedGroup 0 0x14000803b0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34243 : (runProg 6 (evenMask 217) (s34243,get4 s34243 0) p34243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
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
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34243 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4063 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R Z5316 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1802 99),Z6262,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u117 Z2764 117),Z7420,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4556,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,(R (R (R Z5458 u38 38) u50 50) u114 114),Z1103,Z1103⟩,⟨(R u71 Z2013 71),Z6702,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7675,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4819 u12 12),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5610,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2232 99),Z6900,(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3447⟩,⟨⟨Z637,(R (R (R Z4973 u50 50) u78 78) u114 114),Z637,Z637⟩,⟨Z1557,Z5821,Z1557,Z1557⟩,⟨(R Z2451 u127 127),(R Z7163 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4215 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5340,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1836,Z6358,Z1836,Z1836⟩,⟨(R u56 (R u54 Z2882 54) 56),Z7474,(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4671 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R (R Z5494 u50 50) u114 114),Z1129,Z1129⟩,⟨Z2067,(R Z6789 u108 108),Z2067,Z2067⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7723 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z470,(R Z4847 u12 12),Z470,Z470⟩,⟨(R Z1363 u28 28),(R Z5652 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2264 u12 12),(R Z6978 u108 108),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3500⟩,⟨⟨Z705,(R (R (R Z5011 u38 38) u78 78) u127 127),Z705,Z705⟩,⟨(R Z1604 u127 127),Z5966,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2495,(R Z7223 u108 108),Z2495,Z2495⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4315,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z998 84) 92),Z5375,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6446,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u121 Z2952 121),(R Z7535 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4745 u12 12) u50 50) u78 78) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5532 u38 38),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2100 57),Z6850,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3339,(R Z7793 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z519,(R (R (R Z4877 u12 12) u50 50) u114 114),Z519,Z519⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5715 u38 38),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2345 u125 125),(R Z7049 u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3566⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5042 u50 50) u78 78) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1656,Z6042,Z1656,Z1656⟩,⟨Z2620,(R Z7283 u108 108),Z2620,Z2620⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4427 u38 38),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1019 84),Z5421,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1965,Z6594,Z1965,Z1965⟩,⟨(R u57 Z3029 57),Z7618,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4797 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1232 u120 120),(R (R Z5575 u50 50) u114 114),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6878 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R u92 Z580 92),(R Z4950 u78 78),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5766,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2413,Z7122,Z2413,Z2413⟩,Z3613⟩,⟨⟨Z802,(R Z5248 u22 22),Z802,Z802⟩,⟨Z1743,Z6150,Z1743,Z1743⟩,⟨(R u99 Z2659 99),Z7364,(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R (R Z3975 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4076 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z851 65),(R (R Z5321 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6282,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7439,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z268 u22 22),Z4584,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1108,Z5468,Z1108,Z1108⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6725,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u92 Z3115 92),(R Z7684 u108 108),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4828 u12 12),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1316 92),(R (R Z5619 u50 50) u114 114),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2238 u108 108),Z6923,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3454⟩,⟨⟨(R Z647 u78 78),(R (R Z4980 u38 38) u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1566,(R Z5837 u127 127),Z1566,Z1566⟩,⟨Z2459,(R Z7169 u108 108),Z2459,Z2459⟩,Z3713⟩⟩,⟨⟨⟨Z35,Z4255,Z35,Z35⟩,⟨Z935,(R (R Z5346 u50 50) u114 114),Z935,Z935⟩,⟨(R u99 Z1847 99),(R Z6386 u108 108),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u56 (R u54 Z2890 54) 56),(R Z7479 u108 108),(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4688 u50 50) u114 114),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R Z5508 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),Z6810,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3306 126),Z7770,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z486,(R Z4859 u12 12),Z486,Z486⟩,⟨(R u92 Z1370 92),Z5665,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2308,(R Z7005 u108 108),Z2308,Z2308⟩,Z3517⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5015 u50 50) u78 78) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5982,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),(R Z7244 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4347 u50 50) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5384 u50 50) u114 114),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u117 Z1903 117),Z6470,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2957 121),Z7554,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z334,(R (R Z4771 u12 12) u22 22),Z334,Z334⟩,⟨(R u71 Z1175 71),Z5543,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6857,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z7813 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z535,(R Z4887 u12 12),Z535,Z535⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R (R Z5726 u38 38) u50 50) u114 114),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u126 Z2380 126),(R Z7064 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3574⟩,⟨⟨(R u71 Z751 71),(R Z5195 u22 22),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6086 u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2640,Z7298,Z2640,Z2640⟩,Z3861⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4439,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1047 u22 22) u53 53),Z5429,(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨(R Z1975 u118 118),Z6618,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3033 57),Z7622,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4801 u12 12),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5588,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z6886,Z2180,Z2180⟩,Z3415⟩,⟨⟨(R u92 Z589 92),(R Z4954 u78 78),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R Z1496 u125 125),(R (R Z5774 u50 50) u114 114),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2426,Z7139,Z2426,Z2426⟩,Z3618⟩,⟨⟨(R Z807 u78 78),(R (R (R Z5271 u22 22) u50 50) u114 114),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1756,Z6166,Z1756,Z1756⟩,⟨(R u56 Z2672 56),Z7383,(R u56 Z2672 56),(R u56 Z2672 56)⟩,(R Z3988 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4087 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z5328,Z859,Z859⟩,⟨Z1818,Z6306,Z1818,Z1818⟩,⟨(R u56 Z2831 56),Z7455,(R u56 Z2831 56),(R u56 Z2831 56)⟩⟩,⟨⟨Z289,(R (R Z4600 u50 50) u114 114),Z289,Z289⟩,⟨Z1116,Z5479,Z1116,Z1116⟩,⟨Z2035,(R Z6744 u108 108),Z2035,Z2035⟩,⟨(R u126 Z3203 126),Z7706,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,(R Z4836 u12 12),Z440,Z440⟩,⟨(R u92 Z1328 92),Z5630,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2247,Z6940,Z2247,Z2247⟩,Z3470⟩,⟨⟨Z653,(R (R (R Z4985 u50 50) u78 78) u114 114),Z653,Z653⟩,⟨Z1581,(R Z5846 u127 127),Z1581,Z1581⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7184 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4264,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),Z5356,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 Z1854 99),Z6406,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u57 Z2939 57),(R Z7484 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4736 u12 12) u78 78),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5512,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u120 120),Z6823,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3319,(R Z7783 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z490,(R Z4866 u12 12),Z490,Z490⟩,⟨(R u92 Z1376 92),(R (R Z5681 u50 50) u114 114),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7023 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3524⟩,⟨⟨(R u7 Z722 7),(R Z5027 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u92 Z1637 92),Z6006,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u57 Z2521 57),Z7263,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4371,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1009 84),(R Z5396 u127 127),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1919,Z6510,Z1919,Z1919⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7574 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R (R Z4778 u12 12) u22 22) u50 50) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u56 Z1202 56),(R Z5550 u127 127),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2126 121),Z6869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3372,(R Z7838 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R Z543 u67 67),(R (R (R (R Z4893 u12 12) u50 50) u114 114) u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5737 u38 38) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u126 Z2391 126),Z7080,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨Z768,(R Z5209 u22 22),Z768,Z768⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6102,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u99 Z2647 99),(R Z7316 u108 108),(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3868⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4467 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u117 Z1053 117),Z5435,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),Z6666,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3048 121),Z7637,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4807 u12 12) u50 50) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R Z5597 u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2187,Z6890,Z2187,Z2187⟩,Z3425⟩,⟨⟨Z606,(R Z4959 u78 78),Z606,Z606⟩,⟨(R u126 Z1530 126),(R (R Z5790 u50 50) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2431,Z7144,Z2431,Z2431⟩,Z3635⟩,⟨⟨Z811,(R (R (R Z5292 u22 22) u50 50) u114 114),Z811,Z811⟩,⟨(R Z1763 u114 114),Z6198,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2700,(R Z7392 u108 108),Z2700,Z2700⟩,(R Z4011 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4095 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z891 84),Z5333,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,Z6330,Z1832,Z1832⟩,⟨(R u117 Z2864 117),Z7459,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z296,(R Z4647 u127 127),Z296,Z296⟩,⟨(R Z1125 u118 118),(R Z5487 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2052 u38 38),(R Z6775 u108 108),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7719 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z460,(R Z4840 u12 12),Z460,Z460⟩,⟨Z1355,(R Z5637 u127 127),Z1355,Z1355⟩,⟨Z2254,(R Z6955 u108 108),Z2254,Z2254⟩,Z3489⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z4996 u50 50) u78 78) u114 114),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1600,(R (R (R Z5862 u50 50) u114 114) u127 127),Z1600,Z1600⟩,⟨Z2482,(R Z7198 u108 108),Z2482,Z2482⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4283,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),(R (R (R Z5367 u38 38) u50 50) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1863,Z6430,Z1863,Z1863⟩,⟨(R u57 Z2947 57),Z7506,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4741 u12 12) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),Z5516,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6833,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,Z7788,Z3325,Z3325⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4870 u12 12) u50 50) u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R (R Z5697 u50 50) u114 114) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2334,(R Z7032 u108 108),Z2334,Z2334⟩,Z3548⟩,⟨⟨(R u71 Z736 71),(R (R Z5035 u78 78) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u92 Z1644 92),Z6022,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7279 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4391,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5406 u50 50) u114 114),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1955,Z6530,Z1955,Z1955⟩,⟨(R u57 Z3019 57),Z7603,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4789 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5564,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2138,Z6873,Z2138,Z2138⟩,⟨Z3380,(R Z7845 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z574,(R Z4937 u78 78),Z574,Z574⟩,⟨Z1464,(R (R Z5746 u38 38) u127 127),Z1464,Z1464⟩,⟨Z2404,(R Z7103 u108 108),Z2404,Z2404⟩,Z3606⟩,⟨⟨(R Z780 u12 12),(R (R Z5234 u22 22) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1734 u38 38),Z6122,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u99 Z2655 99),(R Z7339 u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4523 u38 38),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,(R Z5442 u127 127),Z1060,Z1060⟩,⟨(R u7 Z1997 7),Z6686,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),Z7658,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4814 u12 12),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R (R (R Z5602 u38 38) u50 50) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2195,Z6896,Z2195,Z2195⟩,Z3441⟩,⟨⟨Z620,(R Z4966 u78 78),Z620,Z620⟩,⟨(R u126 Z1544 126),(R (R Z5805 u50 50) u114 114),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2440,(R Z7159 u108 108),Z2440,Z2440⟩,Z3670⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5302 u22 22) u50 50) u114 114) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1794 99),Z6222,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7407 u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,(R (R Z4047 u12 12) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4067 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5317,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1805 99),Z6270,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7428,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4564,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,(R (R Z5463 u38 38) u127 127),Z1104,Z1104⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6710,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7676,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4820 u12 12) u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5611 u50 50) u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2233 99),Z6911,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3449⟩,⟨⟨Z641,(R Z4977 u78 78),Z641,Z641⟩,⟨Z1558,(R (R Z5823 u50 50) u114 114),Z1558,Z1558⟩,⟨(R Z2452 u127 127),Z7166,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4231 u22 22) u50 50) u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,(R Z5341 u38 38),Z907,Z907⟩,⟨Z1837,Z6366,Z1837,Z1837⟩,⟨(R u56 Z2884 56),(R Z7475 u108 108),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4675 u50 50) u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R Z5497 u50 50) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,Z6790,Z2069,Z2069⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7727 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4848 u12 12) u127 127),Z476,Z476⟩,⟨(R Z1364 u28 28),(R Z5655 u38 38),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2266 u12 12),Z6986,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3501⟩,⟨⟨(R u7 Z707 7),(R Z5012 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u127 127),Z5970,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2500,Z7232,Z2500,Z2500⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4319,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1000 84),(R (R Z5376 u50 50) u114 114),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1897 u53 53),Z6450,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z2953 121),Z7537,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4749 u12 12) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R Z5535 u38 38),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),(R Z6852 u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3341,(R Z7808 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z523,(R Z4881 u12 12),Z523,Z523⟩,⟨(R u92 Z1430 92),(R (R Z5716 u38 38) u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2346 u125 125),Z7053,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3569⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5045 u50 50) u78 78) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨Z2626,(R Z7287 u108 108),Z2626,Z2626⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4431,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1023,Z5422,Z1023,Z1023⟩,⟨(R Z1971 u118 118),Z6598,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3030 57),(R Z7619 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4798 u12 12) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R (R Z5576 u50 50) u114 114) u127 127),Z1235,Z1235⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6879 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3388⟩,⟨⟨Z583,(R (R Z4951 u78 78) u127 127),Z583,Z583⟩,⟨Z1485,(R Z5767 u127 127),Z1485,Z1485⟩,⟨Z2415,Z7123,Z2415,Z2415⟩,Z3614⟩,⟨⟨Z803,(R (R (R Z5252 u22 22) u50 50) u114 114),Z803,Z803⟩,⟨Z1749,(R Z6154 u108 108),Z1749,Z1749⟩,⟨Z2661,(R Z7366 u108 108),Z2661,Z2661⟩,(R (R Z3976 u12 12) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4079 u38 38) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z853 65),Z5325,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z6286,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7440 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4587 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1110,Z5471,Z1110,Z1110⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6727 u108 108),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z3118 u108 108),Z7699,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4829 u12 12),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 Z1317 92),(R Z5624 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2243,Z6926,Z2243,Z2243⟩,Z3456⟩,⟨⟨(R Z649 u78 78),(R Z4981 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1574,(R (R Z5838 u50 50) u114 114),Z1574,Z1574⟩,⟨Z2461,Z7173,Z2461,Z2461⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4259,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z5350,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1848 99),Z6390,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7481,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4691 u50 50) u114 114) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z5509,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2078,Z6812,Z2078,Z2078⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7772 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4860 u12 12),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1372 92),(R (R Z5666 u50 50) u114 114),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2310,Z7007,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R u7 Z716 7),(R Z5019 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5986,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2505 u108 108),Z7259,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4348 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5388,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u117 Z1905 117),Z6486,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2961 121),Z7555,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4772 u12 12) u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z5544,Z1177,Z1177⟩,⟨(R u121 Z2121 121),Z6858,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3355,(R Z7833 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z538,(R (R Z4888 u12 12) u127 127),Z538,Z538⟩,⟨(R u92 Z1436 92),(R (R Z5731 u38 38) u127 127),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨(R u126 Z2382 126),Z7073,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3575⟩,⟨⟨Z754,(R Z5201 u22 22),Z754,Z754⟩,⟨(R u65 Z1692 65),Z6090,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u99 Z2642 99),Z7301,(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3863⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4443,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1048 u22 22) u53 53),(R Z5430 u127 127),(R (R Z1048 u22 22) u53 53),(R (R Z1048 u22 22) u53 53)⟩,⟨(R Z1976 u118 118),Z6622,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3034 57),(R Z7623 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4803 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),Z5590,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2183 u108 108),Z6887,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3417⟩,⟨⟨(R Z594 u108 108),(R (R Z4955 u38 38) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1497 u125 125),(R (R Z5777 u50 50) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2427,(R Z7141 u108 108),Z2427,Z2427⟩,Z3619⟩,⟨⟨(R Z808 u78 78),(R Z5275 u22 22),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1759 u114 114),Z6174,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2674,(R Z7384 u108 108),Z2674,Z2674⟩,(R Z3995 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4089 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5329 u38 38),Z864,Z864⟩,⟨Z1829,Z6314,Z1829,Z1829⟩,⟨(R u56 Z2834 56),Z7456,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨Z292,Z4616,Z292,Z292⟩,⟨Z1119,(R Z5480 u127 127),Z1119,Z1119⟩,⟨(R u56 Z2036 56),Z6758,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3205 126),Z7707,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z450,(R (R Z4837 u12 12) u127 127),Z450,Z450⟩,⟨Z1339,(R Z5631 u127 127),Z1339,Z1339⟩,⟨Z2248,(R Z6942 u108 108),Z2248,Z2248⟩,Z3471⟩,⟨⟨Z654,(R Z4989 u78 78),Z654,Z654⟩,⟨Z1582,(R Z5852 u127 127),Z1582,Z1582⟩,⟨(R (R Z2477 u46 46) u64 64),Z7185,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4271 u38 38),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5357 u50 50) u114 114),Z943,Z943⟩,⟨Z1856,Z6414,Z1856,Z1856⟩,⟨(R u57 Z2940 57),(R Z7485 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4737 u12 12) u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5513,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u120 120),(R Z6825 u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3320,Z7784,Z3320,Z3320⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4867 u12 12) u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 Z1377 92),(R (R Z5687 u50 50) u114 114),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7025,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u7 Z723 7),(R Z5029 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u92 Z1638 92),Z6010,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7266,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3799⟩⟩,⟨⟨⟨Z87,Z4372,Z87,Z87⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5397 u50 50) u114 114),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1951,Z6514,Z1951,Z1951⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7582,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4782 u12 12) u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R (R Z5553 u50 50) u114 114),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2128 121),(R Z6870 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3373,(R Z7839 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R Z544 u67 67),(R (R Z4903 u12 12) u127 127),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u92 Z1443 92),(R (R (R Z5738 u38 38) u50 50) u114 114),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2401,Z7089,Z2401,Z2401⟩,Z3593⟩,⟨⟨Z774,(R (R (R Z5216 u22 22) u50 50) u114 114),Z774,Z774⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6110,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u99 Z2649 99),Z7326,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3875⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z4492 u50 50) u114 114),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1054,Z5436,Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z6674 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),(R Z7639 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z386,(R Z4811 u12 12),Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z5598 u38 38),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u108 108),Z6892,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3427⟩,⟨⟨Z609,(R (R (R Z4960 u50 50) u78 78) u114 114),Z609,Z609⟩,⟨(R u126 Z1533 126),Z5794,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2432,Z7146,Z2432,Z2432⟩,Z3661⟩,⟨⟨(R u1 Z814 1),(R Z5296 u22 22),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u114 114),Z6202,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u84 Z2701 84),(R Z7393 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4012 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4100 u50 50) u78 78) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R (R Z5334 u50 50) u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1833,(R Z6334 u108 108),Z1833,Z1833⟩,⟨(R (R Z2876 u120 120) u127 127),Z7462,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4651 u50 50) u114 114),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1126 u118 118),(R (R Z5488 u50 50) u114 114),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2057,Z6785,Z2057,Z2057⟩,⟨Z3231,Z7720,Z3231,Z3231⟩⟩,⟨⟨(R Z461 u12 12),(R Z4841 u12 12),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1358,(R (R Z5638 u50 50) u114 114),Z1358,Z1358⟩,⟨Z2256,Z6965,Z2256,Z2256⟩,Z3491⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5002 u38 38) u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1601 u127 127),Z5954,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2488,Z7209,Z2488,Z2488⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4291 u50 50) u114 114),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z950 84),(R Z5371 u38 38),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1870 u108 108),(R Z6434 u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7516,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4742 u12 12) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),Z5519,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z6834,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,Z7789,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),(R Z4874 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5707 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2336,(R Z7033 u108 108),Z2336,Z2336⟩,Z3550⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5036 u50 50) u78 78) u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z6026,Z1646,Z1646⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7280,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3835⟩⟩,⟨⟨⟨Z141,(R (R Z4399 u50 50) u114 114),Z141,Z141⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R (R Z5407 u50 50) u114 114) u127 127),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1957,Z6570,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z7606,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4791 u12 12),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R (R Z5566 u50 50) u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2151,(R Z6874 u108 108),Z2151,Z2151⟩,⟨Z3382,Z7846,Z3382,Z3382⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4941 u38 38) u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5752 u38 38) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2407,Z7112,Z2407,Z2407⟩,Z3608⟩,⟨⟨(R Z781 u12 12),(R (R (R Z5241 u22 22) u50 50) u114 114),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R (R Z1735 u38 38) u50 50),Z6126,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u99 Z2656 99),Z7347,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4527 u38 38),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z5448 u50 50) u114 114),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2007 71),(R Z6690 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z7661,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4815 u12 12) u38 38),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1282,(R Z5606 u38 38),Z1282,Z1282⟩,⟨Z2196,(R Z6897 u108 108),Z2196,Z2196⟩,Z3443⟩,⟨⟨Z621,(R Z4967 u78 78),Z621,Z621⟩,⟨(R Z1547 u78 78),(R (R (R Z5806 u50 50) u114 114) u127 127),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2448 u127 127),Z7160,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3689⟩,⟨⟨(R u1 Z827 1),Z5313,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u99 Z1796 99),Z6226,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u117 Z2757 117),Z7408,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R (R Z4055 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4068 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5319,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1808 99),Z6274,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7430 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4567 u50 50) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,Z5465,Z1105,Z1105⟩,⟨(R u71 Z2018 71),Z6713,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u92 Z3104 92),Z7677,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4824 u12 12),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5615,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2234,(R Z6913 u108 108),Z2234,Z2234⟩,Z3451⟩,⟨⟨Z644,(R (R Z4978 u78 78) u127 127),Z644,Z644⟩,⟨Z1560,(R (R Z5826 u50 50) u114 114),Z1560,Z1560⟩,⟨(R Z2453 u127 127),(R Z7167 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4232 u22 22) u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z915 u114 114),Z5342,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1838,Z6370,Z1838,Z1838⟩,⟨(R u56 Z2885 56),Z7476,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4676 u50 50) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5498 u50 50) u114 114) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,Z6800,Z2071,Z2071⟩,⟨(R u126 Z3302 126),(R Z7728 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z481,(R (R Z4852 u12 12) u38 38),Z481,Z481⟩,⟨(R u92 Z1368 92),(R (R (R Z5657 u38 38) u50 50) u114 114),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R Z2268 u12 12),(R Z6988 u108 108),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3503⟩,⟨⟨(R u7 Z710 7),(R Z5013 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z5974,Z1606,Z1606⟩,⟨(R Z2501 u108 108),(R Z7234 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4327 u38 38),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5380,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u117 Z1900 117),Z6458,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2955 121),Z7552,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4750 u12 12) u78 78) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5536 u38 38) u50 50) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6854,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,Z7810,Z3351,Z3351⟩⟩,⟨⟨Z526,(R (R Z4882 u12 12) u127 127),Z526,Z526⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5718 u38 38),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2347 u125 125),Z7059,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z748 71),(R (R (R (R Z5046 u50 50) u78 78) u114 114) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z6070,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2634 u35 35),(R Z7288 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4432,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1044 u22 22),Z5424,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1973 u118 118),Z6610,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3031 57),Z7620,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4799 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R Z5580 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2167,Z6884,Z2167,Z2167⟩,Z3390⟩,⟨⟨(R u92 Z584 92),(R Z4952 u78 78),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1487,(R (R Z5768 u50 50) u114 114),Z1487,Z1487⟩,⟨Z2417,(R Z7124 u108 108),Z2417,Z2417⟩,Z3615⟩,⟨⟨(R Z805 u78 78),(R Z5256 u22 22),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1751,Z6158,Z1751,Z1751⟩,⟨Z2666,Z7367,Z2666,Z2666⟩,(R (R Z3983 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4083 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5326 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6294,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2825,Z7442,Z2825,Z2825⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4596,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1113,(R Z5472 u127 127),Z1113,Z1113⟩,⟨(R u71 Z2023 71),Z6739,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3200 126),(R Z7701 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4830 u12 12),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5625,Z1322,Z1322⟩,⟨Z2244,(R Z6928 u108 108),Z2244,Z2244⟩,Z3458⟩,⟨⟨(R Z650 u78 78),(R Z4983 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1577,(R (R Z5841 u50 50) u114 114),Z1577,Z1577⟩,⟨Z2463,Z7179,Z2463,Z2463⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4260,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z5351 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 Z1850 99),Z6394,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u56 (R u54 Z2894 54) 56),Z7482,(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4692 u50 50) u114 114) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5510 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2079 u120 120),Z6813,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3317,Z7774,Z3317,Z3317⟩⟩,⟨⟨(R Z488 u78 78),(R Z4861 u12 12),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u92 Z1373 92),(R Z5671 u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7010,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u7 Z719 7),(R Z5022 u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5994,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2506 u108 108),(R Z7261 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4367 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R (R Z5391 u50 50) u114 114),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u117 Z1911 117),Z6498,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2962 121),(R Z7561 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4774 u12 12) u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R (R Z5545 u50 50) u114 114),Z1182,Z1182⟩,⟨(R u121 Z2123 121),(R Z6859 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3357,Z7834,Z3357,Z3357⟩⟩,⟨⟨(R Z540 u67 67),(R (R (R Z4889 u12 12) u50 50) u114 114),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R (R Z5732 u38 38) u50 50) u114 114),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u126 Z2386 126),Z7076,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3579⟩,⟨⟨Z758,(R (R (R Z5202 u22 22) u50 50) u114 114),Z758,Z758⟩,⟨(R u65 Z1694 65),Z6094,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2644,(R Z7303 u108 108),Z2644,Z2644⟩,Z3864⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4447 u50 50) u114 114),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1049 u53 53),Z5433,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1977,Z6626,Z1977,Z1977⟩,⟨(R u121 Z3046 121),(R Z7627 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4804 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1270 121),(R (R Z5592 u50 50) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2185 u108 108),Z6888,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3422⟩,⟨⟨Z599,(R Z4956 u78 78),Z599,Z599⟩,⟨(R Z1498 u125 125),(R (R (R Z5778 u50 50) u114 114) u127 127),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2428,Z7142,Z2428,Z2428⟩,Z3620⟩,⟨⟨Z809,(R (R (R Z5279 u22 22) u50 50) u114 114),Z809,Z809⟩,⟨(R Z1761 u114 114),Z6182,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2683 56),Z7386,(R u56 Z2683 56),(R u56 Z2683 56)⟩,(R Z3999 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4091 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z5330,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1830,Z6318,Z1830,Z1830⟩,⟨(R Z2851 u53 53),(R Z7457 u108 108),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4619 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1123,(R (R Z5482 u50 50) u114 114),Z1123,Z1123⟩,⟨(R u56 Z2038 56),(R Z6760 u108 108),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u126 Z3206 126),(R Z7708 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z458,(R (R Z4838 u12 12) u38 38),Z458,Z458⟩,⟨Z1341,(R (R Z5632 u50 50) u114 114),Z1341,Z1341⟩,⟨Z2250,Z6943,Z2250,Z2250⟩,Z3472⟩,⟨⟨Z657,(R (R Z4990 u78 78) u127 127),Z657,Z657⟩,⟨Z1590,(R (R Z5855 u50 50) u114 114),Z1590,Z1590⟩,⟨(R (R Z2478 u46 46) u64 64),Z7193,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4275,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),Z5361,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1857,Z6418,Z1857,Z1857⟩,⟨(R u57 Z2941 57),Z7488,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4738 u12 12) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),Z5514,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6830,Z2083,Z2083⟩,⟨Z3321,Z7785,Z3321,Z3321⟩⟩,⟨⟨(R Z492 u78 78),(R Z4868 u12 12),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1378,(R (R Z5693 u50 50) u114 114),Z1378,Z1378⟩,⟨(R Z2321 u61 61),(R Z7027 u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3546⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5030 u50 50) u78 78) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1639 92),(R Z6014 u108 108),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2547 121),(R Z7268 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4383,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5401,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1952,(R Z6518 u108 108),Z1952,Z1952⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7599,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4785 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),(R Z5558 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2131,Z6871,Z2131,Z2131⟩,⟨Z3375,(R Z7843 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4921 u22 22) u78 78),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1447,(R (R (R Z5741 u38 38) u50 50) u114 114),Z1447,Z1447⟩,⟨Z2402,(R Z7091 u108 108),Z2402,Z2402⟩,Z3595⟩,⟨⟨Z778,(R (R Z5221 u22 22) u127 127),Z778,Z778⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6114,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2651 99),(R Z7328 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R Z4511 u127 127),Z194,Z194⟩,⟨(R u117 Z1056 117),(R (R Z5437 u50 50) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),Z6678,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7654,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z387,(R (R Z4812 u12 12) u127 127),Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5600 u38 38),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6893,Z2189,Z2189⟩,Z3428⟩,⟨⟨Z615,(R Z4964 u78 78),Z615,Z615⟩,⟨(R u126 Z1535 126),(R (R Z5796 u50 50) u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2434,(R Z7148 u108 108),Z2434,Z2434⟩,Z3663⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5298 u22 22) u50 50) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u99 Z1792 99),Z6214,(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u84 Z2702 84),(R Z7394 u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩,(R (R (R Z4027 u12 12) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4119 u78 78) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z901 84),Z5338,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,Z6338,Z1834,Z1834⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7463,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R Z298 u78 78),Z4667,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1127 u118 118),Z5492,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2058,Z6787,Z2058,Z2058⟩,⟨(R (R Z3232 u61 61) u64 64),Z7721,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4842 u12 12),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1360,(R (R Z5641 u50 50) u114 114),Z1360,Z1360⟩,⟨Z2259,(R Z6967 u108 108),Z2259,Z2259⟩,Z3495⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R (R Z5006 u38 38) u50 50) u78 78) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1602 u127 127),Z5958,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2489,(R Z7211 u108 108),Z2489,Z2489⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4305,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z952 84),(R (R Z5372 u38 38) u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,Z6438,Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R Z7518 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4743 u12 12) u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R Z5520 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z6835 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3333,(R Z7791 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4875 u12 12) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u92 Z1426 92),(R Z5709 u38 38),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R Z2342 u125 125),Z7044,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3563⟩,⟨⟨(R u71 Z740 71),(R Z5040 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u92 Z1649 92),Z6030,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2613,Z7281,Z2613,Z2613⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4416,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1015 84),(R Z5417 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1961,(R Z6586 u108 108),Z1961,Z1961⟩,⟨(R u57 Z3021 57),Z7607,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4792 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5570,Z1222,Z1222⟩,⟨(R (R Z2157 u46 46) u58 58),Z6875,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3384,(R Z7849 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z4944 u78 78),Z577,Z577⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5755 u50 50) u114 114),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2409,(R Z7114 u108 108),Z2409,Z2409⟩,Z3609⟩,⟨⟨(R Z783 u12 12),(R Z5245 u22 22),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1739,Z6134,Z1739,Z1739⟩,⟨Z2657,(R Z7349 u108 108),Z2657,Z2657⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4531 u38 38) u50 50) u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),Z5452,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z6694 u108 108),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7673,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4816 u12 12),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R (R Z5607 u38 38) u127 127),Z1288,Z1288⟩,⟨(R u99 Z2226 99),Z6898,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3445⟩,⟨⟨Z623,(R (R Z4968 u38 38) u78 78),Z623,Z623⟩,⟨Z1553,(R Z5816 u127 127),Z1553,Z1553⟩,⟨Z2449,Z7161,Z2449,Z2449⟩,Z3690⟩,⟨⟨(R u1 Z830 1),Z5314,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1797 99),Z6234,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u117 Z2758 117),Z7417,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4059 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4071 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),Z5320,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6278 u108 108),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7438,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z247,(R (R Z4568 u50 50) u114 114),Z247,Z247⟩,⟨Z1107,(R (R Z5467 u50 50) u114 114),Z1107,Z1107⟩,⟨(R u71 Z2019 71),Z6716,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u92 Z3106 92),(R Z7682 u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4825 u12 12) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1315 92),(R Z5616 u127 127),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u99 Z2235 99),Z6920,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3452⟩,⟨⟨(R Z646 u78 78),(R Z4979 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1562,(R (R (R Z5827 u50 50) u114 114) u127 127),Z1562,Z1562⟩,⟨Z2454,(R Z7168 u108 108),Z2454,Z2454⟩,Z3710⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4251 u22 22) u127 127),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z917,Z5344,Z917,Z917⟩,⟨(R u99 Z1845 99),Z6382,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u56 Z2888 56),Z7477,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4687 u50 50) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5502 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R Z6802 u108 108),Z2074,Z2074⟩,⟨(R u126 Z3303 126),(R Z7729 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z482,(R (R (R (R Z4853 u12 12) u38 38) u50 50) u114 114),Z482,Z482⟩,⟨(R u92 Z1369 92),(R Z5661 u38 38),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2295,Z7003,Z2295,Z2295⟩,Z3505⟩,⟨⟨(R u7 Z713 7),(R Z5014 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5978,Z1614,Z1614⟩,⟨(R Z2502 u108 108),Z7242,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4331,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1003 84),(R Z5381 u127 127),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1902,Z6462,Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z7553 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4770 u12 12) u22 22),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1174 71),(R Z5540 u38 38),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6855,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z7812 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z529,(R (R (R Z4883 u12 12) u50 50) u114 114),Z529,Z529⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R (R Z5719 u38 38) u50 50) u114 114),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u126 Z2377 126),Z7062,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3572⟩,⟨⟨(R u71 Z749 71),(R (R Z5056 u78 78) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1678 1),Z6082,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2635,(R Z7289 u108 108),Z2635,Z2635⟩,Z3860⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4435,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5425 u50 50) u114 114),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1974 u118 118),(R Z6614 u108 108),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3032 57),Z7621,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4800 u12 12),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z5586 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z6885,Z2171,Z2171⟩,Z3413⟩,⟨⟨(R u92 Z586 92),(R Z4953 u78 78),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R Z1495 u125 125),Z5772,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2423,Z7127,Z2423,Z2423⟩,Z3616⟩,⟨⟨(R Z806 u78 78),(R (R (R (R Z5262 u22 22) u38 38) u50 50) u114 114),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1753,Z6162,Z1753,Z1753⟩,⟨(R u56 Z2671 56),Z7368,(R u56 Z2671 56),(R u56 Z2671 56)⟩,(R (R Z3984 u12 12) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4084 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),Z5327,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6298,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u56 Z2830 56),Z7443,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨Z286,(R (R Z4599 u50 50) u114 114),Z286,Z286⟩,⟨Z1114,(R (R Z5475 u50 50) u114 114),Z1114,Z1114⟩,⟨Z2030,Z6742,Z2030,Z2030⟩,⟨(R u126 Z3202 126),Z7703,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z436,(R (R (R Z4832 u12 12) u50 50) u114 114),Z436,Z436⟩,⟨(R u92 Z1326 92),(R (R Z5626 u50 50) u114 114),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2245,Z6937,Z2245,Z2245⟩,Z3469⟩,⟨⟨Z651,(R Z4984 u78 78),Z651,Z651⟩,⟨Z1579,(R (R (R Z5842 u50 50) u114 114) u127 127),Z1579,Z1579⟩,⟨Z2472,Z7182,Z2472,Z2472⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4263,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),Z5353,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 Z1851 99),Z6398,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u56 Z2897 56),(R Z7483 u108 108),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4735 u12 12) u78 78),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z5511,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u120 120),(R Z6814 u108 108),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3318,Z7782,Z3318,Z3318⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R Z4862 u12 12) u50 50) u114 114),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u92 Z1375 92),(R (R Z5674 u50 50) u114 114),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7022,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3522⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5023 u50 50) u78 78) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5998,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z7262,Z2507,Z2507⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4368 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1008 84),Z5395,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u117 Z1914 117),Z6502,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2963 121),Z7572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4775 u12 12) u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u56 Z1191 56),Z5549,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 Z2125 121),Z6861,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3359,(R Z7837 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z541 u67 67),(R (R (R Z4892 u12 12) u50 50) u114 114),(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5736 u38 38),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u126 Z2388 126),(R Z7078 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3589⟩,⟨⟨Z761,(R Z5208 u22 22),Z761,Z761⟩,⟨(R u65 Z1695 65),Z6098,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u99 Z2645 99),Z7314,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3866⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4448 u50 50) u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1051,Z5434,Z1051,Z1051⟩,⟨(R u7 Z1981 7),(R Z6658 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),(R Z7628 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4805 u12 12),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1271 121),Z5596,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2186 u108 108),Z6889,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3424⟩,⟨⟨Z603,(R Z4958 u78 78),Z603,Z603⟩,⟨(R Z1499 u125 125),(R Z5788 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2429,Z7143,Z2429,Z2429⟩,Z3633⟩,⟨⟨(R Z810 u78 78),(R (R (R Z5286 u22 22) u50 50) u114 114),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1762 u114 114),Z6190,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R (R Z2690 u20 20) u50 50),(R Z7388 u108 108),(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,(R (R Z4007 u12 12) u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4093 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5332,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1831,Z6326,Z1831,Z1831⟩,⟨(R u117 Z2863 117),Z7458,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4627 u50 50) u114 114),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1124 u118 118),Z5486,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u56 Z2047 56),Z6773,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3209 126),Z7718,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z459,(R Z4839 u12 12),Z459,Z459⟩,⟨Z1353,Z5636,Z1353,Z1353⟩,⟨Z2253,Z6953,Z2253,Z2253⟩,Z3488⟩,⟨⟨Z663,(R Z4995 u78 78),Z663,Z663⟩,⟨Z1591,(R (R (R Z5856 u50 50) u114 114) u127 127),Z1591,Z1591⟩,⟨(R (R Z2480 u46 46) u64 64),Z7196,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4279,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z947 84),(R Z5364 u38 38),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1860,Z6426,Z1860,Z1860⟩,⟨(R u57 Z2946 57),Z7495,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4739 u12 12) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R Z5515 u50 50) u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6831,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3323,(R Z7787 u108 108),Z3323,Z3323⟩⟩,⟨⟨Z493,(R Z4869 u12 12),Z493,Z493⟩,⟨Z1393,(R (R Z5696 u50 50) u114 114),Z1393,Z1393⟩,⟨Z2325,(R Z7031 u108 108),Z2325,Z2325⟩,Z3547⟩,⟨⟨(R u71 Z733 71),(R Z5034 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,Z6018,Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z7278,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4387,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1012 84),(R (R Z5403 u50 50) u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1954,Z6526,Z1954,Z1954⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7601 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4786 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1213 84),(R (R Z5560 u50 50) u114 114),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z6872,Z2136,Z2136⟩,⟨Z3378,(R Z7844 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z573,(R (R (R (R Z4931 u22 22) u50 50) u78 78) u114 114),Z573,Z573⟩,⟨Z1461,(R (R (R (R Z5742 u38 38) u50 50) u114 114) u127 127),Z1461,Z1461⟩,⟨Z2403,Z7101,Z2403,Z2403⟩,Z3596⟩,⟨⟨(R Z779 u12 12),(R Z5222 u22 22),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2652,Z7337,Z2652,Z2652⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4515 u38 38),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),Z5441,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),Z6682,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R Z7656 u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4813 u12 12),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5601 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2193,Z6895,Z2193,Z2193⟩,Z3430⟩,⟨⟨Z618,(R (R Z4965 u78 78) u127 127),Z618,Z618⟩,⟨(R u126 Z1541 126),Z5800,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2438,Z7158,Z2438,Z2438⟩,Z3665⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5301 u22 22) u50 50) u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u99 Z1793 99),(R Z6218 u108 108),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u84 Z2712 84),Z7405,(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R (R (R Z4028 u12 12) u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4191 u22 22),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z5339 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1835,Z6342,Z1835,Z1835⟩,⟨(R u56 (R u54 Z2881 54) 56),(R Z7464 u108 108),(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 Z302 7),Z4668,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),(R Z5493 u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2061,Z6788,Z2061,Z2061⟩,⟨(R (R Z3233 u61 61) u64 64),Z7722,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4843 u12 12) u50 50) u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1361,(R (R (R Z5642 u50 50) u114 114) u127 127),Z1361,Z1361⟩,⟨Z2263,Z6976,Z2263,Z2263⟩,Z3498⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5010 u38 38) u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1603 u127 127),Z5962,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2490,Z7221,Z2490,Z2490⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4311 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z969 u67 67),Z5374,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6442,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u121 Z2951 121),Z7533,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4744 u12 12) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),(R (R Z5526 u50 50) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),Z6838,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3337,(R Z7792 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z518 u12 12),(R Z4876 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R (R Z5711 u38 38) u50 50) u114 114),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2344 u125 125),Z7047,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3564⟩,⟨⟨(R u71 Z742 71),(R (R Z5041 u78 78) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1652,Z6038,Z1652,Z1652⟩,⟨Z2617,Z7282,Z2617,Z2617⟩,Z3841⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4419 u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5418,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1963,Z6590,Z1963,Z1963⟩,⟨(R u57 Z3022 57),(R Z7608 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4793 u12 12) u50 50) u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R Z5571 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6876,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3385,(R Z7851 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u92 Z578 92),(R (R (R Z4946 u50 50) u78 78) u114 114),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5759,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2412,Z7119,Z2412,Z2412⟩,Z3610⟩,⟨⟨Z791,(R (R Z5246 u22 22) u127 127),Z791,Z791⟩,⟨Z1740,Z6138,Z1740,Z1740⟩,⟨(R u99 Z2658 99),Z7362,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4551 u38 38) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R Z5453 u127 127),Z1070,Z1070⟩,⟨(R u71 Z2012 71),(R Z6698 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7674 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4817 u12 12),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5609,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2230 99),Z6899,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3446⟩,⟨⟨Z625,(R Z4969 u78 78),Z625,Z625⟩,⟨Z1554,(R (R Z5817 u50 50) u114 114),Z1554,Z1554⟩,⟨(R Z2450 u127 127),Z7162,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3691⟩,⟨⟨(R u65 Z840 65),Z5315,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1799 99),Z6258,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u117 Z2761 117),(R Z7419 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4061 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34243 ok34243)
