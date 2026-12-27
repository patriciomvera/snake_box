import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s39183 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954848888546885639) (lf 882787997316579350) (lf 57349)) (node (lf 11476967565) (lf 7527172400960118521908) (lf 11476967565) (lf 11476967565)) (node (lf 5436465227) (lf 8043744296414825070664) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 1130511270018580522) (lf 2040053) (lf 2040053))) (node (node (lf 385035) (lf 1144019866924613643) (lf 855785095410728998) (lf 385035)) (node (lf 105015642841239) (lf 100062672142390) (lf 105015642841239) (lf 105015642841239)) (node (lf 122609976533143) (lf 9371909876321398472788) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249018081) (lf 1130534361910591562) (lf 17249018081) (lf 17249018081))) (node (node (lf 153933775552520) (lf 7527082315773431414812) (lf 153933775552520) (lf 153933775552520)) (node (lf 1153027620096901280) (lf 918839882200645690) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 17114587351) (lf 9150621013826612281444) (lf 17114587351) (lf 17114587351)) (node (lf 3195179) (lf 7305793433487435923464) (lf 3195179) (lf 3195179))) (node (node (lf 12953329821) (lf 8486457122796149047324) (lf 12953329821) (lf 12953329821)) (node (lf 126458200129735) (lf 7896107289032050409536) (lf 126458200129735) (lf 126458200129735)) (node (lf 1071983720075411622) (lf 1130507970141470742) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359063) (lf 675621314945531924) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1597603) (lf 900818886352863243) (lf 882790196339834906) (lf 1597603)) (node (lf 7449600047) (lf 918833287144243252) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 9371954905720602493000) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130791) (lf 134704133701680) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 1035940071326973963) (lf 7305793452179133595690) (lf 1812111379)) (node (lf 16711622837) (lf 8043681236124437119030) (lf 16711622837) (lf 16711622837)) (node (lf 136354475983048) (lf 9371981933915436531796) (lf 136354475983048) (lf 136354475983048)) (node (lf 3547567) (lf 7674512142180183867400) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 8412535038512355262492) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1035937872303685690) (lf 15235375299) (lf 15235375299)) (node (lf 15101206689) (lf 1130493675550572552) (lf 15101206689) (lf 15101206689)) (node (lf 3408183) (lf 5682263784414951669772) (lf 3408183) (lf 3408183))) (node (node (lf 15235080355) (lf 8412724189696705167388) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530700077006856) (lf 8043735284817523802176) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 61030076604459) (lf 1130512368456482842) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 747678908983590932) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 864791188308672523) (lf 999887084515098656) (lf 10000375941)) (node (lf 12148170915) (lf 9150548929844295155764) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 9371900864724097204300) (lf 14430134467) (lf 14430134467)) (node (lf 17249018041) (lf 16845832296) (lf 17249018041) (lf 17249018041))) (node (node (lf 3556941829) (lf 1035945568885194763) (lf 107764488405060) (lf 3556941829)) (node (lf 35738356244527) (lf 8486457137089800208438) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 9371972927815693402198) (lf 15101305051) (lf 15101305051)) (node (lf 3260687) (lf 720650710391455752) (lf 3260687) (lf 3260687))) (node (node (lf 121506840682645) (lf 1144000075715264540) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 1035944469373550650) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047258211) (lf 1103496267042521096) (lf 7047258211) (lf 7047258211)) (node (lf 3408193) (lf 6272568601973985820684) (lf 3408193) (lf 3408193))) (node (node (lf 15369281669) (lf 7084369478396991160372) (lf 15369281669) (lf 15369281669)) (node (lf 50033081278531) (lf 9371927879724791709760) (lf 50033081278531) (lf 50033081278531)) (node (lf 13503584176538181550126) (lf 1103490771094913056) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3244399) (lf 720658406972850198) (lf 3244399) (lf 3244399)))) (node (node (node (lf 106507) (lf 125351036928011) (lf 7674737335355692335136) (lf 106507)) (node (lf 9002857885867424645268) (lf 9371972909123995729972) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 9150593979034708475980) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 1103496271069052996) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3691175955) (lf 1144037459110920203) (lf 891820485338775620) (lf 3691175955)) (node (lf 139650863194294) (lf 8412724203990356328502) (lf 139650863194294) (lf 139650863194294)) (node (lf 52232909938767) (lf 1035947768177016922) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293467) (lf 8191102041038283653128) (lf 3293467) (lf 3293467))) (node (node (lf 1564827) (lf 8412616103305648078876) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 1026943867054456890) (lf 1630279) (lf 1630279)) (node (lf 61029942616135) (lf 1130514566540247052) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 7305676342096147333132) (lf 3195211) (lf 3195211))) (node (node (lf 11208532105) (lf 1008905279020417076) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 7822338331533634011208) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023669) (lf 1130534359360454692) (lf 2023669) (lf 2023669)) (node (lf 3506553) (lf 855766396733620246) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 286727) (lf 981870486713761803) (lf 6125039693076896153626) (lf 286727)) (node (lf 12617859212) (lf 8265042163909842763828) (lf 12617859212) (lf 12617859212)) (node (lf 5302214727) (lf 963880278534307912) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 1130525563669954602) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 963880277192015883) (lf 936849888703545382) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 7527136373262611120182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711868629) (lf 9150566961834990714964) (lf 16711868629) (lf 16711868629)) (node (lf 17248821441) (lf 134705073422430) (lf 17248821441) (lf 17248821441))) (node (node (lf 10404224881745549475850) (lf 8412526031313100505116) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 1008911876090232890) (lf 5033746499) (lf 5033746499)) (node (lf 193520556818512) (lf 9372063007504822370404) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326251) (lf 882780300735184904) (lf 3326251) (lf 3326251))) (node (node (lf 123158188531868) (lf 8043744272225569259548) (lf 123158188531868) (lf 123158188531868)) (node (lf 57729259987013) (lf 8486403099391829803072) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755045) (lf 1130514567211335702) (lf 66527500755045) (lf 66527500755045)) (node (lf 3359067) (lf 7305604288900155785236) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1409359877) (lf 981883680853491719) (lf 747685502295261216) (lf 1409359877)) (node (lf 1369129474381430800) (lf 8043735278220454035508) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206729) (lf 9371972920119112007752) (lf 15101206729) (lf 15101206729)) (node (lf 17114783959) (lf 138004682096688) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 963886874261880843) (lf 12348882992) (lf 12013707411)) (node (lf 1414164371814629418) (lf 9150485880549023481910) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 52232909840411) (lf 8412697199984778100822) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 828744803935240200) (lf 3227913) (lf 3227913))) (node (node (lf 1279039888305635340) (lf 9371765730346996776988) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 55531042021443) (lf 954875276826345530) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 134699301601288) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 6272559594774731063308) (lf 3359035) (lf 3359035))) (node (node (lf 55528894275619) (lf 9371954881531346681884) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399367) (lf 954868681233039424) (lf 14027399367) (lf 14027399367)) (node (lf 827469) (lf 137999044902938) (lf 827469) (lf 827469)) (node (lf 3391845) (lf 936849887495585812) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221798021) (lf 1035927976698888203) (lf 882806692772347936) (lf 13221798021)) (node (lf 819754100241744018) (lf 8486484157588052852788) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8043744303020015894674) (lf 8486466156383682871372) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105595) (lf 1103490773108179006) (lf 2105595) (lf 2105595))) (node (node (lf 117108525670547) (lf 1008926169741606923) (lf 999913478834339920) (lf 117108525670547)) (node (lf 69823350956079) (lf 8043744286519220420662) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 1117010363385987158) (lf 15101305045) (lf 15101305045)) (node (lf 3211543) (lf 7305631303900850290696) (lf 3211543) (lf 3211543))) (node (node (lf 121506572181645) (lf 7896071240443822080028) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 981902372551442490) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778806309) (lf 134699302060040) (lf 6778806309) (lf 6778806309)) (node (lf 3547567) (lf 7231817308207136849932) (lf 3547567) (lf 3547567))) (node (node (lf 56628540137507) (lf 7896026217641687826484) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181819088) (lf 1130517866417356832) (lf 17181819088) (lf 17181819088)) (node (lf 3482023) (lf 7305631311597431685142) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1155085) (lf 136347495383051) (lf 8191291205416773091360) (lf 1155085)) (node (lf 65425170161687) (lf 1116991671688314932) (lf 65425170161687) (lf 65425170161687)) (node (lf 52232641372183) (lf 9371972922318135263308) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304358953151) (lf 1103492972668338246) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10256777044238822162438) (lf 1144039658134208519) (lf 936856481612562500) (lf 10256777044238822162438)) (node (lf 175926223028272) (lf 9371954895824997842998) (lf 175926223028272) (lf 175926223028272)) (node (lf 12913153249393756520526) (lf 1144034160576118874) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3440925) (lf 855758700152225800) (lf 3440925) (lf 3440925))) (node (node (lf 1827007) (lf 9371846795140289593372) (lf 1827007) (lf 1827007)) (node (lf 56630687948871) (lf 1144037459110920250) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798918) (lf 137998641790996) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3440973) (lf 7453340366678639755276) (lf 3440973) (lf 3440973))) (node (node (lf 12349391012) (lf 1116991671687921716) (lf 12349391012) (lf 12349391012)) (node (lf 5436448781) (lf 8412634141893413404744) (lf 5436448781) (lf 5436448781)) (node (lf 2007219) (lf 138001058676774) (lf 2007219) (lf 2007219)) (node (lf 3416479) (lf 999881586956959766) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286739) (lf 1035913683047514123) (lf 747682203760377882) (lf 286739)) (node (lf 3288719399) (lf 9150485879449511854132) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 8412697192288196706376) (lf 7449731143) (lf 7449731143)) (node (lf 8121147447) (lf 16845832240) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 1026930672914726919) (lf 8191237165519779430438) (lf 2214731785)) (node (lf 106115288719541) (lf 8265006136212335362102) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101239497) (lf 1008922871877861460) (lf 15101239497) (lf 15101239497)) (node (lf 3252619) (lf 5682227753418909384712) (lf 3252619) (lf 3252619))) (node (node (lf 10537361555) (lf 9371756723147742019612) (lf 10537361555) (lf 10537361555)) (node (lf 13356277955) (lf 1116998268757737530) (lf 13356277955) (lf 13356277955)) (node (lf 193520556703776) (lf 1144050653250650218) (lf 193520556703776) (lf 193520556703776)) (node (lf 3309873) (lf 891787499989942280) (lf 3309873) (lf 3309873))) (node (node (lf 6644080675) (lf 963856089278496796) (lf 6644080675) (lf 6644080675)) (node (lf 57729259986953) (lf 7896125303430559924288) (lf 57729259986953) (lf 57729259986953)) (node (lf 1621353597059760200) (lf 1130534358420930582) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490139) (lf 7010483405318030360596) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630618117) (lf 1026919677798285319) (lf 7305658338692754096160) (lf 4630618117)) (node (lf 3959857203) (lf 954862084163272756) (lf 3959857203) (lf 3959857203)) (node (lf 6107603027) (lf 1144024264971468872) (lf 6107603027) (lf 6107603027)) (node (lf 16577650871) (lf 134703463465030) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1026937269984591883) (lf 999907975236206640) (lf 12013756563)) (node (lf 12953559221) (lf 8265060179407863906358) (lf 12953559221) (lf 12953559221)) (node (lf 1558297154224209946) (lf 9371927891819419615318) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195149) (lf 5903651732698609958920) (lf 3195149) (lf 3195149))) (node (node (lf 88521223397517) (lf 954848888547131420) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042086981) (lf 1035940071326974010) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181459523) (lf 1103486371437723656) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 7231790286609372577804) (lf 3506491) (lf 3506491))) (node (node (lf 12148056227) (lf 9371972895929856196636) (lf 12148056227) (lf 12148056227)) (node (lf 114912455598217) (lf 8412679173491640680512) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076833871) (lf 1130496975696117792) (lf 61030076833871) (lf 61030076833871)) (node (lf 3178857) (lf 7453367392674450538516) (lf 3178857) (lf 3178857)))) (node (node (node (lf 319495) (lf 105557411708939) (lf 101165808025632) (lf 319495)) (node (lf 1387137825643986964) (lf 8412724202890844700724) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 186922681647124) (lf 8265123241897275113548) (lf 186922681647124) (lf 186922681647124)) (node (lf 2105565) (lf 1130517868430622782) (lf 2105565) (lf 2105565))) (node (node (lf 117110136348821) (lf 1117012562409111563) (lf 7674737351848366751806) (lf 117110136348821)) (node (lf 11732417495893935570990) (lf 9150548930943806783542) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 14832803997) (lf 8486511200076538052698) (lf 14832803997) (lf 14832803997)) (node (lf 3408153) (lf 720650714149552136) (lf 3408153) (lf 3408153))) (node (node (lf 8117414157133615939724) (lf 8486367050803601473564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311429) (lf 117654858416186) (lf 125907840311429) (lf 125907840311429)) (node (lf 6778560549) (lf 1130488178260787212) (lf 6778560549) (lf 6778560549)) (node (lf 3162439) (lf 7010483400919983849484) (lf 3162439) (lf 3162439))) (node (node (lf 10847144912192639614982) (lf 8486322028001467220020) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14631403723) (lf 9150611986836148224064) (lf 14631403723) (lf 14631403723)) (node (lf 2097360) (lf 137999447556128) (lf 2097360) (lf 2097360)) (node (lf 3506547) (lf 6272640665065582018582) (lf 3506547) (lf 3506547)))) (node (node (node (lf 9887797105876965343236) (lf 981890277923356683) (lf 765703199339659302) (lf 9887797105876965343236)) (node (lf 11437512784544503578646) (lf 900819985864540214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 12618104422856248573974) (lf 1117004865827848268) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445881521099734106302) (lf 1130525565549002822) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14429905047) (lf 1144040757645852683) (lf 936857581124190278) (lf 14429905047)) (node (lf 106115691389089) (lf 9371972910223507357750) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862875) (lf 9150612004428334268512) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227941) (lf 882806691161735176) (lf 3227941) (lf 3227941))) (node (node (lf 4362346525) (lf 8412634117704157593628) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768159698950) (lf 1144039658134208570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526567) (lf 1103496267847827476) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244369) (lf 8191246158425383026700) (lf 3244369) (lf 3244369))) (node (node (lf 12349374600) (lf 7822284277342989189172) (lf 12349374600) (lf 12349374600)) (node (lf 112713566560397) (lf 9371864833728054919240) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1130512369261789222) (lf 2023603) (lf 2023603)) (node (lf 3441023) (lf 891813891356016662) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 1144000075715018763) (lf 999883785980215322) (lf 1335429)) (node (lf 4228243499) (lf 8043699249423435006004) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 8412724213885960978504) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 138001863180336) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 954875276826345483) (lf 891806189405732906) (lf 5436088337)) (node (lf 136902151184567) (lf 9150449851752004452406) (lf 136902151184567) (lf 136902151184567)) (node (lf 1117015867253227720) (lf 1026937270387376212) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3350935) (lf 5903624711100845686792) (lf 3350935) (lf 3350935))) (node (node (lf 119857237680274) (lf 7527091322972686172188) (lf 119857237680274) (lf 119857237680274)) (node (lf 13624729795) (lf 963880277192015930) (lf 13624729795) (lf 13624729795)) (node (lf 15101305041) (lf 1130488177992351752) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 8191291192222633558024) (lf 3424565) (lf 3424565))) (node (node (lf 12013838499) (lf 8486484144393913319452) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874249) (lf 8486421113790339317824) (lf 57729796874249) (lf 57729796874249)) (node (lf 7181459531) (lf 1130496975293464602) (lf 7181459531) (lf 7181459531)) (node (lf 3318163) (lf 7674566191972782178324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 98963160465419) (lf 765699900804775968) (lf 9463472261)) (node (lf 3691405347) (lf 8265105214304626065460) (lf 3691405347) (lf 3691405347)) (node (lf 14698586323) (lf 8412670172889455689804) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161192) (lf 134704134553680) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3556941843) (lf 1144030862041055243) (lf 936853188446388286) (lf 3556941843)) (node (lf 12685058205) (lf 9371864823832450269238) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675162) (lf 9371954913417183887446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 7674539163777948139528) (lf 3326221) (lf 3326221))) (node (node (lf 121506572230805) (lf 1026906483658801180) (lf 121506572230805) (lf 121506572230805)) (node (lf 117111478853827) (lf 963886874261880890) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1103490769484300296) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 8191020978444014092300) (lf 3277119) (lf 3277119))) (node (node (lf 1351813) (lf 1116978477548781596) (lf 1351813) (lf 1351813)) (node (lf 1663051) (lf 8265123235300205346880) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 138001058627616) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391851) (lf 7674755343157132083220) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4899086345) (lf 116553870163979) (lf 7305793446681575456800) (lf 4899086345)) (node (lf 101716973625493) (lf 9371954894725486215220) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 9371927886321861476428) (lf 14295916693) (lf 14295916693)) (node (lf 1810621) (lf 138001460822078) (lf 1810621) (lf 1810621))) (node (node (lf 954862087519248530) (lf 1035951066443415559) (lf 8191291221909447508030) (lf 954862087519248530)) (node (lf 12953575607) (lf 8486484158687564480566) (lf 12953575607) (lf 12953575607)) (node (lf 53332690034767) (lf 8486529214475047567450) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 828753600028393480) (lf 3162395) (lf 3162395))) (node (node (lf 1319063) (lf 7822320292945868685340) (lf 1319063) (lf 1319063)) (node (lf 8412634141899923931268) (lf 1026940568519524410) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1099004218327990436) (lf 137998104920076) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3293511) (lf 7453223273088327909388) (lf 3293511) (lf 3293511))) (node (node (lf 15503515811) (lf 900818886352912436) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 9371981922920320254016) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 1103490771363348516) (lf 811091) (lf 811091)) (node (lf 3408249) (lf 7305658333195195957270) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13758472325) (lf 1035933474257109003) (lf 855775192826642470) (lf 13758472325)) (node (lf 101717107957911) (lf 981884780365168694) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967038103) (lf 8265105231896812109908) (lf 14967038103) (lf 14967038103)) (node (lf 2105599) (lf 1103496271471706186) (lf 2105599) (lf 2105599))) (node (node (lf 2214780937) (lf 6715425576528734748700) (lf 2214780937) (lf 2214780937)) (node (lf 1153027620231151800) (lf 1116992771199942710) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114603743) (lf 1117015860944126048) (lf 17114603743) (lf 17114603743)) (node (lf 3227943) (lf 7305766411889671651336) (lf 3227943) (lf 3227943))) (node (node (lf 4362346513) (lf 9371864809538799108124) (lf 4362346513) (lf 4362346513)) (node (lf 127008023044291) (lf 136347495776314) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 1130494776001740822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 8781559983183671934988) (lf 3424597) (lf 3424597))) (node (node (lf 10994736881380318601226) (lf 8486367063997741006900) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 990906280989769924) (lf 8486457146985404858440) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1859795) (lf 1130534359494672422) (lf 1859795) (lf 1859795)) (node (lf 810733698323546123) (lf 8191210135125922136086) (lf 810733698323546123) (lf 810733698323546123)))))) (node (node (node (node (node (lf 90117) (lf 954848888546885643) (lf 8191246163922941165590) (lf 90117)) (node (lf 12684927117) (lf 7822320306140008218676) (lf 12684927117) (lf 12684927117)) (node (lf 5436465223) (lf 8265105225299742343240) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 1130512369530224682) (lf 2007269) (lf 2007269))) (node (node (lf 647179) (lf 954873077803057159) (lf 882806693175001126) (lf 647179)) (node (lf 105015642742935) (lf 1116992771199549494) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8265123246295321624660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018049) (lf 1130525566220091472) (lf 17249018049) (lf 17249018049))) (node (node (lf 153933775536136) (lf 7822230220953321111580) (lf 153933775536136) (lf 153933775536136)) (node (lf 1597507) (lf 954868679756480570) (lf 1597507) (lf 1597507)) (node (lf 1144037465621479638) (lf 9371981942711529554020) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244331) (lf 7453367386077380771848) (lf 3244331) (lf 3244331))) (node (node (lf 15100813469) (lf 954848890023739420) (lf 15100813469) (lf 15100813469)) (node (lf 126458200121538) (lf 8043681241621995257920) (lf 126458200121538) (lf 126458200121538)) (node (lf 1108012517094375590) (lf 1103489670912180246) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408215) (lf 5903651739295679725588) (lf 3408215) (lf 3408215)))) (node (node (node (lf 106663500726404) (lf 918833285130780683) (lf 891797395594592282) (lf 106663500726404)) (node (lf 1369129474381430800) (lf 9150503893848021368884) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085556937) (lf 8486529204579442917448) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130775) (lf 134705073340464) (lf 16712130775) (lf 16712130775))) (node (node (lf 1812127763) (lf 112157300195335) (lf 882798992432857130) (lf 1812127763)) (node (lf 16711688377) (lf 8265042165009354391606) (lf 16711688377) (lf 16711688377)) (node (lf 136354475966664) (lf 1117009263874359380) (lf 136354475966664) (lf 136354475966664)) (node (lf 3383707) (lf 666607518621007880) (lf 3383707) (lf 3383707))) (node (node (lf 18143888187405) (lf 8486322014807327686684) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 109958276907066) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17248821409) (lf 1130494775062216712) (lf 17248821409) (lf 17248821409)) (node (lf 3424567) (lf 5903624713299868942348) (lf 3424567) (lf 3424567))) (node (node (lf 12013887651) (lf 8486511165991677591580) (lf 12013887651) (lf 12013887651)) (node (lf 114912455614661) (lf 8265096213702441074752) (lf 114912455614661) (lf 114912455614661)) (node (lf 13355938164155175485482) (lf 1130514567479771162) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3490145) (lf 855785094202769428) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221601413) (lf 963870381587218443) (lf 87967909937184) (lf 13221601413)) (node (lf 12148170899) (lf 9371909858729212428340) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 8043744298613848326220) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284664) (lf 138004682702958) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5704687637) (lf 117654858416139) (lf 936857586492899398) (lf 5704687637)) (node (lf 69823350956091) (lf 954863183674900534) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 1035945569153761366) (lf 14832853205) (lf 14832853205)) (node (lf 3293455) (lf 828750301493461000) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638221) (lf 7379562406379015110684) (lf 103914654638221) (lf 103914654638221)) (node (lf 117111747322053) (lf 116555346772026) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731139264581) (lf 1130517864806744072) (lf 57731139264581) (lf 57731139264581)) (node (lf 3440961) (lf 7453160222693544607756) (lf 3440961) (lf 3440961))) (node (node (lf 15369412773) (lf 7379517383576880857140) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 8412724209487914467392) (lf 58829979639883) (lf 58829979639883)) (node (lf 17114718439) (lf 1130512368859136032) (lf 17114718439) (lf 17114718439)) (node (lf 3285391) (lf 828750302432985110) (lf 3285391) (lf 3285391)))) (node (node (node (lf 221195) (lf 126450682773515) (lf 8191246169420499304480) (lf 221195)) (node (lf 1499191) (lf 1035926877456089140) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 9371954907919625748556) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1720444884563640382) (lf 1103503967650562116) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5838659603) (lf 1035953265466703879) (lf 7674755369545411149892) (lf 5838659603)) (node (lf 1581121) (lf 8486511180285328752694) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 9150621008329054142554) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 765686706665242632) (lf 3326235) (lf 3326235))) (node (node (lf 1826971) (lf 8486403079600620503068) (lf 1826971) (lf 1826971)) (node (lf 47833655337027) (lf 1035951066443415610) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616103) (lf 1130517865075179532) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 8191120057635816423436) (lf 3293515) (lf 3293515))) (node (node (lf 12416508041) (lf 1026919677798334516) (lf 12416508041) (lf 12416508041)) (node (lf 5167996941) (lf 7896125307828606435400) (lf 5167996941) (lf 5167996941)) (node (lf 2056437) (lf 1130496976098770982) (lf 2056437) (lf 2056437)) (node (lf 3539321) (lf 882787994900496406) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 1008892084880637959) (lf 828750302701420570) (lf 155659)) (node (lf 103365502861452) (lf 8412616116499787612212) (lf 103365502861452) (lf 103365502861452)) (node (lf 6375989323) (lf 9150548940839411433544) (lf 6375989323) (lf 6375989323)) (node (lf 8523817079) (lf 138000118644778) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731789) (lf 981894675969933323) (lf 999900283486847014) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 7822284278442500816950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101255881) (lf 9371927890719907987540) (lf 15101255881) (lf 15101255881)) (node (lf 3187075) (lf 138003608305758) (lf 3187075) (lf 3187075))) (node (node (lf 10404368996933625331722) (lf 8486313007608072929308) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 5570650179) (lf 1026926274868150330) (lf 5570650179) (lf 5570650179)) (node (lf 193520556818464) (lf 1117019159479009382) (lf 193520556818464) (lf 193520556818464)) (node (lf 3178801) (lf 7453376393276635529224) (lf 3178801) (lf 3178801))) (node (node (lf 1335331) (lf 8265105201110486532124) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 900825485704495168) (lf 40136939708425) (lf 40136939708425)) (node (lf 57731273498697) (lf 1130525562327777302) (lf 57731273498697) (lf 57731273498697)) (node (lf 3391835) (lf 693635713455046676) (lf 3391835) (lf 3391835)))) (node (node (node (lf 2483101701) (lf 981883680853491723) (lf 828753601639006240) (lf 2483101701)) (node (lf 167130062790672) (lf 8265096207105371308084) (lf 167130062790672) (lf 167130062790672)) (node (lf 123159329734856) (lf 1035937872572366920) (lf 123159329734856) (lf 123159329734856)) (node (lf 17114783927) (lf 134702926594110) (lf 17114783927) (lf 17114783927))) (node (node (lf 14161191059) (lf 981901273039798283) (lf 909831583300042800) (lf 14161191059)) (node (lf 1414164371814629402) (lf 9371846809433940754486) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 50033349713947) (lf 8486484176279750525014) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 7305586267904576503816) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 864776894657544220) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 46734412161093) (lf 981896874993221690) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 137997836484616) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 666609713886167052) (lf 3391803) (lf 3391803))) (node (node (lf 55528894275589) (lf 8486529180390187106332) (lf 55528894275589) (lf 55528894275589)) (node (lf 114912455614601) (lf 9150539929242110165056) (lf 114912455614601) (lf 114912455614601)) (node (lf 200118230614092) (lf 1130534358689366042) (lf 200118230614092) (lf 200118230614092)) (node (lf 3359079) (lf 999900282278887444) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7231862348606289805445) (lf 100062672109575) (lf 891813892027105312) (lf 7231862348606289805445)) (node (lf 1482805) (lf 981883681927544884) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 963882477557563468) (lf 1744981) (lf 1744981)) (node (lf 2056413) (lf 1130512370872401982) (lf 2056413) (lf 2056413))) (node (node (lf 117110136283283) (lf 1026940568519524363) (lf 114361558171728) (lf 117110136283283)) (node (lf 34638576148527) (lf 8412679167994082541622) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305037) (lf 1144031961552863318) (lf 15101305037) (lf 15101305037)) (node (lf 3227927) (lf 7453205256490795139080) (lf 3227927) (lf 3227927))) (node (node (lf 6936696433977169445004) (lf 8043645193033766928412) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125907571875973) (lf 1008923970718318650) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 137997836943368) (lf 7047258181) (lf 7047258181)) (node (lf 3359043) (lf 7305604284502109274124) (lf 3359043) (lf 3359043))) (node (node (lf 56628540203047) (lf 8043600170231632674868) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 9371954901322555981888) (lf 120410282221763) (lf 120410282221763)) (node (lf 2097390) (lf 1103503965234642976) (lf 2097390) (lf 2097390)) (node (lf 3359091) (lf 7674566193072293806102) (lf 3359091) (lf 3359091)))) (node (node (node (lf 42333143932933) (lf 139646432919563) (lf 936836690403262496) (lf 42333143932933)) (node (lf 65424633159703) (lf 1144013269855191092) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 1035940071595622476) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310388959) (lf 1130514570432561222) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12282159251) (lf 1144039658134208523) (lf 999906876395864132) (lf 12282159251)) (node (lf 175926223028256) (lf 8486529194683838267446) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913288357932669026382) (lf 9372063002007264231514) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3490077) (lf 999873890375565320) (lf 3490077) (lf 3490077))) (node (node (lf 999903581619568790) (lf 7822338307344378200092) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98530627489893313900199942) (lf 1035953265466703930) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563847118798886) (lf 134702523645972) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457357) (lf 8191210129628363997196) (lf 3457357) (lf 3457357))) (node (node (lf 11141415048) (lf 1144013269854797876) (lf 11141415048) (lf 11141415048)) (node (lf 12248998395249496195084) (lf 8486421118188385828936) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056439) (lf 1103486373450989606) (lf 2056439) (lf 2056439)) (node (lf 3359103) (lf 82470351798294) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 85769020735495) (lf 828753601236353050) (lf 548899)) (node (lf 4228259887) (lf 9371846808334429126708) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 981894677043822664) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 134702925594672) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473609) (lf 1026930672914726923) (lf 8191246172719034187814) (lf 3288473609)) (node (lf 12416639157) (lf 8412580088802280210486) (lf 12416639157) (lf 12416639157)) (node (lf 16711950549) (lf 9150593983432754987092) (lf 16711950549) (lf 16711950549)) (node (lf 3293443) (lf 5903588682303826657288) (lf 3293443) (lf 3293443))) (node (node (lf 14698127515) (lf 819740897981153308) (lf 14698127515) (lf 14698127515)) (node (lf 13624713411) (lf 1144019866924613690) (lf 13624713411) (lf 13624713411)) (node (lf 15101321437) (lf 1130484879457419272) (lf 15101321437) (lf 15101321437)) (node (lf 3326257) (lf 7674755336560062316552) (lf 3326257) (lf 3326257))) (node (node (lf 2886000675) (lf 9150548916650155622428) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874309) (lf 8043699256020504772672) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960547) (lf 1130491477735243802) (lf 7449960547) (lf 7449960547)) (node (lf 3539291) (lf 7231844334202947633172) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2483200005) (lf 1026919677798285323) (lf 7453232291282698944544) (lf 2483200005)) (node (lf 3557187619) (lf 9150539922645040398388) (lf 3557187619) (lf 3557187619)) (node (lf 6107619411) (lf 9372062992111659581512) (lf 6107619411) (lf 6107619411)) (node (lf 9372063017957162926262) (lf 138001998348358) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14161240211) (lf 1035944469373550603) (lf 999910174259494960) (lf 14161240211)) (node (lf 1581245) (lf 8412634131997808754742) (lf 1581245) (lf 1581245)) (node (lf 1558295504352788506) (lf 8412724221582542372950) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244301) (lf 693629112627183624) (lf 3244301) (lf 3244301))) (node (node (lf 103914654638235) (lf 963856087936090140) (lf 103914654638235) (lf 103914654638235)) (node (lf 97926090784102505085681668) (lf 112157300195386) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504023779) (lf 1130507969201946632) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 7305577262904345001996) (lf 3522875) (lf 3522875))) (node (node (lf 15369281699) (lf 1035913683316555804) (lf 15369281699) (lf 15369281699)) (node (lf 13490495625) (lf 8486466149786613104704) (lf 13490495625) (lf 13490495625)) (node (lf 61030076833839) (lf 134700912214048) (lf 61030076833839) (lf 61030076833839)) (node (lf 3211625) (lf 882786897804951572) (lf 3211625) (lf 3211625)))) (node (node (node (lf 581639) (lf 109955995090955) (lf 7231979448788838760480) (lf 581639)) (node (lf 169328347742228) (lf 8486511179185817124916) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531270608053633044) (lf 8412697194487219961932) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105533) (lf 1103503967247908926) (lf 2105533) (lf 2105533))) (node (node (lf 117110136283269) (lf 1144034160575987723) (lf 8191246185913173721150) (lf 117110136283269)) (node (lf 11732696719620923932718) (lf 9371909859828724056118) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 14832738461) (lf 1008926170412744794) (lf 14832738461) (lf 14832738461)) (node (lf 3424537) (lf 8781370829800298774536) (lf 3424537) (lf 3424537))) (node (node (lf 8117414155484147122316) (lf 864776897476165660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182341) (lf 1117010363385823290) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134550210374361710628) (lf 1130491476795719692) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3211591) (lf 7231844329804901122060) (lf 3211591) (lf 3211591))) (node (node (lf 10847144912193109417990) (lf 819754095341912116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860459299010) (lf 9371972915721065496640) (lf 119860459299010) (lf 119860459299010)) (node (lf 974947) (lf 1130534359092019232) (lf 974947) (lf 974947)) (node (lf 3539315) (lf 747680004737122326) (lf 3539315) (lf 3539315)))) (node (node (node (lf 9887797112474236461066) (lf 1008911876090232839) (lf 828755801064947750) (lf 9887797112474236461066)) (node (lf 11437512780695877238806) (lf 918834384642457654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134471) (lf 1144026463994724428) (lf 14430134471) (lf 14430134471)) (node (lf 9445881521099733975230) (lf 134703462809670) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 117659959222418) (lf 136347495776267) (lf 999907975907491910) (lf 117659959222418)) (node (lf 141300197744825) (lf 1035927976967716918) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101321435) (lf 9371972933313251541088) (lf 15101321435) (lf 15101321435)) (node (lf 3309861) (lf 891813890416492552) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 8486421093999130017820) (lf 6509830173) (lf 6509830173)) (node (lf 118210990497987) (lf 126450951569466) (lf 118210990497987) (lf 118210990497987)) (node (lf 127008828350631) (lf 1130525562193559572) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342673) (lf 7674755338759085572108) (lf 3342673) (lf 3342673))) (node (node (lf 1400875) (lf 8043645206227906461748) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 8043735289215570313288) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056419) (lf 1130514568285077542) (lf 2056419) (lf 2056419)) (node (lf 3506559) (lf 936849887629803542) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597573) (lf 819754091852234763) (lf 936849887898239002) (lf 1597573)) (node (lf 7449468971) (lf 8265060178308352278580) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 8486511190180933402696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 134703462531120) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 963882476215304203) (lf 909820588183650346) (lf 5436219409)) (node (lf 16711622839) (lf 7527172402059630149686) (lf 16711622839) (lf 16711622839)) (node (lf 123159665344712) (lf 9150611997831264501844) (lf 123159665344712) (lf 123159665344712)) (node (lf 3416479) (lf 666607514862911496) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 7822239228152575868956) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 981894675969933370) (lf 14161600707) (lf 14161600707)) (node (lf 15101304993) (lf 1103469878763061256) (lf 15101304993) (lf 15101304993)) (node (lf 3506485) (lf 936823496263729160) (lf 3506485) (lf 3506485))) (node (node (lf 15235063971) (lf 981870487788011548) (lf 15235063971) (lf 15235063971)) (node (lf 12101532530700077023300) (lf 918839884214009920) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7181459499) (lf 137999044444186) (lf 7181459499) (lf 7181459499)) (node (lf 3342687) (lf 8191075026037589147668) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000343173) (lf 1116991671687872523) (lf 7231889376796291186720) (lf 10000343173)) (node (lf 3959840803) (lf 8412679166894570913844) (lf 3959840803) (lf 3959840803)) (node (lf 14295916739) (lf 8486457149184428113996) (lf 14295916739) (lf 14295916739)) (node (lf 25233924214) (lf 138002669437008) (lf 25233924214) (lf 25233924214))) (node (node (lf 29139004465171) (lf 981902372551442443) (lf 999903583229689918) (lf 29139004465171)) (node (lf 1548445) (lf 8043735279319965663286) (lf 1548445) (lf 1548445)) (node (lf 9224371956933029609626) (lf 8486529212276024311894) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162383) (lf 693629116385280008) (lf 3162383) (lf 3162383))) (node (node (lf 103914386186381) (lf 1035913683047759900) (lf 103914386186381) (lf 103914386186381)) (node (lf 125907571876035) (lf 981901273039798330) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1130512367248523272) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 666609717644263436) (lf 3309887) (lf 3309887))) (node (node (lf 1876133) (lf 1144000075715657756) (lf 1876133) (lf 1876133)) (node (lf 50033081294923) (lf 8412697187890150195264) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826438291503) (lf 1130507970812559392) (lf 69826438291503) (lf 69826438291503)) (node (lf 3441003) (lf 909808495569223700) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9740205138888510980100) (lf 117653516009483) (lf 7453367399271520305184) (lf 9740205138888510980100)) (node (lf 9002857885867424759972) (lf 8486529193584326639668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832804037) (lf 8412724216084984234060) (lf 14832804037) (lf 14832804037)) (node (lf 1153058959936684220) (lf 1130534361105285182) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 954862087049461892) (lf 1035951066443415563) (lf 936853183077679166) (lf 954862087049461892)) (node (lf 140200686117047) (lf 981884781439172662) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701915) (lf 1026940568922259546) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 7010510420318724866056) (lf 3195163) (lf 3195163))) (node (node (lf 1564833) (lf 7896107269240841109532) (lf 1564833) (lf 1564833)) (node (lf 8412670170696942895236) (lf 119853881704506) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155788124324) (lf 1130507969470382092) (lf 134155788124324) (lf 134155788124324)) (node (lf 3342663) (lf 828753600296828940) (lf 3342663) (lf 3342663))) (node (node (lf 15503646887) (lf 918833285130829876) (lf 15503646887) (lf 15503646887)) (node (lf 5436448843) (lf 1116998268758081600) (lf 5436448843) (lf 5436448843)) (node (lf 811059) (lf 1130514568150859812) (lf 811059) (lf 811059)) (node (lf 3424633) (lf 747680008495218710) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13758603405) (lf 105560230330375) (lf 909818389160394790) (lf 13758603405)) (node (lf 105015777091751) (lf 1008906378532044854) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577650887) (lf 8412679184486756958292) (lf 16577650887) (lf 16577650887)) (node (lf 17249067233) (lf 1130517869235929162) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214764553) (lf 810733698726395932) (lf 2214764553) (lf 2214764553)) (node (lf 9445602264933595545760) (lf 1144014369366818870) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 140202699612375) (lf 1144037459111002208) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260711) (lf 7674701293364533772296) (lf 3260711) (lf 3260711))) (node (node (lf 6509830161) (lf 8043735265026314502172) (lf 6509830161) (lf 6509830161)) (node (lf 117661167575234) (lf 139646433312826) (lf 117661167575234) (lf 117661167575234)) (node (lf 135805189808295) (lf 1130496975025029142) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 675621311187435540) (lf 3473749) (lf 3473749))) (node (node (lf 90068884532267569981440010) (lf 864790091615698996) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989769868) (lf 954873079279550536) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1859763) (lf 138000118186026) (lf 1859763) (lf 1859763)) (node (lf 85765799510027) (lf 855766399552307222) (lf 85765799510027) (lf 85765799510027)))))) (node (node (node (node (node (lf 286725) (lf 963856087935844363) (lf 891795196571336726) (lf 286725)) (node (lf 12617859236) (lf 7896107282434980642868) (lf 12617859236) (lf 12617859236)) (node (lf 6376005711) (lf 8412679177889687191624) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 1130514568553513002) (lf 2007253) (lf 2007253))) (node (node (lf 647215) (lf 954873077803057163) (lf 891813892429758502) (lf 647215)) (node (lf 7010591510958326464662) (lf 1144014369366425654) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101255893) (lf 8412697198885266473044) (lf 15101255893) (lf 15101255893)) (node (lf 2105569) (lf 138002668781648) (lf 2105569) (lf 2105569))) (node (node (lf 1269787) (lf 8043591149838238384156) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 963875879145439290) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1117018059967381604) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 7674728314962298044424) (lf 3260715) (lf 3260715))) (node (node (lf 15101075617) (lf 9150539909450900865052) (lf 15101075617) (lf 15101075617)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 1108016365720617126) (lf 1130511268676403222) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424599) (lf 828747003763834900) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1089541) (lf 954862082686615563) (lf 936833391868379162) (lf 1089541)) (node (lf 167129056133136) (lf 9371864822732938641460) (lf 167129056133136) (lf 167129056133136)) (node (lf 14027432137) (lf 1026930673317609544) (lf 14027432137) (lf 14027432137)) (node (lf 16712130743) (lf 138003608223792) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 1117004865827602443) (lf 909820590197129258) (lf 10134659219)) (node (lf 1116998273120780468) (lf 8412616117599299239990) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1794139) (lf 1144030862041235540) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 5903633718300100444168) (lf 3178761) (lf 3178761))) (node (node (lf 10477894764999764770828) (lf 819740901202378780) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1613893) (lf 1117002666804314170) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005126304) (lf 1103475376321282056) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473719) (lf 6051198665889813790732) (lf 3473719) (lf 3473719))) (node (node (lf 15235113123) (lf 1008892085552283676) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 8412670166292385923136) (lf 13490512069) (lf 13490512069)) (node (lf 876645) (lf 1130517866014703642) (lf 876645) (lf 876645)) (node (lf 3514795) (lf 882806691967041556) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 1026920777309929479) (lf 1071944679626768416) (lf 11074183301)) (node (lf 12282388643) (lf 8265123228703135580212) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 8265105227498765598796) (lf 14698569923) (lf 14698569923)) (node (lf 2089211) (lf 1103489673596534846) (lf 2089211) (lf 2089211))) (node (node (lf 46732801187861) (lf 1144031961552699403) (lf 108864000032838) (lf 46732801187861)) (node (lf 35738356211759) (lf 9150539923744552026166) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853197) (lf 9150621006130030886998) (lf 14832853197) (lf 14832853197)) (node (lf 3326223) (lf 7010483398720960593928) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682637) (lf 7527136358968959959068) (lf 121506840682637) (lf 121506840682637)) (node (lf 125907840344261) (lf 1117009263874179130) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731139264549) (lf 1103503963624030216) (lf 57731139264549) (lf 57731139264549)) (node (lf 3506497) (lf 6272586616372495335436) (lf 3506497) (lf 3506497))) (node (node (lf 125906229436549) (lf 7527091336166825705524) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 8486511185782886891584) (lf 58829979607107) (lf 58829979607107)) (node (lf 17047609574) (lf 1130514567882424352) (lf 17047609574) (lf 17047609574)) (node (lf 3309935) (lf 7010483406417541988374) (lf 3309935) (lf 3309935)))) (node (node (node (lf 352267) (lf 7114014731) (lf 891800694129475616) (lf 352267)) (node (lf 30239992635415) (lf 9150620987438333214772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 8486529206778466173004) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 1130525565414785092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5838921751) (lf 1035953265466703883) (lf 909834883848290372) (lf 5838921751)) (node (lf 35738356162593) (lf 1008906379203444790) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 9371981937213971415130) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 7305676339897124077576) (lf 3375389) (lf 3375389))) (node (node (lf 1564823) (lf 900805694495195164) (lf 1564823) (lf 1564823)) (node (lf 56629748359235) (lf 123152416636986) (lf 56629748359235) (lf 56629748359235)) (node (lf 57731273252903) (lf 1130525561656688652) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 909804095509233676) (lf 3342667) (lf 3342667))) (node (node (lf 12416491657) (lf 1035926877187293236) (lf 12416491657) (lf 12416491657)) (node (lf 5436448837) (lf 8043699260418551283784) (lf 5436448837) (lf 5436448837)) (node (lf 2007267) (lf 137999849750566) (lf 2007267) (lf 2007267)) (node (lf 3187075) (lf 891795194289455126) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 1008892084880637963) (lf 7231844337501482516506) (lf 286731)) (node (lf 12617810060) (lf 8486403092794760036404) (lf 12617810060) (lf 12617810060)) (node (lf 7449731147) (lf 9371909869724328706120) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 1130534359763107882) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 1008916274136809479) (lf 101166210678822) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 7896071254737473241142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950551) (lf 8412724220483030745172) (lf 16711950551) (lf 16711950551)) (node (lf 3195139) (lf 1130534363252768862) (lf 3195139) (lf 3195139))) (node (node (lf 10404369013426366930954) (lf 810733701947621404) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 6644392003) (lf 1035933474257109050) (lf 6644392003) (lf 6644392003)) (node (lf 1585320401457250336) (lf 1144040757645885542) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 7674737322161552801800) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 8412679153700431380508) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 9150485886046581620800) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755017) (lf 134700241584150) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440987) (lf 720657307461222420) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630585349) (lf 1008905279020367879) (lf 7010510433512864399392) (lf 4630585349)) (node (lf 1466419) (lf 8412670159695316156468) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 9371981927318366765128) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 138001461477438) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 1008922871206674439) (lf 999903577189630000) (lf 12013723795)) (node (lf 1414164371814563866) (lf 7822338321638029361206) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275530) (lf 981902373625217110) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326217) (lf 7674521149379438624776) (lf 3326217) (lf 3326217))) (node (node (lf 1279039888305586188) (lf 900805692213379100) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 55530505183301) (lf 1008918473160097850) (lf 55530505183301) (lf 55530505183301)) (node (lf 6778806307) (lf 134702523547656) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 828743704692031500) (lf 3440955) (lf 3440955))) (node (node (lf 1315106069256880132) (lf 1026906484061798428) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490512009) (lf 9371900858127027437632) (lf 13490512009) (lf 13490512009)) (node (lf 1957999) (lf 1130493677161185312) (lf 1957999) (lf 1957999)) (node (lf 3424615) (lf 101165002719252) (lf 3424615) (lf 3424615)))) (node (node (node (lf 73735) (lf 100062672109579) (lf 909828290536620064) (lf 73735)) (node (lf 169328347856932) (lf 9150566944242804670516) (lf 169328347856932) (lf 169328347856932)) (node (lf 46734814781461) (lf 9150548943038434689100) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056381) (lf 1130514569895690302) (lf 2056381) (lf 2056381))) (node (node (lf 99516339626117) (lf 1035947767908483083) (lf 122058139566174) (lf 99516339626117)) (node (lf 69823216705591) (lf 8486466144289054965814) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101304989) (lf 9372062999808240975958) (lf 15101304989) (lf 15101304989)) (node (lf 3277079) (lf 7674566185375712411656) (lf 3277079) (lf 3277079))) (node (node (lf 8117288054694580748428) (lf 8265006121918684200988) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125908377247941) (lf 1026938369496236090) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 1103463281961631756) (lf 7047258149) (lf 7047258149)) (node (lf 3195205) (lf 7453178237092054122508) (lf 3195205) (lf 3195205))) (node (node (lf 10846928735012479320070) (lf 8264961099116549947444) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119860459299010) (lf 8486529200181396406336) (lf 119860459299010) (lf 119860459299010)) (node (lf 1949904) (lf 1130525562998865952) (lf 1949904) (lf 1949904)) (node (lf 3391859) (lf 720658410730946582) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9887580933094851559428) (lf 954868679756480523) (lf 999887085186564128) (lf 9887580933094851559428)) (node (lf 11437260579116744491030) (lf 9372062981116543303732) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12618104422856248672278) (lf 9150621000632472748108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140204310388927) (lf 1103496271203270726) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14429642899) (lf 126450951569419) (lf 909835983359918150) (lf 14429642899)) (node (lf 175926222913568) (lf 1026920777712959542) (lf 175926222913568) (lf 175926222913568)) (node (lf 12913288357932668993614) (lf 8486529217773582450784) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3522845) (lf 74773770403848) (lf 3522845) (lf 3522845))) (node (node (lf 1318945) (lf 8043699236229295472668) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 125351439925306) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108203214755541699262988326) (lf 138001058529300) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178833) (lf 7453367388276404027404) (lf 3178833) (lf 3178833))) (node (node (lf 101166211170440) (lf 7379562419573154644020) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082885) (lf 918844282260521032) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 1130507971215212582) (lf 2023651) (lf 2023651)) (node (lf 3383707) (lf 855785094336987158) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85769020735499) (lf 7453250302382673575962) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 7822338320538517733428) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 9150566955237920948296) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 138001460478000) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957257) (lf 1035937872303685643) (lf 999890383721447462) (lf 5435957257)) (node (lf 136901614297269) (lf 8486367065097252634678) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711852233) (lf 9371954912317672259668) (lf 16711852233) (lf 16711852233)) (node (lf 3318163) (lf 7453115184498247565320) (lf 3318163) (lf 3318163))) (node (node (lf 120407060603027) (lf 7084369465202851627036) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161584323) (lf 918844280247222330) (lf 14161584323) (lf 14161584323)) (node (lf 15101321425) (lf 1130485978969063432) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 8191264170624869285896) (lf 3375413) (lf 3375413))) (node (node (lf 11208532131) (lf 8265123215508996046876) (lf 11208532131) (lf 11208532131)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960523) (lf 1130493676758532122) (lf 7449960523) (lf 7449960523)) (node (lf 3211615) (lf 7305631310497920057364) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 1035926877187244043) (lf 8191102054232423186464) (lf 4630683653)) (node (lf 3557187603) (lf 9371900851529957670964) (lf 3557187603) (lf 3557187603)) (node (lf 5839151171) (lf 7896161338824648720460) (lf 5839151171) (lf 5839151171)) (node (lf 2039929) (lf 134703731900490) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 116555346771979) (lf 882809992917844030) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 918834386655871030) (lf 12953559197) (lf 12953559197)) (node (lf 12765570287405265141786) (lf 1008923971389489238) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260685) (lf 7231817306008113594376) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 981870486714007580) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 1117004865827602490) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369789635) (lf 1103489669972656136) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 7453151215494289850380) (lf 3211583) (lf 3211583))) (node (node (lf 125906229436579) (lf 9150620974244193681436) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399305) (lf 963875880487796800) (lf 14027399305) (lf 14027399305)) (node (lf 69826438324303) (lf 137999447097376) (lf 69826438324303) (lf 69826438324303)) (node (lf 3228009) (lf 7674737328758622568468) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1122313) (lf 112155286781959) (lf 8191210140623480274976) (lf 1122313)) (node (lf 101716973740181) (lf 1008905279691817012) (lf 101716973740181) (lf 101716973740181)) (node (lf 186922681532436) (lf 981896876067078220) (lf 186922681532436) (lf 186922681532436)) (node (lf 2007261) (lf 1130525565012131902) (lf 2007261) (lf 2007261))) (node (node (lf 810733704834072708) (lf 1026943867054456839) (lf 891817186803892286) (lf 810733704834072708)) (node (lf 11732696719620923899950) (lf 8265123229802647207990) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 6272640657369000624136) (lf 3490073) (lf 3490073))) (node (node (lf 8117414157133615890572) (lf 9150449837458353291292) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8412670172896167502018) (lf 1144031961552699450) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 134155788370116) (lf 1130494775330652172) (lf 134155788370116) (lf 134155788370116)) (node (lf 3227975) (lf 7305631306099873546252) (lf 3227975) (lf 3227975))) (node (node (lf 88859811120685952352403462) (lf 9371765743541136310324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14631395522) (lf 1035933474525855808) (lf 14631395522) (lf 14631395522)) (node (lf 974931) (lf 137999715532836) (lf 974931) (lf 974931)) (node (lf 3252619) (lf 828753600967917590) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10537246853) (lf 1008911876090232843) (lf 8191120071929467584550) (lf 10537246853)) (node (lf 11437512784544503480342) (lf 954863182198292534) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14430134423) (lf 9372062994310682837068) (lf 14430134423) (lf 14430134423)) (node (lf 9445881521099197104318) (lf 138001997692998) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2214780949) (lf 139646433312779) (lf 936859780147445834) (lf 2214780949)) (node (lf 141300197695649) (lf 9150620988537844842550) (lf 141300197695649) (lf 141300197695649)) (node (lf 140202833862871) (lf 9150621011627589025888) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 936849886690279432) (lf 3162407) (lf 3162407))) (node (node (lf 53328528777233) (lf 918820093004709916) (lf 53328528777233) (lf 53328528777233)) (node (lf 127007083520195) (lf 1117019159478976570) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805726941383) (lf 1130488178931875862) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 8191264172823892541452) (lf 3375445) (lf 3375445))) (node (node (lf 10994520702000933650442) (lf 8265006135112823734324) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724033677) (lf 8265096218100487585864) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 1130517866820010022) (lf 2056403) (lf 2056403)) (node (lf 3539327) (lf 101165136936982) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335443) (lf 98959939239947) (lf 855768598575562778) (lf 1335443)) (node (lf 4228243495) (lf 8412634130898297126964) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 1008916274808094792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986667575) (lf 138001997414448) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 981896874993221643) (lf 999892582073237546) (lf 1204243)) (node (lf 12953526453) (lf 7822320307239519846454) (lf 12953526453) (lf 12953526453)) (node (lf 136354475983060) (lf 9371972926716181774420) (lf 136354475983060) (lf 136354475983060)) (node (lf 3449251) (lf 828743704423596040) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 8043600157037493141532) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1008916274136809530) (lf 15235342531) (lf 15235342531)) (node (lf 123709890896033) (lf 1130491476527284232) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522869) (lf 999873891047030792) (lf 3522869) (lf 3522869))) (node (node (lf 11476983971) (lf 9150566931048665137180) (lf 11476983971) (lf 11476983971)) (node (lf 12101424440460528091144) (lf 9150503900445091135552) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7181262891) (lf 138001058578458) (lf 7181262891) (lf 7181262891)) (node (lf 3375457) (lf 720657311219318804) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074084997) (lf 1144013269854748683) (lf 855771894291759136) (lf 11074084997)) (node (lf 3959840787) (lf 8486466143189543338036) (lf 3959840787) (lf 3959840787)) (node (lf 14295916691) (lf 954875278302806092) (lf 14295916691) (lf 14295916691)) (node (lf 25233924200) (lf 134705074077790) (lf 25233924200) (lf 25233924200))) (node (node (lf 3557007381) (lf 1008923970718318603) (lf 891820490707484740) (lf 3557007381)) (node (lf 1564735) (lf 8265096208204882935862) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1026938369899003990) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211535) (lf 6125039683181291503624) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 85769020981276) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747289283) (lf 1008922871206674490) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 1103492968507588616) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3350935) (lf 8781316788803793485836) (lf 3350935) (lf 3350935))) (node (node (lf 12148056197) (lf 9372062967922403770396) (lf 12148056197) (lf 12148056197)) (node (lf 50032947060803) (lf 981890278997311552) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503516619794991923246) (lf 1103489671583268896) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3457387) (lf 936830093333495828) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490004101) (lf 119852807700491) (lf 8191237162221244547104) (lf 13490004101)) (node (lf 9002857885867424759956) (lf 1026919678201331764) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14832803989) (lf 8486511192379956658252) (lf 14832803989) (lf 14832803989)) (node (lf 2089087) (lf 1103490773510832196) (lf 2089087) (lf 2089087))) (node (node (lf 954862087519248516) (lf 123152416636939) (lf 999903577860980798) (lf 954862087519248516)) (node (lf 17114341567) (lf 9150566945342316298294) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701911) (lf 9150612001129799385178) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 7305658325498614562824) (lf 3244315) (lf 3244315))) (node (node (lf 1826977) (lf 8043681221830785957916) (lf 1826977) (lf 1826977)) (node (lf 8412670172895966150788) (lf 1117012562409111610) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 1103490769752735756) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 7453232280287582666764) (lf 3457353) (lf 3457353))) (node (node (lf 126456052375714) (lf 954862082686664756) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921869) (lf 1144019866924957760) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 1103496268921569316) (lf 679987) (lf 679987)) (node (lf 3449251) (lf 765694403246637078) (lf 3449251) (lf 3449251)))) (node (node (node (lf 112160656171140) (lf 105560230330379) (lf 999890383049981990) (lf 112160656171140)) (node (lf 101717107859607) (lf 1026920777309962294) (lf 101717107859607) (lf 101717107859607)) (node (lf 14430036119) (lf 8486466160781729382484) (lf 14430036119) (lf 14430036119)) (node (lf 17249067201) (lf 1130525565817438282) (lf 17249067201) (lf 17249067201))) (node (node (lf 153933775552532) (lf 7084360458003596869660) (lf 153933775552532) (lf 153933775552532)) (node (lf 1153027620231151776) (lf 9372062982216054931510) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 14967070935) (lf 9372063005305799114848) (lf 14967070935) (lf 14967070935)) (node (lf 3309863) (lf 8191210127429340741640) (lf 3309863) (lf 3309863))) (node (node (lf 6510092321) (lf 8265096193911231774748) (lf 6510092321) (lf 6510092321)) (node (lf 126457260597442) (lf 1144050653250650170) (lf 126457260597442) (lf 126457260597442)) (node (lf 1108016365720846534) (lf 137998776008726) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 828744804740546580) (lf 3490133) (lf 3490133))) (node (node (lf 1400994) (lf 9150449850652492824628) (lf 1400994) (lf 1400994)) (node (lf 990904631520952460) (lf 9150539933640156676168) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1728691) (lf 138001058709546) (lf 1728691) (lf 1728691)) (node (lf 864776894657298443) (lf 7305793441184017317910) (lf 864776894657298443) (lf 864776894657298443)))))) (node (node (node (node (node (lf 548869) (lf 981870486713761799) (lf 936831192845123606) (lf 548869)) (node (lf 11409850508) (lf 8043681235024925491252) (lf 11409850508) (lf 11409850508)) (node (lf 7449747535) (lf 8486466154184659615816) (lf 7449747535) (lf 7449747535)) (node (lf 2007221) (lf 1130517867088445482) (lf 2007221) (lf 2007221))) (node (node (lf 9961593105863934033926) (lf 963880277192015879) (lf 909828290939273254) (lf 9961593105863934033926)) (node (lf 9076653869361651925158) (lf 7379562420672666271798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14430150857) (lf 981901274113589332) (lf 14430150857) (lf 14430150857)) (node (lf 2105537) (lf 1130534362313244752) (lf 2105537) (lf 2105537))) (node (node (lf 50031738724379) (lf 8264952078723155656732) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 981890277923356730) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 1144039658134257764) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309867) (lf 8191237149027105013768) (lf 3309867) (lf 3309867))) (node (node (lf 123708011454621) (lf 9371900838335818137628) (lf 123708011454621) (lf 123708011454621)) (node (lf 44535120453701) (lf 8412616123096857378880) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 1130512368188047382) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490135) (lf 7231817312605183361044) (lf 3490135) (lf 3490135)))) (node (node (node (lf 872488965) (lf 963869282075574283) (lf 6272640670563140157472) (lf 872488965)) (node (lf 1369129474381430800) (lf 7896161325630509187124) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 15101206733) (lf 9150611991234194735176) (lf 15101206733) (lf 15101206733)) (node (lf 17114783975) (lf 16845176880) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403094675) (lf 1144026463994478603) (lf 114361557975088) (lf 10403094675)) (node (lf 34638576050203) (lf 900819988146356278) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 8265123247394833252438) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 675614714117668872) (lf 3211529) (lf 3211529))) (node (node (lf 1279039888305635348) (lf 9150404801462079504412) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 46734143692867) (lf 1144024264971190330) (lf 46734143692867) (lf 46734143692867)) (node (lf 1859683) (lf 1130496974085505032) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 6124985642184786214924) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 110514274869385) (lf 8486457142587358347328) (lf 110514274869385) (lf 110514274869385)) (node (lf 876621) (lf 1130525562596212762) (lf 876621) (lf 876621)) (node (lf 3539297) (lf 891813891221798932) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 1026920777309929483) (lf 855785095008075808) (lf 13221666949)) (node (lf 12282388627) (lf 8412697181293080428596) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 8412679180088710447180) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 1130511271360757822) (lf 2056411) (lf 2056411))) (node (node (lf 99516339626131) (lf 1008926169741606919) (lf 936859785516154954) (lf 99516339626131)) (node (lf 69823350956087) (lf 9371900852629469298742) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 9371981935014948159574) (lf 14832853149) (lf 14832853149)) (node (lf 3162391) (lf 7231844327605877866504) (lf 3162391) (lf 3162391))) (node (node (lf 103914386137229) (lf 7822284264148849655836) (lf 103914386137229) (lf 103914386137229)) (node (lf 125908377215173) (lf 1144030862041055290) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806341) (lf 1130525561388253192) (lf 6778806341) (lf 6778806341)) (node (lf 3522881) (lf 828747003226963980) (lf 3522881) (lf 3522881))) (node (node (lf 1368103) (lf 7822239241346715402292) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1008911876761583680) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17248936145) (lf 1103496268653133856) (lf 17248936145) (lf 17248936145)) (node (lf 3342703) (lf 7231844335302459260950) (lf 3342703) (lf 3342703)))) (node (node (node (lf 614411) (lf 136347495383047) (lf 8191264183819008819232) (lf 614411)) (node (lf 34638307581975) (lf 9371981916323250487348) (lf 34638307581975) (lf 34638307581975)) (node (lf 47834326425623) (lf 9150611993433217990732) (lf 47834326425623) (lf 47834326425623)) (node (lf 1720444884026638398) (lf 134703328591940) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 47832446984211) (lf 1117018059967332363) (lf 8191291225207982391364) (lf 47832446984211)) (node (lf 1441187619047604256) (lf 9150593966940080570422) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 69825364418639) (lf 1117012562409242714) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391773) (lf 7453250292487068925960) (lf 3391773) (lf 3391773))) (node (node (lf 1826967) (lf 9150485866255372320796) (lf 1826967) (lf 1826967)) (node (lf 56630687899719) (lf 1117015860944044090) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 1130491477332590612) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 936849886958714892) (lf 3391821) (lf 3391821))) (node (node (lf 101166211170440) (lf 98963160514612) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388872717) (lf 8265060189303468556360) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007251) (lf 134702523793446) (lf 2007251) (lf 2007251)) (node (lf 3219847) (lf 909809593067372566) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 1026906483658555403) (lf 7305631313796454940698) (lf 548875)) (node (lf 3288719403) (lf 900818888634728500) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 8265123239698251857992) (lf 6375989319) (lf 6375989319)) (node (lf 8121147479) (lf 16443179056) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 1008916274136809483) (lf 7305766428382346068006) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 8043645207327418089526) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711868617) (lf 8486511196778003169364) (lf 16711868617) (lf 16711868617)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 10404369013426299748362) (lf 9150395794262824747036) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 97322144410151951708749891) (lf 105560230330426) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457250336) (lf 9372063008604333998182) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244337) (lf 8191246156226359771144) (lf 3244337) (lf 3244337))) (node (node (lf 2885984291) (lf 8486466129995403804700) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 9371846814931498893376) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500738633) (lf 137998776467478) (lf 66527500738633) (lf 66527500738633)) (node (lf 3473755) (lf 828750302298767380) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483134469) (lf 1008905279020367883) (lf 7231871362397781671968) (lf 2483134469)) (node (lf 3691421747) (lf 8486457135990288580660) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1117002666804592712) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 134703329247300) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 1008922871206674443) (lf 999906875724562480) (lf 14161207443)) (node (lf 1414162721943142426) (lf 8043699250522946633782) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224275482) (lf 9150566962934502342742) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178765) (lf 675614717875765256) (lf 3178765) (lf 3178765))) (node (node (lf 88521223397525) (lf 918820090991296540) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 1026932871938015290) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 138001058430984) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7010429357724455305228) (lf 3473723) (lf 3473723))) (node (node (lf 1351843) (lf 9150611967044938924060) (lf 1351843) (lf 1351843)) (node (lf 14027399365) (lf 8043744292016778559552) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324327) (lf 1130494776672829472) (lf 69826438324327) (lf 69826438324327)) (node (lf 3457383) (lf 7305793440084505690132) (lf 3457383) (lf 3457383)))) (node (node (node (lf 188423) (lf 1144014369366392843) (lf 936849888300892192) (lf 188423)) (node (lf 169328347856916) (lf 9371927873127721943092) (lf 169328347856916) (lf 169328347856916)) (node (lf 186922681647172) (lf 9371909871923351961676) (lf 186922681647172) (lf 186922681647172)) (node (lf 2105589) (lf 1103496270666399806) (lf 2105589) (lf 2105589))) (node (node (lf 117108525670533) (lf 119853881704459) (lf 8191237178713918963774) (lf 117108525670533)) (node (lf 69823216705583) (lf 963870382929657910) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 8412724223781565628506) (lf 14832804045) (lf 14832804045)) (node (lf 3293463) (lf 8191075019440519381000) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615939732) (lf 8412580074508629049372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111747289221) (lf 1035945568885194810) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731139018789) (lf 1130484879725854732) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342661) (lf 828750301761896460) (lf 3342661) (lf 3342661))) (node (node (lf 10847144907794593103878) (lf 8412535051706494795828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13691871426) (lf 1026926275271098432) (lf 13691871426) (lf 13691871426)) (node (lf 17181819088) (lf 134700912672800) (lf 17181819088) (lf 17181819088)) (node (lf 3424627) (lf 738672809240461334) (lf 3424627) (lf 3424627)))) (node (node (node (lf 81000833945388945089052676) (lf 963875879145439243) (lf 828753601907441700) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 864791188308705334) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12618104419007622332438) (lf 9371981929517390020684) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 9445881521099734106334) (lf 1130517868967493702) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118209782145171) (lf 1117019159478976523) (lf 8191291226307494019142) (lf 118209782145171)) (node (lf 106115691421881) (lf 9150611981338590085174) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025195735) (lf 1026943867457142880) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195173) (lf 855785093397463048) (lf 3195173) (lf 3195173))) (node (node (lf 2214830097) (lf 8265060165114212745244) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768226848774) (lf 1117018059967332410) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407143526599) (lf 1103490770289606676) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211601) (lf 7453376395475658784780) (lf 3211601) (lf 3211601))) (node (node (lf 12349390984) (lf 7527136372163099492404) (lf 12349390984) (lf 12349390984)) (node (lf 114912724082829) (lf 9150503904843137646664) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 1130511269750145062) (lf 2023635) (lf 2023635)) (node (lf 3408255) (lf 882806692101259286) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 1116978477548142603) (lf 855768595756875802) (lf 1204357)) (node (lf 3154468903) (lf 7896125296833490157620) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 9371927884122838220872) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 134703328297008) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288604689) (lf 109958276907015) (lf 855777391849898026) (lf 3288604689)) (node (lf 12953526455) (lf 864791191127326774) (lf 12953526455) (lf 12953526455)) (node (lf 16711950537) (lf 8486529211176512684116) (lf 16711950537) (lf 16711950537)) (node (lf 3326211) (lf 5682263782215928414216) (lf 3326211) (lf 3326211))) (node (node (lf 14698111123) (lf 7379517370382741323804) (lf 14698111123) (lf 14698111123)) (node (lf 15235326147) (lf 954873077803057210) (lf 15235326147) (lf 15235326147)) (node (lf 15101321377) (lf 1103466580228128776) (lf 15101321377) (lf 15101321377)) (node (lf 3391797) (lf 909801898499457032) (lf 3391797) (lf 3391797))) (node (node (lf 11476967587) (lf 8412697168098940895260) (lf 11476967587) (lf 11476967587)) (node (lf 57729259970569) (lf 8412634137495366893632) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 1130494776270176282) (lf 7449960491) (lf 7449960491)) (node (lf 3277151) (lf 7453205263087864905748) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 98963160465415) (lf 747685506053357600) (lf 4630814725)) (node (lf 3959873587) (lf 8043744285419708792884) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 8265096220299510841420) (lf 14430150867) (lf 14430150867)) (node (lf 206716307161192) (lf 138002266783818) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1220629) (lf 1117009263874179083) (lf 891817192172601406) (lf 1220629)) (node (lf 1548469) (lf 9150503894947532996662) (lf 1548469) (lf 1548469)) (node (lf 9224371956933029675210) (lf 9150593984532266614870) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293453) (lf 7305604282303086018568) (lf 3293453) (lf 3293453))) (node (node (lf 103914386186389) (lf 1008892084880883740) (lf 103914386186389) (lf 103914386186389)) (node (lf 112713432342723) (lf 1144026463994478650) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 1130511267736879112) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 7674512144379207122956) (lf 3244351) (lf 3244351))) (node (node (lf 1482917) (lf 9371981903129110954012) (lf 1482917) (lf 1482917)) (node (lf 936859236700815496) (lf 9371909865326282195008) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324271) (lf 134702523744288) (lf 69826438324271) (lf 69826438324271)) (node (lf 3342697) (lf 891794097059708948) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4899020805) (lf 112155286781963) (lf 855771897110446112) (lf 4899020805)) (node (lf 99517816152213) (lf 9150593965840568942644) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916741) (lf 9150566957436944203852) (lf 14295916741) (lf 14295916741)) (node (lf 2007229) (lf 134702925938750) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 1026943867054456843) (lf 909831585313407038) (lf 954848892909928580)) (node (lf 11732696719070832541742) (lf 8412697182392592056374) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 53332690034775) (lf 9371954915616207143002) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522841) (lf 747672308155727880) (lf 3522841) (lf 3522841))) (node (node (lf 1319067) (lf 9371810766343270563868) (lf 1319067) (lf 1319067)) (node (lf 7822338331541218279556) (lf 1008926169741606970) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 134155788370084) (lf 1130496974353940492) (lf 134155788370084) (lf 134155788370084)) (node (lf 3260743) (lf 7453205258689818394636) (lf 3260743) (lf 3260743))) (node (node (lf 12282290339) (lf 864790088797077556) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 9150620994035402981440) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1130507971080994852) (lf 974899) (lf 974899)) (node (lf 3375481) (lf 7231871356900223533078) (lf 3375481) (lf 3375481)))) (node (node (node (lf 112710479093893) (lf 1026926274868150283) (lf 101166210220070) (lf 112710479093893)) (node (lf 101717107957927) (lf 963870381587251254) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038151) (lf 8043744303011894837332) (lf 14967038151) (lf 14967038151)) (node (lf 17249067257) (lf 1130534361642156102) (lf 17249067257) (lf 17249067257))) (node (node (lf 1543675913) (lf 1144050653250650123) (lf 999913473465630800) (lf 1543675913)) (node (lf 869299194305118368) (lf 9371981917422762115126) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15101321431) (lf 9371981940512506298464) (lf 15101321431) (lf 15101321431)) (node (lf 3211559) (lf 101164197412872) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293661) (lf 9150503880653881835548) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023060679) (lf 1144040757645852730) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941351) (lf 1130491477466808342) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 909804097522712588) (lf 3391829) (lf 3391829))) (node (node (lf 10994736874783047434250) (lf 8412580087702768582708) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510062301325) (lf 8412670170690432434248) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 1130525563401519142) (lf 2056371) (lf 2056371)) (node (lf 810733698323546119) (lf 7674701301061115166742) (lf 810733698323546119) (lf 810733698323546119))))) (node (node (node (node (lf 1597587) (lf 864790088797028363) (lf 7674728324857902694426) (lf 1597587)) (node (lf 7449468967) (lf 8486421107193269551156) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 9150593976835685220424) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 17114800375) (lf 138002265882672) (lf 17114800375) (lf 17114800375))) (node (node (lf 1543675923) (lf 1026932871938015243) (lf 101166479114282) (lf 1543675923)) (node (lf 136902151184565) (lf 7896107283534492270646) (lf 136902151184565) (lf 136902151184565)) (node (lf 136353804878024) (lf 9150621005030519259220) (lf 136353804878024) (lf 136353804878024)) (node (lf 3514795) (lf 7305577260705321746440) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236557) (lf 8264961085922410414108) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 1026930672914726970) (lf 14161633475) (lf 14161633475)) (node (lf 17248821457) (lf 1103472077786349576) (lf 17248821457) (lf 17248821457)) (node (lf 3359031) (lf 5534689831825006821388) (lf 3359031) (lf 3359031))) (node (node (lf 12013854883) (lf 9371927859933582409756) (lf 12013854883) (lf 12013854883)) (node (lf 12101532526851584983048) (lf 9371864829330008408128) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 61030076801067) (lf 1130507970409906202) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408225) (lf 828753600833699860) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 100059450884107) (lf 891800691847594016) (lf 13221568645)) (node (lf 12282405043) (lf 963869283418030132) (lf 12282405043) (lf 12282405043)) (node (lf 14698602707) (lf 9150539935839179931724) (lf 14698602707) (lf 14698602707)) (node (lf 16712130745) (lf 16443179112) (lf 16712130745) (lf 16712130745))) (node (node (lf 5704491029) (lf 1026938369496236039) (lf 936856486981271620) (lf 5704491029)) (node (lf 35738356244535) (lf 8412670160794827784246) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 9150611998930776129622) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 6272613635771236352008) (lf 3244303) (lf 3244303))) (node (node (lf 88521223348365) (lf 1116978477548388380) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 1026937269984591930) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1130514566271811592) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 5903633720499123699724) (lf 3375425) (lf 3375425))) (node (node (lf 15369412773) (lf 819754092120686644) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 9150566950839874437184) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503584176538449985582) (lf 1130511269347491872) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3342701) (lf 999880488116797460) (lf 3342701) (lf 3342701)))) (node (node (node (lf 13422895236) (lf 123151745237003) (lf 882793494874718240) (lf 13422895236)) (node (lf 9002857884217955877012) (lf 9150611980239078457396) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295802005) (lf 1008918473831350348) (lf 14295802005) (lf 14295802005)) (node (lf 69826438225983) (lf 1130514570298343492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 1117015860944044043) (lf 7674737355146901635140) (lf 1237015)) (node (lf 17114325175) (lf 9371927874227233570870) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701903) (lf 9371972930014716657754) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277083) (lf 7453232278088559411208) (lf 3277083) (lf 3277083))) (node (node (lf 1269911) (lf 8265042150715703230492) (lf 1269911) (lf 1269911)) (node (lf 8412670172896167501956) (lf 1144034160575987770) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273482279) (lf 1130512367516958732) (lf 57731273482279) (lf 57731273482279)) (node (lf 3162443) (lf 7010528436916257636364) (lf 3162443) (lf 3162443))) (node (node (lf 12416508069) (lf 981883680853540916) (lf 12416508069) (lf 12416508069)) (node (lf 5167996997) (lf 9372062987713613070400) (lf 5167996997) (lf 5167996997)) (node (lf 1666396739890462770) (lf 1130525563267301412) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3473785) (lf 7231889371298733047830) (lf 3473785) (lf 3473785)))) (node (node (node (lf 647185) (lf 1116998268757737479) (lf 1071947978161651750) (lf 647185)) (node (lf 135802102669463) (lf 1035927976698921014) (lf 135802102669463) (lf 135802102669463)) (node (lf 16577650839) (lf 9150548947436481200212) (lf 16577650839) (lf 16577650839)) (node (lf 2105593) (lf 138002266128458) (lf 2105593) (lf 2105593))) (node (node (lf 153933104447496) (lf 7379508363183486566428) (lf 153933104447496) (lf 153933104447496)) (node (lf 1153027620231119008) (lf 900825483422728250) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 17114587355) (lf 1035953265735155812) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 855758702970912776) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293649) (lf 8412670146501176623132) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035945575462789314) (lf 7822320312737077985344) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1108016365720846502) (lf 134702523662358) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 7674521155976508391444) (lf 3539285) (lf 3539285))) (node (node (lf 12684976293) (lf 9371810779537410097204) (lf 12684976293) (lf 12684976293)) (node (lf 990906280989720716) (lf 9371900862525073948744) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 9224480056518695862450) (lf 1130507971483648042) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 918820090991050763) (lf 7453367393773962166294) (lf 918820090991050763) (lf 918820090991050763)))))))
set_option maxRecDepth 524288 in
private def p39183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb848ea826302b615746c981d3012e44fa945c1611b36498c72182e325154a3637c81cca517365c10880510c8e056c0b48d9324ce369c04b91431b46019c20591dea4c719340ce92632513077c10252878c8a4a1c15f82cd17b94a1e3228afb05862a5a942c2c715014a0e0ab82fca50346ec126527f884e173a93ec61509ba199293dc231049949e60ab927781f236ea345c68b0de949d60ac8d92a4e71c743a487e3220949c638e87490fc618ea937c0f91b0149b632380a7026a0462935c237059a0aaa3f5c7ed0fd646fa894d1291a3149a60b2828aa4cf17cc2f5864524cb160c2e25223841e08446f14e0ba446378c70181d30aca382a931ce430c9a1924931815b0601498e32282e103b64752930c40f242d494e207840b24a5493e118924ea4bf014436086fb010e16e40ea525d83ee021c8f88700a4b7191c70291431c05496632383d124960f5c013806ea4af1f5437c52558faa1aa269dc6471a7e450c69d52539be6450c6f8520b809e021c90580e8a4a31aec345c68b0e1608a2927c24d249b45f415547c18fda1ca2348c6f90d221f042de524b8c8e450c1e88d5f07de39ba924c09701263472923c24d248746ec31c46b1a4861ac2922c7012487483411252418076017a8dec2310e2f46f431c469b8d36069c38b824ca47f025c90b523d8fce1ac291dc6bb010d48e610a9216a46f01940288193243e07dc91ac6f70fce1c02919c3ab00bd482690486f8a463014490f522f8d761f94357522d811a089234cc75b010e1a6436246958dea1bf434586950d4a1d64903522b8d7e021a914c0870d761afc34586910d4a1d54903d20700b5489e3ea8754a44b1c44112522380a2014c6f85221831607f290fc193039d47a632391e8a43b0c242348370a437159c1b652198c8e10342088e1f2286387290bc0870d761a2c3858224a42b450c73852139b42450c6d1521180da088c907c6b1241b1f9c38646cb8faa1b2a905c6cb24131f5435f47118d2a1c42903c00706d9481603180651b311b1e3f286c6a4071f0c36f4e438c92172a6f0c64d1c863784900c205033b06740fe51ff84f60b826f0ce291c8637846fc818d02c236ac031920123fe025c0ad8dd2a40347740b48e8ca3ff08440288645010e477c35f82e30d220b8437c82630399390e8fc8645040238347148065041e05a40b2815b1d1a36446e991dd009e025c04386bf0d221be47218df923be4784171826305c1390e8fc82011c1a0194714820f02d23a348ee81651b22013c0ad8dd3012e021c35d868b0e16088c32282e31c860b828f5d1eb0de9478e8ef91dd23c547f63f286f4a3f71f9c36d51f98c9a47de104820d23eb065c0fe47518fca1d428f9c6db23e31f9c35e51ef8d9a47b63e186faa3d71f9435251e987de0f428f3c6950df91ee63f487b8a3cb1bf404386950d85478e0ae8e8ca3c3064c0e651df8446021c38587e50d754776323840f0816476e73b91431d0147668858636a3af17cc2f581db0afd443e305910e9c8709ec72151d58c8a1712393c6790b8619c2350c6a10e4d474e127917da2fa1ca28e8c19f034217fa8e7c1c704dd473630f8601054645428e5c4510efa18ec34fc69f0fc147268da9190a38f182c8df91b5a36a1faa8c5c6870ba11e260b9850a8d47462c35187290f120aac2ee84aea38b18342c68636a387041c09351c18efa08c434f871b049d46fe3058664a2d745ac39451bd849e46ee3ec91b98fd21c5a8dbc7d90c7546ae30391aa8d3b1f6c34e874305d146d635187d70c7546ce345876d083946c62178450a35f0ae432d51ad8c320d9c23551ab847e09728d4c0b7049d469e300867f0c8546962ee824ea347182c31d51a18332008a8cfc1770a154676285842f0f42466e3bc8450a3331a7c3d1850aa32f142c8cac7a30d3e1d141755193886212ba8c8c6170cc9463e0be82eaa31b1a8c8c5c73f05d5462639f871f8fda1c7a8c3c509230b1ddc3f4879ea30705dc1755181886612ba38cc71905d61a743a1517f8fd645f63f68714a2f708bc1275179898a196a8bbc0e504e11f3e3e785dea2eb1ba43bcc7dd0ef145ce3c487ed0dc91b5634f86d4a2e31e443d28730a2df1dd48b6c7ed0f1145ae3f687d6a2d31a743918270a2cf12bc2ef878d0fba1f3a8b2c46b22c71dd43c0c7ed0f014586374915f8fba1c628aec01d003e14f28adc61d22b3039423651158be6179488a5157856a196a8aac50922a71f6c3ee87a08aab180c2aa51518cee190a8a7c617058e09ba8a6c42f089d452e00b801f06ad45260ad82f8a28f095c05480d4a28b0c641e6514386320f528a0c0a501a9000600280010422073c89fc2250dea1f94385513d8c8a19f489dc2b30cb544e61be862d06f5066e3e186cc833306640cd85fea26f0ed402f513589960fea899c401083d44c61d9805e84b3096406e512f89960ffa896c64516f544ae3f2876ca25334fc2548d46a23f0c4c88f512787464496188837ca2470eac1be51218762017a88fc3ed079944761d5837a836b07140da8022a237134c88cc2bb0cb5445e2fa85e7222b0ad4889c4d30cb51ea63f487a8a223132c32d510f8c724436331910b8fae44263f687eaa20f183c31d51058c2218ea881c43b087a008a880c63b0bae093287fc237057e0aa287ec19d03b943ee26b90f9886612b21cdc3670735) (ReplayFast.packedGroup 6 0x36961088db48d9b013405186cd1b8a102c0318055259e1bf43cc86c3253d1b36323914307aa370c010846903fa03a46d886cd042e47b48f04d739caa056c6e6484f9be203e406f8d85009a19342fb85eb0c8a0af410e8267051e4b24896884f1b4a018c946816b1c4a024c07b8d730b6a2a1415381071c1224a40fe813f032e08322dac64725ca074c37e87990d86021c1e185b51cfa3a348a19266a5cb19142ae85af0b8a3a32946c267043a05740518063009a191c32292e51b864a346e485150a06119407486cd0f861bec967528d82ba013404a840325194b960ae8063009a191c322914308ee371428183c30a2a372404a928d810e1afc3ea86f9259d36966d3815d1b25213e13392c9043a0af406f8d850bd619142fa84d502d64b94427865f0586136c2718dab14f629dc2e2848306ee14846d48a7107323692427cd85009a1914427928d09c24b9c04386bf0faa1be493a528d8c8a213c26a80df1b0a013432385eb0bea2b4c24191431b46102c973808724161afc00887d525194b9e6c280931b354b9615e80df1b0a13540b592c90c8e17ac32285f500c6028c25492bf0586041c494818315d2135c26c8ad32416120c04a805922862aac1d48e7aa57f028c0318645150a139426d84e3241629ec53b848b00b229c26f8c0f901be361432385f70bd619142fa8d971b5e056c0ae828f1bda37dc95f92e3095237cc8a183d51be2120c010846903fa378c1538a77058e2d52971c6470c8a4b2415f82c716bd4afe07c8daf02ba37dc929815b1bda36146cb8063009a379404992bea5c3191c3228a8f17820b3458352df809a024c8ef52dd874a0dea96dc025004e00b46ad92d91c8d4a160c5819325094b661fa807ca5af0c441bd52d387ea10aa965c55d0b8949e62e28e28a43b192c32385eb0c9217d4032806100ce36c46ab8e0524b6450c8f484690906149470385071179359e10c820f1c29354e6a9926d1acd36166c2815702c6487496552778af2171290ecd8524f2055c90e9276a57f084c8ef527781f236ba929c64724a548766c281570c8a4874209840f23ba4b4c2e2521d9b0a055c0b09277033a36140ab92bf243a1d543ea86bf02ae013402a806504324a7e94f8086a5ab0b94114521da43a36140ab804d0c8e03e46e2914307aa37446e1830308d20e441b5521d833a3614082913f02ae48742d092bf81f236c290ecd8502ae191495f85c5009a157490e92d38af203e46e152bf81f2374a6c2d279020a44fc0ab816302c2057c0268d791aee36046c5819d01224af46bd80650432021c35d86bf0fca1f543528755257e098c6c28d890b42481c6c84d85809a191c8a183d51b0e0084181831303ba36142ae92d187160db295fc15f02c6362c95e81611b0249e46bc819d1af608640ab8d770122013403280870d821f0c39c86bf0faa1d5435d87e50d4a481c6c8865f05aa4aee1728d7ca40f013432285c50af215746c38d8f0722481a950d1e1039a48846bd527982be058493c8d81043a055c6bb8091257617dc2f581c7051e0134326864905fa35f41728841257d49e60ab805524f24a7e04892491b6949e695d815702c6057c026864724f2087494f80f91ace373493680a71aa60464030811b259e1bf43cc92a0a59f47840e692cda44236c2965c0f91b99482690481d2a593191c3228adf058629e2963cdc52286370a962c08705aa4b0e36092c18f861ce295dd2bb02ae05840af804d0c9a19143248d771b02024410e82fd25720b9495f8851059a220295fc15f02ae35dc0b08d8105ca058c6c591df257b191c205840f1b12450c6c352bb82ae05841339276a4f3058493c52b99c2a099c6be51f1802a021c8f8868c8e0f1e6438352b79baa47d46fd522f87aa387a8f9c6c506de1d6e39e875aa25748bc0434109854e021c8f981088843021c210912b0d754ad66fd82a71c2947fe32291fea5674a64176529f81ee4a7a958c27b05f94abe92a86b2a55b0a9c0fa52ab8866135c25752a989ae33ca953c06503e94a960ab8154a5470b0c17452a18d861adc04384050816103c92c8dc48e571fa439547058f861c1294fc0fb1aed4a763b9873d0d714a6e38387990d6d4a663ed8742a52f4a5451880bf12194a5605e80c313054a4e21891ca8d3f1a7c3be5291a2a6142a945c60b0c7146363f7878b8fd21e2a394d18d0e511f6e3ee87daa5131b0c04352879b3e057c6c052838f0e1e943f947778fd21dda931c0f5049d48de118824ea27f191c89f926302be4a0c70a8d81009e055c6dd809702c6395491b8dff03fa06740108ded07aa084472680670816485a91bc0970c8a019410792871cb617142ae9217246e103c6f685791c954a1e209820f00ca48fa942c1fd1bfd4a0e0af864d0c924a1c9429283251d4a1632685f70bd64a12943c64d0bee17ac8969285851e0a240ce9288a25b0b8c94392852259498e89f8d9f0c9a19249488d9724c60be417e829725154a460ce864d040a077c6ce528fa50e2c3a945c6470c8a05640ae81851aea369c1338afb15b6136c572527580a247840e692211b31498e89f928b24c649d2945cd971b3e17dc2f58d75051e099c9438a80a4c7365c0288d9b227e367c10986470bee17ac32282e5012e2c3c43e8bbd17ba4a1c8ef828f09ca059c6d3513f8c8a390c0b08d9b24c6365c02882112516)) (q (ReplayFast.packedGroup 6 0x484a366c2d30c8a07ec2e2855d0b6a0564026864700c61ce418686cd1b4a102c20792c6861b062c0c9830c8e73018c13282d30c8a07ec2e2855d009a191c2f985eb0122160c1b091430e72062c008819303fa496c20584a9010e1af435f86c10fce1f543e186db0df21e5c087810b03a60b340b984ea8e7336940e7840b0dea1f9438592d51c3d161e04382e524a10996169864503f617142ae85b502b205941858265009a4a1c6dd92851caa018c0488da505cf191c205840f1c9a450c72542d38b6a0594169821d253d0b4e2da81651bda084c6f241fb8b6a05940fd82d3043e08846f642d39bf2087472d41fb9b1616d40ac816506163614026864d0c8e19240fd8df91b56396c74691dd00c6021c35f87d50df20b4c70681fd0042062c1ea8e810952073413192e305fa4b82169cd851b56018c02691dd010e1af43f38701054e064c0fa41fb9b1616d40b2830b1b0a191c1698df71caa369c1738e09054e07ec2068411242a39f20fdc2e71c12064c6c28da700c6013432380870d7a1afc3f387d50e021d540fd85a11cfa450c1ea8e7106060c4c2b392d11cc90b9e6c28da700c6013432381fd0042062c0cb83d51bbe39f4015840d1b4a021c2ae85670d7639c43f282e685a7362c2da815902ca013432686470c8a192420982fd05a61ce403180870d7e1f543aa8587109e36bc6f68df31bca197c6af484f909e1924326816502b20bf432386450316063494281fd256e197c6d88e051abf0b942548bc0909f104c0268063010e1afc3ea86f90d761f9438586490c9a05940ac82fd039a098c6e4865f1abe213c6e284a925c537261128e149abf197c42782e51aaa4b8a427c0630826191c3228bc1109e35562548e1e8e73192432685b502ca056417e84131b0a19146cb8d9f1b26366c32f82e51102213a169c5b502ca05642098d8500ca0b4c6cb8d9f1b26366c172884e85cf1a941734587809a191c1dc83d500420c0c18981fd1c02378c39c925a85a7104c6c5804d00c6021c35f87d50df21d5435e87e70e021aec3f286af0b6a05640b286470be617ac6f8914307a20f542c383d706060b4c189841523d237246aa8df51abe047c92c4d5580c637bc6aa802d023e01ba6fac04d0ace487a6e4c04d1b5e370c6df87398ace4b42169c6470b6a05940ac8413009a018c04386bd0fce1c046f883d50606450c35f87d50eaa0b4c6d78dc91b860e3c90d42d3861616d40ac86490c96149432381650826013403180870d7a1f9c38086c10f861ce46f883d107ae450c35d87e50eda1abc32291e30cbe0a9c1698b7716d205dc28392590ace37d28f1ce511c96141c1c7841a9be3018c6f88ded250a39342d081f69be3191432f82a70b2e2dea6c7c5a116b5362e2da81591aeb0244366c0931b6916d618582651b0a01346ba8d791b16018c2da92bd1be2364410f86cd1b1d37c61328d851aea0c2c6c58d79257a16d4031804d0c8a17142ae8d731b4a08446be4da5a3ca073a6c7c1cf0dfa1e6436180871ae7024c6be430b84ca059c0b48d8102ba35dc95d830a8d9b158c6c7430b84ca059c6bc85b502d2360410e815d0bee17ac147804d0616073c6be85b51b0a35d40318d7701223604026864d0c920bf494783711b2216c442745b58316064c0fe8d7a86170134132816702d236046bc815d1aee0244185821d0dea1f94385822925710c2e10e92a10dea1f9438582231af909962fb85eb01be03e46f8826506160af4133828f1b4a16d48f182bd01be36140b58e250146099c10e804d1ae60a9c16a81cd031a4ada16ac6470dfa1be43cc87d50d9e1cdc07482d509ba138c970818515a916d607c8df104ca0c2c13380df0bee17ac15e828f1b4a087402680930d161b348f185b51d19478e1338da5057a1934324815d05fa4b849468a968b6b018c10e86470c8a478c70482a714f22a142da8a80a3c7191c0fe802107aa477c2068e7c8d9b013410e826701261a2c6d280630d9a478c32f84132589374e96180868d1719142e2855d0d16074a6d2c21d1b0a49d437a87e50e16366c04982289ae7191c95f8a78861736141858d9f01f236ec6f8928501be17dc2f5828f04d635cc132804d2592369472d92b901260dc26d2cd851b3e018c06f84132572213e10f92de86e3084432285c50aba1a2c0e7430b81f209946f8815b1b4a01343228db501260c2c6e985c50aba08a438787d50df2073c90f92cc861b07f46d8430b8b5a390a132c0f91b0a213c13582651b3e056c6c9426b82ba05a46dd426581be03e44278d7305c637c42fb85eb23da0a3c6dd92c904ca084495c4265a50a028c031804d0c8e19141328e51012a101404386bb0d7a1afc3f287e70faa1a9434686db0ec21be40e7855d0b8a396c2b38e4b22863934254810b023609ac181800705cf0df41c2805a84d7013400a83c7004a009c1eb807d1ab509966dd92c904d6099494280a3009a0c2c0e786fd0f321d641868e4d081612a4173430d8c8e450c1ea8e4b060611a42078370861719142ae85c51cb6158c72c42e780c6013436186930dc2021c085809302364b6c17380150e820c2c18687cd8fd21f342ef52c9a50a028c031804d0c8e191494f81cd0dfa1e6436186cf01d211a472591431c9a102c254808715be025426e8e510a422b5294fc2111c2947b66f880f90c8a056c17082630d9a) (q (ReplayFast.packedGroup 6 0xf0c04386bd0fce1b6c38081f49ae700e4324864d05fa178c32385f31bfe2c1c172912103ca15646df8dad1ae63742701c0390bc6191c2f98e25095237fc89081e51c3215646ea8e271ae7153c5ac46bf807201a4324864d05fa10546af80631bf636c47048d73012e3684205808704c61afc3ea805f0df20eac7054dc983f2191c6938d2b1a3a44a41538dc89c0319341044dff8c9a17dc2f58649050e0be46e14dfd8c92192c29286471bf636c47048e0705ca12a42838bb89bcb099c051821d00a2191c32282a7032629e454281d509c6379437e4df9862237d623e837a9be301441338d8a9bdf44ac0384de58f321b3c0744ddf92260b1c4954d8f8bee17ac14781f90c8e348c68a8d332252363a0fac1f50022064c0878df3095237da6c8cddf1b21378621485d09acf0ea42e842d39ace0b4c6fd4ddf8b4235ea3a8c7510d491aee04391b30d7537261728b069b874b8c9704da185ca4b826c7c2a704ce29e26c5d209010d361610b91e08ec31f9c3b04755809a021c35d87e50d4a016c0028da4800f021c35d86bf0fca1f543528755000e0daa6c0c4150ba135d61ca841a9acb109c2e84d5b80c6356a003c00700b5358e232920a9abf084c10e8de49ab7028c133920a9aab378472d426b81261024135484f8c921742141c2830b051b360fe80210d53191c1ea41fb8be617ac322819d24c907e66c281f90126366c0fc80950112024c0fd86471aea056c0ae8d6324961b344278d550d52395473e8e8d054e363a354cd550d9a07e404480951ac6492c6ba815b0c8e19146ad8b5b16be357c32f86a89abf356c0fd86cd03f2024c04a8d63109e3a1c73b86470752016458d4d5b9aea056c0fd81f9012602546b1884f1aaa0a9c72d8089249639342d08d5b1ca2392c366864707521484609842b07ea391c1cb8e589aab07ec0fc8093012a358c427819d1c1a35d40ad8dff02ba382432f8e071c061b3432386450752016460b484f86163872366cd631aea05740fd81f90126022404a8d551abe056c427924b1aca39f432f8d611cf639ac0ce86cd054e19141d48521164e10ac1fa8e5f072e39fa6b2cd631aea05740fd81f90126022404a8d551abe0674366815b109e0a9c25485a11ce207e404a815d1d0602246b283a90a422c8c21583f51cca0e5c7454d55861635547374d739c12355c70384a923d238126b1c5f51aea05742f5815906c2120c0ad81f9012607ec0ce86471ae6358c95a8e2508d22d226b1c1fb033a07e404980951bf635d40ae815b0112355472882a71ac535566ac8e2523d235526b1cd7502b207e46b985f502ba17ac1b08483012a022402a86471d06358c74284a908d20e4473d8b1907a20fc41db4d759aea07e2362c6c5010d357e74684a90c8e476a427c6471c9639548a184a91c991b3692d84a91c111aa62d08e4c8b6b197c16b4265810e1aec3f286a500b5089e283842083f3089c0fc8e1502b605946da80f91af907e60fd819d044e37ec6c28d9b0c9a192c3238649054e07e490c8e29061617447138e1d0722103c2048e251c3e05741e891e91b6a10940a88d59023e24b20fcc1fb033a089c6fd82191b0a366c1539205009a191c04386bd0fce1c041328e1d2286387c1858e290b4207e2185c64524ed09966c281fb033a48141138dfb0432013404386bf0faa1d543238e27072209941b68303061248ba132c6450aba158493c422783f6191472185c50af20994113815d061616d2135c39104d516d66c281fb033a4814109804d242d0c2e32485d103f60674326830b1ce2102c366430b8c9217440fd819d0c9a103c20485b51cf9089e13282130c92191472181fb0ba217142bc855d044e36140ce92050c9a37446e1839104d610242da8dc484d7013491442659c8607ec32285c50af215741138d85033a4814026826b04ca36c46dd8dd11b86373410781650722103c6bb808708d247ca132c22704d6390c0fd86450b8a15e42ae8d85033a4814026815902b636041698e591c9639541c88469081e1a641b742278c92172c32481fb0ba219142e2857904ca36140ce9205009a193410491e9044e38247018e0502d2102418542278c9207ec2e8864d033a08248f486450b8a15e41328d85240a013410786a902d2213c11382e51b42368c20491de8d5307ec32285c50af236140ce9205009a39c473e8409242d089e107864903f61744326819d041247a432285c50af209940b68d85240a013432382fd109e0b9415391df044e2c1c587870f0e1a0f0c3ea87e71cfe39ac3548701072207d4002805a909f39540b3926e84cb07ec0ce864d0c8a192413284130816103c8ee85c50af21744366ce6b0b6b47a410442658c92172c6c281fb033a481402682650617485c169cd67042637fa132c1fb1b0a0674902804d04ca47fc17182d3041e477a169c1fb02ca067407c8d7a84cb07ec0b2819d04ca083c6fe42659b0a07ec0ce9205009a021c35d86bf0fca1f54352875501f2481a0fdcd85009a0c2c2da816502b20b4c0fd8d971b5e37b46fb925300c6024404386bb0fca1c2c96a8de483f707ec2da81590616013413286cd1b9a024471282e506e2062c0c981fd1c111b36169864503f617142ae85b502b2361402686470d9a364c0488739109e07f4010818b07aa36940338da2909f48146cc81931b491ce6323840b081e) (ReplayFast.packedGroup 6 0x18490847dd80c237ba3eac0511b490dc602883708fa701446c547d1843e497a3e7c03b226d09ae033826a8d2b014c34a42f780a20bda3e5c06525591f2604a8d748f8f135490e47c584264b523e1c21d1ab51ef60fc912884b3011412c405b809a016a0e6c051039901c6030807083ef01940fb410b80c6042a087c063021d0db6029836c80db018403643c980ce0f221b5c05306d50dbe029836e821b018c08641d180a207420eac05103a9074e02881d281d3013c07443c780ce0f1a037c06100dd01ce03080728f6b1f743e747ad8fba1eb23c2c7dd0f091c8e3ee87228da71f7436947678fd21d9a373c7e90dcd1a3e3ea868e8f4b1f543da46f18faa1bc23afc7e524751d263f2875e8e8f1d243a347338e921cca38ec7490e391bb63a486ec8daf1d2436b47a38f4a1e8a3c8c7a50f211e1e3d287868efb1e943be46eb8f4a1baa3d7c7c90f791eae3e487ae8ed71f243b5475d8f921d7234bc7ed0d2d0c3e3f6830e8e7b1fb43d545ab8e7a16aa3dfc73d0f8d1ede39e87b68f371cf43cd47738e7a1dca3a7c73d0e9d1e663cc87c48de71e6437947978f861e5a346c7e70d191d363f3874c8ddf1f9c37745df8fa6177a3a5c7d10bbd1a5e3e585de8b571efc2d5430f8e960c3a00ac69700291a3e34780148d1b1a3400a4d2f80a23612695c04325b1349e896928e8e4f19143934d238c024542690c045228d155e301855684bf181c12f46758c8a19d2338c6450ce119be322866e8ce7191433944b98c8e12e225dc647097512f632384bc896f191c25b455b8c06156a2acc6030ab1118e302846284bb181c12e42618c0e098212dc60704b5190e3008642897f191c25f4d1d83f234ea68cc31906f5345601f91309a2707e46a3487b83f2350a3b2c1f91a7d1cee0fc8d368e7307e4695473783f2349a382c1f91a451c060fc8d208dfb07e468e46f983f2345237ac1f91a311b7e0fc8d328db307e46a5414d856608120a5c14d0cb2052a361c2b704091a4e90687008d17138490580e909ca1b3c17f82d689c3138c2708dd305ad161e2908188878b1c1436f42ff8f321cea17bc21d054e478416b86f90faa1cda173c2ff0ca60bda169c73d0ec9062e21283f8813f1f9436c4087810e38dc04f81570315027e0438e2d0316021c03381050bee17ac0af8289227e192432682f91b860f0c04f819d05a60b9c1698e111b72013c69742e780ce057c6bb8d7d1aa20b9443d409f831604142fb85eb02be021c144913f0c92193417c8dc30786019c35f8d5f1c2234bc6dc40878316055c0c5808703f234fc0f18df303ca376c0c68e4d1abe057c6c4804f04ce073437a87e50e16387c6e2809725a9021e68981e303ca055c0af86bf00ce19140438ded1b76385472c8dd70422025c0c681631caa0b9c6d2855d0ac617146aa40878c92193417e815f0d7e17dc2f5828f00ce041489f8d5f1b860f0c1e283bf1aa2161c6da8daf1b5a099c18692cf0dfa1e643618693010e02346a9809f0e71161e6af815f0d7e161c9368d2f1ad1161e34585871ab237540178dee9ad303d46b44d5182be35dc6be8d2f812e161a689c067020a44fc0af81f90c9a17dc2f586491a6634ac68a81570426013c17e92491a3a344c172819d051e477c1e18da090f70674029887b1b0e0c2c6c84d1382be07e468a8d1d1a5e03d46894d2f8c9a49b410447398066005236dc1f91a5d1afe02780511af1062e0c5819d0c9a1afc0c5819d03f21b6c0ef8d2e8d7f0784102468b812e022c6ac418b8d1605740c58da300ce390c6cf884f1b3a365c6cd8da70e7207e468c8d5f03ca365435f808d1aa200e402f83ab24cd1afe0c68d8e8d17062c6cb80511b46019c6cf8d5f1b36193432482fd1b26025c3458dab081a161a345c0971b3e0b946cb8051227e1afc1e18da104c61a2a35fc067012e35ca0c5c18b0d7e390a6c7c0510c8a4b2c6d246bf9c5a07e469981e5109e1afc36dc64d04091b0601f91208d7f07ec0fe83ab05ab006402f41f58136485a0c5c18b1c85073e02881ce831707d40fe86bf031600646af85f70bd6191432481590b8a0a3c2ae86c102ba05640fc8d232252351c68a805125c6073c051826705a91afe0fa81fd03161b6c35f8df28db719240fa81fd031600842f985eb0c8a17146c786db1b6217442c18477223936c60fc8d231a3a492402882e506e11b6e00c81f90be617ac32486db1a55363e324864d05fa00646af80630be617ac0b58db10db607e46a3840b1b1d36c601081f90be617ac3248d2b1c4a12a42e885831b8603c488e4d8f83f2348c68e92491ae701442c341f58bee17ac32285c50aba07d46f98e051ae605640ae828f1b12379473e4d739c0a064c35fc0511c3e3714172809706e107d632285c50bee17ac32481f502b205741478e010d7e363c01c86c1a26e174235fc15d02b215746af8de31c1235ec02884a90146099c97182d503a507d632285c50c9a17dc2f985eb0c920bf40fa8167051e380435f82a70d8200e436dc5d12466160a360c1f91a4634ac68e8d1505ca099c53746bf82ce357c6fd8de31b6235ec02882e5012e099c34541f58c92193417e8dc91c021afc15385d103ea380c6fb84a91ae51afe324864d05fa378c0fa8dfc8d7b1b0404341f580a2192432682fd1abe018c6e48e010d7e0a9c7018d73095237341728097161e)))) (q (q (ReplayFast.packedGroup 6 0x451c3c687910f161e143f9879f0a1605b441a88b309122304219927d22b60af4424829905f520d63b488f109b6019c03191470f161e7c285878d0f0a1d9c477886310f21a0c21891371cd6230431180c3106a0a7c3214e6b8ed223c430a80f508d939663b388ef1c3e233443188790d060ad43b488f100c6019c0c3848d09262304459861509c6381489b879101861fcc41a8665053e0af417d48638ece23bc3b488f100c6019c72c88db091a124c46088b30c2a138c70287910fe6199416188629cb31da4478806300ce136c8a3878b0f3e38a60be850a9c3f0aec26386470ece23bc476c60111d9385618c837c86bf01ec106435586aa006c1af48ed8cfe196a472c5fb0ab1228626d850a8ecf1d9c47244b589c612d23b3c76711b61a1489591290fb21e2c3b388db1c5239644508e150c0623b432d4e1580c6019c3238e15119a0d3470f48eda2521f6439588ec9cb710e42314e5185860ab2726c1c304bd385603180670bea191c2318e508ecf396c03391290fb21e2c031912b0ece39ac4598e05119a13143f087a30eee1cac373806511da3934408807b1c2a39ea904c5ad0cc139ae3b488f100c6019c0308e6b228e23342618463064a0d1c1a68895114210641f55207869a118a902c631090547fe34385caa3e7137428551ed845e0b1c13851eb8562196a8f4c34d0ab14796396915f246d478e26a84b8a3671a1432d512b816e46cc89588b2a3c31e7c28451b3816e018c03091b3102204ac37487db225146ce05b876911e2182c06888350c761f648dc91b2a3bb454c31d51db845a093a8d9d23710c5466e29b8022a2a31a1c2e4514789b612c2735c06300ce10b421c8e6aa26f018c0338e05086244c68cd878ca25b1774157512b80c6019489487d90e561ddc2288e158bba3852894c769234623c2890c68706014476343865a9d1b1e7c3d087770fb611442ea863a9d1705f428847698cf21da2743ce83049d3a1606784628fd314dc3f44e838bae18ea740c4150a1139ee228844f016e0c940aa83ff02da39de20a85109c3b10e425b4e0d8c06196a476c06300ca0adc70e47698ed2383446d8e5924fe22823b4c8ed0ed21e3c3d787930e66018c03380650b5a168c2ed8e15855e218a3b4c06300ce1da42168e151cd712cc4664e159c1a236c73587690bde19cc71484451c2a12ec1e7842702b6149270ac5ef1cf51da670688db1cd638a403180671c2a22cc3b488111c0a2334725c11309711da670a88b31c1a236c7358e2900ce018472588cd097239dc20a8429084e2254450832b07d61da43bc914d118239f63148e7b82c219ca73bce0d11b638a4735806300c214940b681291cee1ba433987db0c56187c424910511dd39de15e806300c2019409486e510c61f041564e6f8c76389694c82ea9c2b383446d8e6b1c2a19cc71481610972392c4664e159c1a236c71486451cd618ac424861f11de3894408860900c6018472c88a1084e14940b68e15025138963028e6f1c4a196a738c0d104bd389615a8e2510f20afc4314e6f8e5a1f6c8824e6b80c6019c26a84f109ea233446084330969397e062812a9c97383446d806300ce381425988b3086612144604e2980c6019c26084c91ca138367148e0d0e621e4472f881100c21bac0318e4a9cbf018c03384d1098e3942706ce291c1a20442698e5b914239662d388ec9ca3233470fce0511653836706806300ce387c33984d51c9a1b948b684b109fe2332726c06300c2392e0b981289c5323944318e291022191403180650c06196c15b913d106a21e41188e11055e38de3e086e49c5338a4472c8e50b4a23b2714c6451c4f180c88c4e1f80c6019415e8e1e9c4b018c0328e1f855a218a70ec863106a386611882ae9c2b381c3744e1180c601840bb81289c1b187c477862b0c122124431806300ca08dc1578e0b8e5a381e3ed863a9c0b10c42594e0380a21d6491391e7245600340e74e018cb20fe26ffc4c5097937f618892dc9bf7010c03e4df7854e0b5a6f9c3d107aa0c4c8974def86da37b63a8805a9bcb1b1c3574de3805a024c1cb805a9bb70f8401887dc9baf00e403e4dd5887e130427784b68287050c32d4dd38056016a2bac01f015202ac1c1856f8ade15d42ff4dd18f0e11ba6e6c53d0bfd3726268865a84ff11f41d480f306f609e413f8dc5863a0c6c2ff410980ca08640844dbf8572096a6ddc4cb07f136e68f581ce9b6b0c541ab4db187520e026d6c7b50f1a12b26d5c47d01e5369e11f825a9b4b0eb402f4da18c5219ec27a86729b3f4abc03746918d2248c26cec4cf0cb51c0e0c781f70e0606b26cdc30506d5365e02483569b2b0c541ad4d9184620aa26c7d27b22fa0aa26c5c3e700dd362612691b90e820ba26c3c2030cb536160a483f700f90bce179865a9afb00841ac4d798ca617426bac46901d1177e39985de9ae7031c0d880228b7f1e642df4d6986220e0a6afc05b23d634ba6adc6070c020a926acc6970e2935562b2830506d9354e21285d09a67083c69947878f0e1d2a6a8c6a10bbd352e91286aa9a8f1d1c1754315862e0c542ff4d438cf618a427a866e9a7f09bc69dc71f0e2934de107818f1a6749140fb47038de21c0a3f6c7a30a111f96046802f0fc91ac604686b08fd314d401146b18d6201b23f3c47d07010a3692b81cc850b0a142f8828c8fcb) (q (ReplayFast.packedGroup 6 0x37c3e347c5812e1f121e3c401078d4d162699344a45f024c9174da3858e46426ccc06300ce368c03286cd1b314eb63238119003e0f540b08086a74319f49d052ff8cf24bfa6c2c0411b094eae1e883cf08720c4c23153a990c24e9e03180651c314e9623b8dfc8d3f1a7c88353a38c424bd29d0c2db0ec537be2fd85828d2b37bc34a539f857e05dc7c8539d89f603729cdc67b0ce54e6630c860f0c2a343a9cbc38f21c14e565058bf7018a25829c9c18d043a07329c8c4c1271f10e425c538d8bfe0c549c5c53b0045476630591d90cc10f1e18383d9078d4e2626682bb23654e1e0ca81dc8843084c04d8420a6b3006c1bd46f18b124d62359c6b30de206b29c2c5212707181430084a2a703133c231537f8bce1784241537d8862113a8dad1b50cc143a61c590e8a6e312842689370a1c343841ca839721e14dee1cb8e5c8a3f146428f53798c620a3a9bbc5f908c5107e20f877300294dd625184a126e7133c9b8c43708c5147e28f865aa6df08449b74f05871a3c129b7c2171dc5445e88b84d308c54db63428524a1c3437c1cc90e0a6d706340e653698efe1c7412953679d3a3e9c1c78fa8a6cb17f42f88482a6c705dc28852cba5964712918c21724611fae3f5928aa6c300bc3ee535f8c22490c8bd535da4ca15a2938d271246d4d6e3ec91b922f54d6631b86970fad3c161c48f04a6af14cc2ab51138c0e444a9aac7ed0cc116168dc82528b0316142f68580a6a73fbc07c9048a6a3455431e500f871642fa7a5cf4b201e04847aa4f4b824604747a5534f8d3e45329a6c6790cb5383633c8e0ca69717742eb846aa69310dc2679206a68f182c33051578d0e455a9a2c07b07fd4d0e16191bea68346e41264e97a59618f2748ce911d323a3c08f8e969d233a4474981211d613a46091811d1d214cfe07a850aa67b4ce4779533b8e3248da6f7c013000a37ba8f8c0e123e14ce61c7839521794b66312829925b14cde31192f4a66b030c22a4d89845e3622999c2bd051d3aa607a8ea89f873f0c07c80fb1ef93f0e7c780f71f854cc60ea91ef01d13ab675680f51d414cbe31091a68fdb1fb43f9532d85d24cae3a387f491df0aec4775329a372093a993c26720ad3dfe07c80fb1efd4c968af87a0a2270ae48895323898e196a990c5330b05348e30f8d22a63f18643c391aca2c710bc98e916322b54c7606191b08d2b1a540e7531ba3120baa01cc03900bd4c6618983cc8ec718ac33843c9879216f43cc87628b6b08842da5317814603a298ac04f25114c4e2209311864217fa348c04708be0d722d0c5a10d214afe95f85bca61f05f4986ce250c794c2e3bc8742a6130c841e7530783064be2982c1050555150e38a871d0d2e1f8c2a18636a6074c0c05e80c312fd4c0e48480bf1459459e11b810722cd4c062579173a2e604a297fc5c30c4e19ba97ec60d0c6d4bee21b86310bfd44ee344913aa55b17542eb92aca5f31334292528d8c560b6c94652f7887e12dc70a8482a5eb0a8c96c52f38a661552978c2430196097a977c4db09594bb615d807b04110cee19d834b00454bae16382eaa5d33b64841838b21094b9e31092d8a5cb06dc1304db99b72016a971c7750f0211b2970c0bf23614b7e15e87278c4e1c9a96ec0b708a14b6e310864286130c248f852d98d06190a968c74b0efa113a967c4d307f54b360df85569f0b3e3c7c2811f1e594b2e3ec91b9246d4b2606192c7a4e2093a962c1bb040d4b0e11780bd049d49ce939824ea0e33f741339070a57f1e6494452bda4e648da95dc2cd221d4ae63ec91b924f54ade2188450a56b18748bb52af8862030c956c451254f093c950c71d0efd4a3633e8672a4eb18449464f51a4ea3e440908f50a53f1cac3905169a2d21fc2947c611046e4a32943d28704e14a36138863b250f1a843f151eb8c0e47aa942c43f097949e63da87f0a4ef0acc1805275823a047c797526f8d320daa933c6290ce549962e985d908d5497e0d181a50bfd496e87d84d724b31e2c929c79f0a15494615d807ca4970f3c1ea9245898a037291dc06708161d7a919c21d245548be04680971d2548a63098662a44b3ea41ca8fa4a2030bac3a0874323721f6c880521f807a017a3f5c7eb0fad36560248d94a43b3894882521b8a5214bc576518da31a12ba13ac403071e37b41b7426d84da175c13a521989520f1a90ac7bf0e11484e02280daa42315e40ee520d8d02196a35ad2030d6a01ba8e4d2af00d91a9e34686a6a2571d0417551298a721a4e31785fe8447083c1118693254d39ae208856106d9097611f82b904b93966242848b06ad387e8af874291e30b348e448ef89a601ec0aa48dba2121982459c42f1165233626e927d0a1623063d187f2916749f422888958ef21fc243cc6830cb520d6264865a9023182c94940dd887e12e206cc0dd002e03623b3c8790ece22ca3b4c3450aa91d9e41a88110ece23bc03180610ed2236c24688c1017e10bc095917508a11da641a881100c601843b480bf02551da641a881102e61bb43d386e90ef21b4c41a88110ece23bc3b488f10a16144426e88c1091e225405f8455072a040a43cc83510221d9c477876911e2018c03084930912236c46084dd02e61e2409488638dce1e7a424c325089d20d670f88cd0ece23bc3b488f100c6019c4318879056a1a0c72c88db09b6) (ReplayFast.packedGroup 6 0x461c9be54fd8c2a1374a7e557d85464482abdc4d52af30af4a2355778086054aabac43309ae456aab9c4c711d955c619d8554aadf077c2c1556d8c26301aa61c0c3298555ae26988ecaad30cac8a655678fbe1eac2b553df8eea18349ef55658b5a19baab1c0c3256d55860ec8582aabf12bcaaec4d50ce5556e31783770b05556626a92fea2ab455431d5557803200841ab5555807e07aa349c6030a661a4a0e0c1c10ab54f56308860d158101de269807727a9554e269801b00ee0d44aa45551845e1844137554f99aa10c4649554d8c1618443068af6a3c34aac26b91e0a8674a2ca19554b8b4e2be2aa4c3d507f9551e18983ceaa8b182c963554389ae478487d55418c5e076c299857ea35310b42ee91a8a65b4cb4331553f89c64d1aa9ec37b0b05476626e91d8aa770d1c97951a9a352118aa9cc105096554de306861115e554d605e8252aa6713743c45531a3721e0aa97c78d0f0a456aa96c7850f1952d633b94b4aa57182c3088afaa37746ec12955298b522ad2a93c173024d54962d685caa8af136ca2b552382e24192a90c2c724f9501e05e8171280d547e317853b0bfd547627184db196d546e20c8508aa33138c6595517a52218eaa8ac5370366155aa00c63b034e5002a89c60b0c1a31baa88c52f29a5543e2eb9408a71b4e3452d550d8b4e2aca9c6c62f2719542e2d38c46aa13130c21c9507809201142315505854607a234ec69d0c71540e8aa928a9b130b1c6c45501885e32baa7fc0c328bd53f633094b30a1153ee2d48c54a9f30cbc22754f78b4e288aa7ac04906b553ce2d28c68a9e316bc3098660a9df08bc3e691b6a9db169c50c54eb8b4e314aa74c4252689539e061940ea9cb109c1e854e382ee501aa70c5a914b9537e68394dd8b5231caa6dc5ad0b9953669538454a9af137433054d386ce1634a6954d586ce534e31d87df0f5615a2a68c61b1ab1533e117861b0d2d533652f858b14c9466e2ad855706a2466aa15d42b1949532e317828aa81710bca05917aa99314cc97b546fa8de4412a63c67f296d5316034812ca9874a9c98e54c1884e1492a5fc77f0dae040aa5ec0e529771dfc36b80fca97310942e454b78c4a0a6c321496b92d6169c4c154b58c3e19baa59c415296316b42e75311845e093218fc31f262152be33f85c8a95b069c9ab548b845e522aa54c5a7295152ae2099216a953169461c54a78b124bf2a52c0c5281f4ab4a075407858e501aa51d4a119de16a462f54a18b4e169462d549fa8fe3412a4ec5a70b4a319aa4dc20529330824a4bc1b900f952562d289cea927169c2d28b96a9230c8429e548f8b4e2852a46c0c5255a517aa45c1a7049952260f894879bae0832a42c1a5079d3a367468510a90728742d38a5ca34b469422954818b522e6a8cec4dd233951fe2d48c70a8fb169c5cb457d8c5a15f2a3bd47714ba16a4510547b86320f3aa3cc5a50b4e25c2a3bc5a70b4a28726a3cd470fe951d60dd8204a8e710c42178ca8a8e31694678546f845e4a02a36ce5f1c6e4e9aa35c0c5226d51a632286290bfd519e91b824f045e29f2a32c05f03d5518e159820ca8c3041c4b0545fa80218eaa2ec0c9004546ee8dd863ca8b705cc4a7545982e6496a8a9c50b22a618daa2bc4dd195149660bb9258a8ab05c4a215453a28e136c92c53fba7f6283aa28c4cf069e3a12a27c60b1c0d51361598878a897029c06a5449857e4872a23c677278151160bb9443858e4872a1fc4cf068650faa20c20103cd50fe06a8462a87b041c89f51e18f164782a1dc1051c3150e600f801b01b550de03d82bb1cf739ec31e54358b4a297aa14d429194550ce97e8a66a86308bc128542f8c1650b2906c60124194ace959863aa85b030c949542b8b4a3272a14c5a51935509e2d28cdea84b169466e5199849e466438d54238c2e0b1c3315421816e2042a0fc6110c71507605b810502a539ee26987d90fc21ddc3d18e7aa837109c34285cea83319f43375417a2fa36428b5c2c3251645ac6c85171a2e23812a0ad23723764a2a0d2c321062615520cbc1a5032e155aa09c1fd00420f526acc22f1ab245eaa08d17f0cc5503e31d940d8fb24ee68dc87772771502e9508450a8134a0431e54078e3245eaa02d31307a9500e2d28a60a80316143ec53ff888617fa9fec43127fa3812977c43125de4ff68b7844ea7f7169450553f9888603bc90253f799f2136c67353f58b4a2a4a9f9c5a517494fc62d28bc2a7df45b43ce53ed817e4a4a9f5c5e10cb54fa62d28a50a39710bc8e548798c0221e29f3c51127cb454c31e53e39c3245f493d53e18a5e16bc2d153df8a5e1a5a9eec2c316dd4f6e197914ca7b3351c3bf51cb8c1e472a9ebce070e854d6e9ad9104a7ab0d441ff4e0b8c16382a927c2c3249d4f4e0dd855aa7a306ec2ab53cf837608329e6cfa91f1e141c7d553cb818a4da69b48454a79305dc09353c78b4a2ea29e2c5a518114f0e0bb851110c7218c09353c18c3e19ca9dfc405242d4ef664685a519214eee52885a514a94ee68d28450a76f084c0fa53b58c1618444ea53b394be169453453b18b4a27da1e4c40d079123c630b88f09ae706f46b9523380a248ca13ac09504e937de10c8df6a72f10549cb53af805e01c2782c3911e094bee30292fa9b17023c6c544b5886612d26f0c6851bc11f2e10c87ca8f8f))) (q (ReplayFast.packedGroup 6 0x4fb47cb892513a6181c8d74513885e19ec322851308a24c7405f89d3124a181c15884cd0cb5144e1ee869f15f10f7633d83dd152e144c16e93c08a270f7454b8d43092e2a9c2498ac3091a2b3c21796910f06144a7cbd31d04624a9a289c4d5235a4e8c57943dd8cf6350c28d968d091a2b3c2498ac3085e125c5538d430a36130426684cb0a265a3c56d8925156a0f443bf80bf02e20cac3768127025a0f742548f9720b6011c8a580d687bb41a41ee9066ac4314e41bd54b58992133456189251cdf05c4b3c4d43ad2e350c6d082bd09ea4bfc16e8a97091a2be473785a902e22bb4492860327230aecb104d4387ae105428d867b159e10a45538d430b8613e4579838106ce18649c8861f0c86124c561842f065655a43bd87750eba1e041ce846f01f203dc82c8f950542452cb0a5391959e2a9c28d8af92d3643cc832849f2722057c80280f901ea588c9208fb6a72343cc811939115b60f4425490ec9a87350c56794b515f2183c28c849f0c0a5a1aa5ac51529695a7e219969d820e12bab4dc58d15e656d6ada8726ad331554a8a833aad2f109c55a5695818a48dab49c2b70cb55a4628d867b0eee1e2cb47852509aa13c456d937d095a0c9419583b907f22ad2b47c4cb089e0cac55a568d89f21492b45d1c32a6f458491b451b8a2e146c0ad939a9cdf54dc7375689817e114228dc61f15f2146c2f086092d0f19ec3228a810cb60adc15d89d32cfe2492b42ce250c715a0e33d96818c8a196ab3fc2312cfb02f4963567b8cf6191441a5679886202fc2289175238559de27885249c3f387cb1956758b8a1722966c533259959ce26d9190ace3010c023814aacdf0aec03d93ceacdb172497985c4acd703bc14556698512077c147435186a20702b33c6dd0d964c5a0cbc2bb032e51d2b32c62f03b654f2b31c53506821552b30c2b5030e4482b2fc55b0aae14d41ab565d81f603d4753565b8b8a47fa0f6c05f03d915de2bb85feacb318b424f52a5a54a054ab2bc2a503e159563178582a42705540a880a72425594e2159624ac2b011c06d551daa3a585466a5637ac6e2f7a9ccc5370aad331e9cc8cc6aca307f410554118586504493d4fc389de0372754cfc31d863aa474e564f87a2021ab26c3410876118a9ffc62d27fd592e3298154ac93194c2e5564785860aaab22c2bf13a9045608a95eaac8701242aa4d8b8062362ab20c313004558fe01081612c7b1aa404347198e320932b1dc72b0f9a129c15556398222053c0ac80b4a3db185c8f6563796fa0afc57e563589b62c1ab19c2c305d558c613382f6ab930f3c25e5501ab9254046444d3ba62234ec8f6562f88561742943c60b250e468ab16cc2f0b4e2fbab0cc62f2c4e17fab00d6012c3158ae1618a70818f155c2fd85350a6e097c0638022ac5309041218022ac4f09141238022ac4b17142e656239d5e11a478856218d0a46ccb0fd1d50b954436305910c8b43087c2d0561d8cc2199c3098b7505862f5a8dac60b2369586e0be9616ac332c441668a98ac2f1064288561589ba32ba934d269050d584e0ad8161029d5846978825f0482008a66bcc63077e335a0cbc19703f9583e19d86310886091c2ff560d8cc6583433051b3899a46ca9bcc1690a06059c9bc560da8460b0c53d84db14f1582e03d92ceac1317f4143560785860b1c53b560585860aa2b01cb03059a2a2ab00c2c705862a0aaffc0f1240957f65df84db17914836266920cabf702a405585feabf3030c8ce55f782ba053aafac4d307f957ce26384b6abe308c41178a7aabdf4ae494555edaad623b426383ccabd7111c25c4cc78c1a331aaf4c9c1059a275aaf3c445079d5796316857eaa5b187421983bf09c64564a9684acabc72e040728a86abc32a5c0728bb4abbf0c441bf55dd83de487c0f453338c2a4cca8acc4e322b1576eaa68636abb30a7489055d78d1247aa2a1c52b0a85096e0d8825aabab0b1c174515988664562ae5c3312b95574e27a92feaafb061cabe55d18c2a4a0c33055cfa656198aae6c2c71a8f351ca1147618ec21dbaae5c32f17dd5726218843318fd571e2d48a18ab8b163c4f655c38c5a17fc9c5c5392715062e1a1818a8a8718442a155618a765582999c781221210cc271846d0cca037c99955c1867a118aadfc61501ca368c941d28308d956f604c86baab7710948c5544f8d0e0be20ded27d289e1fc20d8c1b1037a008aadcc62f03b614e4adbc3750b054a7694e841aa97319e4a5c55b582d24bfa3a4c7490d5d56ce04d92388a8708bc34b92d10a861f5c126854f0c6d56c62d28ae4a9df1844a7754b98b8652e2ad7d2a108a507160e28714ab5b1874117874aaa63093ca98846c8f2f1af43cb84e8a31b185421984e3231a1992ad5cad5058e335aad4c22f0186093aad3c22f0c3a1ed2ad2c105029d568e2ea84aeab43368c8bf9310ab3f185430b89c8ab3b0cbc9be559b9c3e0baaaccd18f1c3f387c1275597a3721b42acac31f07a9564e0108448802b1e6c00a55918542348aac7c4d70a1554be21984d72a5e4aaa953c0c3254d56360a781512b17010406d558981864da2ac3c22f255d561606194d8a5c710bc971427588d209d2886d10d0c7502be05780f2ab0754b487d54fd8f3e1fbca7e557faafe31c20e2d16d095d033606681c504bd56063218623093555fe1958419230f) (q (ReplayFast.packedGroup 6 0x2c2abcbc2c7058629f2bb5d703058e5daabcac47b08e617fabc9d38703e158deb009636af234414578578f95220b34584578d9756255406289fcaf17006403e82069c97131c72557878cf25c726b3c5790b8a19e4bc385791ace0e029a9d3531de13ee6bc58fb907c23cdabc5c3e707b23cd2bc3c5792f0e5e2633c85c4af0f15e4b8e85c4af0b025c69b4e6b860a39aa1aec0430c061814189835cada70f64b695783843e1d52bc0c16101695dfe10c86baaefb0c4c1ad451d8a3a10aabbdc9810186242abbcc0c3017e2442993cfcd264e40da904d2090b9544c62189131095929ee16182c714f55dde30995ceac570b1cb155775958e2d1c15f8bac976f2d5456982bf176d5dce5049237163955b630a956caee3461495b576f82fa387a44ac89526f95db601f805eaed70b0c53f4f09871e0e1c784576982ee470abb3c1db03dd5a262189688aecb18d425157638d0e47aa7a4cf491b455d8601387512e01438607b8fa29c3f08c470f4f4f87224382184c40906113d2e7a58f4eaebf19fc2e5575d83d64d5c0ee4def8be237babadcf250a9e3cc2bacc45f06b50be615982f8aeaf1f04b3b57558ca6354aba9c021003e092216ac1db03d600e410382d503f94dde267834d26ee47a26ffc4451bfd5d463238b5aae9f01f4105574d856e06dc10255cf8586573cb1940bb846a02ec127574b85865a5cb194dd9871e3762ba4c6010c0a127aba3c64f0ba14d063d493410bb6154a921c61124864c425f0c5a917c10d761f8835cae8b16944b257438c225a12ba0c0c5134d5cfe2d48beeae7b2614061890eae7716a463657398b52288ab9bc2c722d15cd62d48be2ae67180430380c314c95cc6317828eae5f120c243837cae5b0a74a27572ba1fe07cc1024dc98c0a0aec6e44d8f8462363ab94c4771a315c9eafd8022ae4b02dc74b57238cfa0acc16d82f8ae43194c3394dff9bfe5c7e0b184b69afb00646be571d8c521404339571b854a07a2b8cc35d09220d62b8ac04d2e295c5e119824ea0ff086c10b820f20fd5c5602780531d555c4e10786bc8fcb0b9410987e4a5f3181432392f8ae23136c9a352838c2a4a0c332570f885e185493e84dd25055c3632c8208ae1358f41898086a2cb45342179164adfb0b3411b82a89e8f5c24b7e8f468157029c05584b8ae1713442314da78526369a6ddc4271b755c260918f46ac1317bcb0457078422159400757058c5a5584b668022ae072f6458682cd15295c06044805aab47136c884916d2b461982b7fc67d26570b74339500d8e461e147a9c2710bba11ba7a4d32b25d504867a48121023a3d4a7a4cf49024640327a7cf4f1e653e267c3811f1f253d3e7ca811f1f113d1e7a7811d1e8d5bf6090900a8d6700bc3598512adf7007406a56f9abf60352b7bc0a302155bd615a8150acbb0fb4aa34f8181f23e0234ac5650d290e8e1d192d69ef708dc1554e9b9ef6597474d56f380ca018c7a24223831e088ab78c021003e092418a474f8e9e1ae2b77c9a302fa2542b76c96912be136c4ae56eb82b2053ab74c03b01b5380e079801700bd004e18c8382801f380c1b6800f00261f52a55c20f295525260be817312915b9eb738bcb02e6255ab73c17d02e226a2b72c413080e1422b71c04f00a209cab70c03903cd5b7e26084f109715b7605280f2adb7030c99456d9a2c2470ab6bc4c327395b560498d4b00b55b4e200841cada302fc22a56cf8c4a0a548d356cd8a720de42c156cb81a20972b64c60d0b5e198293cd2790cc955ce3239572ad8f1ddc3cf96a6a97f52fc22a479589d2042c8fd8794ad8b2d841668ae0ad8716b488656c1899e0ffab5fc4e70d79596eb2d894cad7b268c9ab89a0acb7596c4d085a51349596e32e81bb0aae14ccb2d56bb85661a1c17e557989aa55e4175534fa69e468a69dc6171a7545a630b91692321527ea4e949e828705140a14265809a0992389c09b044a10743b98712ad7302840854f7b81f603e47bd5041a08240fc2348fc0ad2f5a5c3a0538f89864e3aaaed55d0a155ade33e96b5856a18146e456b3857a5572b58c4d50a154a469489106ad5f19e433956ad8c1e49c2381c59b0a921c0ab55c61522d249f2b4dd69b051d5aa68b08126ad4f360428856a5857e59da982c23726095a8e04d82ecad43072c2b5569b857a471ab4bc72b2ced5a4631a849cad1f10548a8568d820e4aaab43c0c522f55a06117967cacef08c41555623885e11aaafac10524d5576694891c4a96b031422a53cf81ea0baa9e0c0f701ea3b429d7c2310d2d4be6261865a8d4f1a9c02d52a78cf21d8a8f8c237057e09ba834c07d0419419eb2a85fb051d416e92f81fc9f870acc9e74e0d80f657d26a1c2b12bb1062e267818a819b0ae4066468b8c8a383228dc67f1aa5144e04693ae89db13047e14115898e04521eec04f23e10ef6027868a80d7109c1e740158a36350c34f8adb07ba2be433d8a81002a2b0c26484850a4a2b3c26a8491154e01ac3c68433095e041c49282bb0c0a5a02035c60f0fb65a6c31b40159502146c6a1869f15b619ec32e8505109a212c2188513159e368427a82bd0a4a4be4265892509162ad405f8107154e114419587750efe4ff48b687c10dda0eec1de84af055604ac276823d047601ac00a469f8cf61304b3b451387ba2be43078a810cf619142898a97296a) (ReplayFast.packedGroup 6 0x3cdc042800308363a3c03f8f330eaa3c7c1d6847d2f4d1d562e08f27001e3cdc04286ff043a37c237fc00f1e6e021403f8f330b823c9c033806301023cd4790831902be058478f8f2f266211941d6837a88370db4791841b00c63c840af91e68837003c79b80850006170479387d30ea90db60078f37010a000c2e08f2706da055c0ad8e8f1e423cbc031821d0ea9021604a80990f7d000e2ae807f1e66000c74783ad01090dbe03f8f3306321704793821d1e5e05840b4924a844f003c79b85c11e4e01447dc841b0eda1d643af408580fe3ccc1be801b00bd000e2ae807f1e66089c001837d1c2a0c4479a8f3100ce0212113c5c10fa63c9a001c55d00fe3ccc2e08f27074a3cec7988003005a3cf4132806700c63cd4790801302c25e7a042c02d04c901fe0078f37010a3c7c0ac8f230132057c79080630b823c9c02881651e5e08740b38f3900fe3a3c1c7822680ff17047938051001e3cdc0428f1f02b23c8c04c840302be3c8403181651e5e08749159257244e0dbc03f805f04c600fc7018f3108ca1bbe1c38d9a86df003c79b80851e3e057c79080630b823c9c02881591e4602640b28f2f043a059c79c8385044d02160078f37080617047938051010a3c8c04c836f08d23ce40b481631e5e3c8410e826700c648ac913925701f23a3c03f838507663cec6aa8f3080ff1704793921f00fd0dbe0078f37010a3c8c04c84030b823c9c02886ef1e5e058479080630dfe1f0c91592272f060dba3e1c5c11e4e1d661088f2a8dff1704b978f268ddf003c79b80851e46100c04c85c11e4e0874b979330810b003c79b84030b823c9c1b6815702ba056c7478f211e723cbc04a84690f85003e795800f1d1e0ed40078e8f0eb23c8c04b85c11e4e084479d80511b723c94377818d0d82017cbad855b0036224c37f870f0e16495c3af81cf010a15748918f328dff3c8c04b85c11e4e08443e282291e5e05c40b0814b12c11bbe0078e8f0d823cecbad85c11e4e3c940c6800f1d1e084479d8f31006e0e24799805f0036448c2ae81cf0dee1bbc0d6407fa7263c92007cf3b001e024c795400f80fe170479386ff1e6615941c8800f0fa70874bd446ff8b823c9c03f8d4f1a9a1bfc79a806707525e8c797923324ae1f4c78f847d06f6007c13f8f2c8fa7087413387d3039a15740088d6307011bfe1d486fe8007087c00146ff863217047938d4f1a9a385468c91390aba1bfc798802d072e016c35291fd24623ca48a1843f20b51bfe1f6947a80ff1d5c79c840f08163ccc79a831900fe0e141cb8f3107da01ac215407f80fe1d5c79c840f1e661bfc352840b1e6a0c6402d8025005a0ea47988d1907da39642154085810a17047938565081e074c79c816702d23c7c1338f2e8dff47f404285c11e4e1bfc2ae9231039e488479446ff8dfe3ce43abc16702ba4daa37fc40b224e3cd22e0c7571e461d640ab815d02b63a3c7908f391e5e17040318f3d1e5a077c79d8f2b1e4a024c109802b0dfe3cdc3f38265081e102c7998f350af2449e1d48e148fcf0e5c1c88f311e6615e489346ff87321bfa3abc75701f217040488f1f1e7a3cb40b2815f02ce077c7978f211e723cec7928f2b0426018c01592d52f563cdc3f38f330722103c13247e78af20ea43f357ab809a0e642028420a5ab03e478f8f2d03be3c940158f2b02ca3cbc1098f3b02ce3ce404885050a0e3cdc3e2804d0e1e1c2c92a923b1bc6016c79a8f31070a37e61f6842a8f7f3c8c3ac8e8e8dff101413245c1af5e3cec96a8f27043e158c6fc8f1f01f23c8c0ae815b1e723cbc32f826703a61bfc3df85c09bf3087c0ac8f23012237e400152d5809a0154bd697ab2f463c7c797815f02b23c84791806301221d7c38592d4af5f10442098407081a3ccc79c8f371e6a0ea4b944df9870a0e441cb8f331bf23cc2bd6d7ad02b63c8c07c87578eae3a3abd6c7571d1e5eb40318f2102ae03e479157ad9d1e3cbc11080f91e5a3c8c0ef815d1e563cec7928f39012600ac209865f262a09943cc8391072e0e642e08f331e623cdc2ae9126a5ab4b5479557ab9d1e0884bd4cf2f2f47056c0b2936b9e46479e07c8f1e9aeb0254132475986da1d5e0f18f2c86db3c9c1b6936b1e650db61b681591e3d0db67938f3b0aca34547988389060a057479c840f06da1d648f38757033635d4133815b1e5d35d60e880111ae94dae0ad8f2f02b208740ab8f1f1e42099cbd486cf23ce4dacbd157a9a62e11941d697a7a6b2017a998c04f04ce4cc4915920b24ae00440ea53318016003499857a583aa47bc98b45a1881a1682113c405044d5e8e6dc8f24af2b084c3af5783871a3ceab97c5651e75485604a805aa42315940e74f85843607dc90a85bc8007158c00197829b7307947964003800600346dc4d67a3ca59da0d0c5791ace06847c283828343484424781a0a423359c2bc837d1f0b00847c281dc834315e46b381a11f0b0b7c2e243738b5228920d0c3731ace05a40b285791f0a18a40d0830b886e5cba0d0d2110342067c18597a30c0e5e52bd1c3731f0a19e42bc97a322461742bd1d211003a006406d8d671f0a0b740b2815b054a3aa27c2c3a91ace5e842e84f479e8e3e12bd0c68705c15e7ebc385c4af3b4f745e8579b974a0b0c59f5703ae062ddc15f8af6af332bc45e982bf16e15e5ebcb8a93059a))))) (q (q (q (ReplayFast.packedGroup 6 0x448e22f9122a4bb019492e54598a4210aaa13c0472eb14fbeba98dc4a647191c991539381ca09ca9b5c0e508c109461188250a6bb40ac7ea80f91db138de0838171057e470c71b8f7aa663138cb4e52d585f619ca8c4d18904dd393615e8e4ca50f08dc3e6474f88061072199c03106661d3c0375285809e01340805247a2d21fbc3fa91b90e8e48dc07a9632a4434ae48d1441180a6104290cca3f13f6279c90ac2c324f9479e05e80c3128d473e93d8253236f02f40618930a35736e429e915d0032035220bc41709be540a8bfc2dd2f0d456e1a2855aa273162430692468e7b18643c0873d26b90bee33e815d05f5449eb8f8118a247011ca1c835aa22337141bd4fb98032007406b4fb1803a0084aab919b06b53eae5058f9b94020cc45014f3daef602fc05e8a2e9e772c740be8afe9e730afc1668b8e8447025c17282a704453cde20592189e6b0544020814e8613019c1844cd78aaa14d4aa44c638b52169c6834c5985664be2627c1732c2d2396b8f928487a7010403e41c387a6133c0e188e50b4e31d42448c4e91cb070c472845d099e130c26484650a06335c62c8c7518c610cc26b81731e6a2ae48ad87850f42563a79acc6302e6196414a8a25017a3e6c0c482991f55335e2d383d288c302f407e959722f50a5614a91aa87a7070c47284cf0986132467d8c7319d2344424a84891862332c20c817309ae143c3cf878b2556041c5bd41c391ca130c22e84cf09920f4c67d8c7319d205cc230879f0dce2dec8e185a9017a341c0e18a6a88c3585cac78c31090e332a1e9c8e50986116c22e84cf09920f4c66b85a718b205cc79b860f189e121c5f884611e6a18f279bc63b0992130c2678cd70b4e11740b98c591e6b1f643f086e70f461e2425494f3099e049c05e81c3144911862c7846118d10f4e26484c3099e23941e985a718b2318c5f8848728b2313a1e9c4c308b6117426784c90c96169c62c8c630b4a31a40e192f308c22894a8986370fb21f843c586d50f4643ec62781732cfa5a0405e8511045a2ae408192fb072a0f4c7d844618b1a15542998c6e8387070c23048e5899e25e42d389ba88c3196423088e504bd06d6223844503692a36b038a8c9e67580457e4f318a164fbc2564f2faa3a33f2735c4f31c951a662f085eb2275104673584110d311ad6018808b023e1ad40854f2d8fd215621e9c32107a53cae26788ec9e531a148884f278d0a20d262ac5a90b4a3152792c1b904193c8e15f81712e850cee21b843b2cc90706b4c95150fd20cec0e04ce5a62245fca114cd1869e4e0256fc65107fd2b6656f8ad90c1a334467287269c9b07cc1544ce58c222b6456a82df15bd32c60b8930c95b32b7c56c86090cf613e43374adf95b2182c3068ce50c222b7c3078cb11c9a3c861bb8e5983b61602726c60b1c9a293c72c8cdf0c1a33943088adf182e163ca878f1f834e0b52747c63d01fa39c636a87e09cb3182c3088adf0c1a55046724ad98c1a182c56c8ce519d215ec30594269c9b18443058adf0526182c3068ce50c222b7c304823f03b649a270ac2b7036e369a6f8c207041a1964a0983fa99570c4c1ea4ad98c1e183430885c315b2334465582df1b4136e600f801b01a9358e05f80c3120d35566a6897b017a28a26a6c0bf01862412211c423225d31167f98fa901ee3bd23e1c5ef0bfa0a223abc0c523821152230c34106a61184b0846ff8c8e13141e2c6072d25039e07387570dfe18b43108609078a2d2c11b82cd09421f0c05b80d124e228e23e1c6090bde5c2c1d291a3221a1f5c2d6871f239e1602296c2b91ce10f161e28b65078a065c2d28b60878b1d5c55886fe81cf1d5c37f85ef0a5a131c0738b3d23461f6439587e681cf14b42f786ff078a18bc3ab80e7188a17b43e14c45898e2d84b6291a3238e1f6426a872b2bea12e2296c3c501ce1bfc317857b199e138cb6291c6878b18b4073857b1965039e30491b70eae1bfc08d862d0c121cac6a68d4f046e0b34622842f23464a1c8e3910d0f9a1f5c07384e30a5614b438f826f043e5bf493581f7078a042a622c7570dfe353c3168d4d0e5631143ab86ff059a08dc08d9287238e443407084130f2a49aa622c77726fa0c941978331180653a46224d4f8b4a2d926a6cc79167a2ac6166823701ca4a1a3f3d26b059a04148f191c68fa70b1ca6d910c8f871554192934e8f7f0ebcb85475f8b522ac23acc42506864d123abc62f032e56c457046ff8c4e1d5c52c82b90dfe18b465c86090be218ec3ec87771c9a02dc06891b119291d5e313862f15d208bc30486ff0c761f648dc94ad04991d5611796db0fb2441a37fc62719e61bce2d28cfa8b83008c881833d2e1515ee0dd93568aef03647544227812e089a2b9c2b505f915c601d8da488371944b25436f809a48ac132800724ae001407281cc835b06340159215035a1bcc355436d87265b4a113c215245502161ea83cf098a12e203fc5730af617fa007c5710aed000e03f8e8f00060e140078f3700be00fc79883931e7501fe001800f1e6e0e6479d4003801e3cdc00184051e7201fc3ab8e8e80ff003c79b800308023cd42028f3900fe3ccc1d697288007106c747807f1e660eb40078f3706da3c8c3aa8f2f02d23ce4283808500061bfc2e08f27243e017c792801b007e06341bd8f310faa0dbc1134755801e) (q (ReplayFast.packedGroup 6 0x134c34585550bf217ec7e48cd70fd204ec07680b4a283188c27d944702ca4bda7e4c4d3028e04dc9ce8cd69f870e6c24d4e99869a598c2aa85f90a6e5c2ca28945c93a7482452e81c113f60e6c52a890d02ee5b1c4e986231f8628fa4e9c6431d3228fca6383512a2a274c0728fc90a36283a7e4ca3f073607040c489fb14aa24340bb83850936133c1a696632206118c979837f2282298c1b38fc89d330e6c0e0818913f629544868177091e12245078a3101b202fc7ce8455072e0c9474c81e50ab548260e089fb0736295448681772412123c50796c7091228c490cc32f2da148260e089fb073629540bb8a3f2412486426a9447057a0bac3a292d58f465a9a90cd5b514c63f0c1cd8a55038227ec8cf879f0f421ddc3c287ad2432283c24a92e114614866294861906ce162c8d68569086616b452584ff0cdd482651f81c113f60e6c52a8a6b09ba467c3ce910924313f0e0e089fb0736295430f862514d6274c460c4dd2a4223048cf4e8d857a4ad2378c2970de11cf60728e8e8de319f496a41c19d1a47fc9048a5d0de21cf40e095bb002e01f47e1473dab6a298c8bf8a3f0c3216b45078367239a29a42c694d5238a17643eb87810e7a11bc26a928d01ca274a904c39b14aa4cc45349209147e55f453584dd2d3955f69988a692da64bfc53194a70fb214a494689d3241228fc307957d250e279ab69d6d302da4d3ab69c4d5073629549988a6924124a4451f52099d1a140474686292dfd3a361cd8a550de224340b9933114d229ac30586872412136c525839b14aa1bc448681730d0e31648c58a31082a02fc7465331a5ea187c3118a3f0736295453584dd266155f6343842f2af91bc6343839b14aa0ad4b6984d52e3e28fc26e84d714d6292c97f928d098e298c4e9868b14ba14a430d957325f229a451889e7085e08dc378571fada613541cd8a552cea29ac26d8a4b087e392a9d0c5c327415b4eb3a8a6b2d3a29a4998c39b14aa4cc496c861713a55a76535839b14aa182c998567583024d3aa70c0e529c159b615a868703020bf2abeca31086631645255565ab6a298a9a6c6452699538616682372d554f5e15d88eca6ab05dc7a45331a3fe462c2d6841526a94826285879d22124822985c17d234646d43f085ad0f46173420a850ea5a706ec2ad857b2a2a19fc247967525a6540a983c23725694afe2659682a27f10c495b84af11b702dcad24839868a4f4a41bc1712c650e6e46d883725fe298c9f68a21260e283c3428839146212142498a3f14d20e6c192832d14ba155430785270bda5594a69439b907228c42498a69106e121451f91070fbe1d7446d92ff14c64c1c507858d0d0a36041cd483991b620dc97f8a6327da28849838a0f107229a42468a3f085e55a430c83670eea1e0423780e51ccb531c4e94839a7da28849838a0f0656112c46d883725fe298c31a860d093e18ec3ec877726fa115452580bf09da044c486483794d6279c41b89fb10724f5c53489e7092624349eb8a6927da28849838a0f146202fc19584550eea45b4732848d147d3996486842f1cca13049988a4a9ccb44fc9eb8a690c0244ea41cd3d714d20ad4abe483794d64fb45109307141e20dc7328a69107224340b892be907339945348a6b14c6184c9f68a21260e283c2468a3f06ce124c518832b1072459241bca6b106e24340b894e127da28849838a0f257f12342498a3f146255a49859632906f157453582c327da28849838a0f106e29a42468493147e28c430a95690eea442433288398576138cab98a4a906f29ac1618a0f106e20e430591c7221a065c31d841314ba1f8c2c78747261a4a8c0bc8215257d53867328a68a7db1a146b253d79cca06149a7c2dd2d754c1e46d848b147e1244518849714d210a43429307121a3cb605f91ca836706cc7964f278c0a3c9a89fc90d0c8e44fc4f381071495399653588db0d0a4d3c5188e65084e53049838485030a2434a708a3e9ccb4d3c51884c90c0a29ac46d868527ae14942428a3f1cca597468a8e1d1496138c68993ed121a44eca70c9e72a4627ea9f6d4e1144139969a78a31090a28fc51093ed1cca53844864e658992181453588db0d0a279ca9189fb18b244ec52584e31cc9548e0b89107253258ca9f6d34f1462132453588db0d0a0c949f68a2127ae14942148485141e28fc1968a5d032e4bcc4868a630b8a0e042c6836723fe548c4fd53d78c164f5a9f6c4c90d0a109ca608dbb260e055c9c783d5087636e4ae0534f94d6182c46d934f27da2884a6093d782da06144fd89e727ae58ca9f6c3250d0a0cac1988a0f14ba10a4b36534f94d6182c9a78a3f2d3a060c0ab890d09da4fb4525569d94d6182c46d94c1144216a452e8197121a18ec3ec96998eee5b429a7d34f14d5530634284cb2981236e28a88daa9c3065ca7048db8d0a172446d8a6909aa16b427c91b514d55a4e1a692f291b7123426a8685147e145424984971462283cb4995b50b9229ac2d688db0eea4f6c8a68a5d064a4bca46dc61511b55a4e28a868509f259d2b32c5290b1615a2b25c2b3289d56c60628126ab2f14bc2d7856aaaaf2eb40628956aa2713f4725550f8c560b7c14354f3aa2a06eca79855aaa0707f410354f383fa081410382bb1a5553a624e8429093d52b60dd93570b8936166c283c4a2430acca27815b2241) (ReplayFast.packedGroup 6 0x62405f8f90a9ab25045a394a516f94f9617080d9031246dc9f282a5091e53545428b69164e5b9ca8dd17b1f3a532438d54d5a36e509c7c88f9d2c560b1c53d8a7529921c6c12785dd2d8e1142a64c6d50f46040c1cc8510a84f05f40b88936a7cb06241708f8f1f465b9c0be8a7a84d30b8424682a504d226fc53a8a831efb46dca07426984d227ac47d945513d109a606c822f236e3df47d18269058e4f945be5247857e08dc9238da291cb2a4c2d28a9687e308bc0bb80c5057e566a055c4890cb2194cae08659087e239405583f1087e4e0432983ed0ba102ae1f88487057619641e594c9284e121405b80ab056e0acc32686532a361694a6a95532b2e094c12781a7045a0b548d592faab2f169438d871d0f461f8c8d185d12dce39dc6795553aaa6278aa6ad4d51a11546e15d82b32a3602dca648487056e194cacb80770ba21054b68871b0e3a1e8c3f195b319f20e6c28856d184a648dc2a68551127a2c3c0b8905eab6718f48d1858f186102ae15b82b3054a02aaa8dc18902ae13b273ec4fb1cfa5b5a055c2b307e20aec24281890cb211e4243843f01563344511c05f1d5124be7d1904701ea3fb2055c3f10576196415b84fd0156035400c80792a12540a1f8c487091253241a5843f05760adc15986592a3612140c483f108c602dc51195b3125e5b9c5f88a250b1e417c2a891ba925f06248d187d9237224bc91b89ef1e12286a497c9db125e2c545808b2d04a605dc2c7855120bd56ce5cb8b2f18d23c2462d43f1a9921964ad983f106260d64a84803f2d9b081cb31c19d03d556ce21f88e49447288c4bb8b35173a3184ad98c74a9af087410c9072a99313f432c8479090e4f442f694c8869710fc32c83d729ae0d2cb3183cf11c95a761cd8bc702e22692984c94302fa257a927c1a7249d0d2ea6b834b27a5452e98484b686970d2c1eb843f057619648a59547224d5a6608e96328697535c1eb95150376156c1a592512a0558761928756abe70b0c8e355c189f639f49ce551f88f24bda292c1570a49535e2d382b700ee16a4a6b82b70576547c981848d0916169cae0940f193157064d78c9b16de5704613551fa9ae0aec15b95f30b4e16a4a8f55f3891e0f5c329962eab830cac3ab55b382ee387aacbcb6d179e01dc677976f1a0d11e623c815f01b955f6abe8c9caaa72984aa98a50aafb52944d85565af2e5e62a8fc9ad00ee3414a528c98a9af0aec15b82b30cb2535a8f1c10523c5535e2d485a707ae121424394d700ee546c4d88c292dce02f45b8923719e64c94b0b551b887e13ecb6b862914d2057ca3d8482a9af122424384850b525354305951b29ae135406e81052a3e278caa9cf0913ed547e2d491a30fb21f8439587a32a3e550c58f8c4f1271550e1619676aa3f16a45c38c4f129d546e5b089a12cfe2942a6ac9af29aa02f452f54d78b52471c8d187e10f46535ca8d82c3170d535e2d48b1f2a362d82a6acb6f17a233c4bce8a5f04625662a12c5f10bd25092a2ec5f1284b17dc2fe905aa7cb4b1c4f55127a24e12f299ec0b1023111ae21984e308d54cc6166927ca4230b348c852098b4a2b2a8d0d42519cd465e308860b15a545662d28c1ca28354746754c51999e0cb46285119999e16946694fc98c26565a784c17d1199070e26881c29ccb1854a6b4dff871a3c221e5c3cb1bfd31663438c588d33132c34c46ef88061bba714c4cf2b81387614b9722998f009cb804a6b8c5a5b32510c635144129a62618e1c94c704fc1e94a5d80c25bca52ac169010d031e15c80c694974d1cb0e4407880e56ca51fc60f29a528c630a91589443182c6634a0f848a547a18dc3110636118a4fdd79303dd1f2602291a08ec3084490843d988160f6428383c70ec21f221f8c04306260fc41ac49e7811a485a486d33d21850f7e06780c927150e6e0b9817d12a507069f2878880ef01dc534839b14aa07041ef890d09aa142c3d087db0c761834ab2490d873629540e0807714d219e41ef92ff14c6183431d92d50fc107060e089fb00ee29a453583df13ce2336b19929923450f7e0e089fb073605f452a40778cfe0e6c52a81c113f601dc51083df0832283c0be848f147e233451883e51cc90f7e4668a310736295403b8a21038227ec1ef890d02ee29742888a0f0f3e123c3bb92e1147d0f7e4668a310736295403b8a210c0207044fd8e29149610c41ef8a0f0656113c3bb8fc38f3e3a2a1efc077119a28c41cd8a55038227ec2478a3f02fa0f7c732d6c722990f7e1cd8a55144218041ef8e292a86292a714c4c70c8e446252ec32b073629540e089fb02ee14444e9d6990f3d23364668495141d23361cd8a55038227ec0be80771442585c3d3874705d6279c15f8e64834b0afc983407780ee28c41cd89d313ce29540e089fb05763724ab98645149629ac0be82c309b6465a03bc1a5141e01dc52e89d309a618041cd8a55065e0aec03d911b2ae619145258a6b26fa4bbc26d877707721e7c74083fa834b123c51f81c113f60e6c52a817d13ce07044fd839b14aa0694535868b858623320d2c60113a604ee322911a80ef354c4e989e70c020e6c52a81c113f605f474c96c71f86188c09d8a6b05860bac3a287a31c52144426a84db082a292c03b8647087e57cc08a81a5004606648cd413b9d3228c426995b52282292caa9937d064a))) (q (ReplayFast.packedGroup 6 0x2414487890311f623fc30588cd2be618ec0b684d50fb21ddc9be832b29822402167c4f504a2123415b8485091602ac232840d02e2198474189e9059e277a741c1712cf223345264661946623344ee440d82e202f470f8e83280e0b243308b4510b22cec305863b2a8a4acc3ec87d70fc2177411a86e70f16442436a812d01fa02341de920b268e103425646618592501c05e81711c3e503c9568869164a2d7495b87750efe442436b871d020603f405d8059077a482c330840d22613a0e05e8171251e3a1c1758b5d0e8235363bb92b689eb0944242848b091a02ac15b86531a9a3a0cb2280c5281e5a9431484f50ce60af4062940f015605c49ec8c1516ba1d5c91b832f0e2a1c6c66e87c10dd6364409681f300d24b129ecc171018a4f6495b56a596fa39bc6755645a51e0af46d080bd168e322cb00d23702e25b62947c171017a3a1c5a2968b19113a1e17587410e8646e43ed8e869d073a0c51a8a03146618a427a867302e20af4986858d25fe28ba741c0bf1d0627ac4ef862909ea19cc0b89689057a4f62741c505249a18a427a8673057a3a0c7378a4ca49b39bc5274e839d062b6431d81711c493a0e95b81070eea1df43e087e11d060aaa6a6c251090a122c24680ab05760adc3298d4d120a2444487890311f623fc31484f50ce64934949860d25fe242a926d24d057a1f8c3a382eb01ea0b7c94788f89a9b0adc24682bb04a2121405586531a9a261c49889850c5213d43398231057a5804b22863b0fc61d1c17580f524ea0b7c48d56458c1a21fab00d2710c1a4bfc4c04d4d8a0a58044ce893515b235349385601ac023df449f5601a382539cacd51c1a3824ada926d1c510ff4bfc79e4251890a123405582bb056e0acc128887f128e2554a7388fc90ff1214329960110fe52945d08bad160602f431484f50ce608c40839237057a4932b00c48513e627fc4f889d7086218a427a8673020e5a2415e877522da1f0425982ad285f167403b536189aa499a43fc485091a194c5df8bab2b362f7c58892b70c5213d433981070eea0af4bab425185660adc15d942f04a227cc4f889fd059f02fc4084251a85e58045df8bab2b362c4443f810708625a24b3c87750efe05bc8b687c10dda1c7425984af2cee397c128840b059e0f8c9b05601a85e182c05e92712beb503c581542f9296251c4aa942f11f9570691b81712d51566eb9e80bf017a28caacbc2c7058626fa9cfd64513d54bde05a938a9bcb379403852d3857e3dea923c2c3057e24a28cccb9506562e127e2c1772c653d467ce93c11f993cce2d28bfa815713f40554e0b865e1d5a6b2c5a518e52a662d28b32925f05dcae747f792f25294620434b9c16550a134ca51121205dc4fb407f8cae193403f828e815709a421f865901ba057c90284b728f602acbaa8653298e359425142698cb2194cae080ab05760adc159826906961fdc49782bf058624a4bba80c5281e3ccc2478aab0eae0c9419793d32ac924be15982b7057602ac170865908f22a640b68f51091a0a9406c892e9ea32a6415982bb2dce2a643fb834b05660adc15d80ab04d219640be82311ea2491c26a80dd020a5a94396915f0e46093c07a91ec9ea305c448f4a9985660adc15d80ab04d21fdc118834b087e196417587410e8a46e439587a3049e59dc08284ed097213542858a99018a26a4923891e953332549238abc8fef0d2c15982b7057602ac13482e10fee275447c82c3153227340bb88f92b2e271a54cc8f9138e123406c8a988fef0d2c15982b7057602ac13482bf0fee48748cc817112211fde1a582b3056e0aec055826905c21fdc51a891114da123406c977903124e7c52c47f786960acc15b82bb015609a415f82e101b21fdc246890f153228ca3fbc2b7057602ac06c834b056609a415f82e103121fdc515890702e2358c7c847f7856e0aec05580d906960acc13482bf05c2196423c91d30fee05dc7e282bf046e02fc07b8a332c663b14247874100721cac7a896468fef185c15f87f90fee05f4b1995cf0e8a40f43d184070a21474e15f817d1f210d2e15982b7057602ac13482e1069627fc4e088fd13e20b348e989fd091a03640c489f5017e05cc7c851d3856e0acc1a589c113fe0aec05582692333185c1668659238e18ec26a87d901ba1cacafa4a99854a02fc7d1434b85660adc15d80ab04d210fc32c959b05660adc15d80ab04d208c41a58a99122a2a2c24680c5152205cc8e984d52331474e24786230566196423c92f70af623921a5c2b3056e0aec055826906964b4c2468bdf2c02474a969c6590696037408282b7057602ac06c82b304d211e40c496d325a62eb44ab80c32dce5bcea9b95b0a5a70b3430b926b0e661fd433184ef8b5a5d7a1a5c2b7057602ac159834b04d213bc96956d385c20a945ef9601125d4b4e159865325a6123c6a98b9ca5a71354159865309461744969841527e214243ce910924225b465e985a517b94fc69f88bc6a3a70acc05582bb056e5e3454c82310cb2037408291d31ef556ce19293d2ab37566c48a94a51515566e308863b24e21f643eb95570e564424166926b23c64642134c65908f2194c1348b1314de185c58189d71256031411780d92cfa45ec588871b091e123457f8b09031205cca648f9c84d30b8413493e513d623ec4f089dd137e0b1c0bb959781b2) (q (ReplayFast.packedGroup 6 0x25bc5e095b5145d2f0615b86530b1228b4a7985d0975b028415b82bb04a201fc4a284a70c62166415980bf11fa05f44b9891112de56d4485858912122e4ea798d78928b358c51544a78142129c15b82bb11f201fc05f89c680ff094405582b7057602842cc84a7016e18d415986590c9a121c2c9807f139a270c4e589cf11f227040bb89730b1e2754314896e80ff193432c82b3056e0aec05582510c6a02dc25380a10b26121c21b8463128a0cf403f8b9327f501fe318933d02be058caff816100fe0df25c9c43719a21964231833d0c62195c32680770b4a27dc134955314a2589c4b792fb0b1a555c9c6496b8b5228024a2c2b3056e028412886350576196405b864d094e164ca3b480b8b4e28722c9c487086e118cb26934906a625140c48487139a270c4e282a511f227040bb84190856413a050c4a7016e0aec15986590c9a02842c9880b086e118c243964d06a6251405e8914928b10dcb1392fb0d261fa4aab816306fa57fa494d677055e0af44a28929096125162ce8ba89253135426d86731759202e15982bb0142479a2c9c0a105760acc2c980bd129d164e15982bb0142169405e8952814302f405044e585864a621b2d75512d50286050862904a20aec1b284870b32030c329897d02fa06444b791b924f6069c2a6897f22b625aa0c8c79f0e8205f44a2918e81431664118825101560aec0508929101626a4161860b119a57cc8d1910d09ca48843ec87e30e5658ec3a382a90322164c951820f133f025c92e4929857602ac128859901420d94253865312e624a44cf863b0c1a26dc51189b11aa616a44bc4a238cae1934a8a92f30a66583a4cfc2bb0b3202ac12880a112e6194c3f087a32d4e0aec12882b32dcd02861188807101226544cf82c3119a57cc8d184df069605fc3ec87e30142042c395874724060aa4b8992a292e7136caf9496f8c7a1f843d18653261a2516b59850a883f1e8caae43a18b1e16344d0857b13450e7eb4b82ea86cb166415d8365017a3c240be839f07420bac880930d0e861d142a687db0f4625844d8850b238a135497f89aa87433c2415e83a10c7a18ec306841f0b1e25a43938962883f26c439389aa87430b040be87d90fc21f8c39586d50f461d1c9d392850a22142c1d082ec873f030c1b2817d017a16641cf860d0c764acc3ec87e30e561d1c9d3918f058205f4306863b0fc21b5494287a30a22142c1d0c09b277d0e7e15d80b7073e4d242bd89730b4e26ca1cfc2bb0af626021b2c2510576030c05b8659017a25f421b846306ca26841a6896f0b4e26921b2c2bb04a202dc2cc80bd094e247c061897d12be25140bc80fb0cb210dc23183251016203405c80c104620acc2c7863d28121f7c0d381a90eba0e841cf836505aa5bba1b2c4030b520d9420f49458ca623344d48945137f0af4b8e4945a2024c340d3858f0b1a5af22ccc4a704a20aec15b82b30ab21664243859b128a02f449b4945857602ac15982b70ab2166425384870b362514329817d017a24d44898631137e142caec87a10f4e24ec3ed87472346463c4a082bd0b861d8a4dfc4d509b6250433992ff057a24ec2c6930c928b02f4496459b856e02ac12889e1137e277c31882b70b362794424930b2b6a27aa424c4d509b64bfc4f5459b856e0aec47d817713b2194cb9195d9261e135426d82bd0ce627aa2ccc2b70576166427a88fa8b330aec8db44a785660adc15d84a70ab209443298599126e05f490e9443057a5c744a0459985660adc15d84a70ab2098c1288653017a27840bb921d28860af4b8e939e8ab324ac05e89d6894f02ac15982bb2e5e184415b84a70b32252c47e843128de53bc31d81a70a92149c3ec894f0eee21242ac4599818a27cc0838431046e184431d87d90e564a1c157859b00ed129e12880ab05660aecb978611056e1964329863b0fb21e2c2539287128a2e844a38107096616645d449458cb20acc15b861105760944b978653015608dc21b894500ee59f44a944a7816e10b44a284a707362f1a253cba90c2218ec3f087a3046e098c31a848703120a94253900b0232057c00b8a22894f2e4c4a6894b094e142a5c9c1072cfa27ca4a2c635016e184431d87e10f461f6439585a50b4e25149038bc1020e2e845c9934917752f0613182371ef60abc93582bd0b3a32ac5d18bc126c2142a655c46303120a94655904ca40f5ca415e82cd2e7925164a3894f240e2512b9ed71d2dcd5ca611b9728ae5f0afc11b921d2e5303d493a572385760adc32985890b1a282cb8fc1bb2e03156ca8a85d11a56540ab79c1072e955b660b882eaa5330bac94c928aada7375c10356a9949a470c48756a5aef2261c05e8a34ac8b2dbc2d28b78aaaf17ec2fc80ef01694f665c393478b4a2e2a962cb830b1e2eea947c5a500ed491e08391cf818a5bca7bec48f1705071608381c5246d3a0e06291c097832f044ff8bad2aae47026efc8011bbd26160d781b9004520069238957059a2452330c9f32cf227c227ac0bd017e2772245c38500b51036a9b8126859f25a42c789b084a302ac15d82b7091a122c242825109ea0b3c2068661133a566c4c291c1127d1986305863b0fb246e48e786611efa24c2330c60b0c761f8c3a387d90e5646e411882c3246e2334af992a3055244340618d5502f2139410a818f100258ec2cd925c881b) (ReplayFast.packedGroup 6 0xd141b292370e3a1f8c38a87c122da08c41289271234617543048ad9020e0aac70c84af09660af426a859d0ce60eec67b4365a46e1c6c3d181772d4d0d16160807f001248dc38e87e30596094415d8345074218f21a2c2c100fe002491b871d0fc646e416582bb0ca6468c938863d238a18242c78345032226da1a2c2bb0af656d44d842cb8582002403f825101560aec159865305960d1495e8365083e121c2864513923216a4490450da46e46e43a08917231e18c491b871b0f460af416189690ce61354984850a883f48dc8dc87410e361e8c375865302ee460c7e29769057a121c5508c170c6255721b2c2c100fe00241a292370e361bac16580ab05760d94bb4841e86cb01fc16082bb281e0d944ac441f8ca6503c91b91b90e821c6c3d1897b02ee460c7e282bd191618a433984d50a1a10546bc43e3a78e2e921a2c0ab05660aec16582c1001201fc3298345090e250c1ed8b82868b503c91b87150f8245b41188ba1128e0d14083863112510d1691b871b0efa08c495b927315150b2e1608009046201fc12880ab05760acc20f8345170a2ee44a68873090e041c5d1843107c62a4491b92470e2a1c6c8b687c10dd61df470284af055604ac229840b0596022c6ed43e3856602ac1288bb9090e2e8c2188009058201fc5118bc50c1a08c491b87150d2e149c9e8434585820024118807f01560d14289810707c5144e160807f001248dc38d877d083e094405582bb12be2654243897d086256cc2294345858201fc00492370e2a1f048b6823104a20aec32982ab25a6550c15e8513068a257c48f89a9090e18c4339897d09aa464a289c2c100fe002411880ab07c72b649634345858201fc00492370e2a1f0411882ab057a550c70c871b0dd645b420f82510ca604ac0348513090e0d141f18e0509624d8464a4513984218a433984d50962167460e4345858201fc00492370e2a1f0411882ab057a550c8b6825101560aec3298487068a30dc3fb84310c52557a1a2c659068a335a20fc2c1001208c403f825101560aec1598653083e2f0c4d08c19199e041c91b871522da1f0415592d32a860af45708cf30c6219cc26a84af0862121c646441f84a20acc32985a9083e2e146a98b94883f16a4160800900fe094432992370e3a1f8ca53841f18ba354c60d441f858201fc00492370e2a1f042d2825101560aec4d283bb020e334a1ddc2312a860aac15e872719f500260048251083e2c741dd858d0b1e2d8c2bd8b60883f121c20f43bb85820acc128800916120aec49b807f07762d842d4863d23761f64a138cb10dce279c256c12d0426144c907922c87770b04159825100122c240558b57057601fc29f885f126e119431e91bb0fb2509c6588e8f0dce46e43c589e7025a084c8bd824f2e2e02ec04685dd077a482c35983bb0959107e128807f05820024a078b3c801302ac160807f083e175c15d940f001224c22ebc41f058201fc15995f4883f0b0403f82b3083e175c9ad8a6e8baf0aec03f82c10566107c495846504c6175c586860d28be18ec3ec87e10dce1b54655c7a3178305cc08180fd024e04b4288809500564c5c1f48de48baf0acc05582bb083e2c1c495848715fe175c2bd8b0a8baf163c2eb84d50381175e2c781c125fe136c589441f81560aec12882c100fe194c5e08935284e3a1c15e85d7258e093c304860b0e36107c4a045d78bae08bc31d89130fc218c43d1850b114213543398940978302ac160807f001305dc00489e785da4acc3a088558bae4ca2004c1770ca62154004825325aa1c6a004c1771d0e084c2a68bc10c76175c127871b0dd61e8c0968e11233e144420283e913ce00243594bc18fb21f8437391b90f4604b4b8b851107d21aca42ac1771d0e084c31e91bb0fb21f840d386e70f4604b48cf851100d200bc0468415080a0fa43ee8df110a9293eb158b2693e319cc3d1859890534adc8b791928b3719cc2ccc4d5233d0b062cc82b70566094405582bb0ca60b044f089d713be509c2cd87430f420bac3c488a1057a135493389ea8b370adc16082b313ae02ac4ef807f0fb61de488292b70b36121c4ee42c18b32094405582b7056601fc32982c113ea29140b88e37020e470c4e686e50dd618c48b687c10e8a0bacb1982bd14b219cc26a84af09621774a1782ae8583166405582b7056601fc329817307b627cc41588291e12293c4f88105058204b405582b7178214443d087db2b6a18ec3068a48978301a415b80ab0cb210541f48a1907fe0fec2808bad8626492a160c1730dd21bb437586d30f4e1d1408187890a220bac1768095080a0b0490b49f19b024f0a1edc173020e470c37486e50dda1f6c369916d0f821e9c31d863d250a040c3c485110baa175c1cc809509b212cc15582af00ce0f6cbbf459985760adc128890711f60acc47e859911f225be15f817d2439166605582bb056e24141288907056623f431889f1175a23fc5e085990fc21e8c450896f12212f0615d82b70b1e1634484857b12152eb64f882b7057602ac4828251120e01fc3298bad090e240a5d6d6c7256d27c615b82bb04a2241c159894582fa23f22ccc2bb056e4a2c48882b705764714ada890a894f49648c940a182b65c7203fc07f01560aec15b80a1175a3552050c2b705760944050807f128a129c3188599056627c40be8f09146a)))) (q (q (ReplayFast.packedGroup 6 0x2f442d28bda80ff12bc159865305761224581800900fe02cc2e88415017a05cc91b93250a2101fe03f8954895f0acc15b82bb01660b2c2328559256e1dfc3bb86d70f3e561cab1877f0dda1c74061923704a62f04495444fa5424ada1b2c1732cf104660f982ac81670adc15d8251095e241c1b2848f11fe194c24489030156241421882b3016604640be96c729f2113cad98908895f194c15b82bb06ca122415980ab0166046412884af13c2277c4ee81772d8e5a22257c2b706ca122405580b3020e28a405582b706ca123c0598107140e094452282b30576062408c82c11492188c329844b017e0364a63975f139612bc0b491d2895f02fc0bb85ad095e5ddc92644af8ce60af42eb411993e623f408389d681670d94160825101560aec15b82b3023212bc24480b311fa19844eb40b38c46123c26a80b3095e05f424484f511f6217ca6388f889eb05f40c480d91f06355427a94c710e512be4fa89e1120e29140b885928233094415d82b7056612bc08c89f502e2241a08cc173128902ce08c815f0166007c1be8482895f0adc15d8365056602ac12884af13c2241c5228593891259e451544af80ee12bc48289f309123554431919e895f494c395878b232612bc25885dd0b3a0abc494436584a202ac15b82bb00120acc32c864d121e295c4fe8a4d13d205dc083836500ee1a4c373872b0f165aa49699193016e28cc2c994348d27002415b82b3057609441b289fd121e295c3cf919e86cb0adc159825109aa194c00480ab149a295c26d8a6d0c5219cc15e82bb121e27f40bb912b056e27a415d890f020e1cac3c582ab055a1774a1784b28583002412880ab056e0d943498a57149a0b0426a84db25fe29b2160c2b700120d9434989e9058202ac5268107056627f41288a5702ee1a8c4f489fd057a0b0c3938a6c8d27094400482bb01560d94160862d056e0acc329869316222efc118810710925e345d5891f05560af441484d52bfa19cc5ef491f8e5a1de495b4849856600241b2869317b616942d38bd12d262e72349c25100120d94160884912a22d9c3498a8329c645ec5118b7c8d2702ac1b2800912a22d74160825116ce05dc48f88490c9a2a2c5be86930e361e8c4504693886e1a4a545c3650012254448f84370c9a09445b3884914461a4e127822d0d265912511d1b90e824b7c8c749519092094400482bb01560d9416082b312a205dc5458e1f14452a2e16082b3057602ac128800906ca21244a88a6faa6e5da24a8c95119a9251e8bd917d25a5247e424825100120aec0558365058218b448f8b6716ba2d140bb8d4d0e821e7c4a38b5d114253524a3c177128d247e32992370e2a1c6c8dc916d0f821bac3a0891f020e33540bb8fc5144733ac91b91b90e82251e96f82ea923f59dcaa193c9057a33f466a954f2abd212605e82c086cb247c42482c106ca09441598947017a279c24491c11745279e91b871b0dd605cc8e1494786ca0b0448f884904a20aec159894712a348dc08387150e361f043759543238656d4b734947858202f4424491f90920b041b2825105760adc1598653123e1224ada94b727c9247e2ac8b09091256d45818b13256e05cc8c288a090930b041b28251056e0acc48f89e113ae21243cf87772d1224a624489dc909321248cf491f8582094405582b70566247c4fa84890cc305cc330491f856e094416083650ca652dc24488731cde28aa439c10702ee217cb3c89c690bf0afc39492d286cb194c24782c104a202ac15d82b7056652dc2bd8189091203646aa83650baa277c5228a07139605dc15f85d79f3a0baca6487448bab17545ab8b1b14f205dca8d45d5846248dc8dc8741083e17547058c0f07762a822eacccf15ae0afc8c7441f8462320c55d83bb857e56621b2c2b705662c1c4f98b83083e382c5d042c18012094405582bb056e0acc32982c1126a26744a58995120a08c4a5b891d09120afc6aa95988583002412882bb0ca60d9416094b7134d0e864d785a513710b0632982b3056e0aec00482c106ca0e840be83bb05d60af439396a70f3e1ddcab1850d091224fcb1989bc8a1b24c4b19898687771d043a287770f46558c450850b09aa4bfc4de8489130d0e86a5b890e86cb0acc15b82bb04a200241608365074223ec47c82bf02fa0bac39f91092ce656d448843a185660adc15d825100120d941608189074224fc49382a5057e05f48c790470e8a0b843d195590a150e8615982b7057609440048365058215ec24483a11226561c49843a184624abc4bf891b057e56642d2929686cb24dc48389a709120d164be82cb81864702160c92b11fa255411888fd255e01fe244894680130aec159807f05820024165834506ca0e842bd894f0b1e3a5a1d0d2cb12a10d96055834505960b04004807f06ca3a5c159858d0b1e0eec20f81070741107e2bd8bba87770aec15986532e3e2f321d0c2b30ca615ecada8bd30ba2172c26d84150b5a1424ad1879c86cb0d141658009058201fc12880ab05662ee408383650b1a163c5e2857b17850d965dc83650c5208c43299237237a1c542ea916d0f8212bcb5982aa86cb50545e5434585820024118807f04a202ac32992370e2a45b43e0834506ca0e84a0a87170baa182456c81070556386425784b3057a13542ce867319f50e86165858d0ca602ac03f82c10012) (q (ReplayFast.packedGroup 6 0x129c70c86f105b62c2460842db85b6259c1b28e8314210d9615986450c0e3ca41b28c1e85b737c416d97450b4a0d9460e42db88620acc33c864509961a648f582db0a863a0c947454392ca23fc2a189169be325846f8836518313896a528a0a9be3309c21886790c8a109c265915123d630942e18a0b272a308c11893df256d129e2538de59e662fda253cde50de235cc6f884a71be638661af91f525d9304e15d807b1c1a054c1dc9538894f37c42538b098b4a304a253c6450cf2444c2d28c1d12ca30bc5c58177020e129c26a84d725fe30246158629294e2c243394df19822309c5c38c191be2282ca52940f12c237fe05b8df7857632aa6f8c6450cf2444c4b0810702ee129c26a84d7180a18a433982bd243a38545524de59ae6132c33c8645078a37946f88df38b4a01dc4b294a5185d37c6213807b1be6582a6f2c6791ae6132c32283c5184e377ea738a0a9bb74e54a0746f1963e16945914295a5ba0a5216dc2db0de1369e03d820a9b3b05f420a806c9ae735cc5f48bed8b4a2fb26c0c5a5185d35ce2d485a718491d8e315876302d219ba6a6c01d2b25352e87590e509524082675c17700d92ff65fe95cb184d335e24f8cc78c52547a036d1950a2100be017818f00da4a6c3e54cab80f6134c477815702a5322e061927097572eac12f452d81a214b42fe970a99071814b3d4c5d81ca08bca984c5789aa1e22627c4c31cb530ee25283cc97bf0bac5e0c405276d2eb61099216975717f42314ba1845e185c16394230fde1fc4ae691b90e46498c1384b9d836e14b25b3c17124392d160be9290966b05f42874b13845e530a588c2bb04090d7e15d835e96130af47124b038d0a0f12545c5292acd29be023957694671e1493249dd93ba3c6c87490f0944733c42d48c6093bb4e5c6ff8f1092a305e495980930205253611b8231139925160b38165288d25060b88f9c926f0b7cbc34935803e09746b98da692633eac516832b143924a64a181071705244e03080671e9923ee083918c90e7183c8cb4753a206118a3a6cfcd1ff60b947f543358ea61d3419a47359bee0a9c39a91fb0219219e32385ff088f111c222802290c717e497b484982e624fa0fbc193042e07da414d0e11ddd200602d8cc70052000a3eec2b725c90db604d836c8ef3084404980012da91c0e5f58c3b065e3192374c0931a96378a36bcddf10022502351d51919e51a4e95c86368cc318146ce45d7a20a442ca1144f580765c9a26cc15d0ce5107e7f980f5209d0ef60ac8ff28743056482742fb80ca01847b04291a51a0b6c14882fa84bb0a4c12e439f853a59821a2c5f10bf615fa160c07b2a91023615d808c84a30d349e940b3820a0e7a055c43309ae4c7a03fc2c10576002403f808d97260e8203fc251001202ac160807f016602345b380bd2c023352046c08d00120b040558ce70b4a2e4c66e408d868a0414059808d018a01fc0bb80090582196408383bd0efe1ddc376879f025a01a420f8b250a16585c28884d5166a10541fd8bad07fd107e16080092eaa2cd42d38b78877b023405980c5256d0d16059808d018a01fc0bb800901560b04ad886e922be1de495b969516b9023603f800901560b04059808d191214345a2408d80fe002405582c1016602341a283bc878316a462b43bd846202f42869599057e2b721a2c08d00fe002405582c1016618c40bb8653017a143491b8e1f23720644675408d81560b040048b5d00fe02cc2328653068a17741178233046a2a0c31880bd02ee107c129808d09b21d12046c0bd02ee107c129886710d2463c17682bd042613d43cf87a10dce1b4c093812d01fa0234017931724160ef43648f3107821a3227ac177233e228426a867316f9136636a86eb1955107e38d91b90f4606444508b7c868b02f44338177049e566438d91b90daa1bac3d18741025a0bb40468213090e2c94627919f0206136402b87dc858301fc059825105760adc1598489068a107c27a82c08bab462417544f582ee188c329818901b202f47c7829b09ea143453a940722f62d1c2ced1b90321143605e8a6e89eb0d94ab1877703224f92160c41f068a094415d8653056e0b04244862300fe02cc159818901b21434117817d255e2604498861b057e13d48c795990e321cac3a18745018243fc39187a323e2142c0e585938e0658ea286c50d298e246a286d2af0462244c8db829b02fa3e3a27ac17d0e820644286441f80fe0d14055825105760adc24480b30566107c49a823112f6062406c817d018656647c782bf0536247220fc345056e0aec244807f0166094405582b302ee13d459d818901b2355420f855985363e3a27ac2b70576194c24480d9016603141a2807f02ee0acc1288189091e02ac7c7829b0baa4f4c19296c729690d16055825105760adc244807f01660acc1a2899519062d5c2478c0f1c1613d4667434589120d1449b8b3d018a062406c81711f1e0a6caf8844f049d0d161a28453820e02f4ae0407f8166002412880ab05760acc32c807f16122ee44a68bc9020e12245d1848f2d2a031421887150e3645b4375877d1c0a397c22983b900d20c941fe919880ff02ac15982bb0166002403f8bbf12962c1c2448ba10ab22eec7058f7c8ab301fc05582b3057600245df848917422c1c4a580b309eb58749e9407f9726002403f82b3095f) (ReplayFast.packedGroup 6 0x2fc48d187d70e3e1f6430884cd030e141408d91c7221a135420994c1090a25ac11b827112de0e7c11b872b0c222ac40708c09140a14acb3b963b0f2925be5588c0492d72c8c58a8b19256a54b41178b1b13b229a406893aa8eab0a446c08c2885b7224c4b7875505b62c9c0c388f109aa53041cf8be10c22322c4b54c1383e60532593cbf70c22322c1cf8a0a85b72c7c5f88187238e135416d475585222c9c5ff8bf1046e0e7c50987550596030c6068c17049e13b438a81052ead25be449829112de29c25f8c2bd140125be4b78aaa9537530454d496f8c16304c1cf89c291270a441558ceb112625bc5f88f391e9a2e148d188f10fae136c5928b829e9b08dc2689105119a49d43ec816d01ea3c248dc872b2ee6591c15c80d12b493ce66758bf105220aac449896f1e722ac42428b809e733ce479dc8f1119a13540b68ab129821214b9a4f3995623e8a5f8c291055633ac449896f163e2bfc5f88f3b24392fc657f91c709aa510c0b682dba9820b6a4b7c291164e2e3c5f8896f18412fc6593823724ea03942428c0c912733ac308829105562fc437888931e722e14478863b037a135426d87d917022e0c39584c7260a037279ccf391e122fd279cc11b184b08dc308910511e2175c46692750fb2104c07a8f091562038439592930f2a591a449c6f105220aac6758bf111264d1c47888cd09aa05b4a6085de91272fdc5c38893112214146128611156223c42eb88cd2e5e104c2db817925261e5a5f8c291164e30a45c7910528921f640b6872b0b523dec5f881051cfb0aec6edc07b09a605426c0c5a5186133ae6018aa49827322c54e4c038b4a2a9a5f3c0e5046e0b345f392b4964b0b3488487c1164a46425f4c0e52d552f9e39091690e562c9626a8b251ef52f9607284e322d12c96082938e949f5b84a314a018d12061c2b947dd853a1f724afc4cb078914362698c1288c3518460842ab85562a1c1558f3915fd0aae52782bf2c562aaa148c2910c3e4bd415543db82e21182155c2ab05220f6c206c4ff288e05849c743dba98e564424986450cf2372424483db0cf2174420a840d0a1a280415f895f19d6303a500cb8113da3eac5c2495f820e300c15f8cea8a1b2a1c55189c30a1a2a82206c94312be245a1edc92d13b22c745388fab16310a461488c27081a19e4155864505661984b9f4291881a0a4432282ab0cf20acc33085de852319141558679081a5ad44b08b1f0522282c5008c19017a43941ed8e7d18210a465008c19081a19e4155864505620a4497c86611bb630445f4910512c2041c3ec87e102e61b9c3d1851107d204a2500c40d0556181432284c9090a5a0cbb182b51ef9103620686999b02309a206c699081a0aac5928f4d14022bfc4f680bd24e218348754a018cf21914250807f0cc24be42d48a0117ce2c542868be49e9b103434c811b0cf22e1c60c8b1f1416439405e86290b3a48da592c2ab0cf219141e284cf0bbe10348108aa5126e1282206d0e10d320aac7b08b8d14222c940b880bd1e9a10327b0d0e121d21a6415584850b4a2c8c03b8f61181143c68b984b2a1d756d45c450e98556121434c811b21c243967be8b1ea1c30aac2648fb98cf219141e244fb8c5213ec33946998d323ee2810cb87184e30644b78b1e9bb719e46ed4fb9ae8a25827d5c17326d50a46158829115493d3608281071e9a30527d1c48518093e0e21b95c29efb309c4b08c0514163d86307967e9e9b10e4b6f495f92be396c4ad40b5816a3344011443d856e118c5d5843d087606c213acfed1dde42ec85c8fa3216e00a413a4f3383fa0822798c6452d6d3a3e0b085729cdf151c9884c5d8c3a3172601cb1d1546300c15f92d3253e4c1a72dc2bf02fa4c6c98343bb84620eea703ca6b0941369e15d8da69be7057cb754df181a209726f2d75322210cee2fc833a9bb713443028645235d331e7dc825e92cf376c505491f82e24daa2a3c1a706bd12feac787a10c1e381a155c2ab0a8e187c48f84c512ce10fc27d944702c212fca3d8bed82ca120a4b3c2ab123e130424d491f8556247c15585470936187c278939b02c2259c503c4f1128e5b7a4aec42f0c3214a49684947abce12ea2a3cde5055635cc2628547123f13ec97f8cc68a8f0aac6b986990a8e19e437f8df28a8f0aac6b986990cf21bfc2a346999c3235ca2efc5a917d9151e6138c05272a472a2a1c62b05be4e6a2a0c171017a4cea1f8c60f085e08dc1f885410a964b421f8c60f085e18dc3ec8777250e151c8a6436583e64bb216dc5a916290aae16d861f25ea0b6c6b982ab17e62c5c5bf813b12b256445018365020e02f44a3413b8c0204ea1b2d4c715390aae16d94c705b61a6472d8df106ca56d41558b8312ba303c50383f115410aae2188543170e27b45c48a871286031411885290c36041c48f82ab2af6459a2a1c4311cde150c0838e8f25a61cb48af85df2d0e28322efc5290bbd3a3e0838aa3138605dc8e7454391fe258c2a189169cdf25845059395154a041c4a34365963e2c6c49689d92b6a10c40628b210a5253441b245df846e186c2ef92d29cb70b6c6b98e3789f2259a6f8d59105b5259ea23815b29811a6616d86011ae604ee33c813a8a8714a411882bf0c36533c3da87150e7e1694396931105d20bacbc282a8894f531c5524365a98e29c216dcde51ae6))) (q (ReplayFast.packedGroup 6 0x27da4b4cb1d08da2d5c4a187b316be16b4886892d85861bce4ec858f13c511b65a58b570de62c745c7846d03b62d9c49691a30fae1e0488489690c1618bc886953f057a4b1455084c1096e12e468c815f20cd2d9e26a892d23691ec60b084b88de72d5c58e81db16ce1bcc3d8892d8b5a2d7a3d8d10d05860af48d187e10daa182c3d889390b1e24b25f0c635093d1bce16786f3017a05c474382bd0c1e441c73887b096cf2c745a5846d16ae1a1431a8b5f0b5a060c5b3910d236a0af426a94c1093e0cec72583d1170b021c6e44b67963a2d5c3798b1d16ae2d9c2c78d8096cf441c3ec91b916e23c7c93d4b5f83b618bc8eb83450afe16042f2911096af2c745a58de108d92d2e14b9120963b0b7c3934aff9412163c5284a039406163c51647b39426163c530446d88da1ecc4a193ba8f6711b43d9894300ee2a1e2d28a3a8f671ecc2368a8712864a3a543ca6112870a4c4a14a71a80601da4b4cbb10b1e2e023dbcbc30b1e2e12236c46d0f6e24ce5d885a517691ede3db846d27e21ece0ed87b28f6f5b44236c63508da12823d9d1a30fae1e04884860b037a399426e82bd0f651bce660858f18191b1e679858f184115165ff858f193911b62368545057a44342d68e59075217322a2d1a30fc21b54305838503b6151437986c713161ec605e967d02e203f41168a708d8f468c3f086d50fb246e4305855d04c6252446686c7163624ca363c591131a1ec405e80bb0d8e03a407e46f3a3461f8436a87d70f02442430583850aba18d44b486f3093a2a1c2d687b6950f182c884878112d2076c3178e59068a0d84b98933301be057c238846f09aa17749c7967d13291ede88682c31a9d1bce2c889a10f6e05c405e86ad28be040c4a88dd28a8b2d9c3798545150e31e45a58aff05865b0a543c1db23461f5c88495b9150e2bfc58a85ad2e6244348da971102be0b0c26a938f16912a1e7848b388a8b076c31791a30fae1e04884860b2b7225a42a28aff162a16b4b989333221a46d40af82c309aa4e3c5ab4545915a2cf4457854492d3076c73284dd0f6716b472c834506c25cc406f84708de72d9c3798b4d1e1232ca379c55d070a16443d991fb0236468c3eb91090de62d841a596ad163a5ae2379c1bd1cca5e6c2d68afe88db11b415e89690de6303c88387e30e8e463a4b4c96919e511b6adc81db08da015402e96272e62037c5f996e7150e303c88387e10daa0402236cbe117e65b9c5438c0f03b6183c88387d90fae46e43c081eb034e093493d85dd045a5cc406f815f08da13549c78b5f097e2da2543ccf3198226c4543860f017a50025f9cbe12b72076c58a973102be58f45f98c01181f16946654c01ae621344302862f0c1e441c3eb8781154217fc1ef82bb2dd52fce6798cc116e22a1c8838bf18462069c9404be196ce50aa5c7cb8f0b1e2f4a5c1c2d9050d2d9e31a844b09392d1619c8022964f15349104b1d89c64d0a2a2c8cd220e1f8c3a387d722121f648dc860f24e249ec9a182c32546151406080b90352139c3318227086a1a3a2a2d27b0a8a4eba58dc0bd0a9a517a58ac4d10bfa589c1a48e84961313745a24aff83b618bc72c857f0bf20f7c1d2970a956346e42a6927a954b50b49498a5b016e0972065c0cb00452a8e5308c9d19162dc2550c62f085a17e42fe9655051e0d8406f846e953703243a94a87a20e1f8436a95b903b605f40f5805500ba0404b138a7181be5cc24b7c2c3221925a60be8e8705d6030c3a18c9d0fb6441c2438cc09287076c317823f24d124a60ed955a922f13748da48f1992e296ca5289aa8f2b109c1af960b268a0124bbe47558882570a384c325016e5c2a1f8cdc902c247e479a805f02d201ec1e887bc873f10c4ad7923685b71a6406ec2db073e33ac3aa83f101b91bc6159866087e30a448d187d90fae1f8439587a307e21bc416688f1221a3dec26a8b250b5a041c5588c01090a250c0b9879489d32284230c2bd02da5aea1f8d1a30fae24b447883f1164a5bb21f8cab1090a256a06ec75519d60e7c16d89171252128c8d187d90e565bf49358107020a08dc3eb871f0c220b3413781c711e2443420984d50a0a11841f884c101ba12ec25c8d19085a17bc2fc92870b0614a42958c2a87e32fcc1f885a503ee13a43cd870888c346e45fb84612d0e191c26095d7141524a616d839f19d61d5448b91a30fb21ddc8dc8b1f162e5a1c4ec8687017e5a2422a8b1b06621bfc58a4917925a0b34449d10d0b5a47fa3f3c2b12e590e7e16d82910556245c1cf87e7112624a24a1c105020e4e3c6074929a346471c4a187d90fae1f8c3958b250e8e3decb76810717063f146074893873e0a4415591a30fb21f5c3958893164a3dec2308f3b12511f9e14887e692872bfc49694451639245e16d84a3073e0a4430882ab0fce468c3ec87d70e561c7c449823724d609c448b81051286578c08384ed1705245ea218171184a2562449caff28aa24b23f3c96916ce2e3a1cfc29105562aac5528a71122e2a1c8e388cd09aa05b40bb85a915362a8a16dc89305b60e7c3aa896f0de21f9c8ac82cd23461f5c8849673164a2c224b7cc591546468c3eb91090c162a8426d971122aa25ae2d6968e8fcf0b348d187d722121f643958c19266259cc6028c11098e10fc3f34795ad1e14421cfc4a305b7224c16d8ceb0eaa) (q (ReplayFast.packedGroup 6 0x2e1a510c58f00d6162449dc5a5185523662d48bea822b236408a86790c8a372449d4943885e4eba474c5a718c9236608a88d900d623a4676858d052233bc33c8d53294123a646c81150cf201ac47489ab135a16344a18290943f16b495348e9822a2364474862b0cf22a8c5108a1f1979288651082910c5619e450f85a71aa6311a551c11511b223a45108291090e24ea510c62b0cf201ac2c689371976287e88387e10fc61e8c3a3834a91d30b6446c81150cf201ac5e6858d11d20a424a1cd5328f124ee31a849d126e0452474cbcf0b4e354c5cb48d9822a163c14885890cf201ac6a988d58b52169463545618b52287a1a5d19f2d66460a08ac2d9069623642c688d5022a33cc5e18c190ac237c452884871966441c3ec87e30e561d1c5b082c324422334951910d1b2205e42d78d368ac30d2c08a8cf311b2163460c82d9178623544d084871966548c5b0411591aa2364306858d06960b642b08c2917a623ac474817d0c761f643f091b90f461e244d88df114c2121c660958f19be10e45b8923724f602dc0d3970b07660ce41a481eb2522075c26a811500451e2631d87e30e8e1f843d1817d0f1214445ef92b28ac30d2c2b0893b1612250a49dc56111aa23642c6834b090e3c2458f456191aa23642c6834b05b22e1c5858487176224ec2b08df113ed158626e860d0462468c48b87d90fae158494891b90f02498c238493b85b22c2c306894f2cfe24ea46ac63511aa12724a1cf091699235623288d90c1a0d2c16c894316c233cc46a88d7178632341618c8b119a57cc8868a5102e205e42dd85b913421e5ca10825c92872364306834b1286385455149438c1a16345108b17128605f478491a310c22cfc4f187d90fc21f8ca8b825d0eee1b543d1874709be02dc22a81030a220bac01682c91ae9250e7848861128624e258bcab129ce2cfa558d1a30fc61d1c3ec872b0586488446692a31b2244340bf85971a6d288630682d916162e94645893b9c2a27da46cc34b00d62dac1a5806b05b22f346818f0919d90d2e2c482d900d60d2c5b18bc519ee182c16188d90ece2334af9910d0c7605e420987e30e8e48e4951434b962e16240358b5f06962ddc2438a210c761f645588b4e86972c8403585890b1e24ec5b38b27084a121c1a19345069524ee14996cb0e2624ea593c589164e16a45984b218b120b640358b0d164e2c825afc58900d62d7c65094e7169d2d7e2c4806b16be2e0c7848b409707162403594e71c2a2d9a49dcf0912752d9e78489e496bf182c2c482d900d62c345d38c8b16412d5e2d48c6e969f3854533434ba3461f8c3a387e10f461f5c884860b169e2d8c4d188cd069604749384b4f969e137490a919f12752d3e5a78fc5131d2c8670a89f8962f01ac2c4858f05b22e2460d8c2d1e122c824b4c4c10cb5250e0be91a30fc21b5494287e30e8e1e8c305919f0a224acc17584df01360b2490b4713a3461f8c3a387e10f4605f4305919f0a224acc17584df0b520b24389492d87a60832173c15b1a850b6616c91ff00d60a5c173815d251a1712494c4370905223e614858d1a051a8e3518cce911b46acb7c47b7887e544a3d8c3af08c515ce0c085728d8f10e42619127014e12f2348d1ff0b5a443415e81852d7515fe2fc83df0f7d149630291032c3111b66318c68868b1a441db420b80fe082a186c84f2e8e003a065c0d301950b3e0b184bc83a33fcc07c8ef483871604b10857e80d718bc0ed846d14d601ac14b81e92ece00f4b138b8280d724a403589431542070c57f81d10b5a170c3d991b509aa0b3a0e8c46d1252250c03581c315fe2a8431781db068a16040e882cfa5fe1ecc78486f283a30b3cada87b2838724a4035846d12862a84ae987b30c16468c3eb9109061a16b4496866280d756d4236892903b629ac0e18b8f0c16074403586c71baa1492363c68524fe0f3a035c1c303a211b44948b8f0c16076c53585ad236a13540358525a58a50b424284f796fe163c5d2406b8d0a13042768dd500d614920e8c929171e11b431781db0c6a1edc0e895e5068a16042fc82cf094611f414782bd238e136c96284c30f6113d630584db22a9120632885ca83a324a43db846d23461f5c88481db14d618d42d691b52e22135496284a312d22d7a0e1c1c303a20c3634285ca83a3070c23689290b5a074488682c329ce1214bcd858f162d074624294e70a89070e23689290c5e076c0e883450b02070c8d187e30e8e11f414782bd238e443417582e90826025c10a918f061a163c447888d242d0c3646b88d5242d0b3e26a84812d35070e49486c708da539c2a2817d03b607442c095e50bf20d1431781c308fa0a3c15e8e87016e02f423182cf02b60584b38886283a311b40ed85ad03a2443415e830d01e25cc2186c92923461f648dc822d1e3e09320e8c46d03b6074427b81db08ee37ba0e8c55d03b611b453589290d8e05f40e894e70a8a13d45ab41d188ca098cb1e80f102b605846bb8daf1b260c3498b91ef03a12d5e21b860516ad2d7e21b86050c8e2d5e2b795fe89eb11b449494e70a8a10dc0ed8a6b0c5e17dc2fd8247048a589c0e18605163a118c3e484f503d52c76024955492d3589ca8482d4925311b40ed83771e4237bc2e1892909ef13dc27e9378925324a42fc83772bfd11b65a58b5708da250c4b48aa1ab8a) (ReplayFast.packedGroup 6 0x194c2db974d036e1ecc0fe45b781ba2fe449684251aa6194c06c806b0c6a0a942e685ad01ba37840c48385182e069c5b585b701b201ac31a82a50312182c88691b50dae135458d828d0e264f3405f9602982f4804b8d496fa1fa06dc58b492d92de181c15b974d036e5174496496f81ba378431a896f00121272496c92d04bd25be06e8de1031218d403582a501b252240d3896f0b6f16dcb7397791f1d25be305806b0c6a0a9460b854b0b4a4a5c4b74c1781b206249818f8f28be09a2601d4a119dd144e28994a5157d2dfe5bf910c866f109419b4c01a40207aa5ffd1f5041123562c488d497f30accadd8bf3974e2fae0fe8bdf803206bc8344ba7856652640a64ba5aed65c0a5c4d1dd0a1d094664c94a51359090e03586110c1a4f5449194a513a106fe3068250819b090c06680c7837e031a121c5fb0482090cab84b7f80d655942c4976a966f16946864b2780d62bc42c48af6959b4e1c0f74a9d86920ce4b1449678c06455a4a3cb9f057e2cda474c113128e392a447cd4f16c10cde19b8375076d1ece1208cc687e30b7439340dd81ba0fc43d94883837e1f9e06385570bf603323d9c06b0b1b0adcba681b721fa15165c4820c84a3183c3088acc81bb1634035863501ba151412887e70b1b15141f8858f0b1a1ecc52d81970b1e16341288a5a8f6716342c783f10f66065c67f858d0b1e01ac0cb8aeb0c2218ec3ec91b911d216342c7806b1cde2baa3d9c54507e21ecc128c25113c11ece2c6858f00d62bac5af89aa8a8b1ecc4418544910b18d406ec19701b9220e0cb87e68a8b1ecc1f8806b111e2fe454e8bfb110622142c48bf72e3e19e43438bff0a8a2dfa478c4c1164d223e3d983f100d618d4447858911e2259a5a6c0c529b11ece2c6858f07e21ecc15d8ba7169a2e9452d4ba7857616342c78c97174b06ec1af820d00ea597a5a6c197057616342c783f119fe503c2d380b7195631923d9c3f100d618d43d988f197264f4c0dd9475041a43f469581e923160a923d9c58d0b1e23c21f8c57b07e21f9a348c63501b913de278816127350fc62bd84f70c0a0fc426486852b6a163c03586350d220b84ab285cb0b5a0f145d2921f054a443436d8af10f664e245af8b4c974b13dc264868500d656d417083c50c6a2a821e2c3c52e9a1b340434aa18de60a94a8181d903d11a4627b84c92b6a181462c918b22765394043816923f2058401c87bd0d22337a1f8c57b07e206dc5504b8f8c0a3e0a550c3f1056e2a825c4c03903d52e0e7a78f051e020e4c78646f3854a00e40f843f18c6a12842c795b507e218d403584f7001210dc31682e12aca18141528b631c5a184482d863b04121f5c01c871f03de071caa8826f046e1bca5b5c2e12aca18d40c482a516c6411ca37826887e30fc45b3c63509410fc689084f716ce077c159868718b256d42c78a6b07aa2dac6e484d1010e056c2a183f119bd2dae89091ff03be0acc34384f705c606bc0f281b903fa082403e86610e6e021c0ad87050e72064c924837096cf462c0a69463085601e40ce946496c72a4c5708af11e1229f25afc6112d012d364d88939059a443227bc57b09ed2bfe38a871f229d16de51a946f158d151616385d70a8a471a27bcbe12b6a13da2a2c5b70a8913de27b8009155706dc550d74d041a280e01c96628a8b44143f187470bae104ca21923f2ba913de27b85450f66280c035895915e1280e035858f15562566308822f259113de4ac8a031542468c3ec91b90fae1c7c3058a2d2d0225fc5b18b6709ed2a8650191a30fc21e8c5508b4d13ee175c2d685cb0b9a1a1420a8e8b15fd2a8631a85432d7606142514a0380d6182c4e78abf191629f24acc58f23461f643eb91b90e3e2d7c5508a03258625645b18b7f16cf45ec8f680f528852d8e2a1966c95432d7c31a8b631542175c2d685cb0d0a128a550caa1169b030c5a64b63a3461f843d1858f231610542a196bb02da1444348915896bf163c0358c02969f0d7ca3e47e78c6a01ac06e42e785ce1f9a5a6c22f2a890a2e0f081e505152cc60dd86450cf23724b804b278bf213c48a54b218c1e183451e4b17a90e07aa06bd5fb01ad2a962999321062254f23b1c6790ec50bce14b966085df0bbc17942b9857246ca1a3c34727a501ae0358aa3aa2a28865c981bb03fa08124f0d3d3172606ec6fd820c851b278416189f4800b0894002828d0e1d25be31d87d90eee1154a2f948f00ed20464088a2492c705c4b7749358d0e58ba46cc19d03d1223e4b18bf9294a2832408c5a700ed150e34382bd2a4a443219fc0230fd20b6619f855484bb156c19f919a822b13748cf406b80d604540d8c4f90a8501ae0358115036218149c8825d022a06c434282d900d618d42488aa3090a223c70a85cb21ca16b42c6896f16d509762c785890362045403593ed0922236212dd4e7143906c608a8de1144206c42c68bf71c2a2a920d8c1b100d6288408a8c23192e32ec88387d90eee55a49f68c648363288408a8631162e06c42c68c2917ee2a943038293047e097415c8935016e096c4088b2718212a962c68dde83632c5c318806b144204546818c970c162c843038293047e0ae449a8dbf03622a9466c8b278c8e4c4c6ea4b21a9ce296a58bca21162e38542c68bf71c4a258258bc06b144226ac64b94a51c2a296a551cbcd0b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f44d0427582fa241a0ffc635094218140738635054a002434285d10b963904854851f0a42145455081ff20a2433490f95dd213e025c77b857900ca083c02692612189095605e899112a6069449e41ed803601e4023954881a71f7414e80d3036e1b0c0ce81ec819717f412a80ca83db06dc0f640e784ea039c31683772ac214c60fe974c8a5b17f427b96de81cf039c58d8275856e2aaa073c2b7036e039c60081fb80720832073c2e71c2a0adc0db84870af60024ada82e110e609d42678343175614b405b849103125d340fd819d03d6173402a85ad0c6e1f8436a80e7221e5b9c82b4275836e0adcba6819d04ea2c5a120c4410905032e714824101963344b144481978e32d40d28b64887b0b34983443581ca3d4a1bac3250a1909d65ce852d25e209041a48b44839f02e438f80e5256a09cc0c6821d039e1bdc3468531086a1a5a0ecc6530409044e2d785d681bb38443c440c78c761f6437394c5041902a60b98510801303740638009056e02a4076c4d101a210f41a48339036e5842054c009056e02a4063806b01da191433c8661125903b603580dd0152002449680ad884a5892004c0a9018e037403586350012462c6bc85d1022609ac33c81b9035e440c15280ad01da0324b8583b3159903b606e80091af218d403580a9231609ac0d785cd018e17440898679037203b4328954d034e16b44c283390ea602dc31d8b7f0fb22c9c8dc9431102102b6328864903b2457405681fd293502b63028487068618ccafd8752801303740548425001247fc601896e801302a406e806b0c6a002415d826b054a0ed4566400981ba10946f080a9018e1814035863513c202b413a81b9035e440c1ba864d0cb200240ec87b122ba029405381892bf618cc335866d02d50dd603580dd01521094a4d90fd06ea0ed40f7437580d618d4152430d84225b5213ac26b2e3643f4103824383ba006492840ad81ba109405489e1018e181403586350b961204b2486490cf209ac5ef81b9220607643d8915d2bf6121c31940a9818e0374a9d95b500d637840548425090e133c1a195bb1af2173443993450b5a02b40db8bab016e300402a863b0fc21b54073910d2dce040a073d5650dae169407f810302e25782056c0dd0152109406384cf06860ffc03c934500d656d424388731af256ec6f0953b0c6a305c0d381af16d61d4c2d280b728be01da054c0c70c0a039c6bc91f7015206dcba68c0128ba2e746eb40a981ba039c6bc85cd23ee16b42e886512316031ca9d95b50aba01ac31a8c17034e06e40d79103054a121c439949701520c340f783b310e6440c170970b016e5b7409f813502d618ec26a87d9236a090ca2f85db0bba27ac94389d4815318d415282e1045a092405480ad016257dc3a983a5076618ec13a87d92aca46e42d2824d00ed090e9638a7083b3035401183390ea5039e06380dd03b2039c15991210d0e25bc268857f2d6a59b42f5961301921f3c60081df2b6e26120ecc2b703f5039e06e8de12b6a18d420a80c70c0a01ac0ec82bb09a2121c2db857f182e21cc0d791030f7e03244c2824906ea0ce419183d111d2219c26a915501cd076603595b505c203746f080c70c6a07640dc9497035e440c8fb865900121ec40c480d51b725b7405383cf02d61b1c28141d9ae360764a818dd72cad03b62128d532f121732063c0c71c32090a063c6a3231616040768243057601ac0db85b70ba2173406386790b5a553431d87d90e562dfc59388d50b122cda46acb712e562f4a351c0dd0b0203b403581b72e9a43f41da81ea8b0303b412180dd1bc216dcba6819d03fa0074b4883772e090eaea2b86a283f706dc106974d0c0e30040ce945d0756160412f81fb0b8e36121d8c16702ca19ca076c24305760374035863501da044e2bd81bb27a651d413590fd23160ec40f540ed81da17342d685d10cf219448c582430b6e03746f082bb00d618d460b81af11aa044c22384bd1c960f3c0ae801f2b19235603588d500ee500c30591a3221a46d43eb828d2212136cb0689f291ab01ac0d388d517f251bc2d48ab897f3182c8d19221236a1f5c884888f2c1a58d246ad565221a2fe2076c24301da47fc46a8c03acea171246ac0ed04860604b5d816902ca03748908de10b6e0aec46a81df2d2218b41bb97050886120a5fcccdf16e20b2c64e48d5876a3002076c63500d6090c15d80ed04d6069c5fc807711aa202a5fcc06b11aa2fce2be871d0fc618ec3dbc6110c1a2baa2bed27b262229f2135d71b21fa0812076c24317e61edc03595b505c203741e880870c6a090c15d8c17034e2fcc1bb862d035e16dc6f081fd041215f42e38bf901da0ed41354bf9882a2fe2135c55d0bca55bc13540ed8cb6050c09e816b01da008c124875484d7383c7188d2d1c6a09ac715457d80d603741bb862d082a15f42fc938b01da120c5fcc4d517f21844a958b638b4a2d8a5fcc63b22aa1f648dc888f24f64eea5f9cb1b01b909ae109826a96373784b4845b7857601d4792424381ba1c4c2db86791aa6090c4b7c2b317e5090e03580dd0e2616dcada86791aa6090c496c2b712de5d32121c0dd0e2616dc33c85d1082a354cada8de100d618d412181a72e36144e87e978b03b9090e121863b0fc21e8c03588d518061444134946f0a251c4e41c89e08b6f03745fc892d1aa6) (ReplayFast.packedGroup 6 0x1f648dc8635054a099421a84670b4a11c425f855392123c8c4f144bf886e181403f931122f6069c05b8cd100be1b6c46a862d20b60812238c80b16be51e2233c265086a0374004846708e2037431684370c0a002431a82a525da390482d44718b4a01fc31a82a50c2218dc3ec872b11aa4bb40d381f3248643fc4f144678012037413284350b4a01fc30886370fc21e8c31a82b9034e490c5058a1d2c3612145284435890e0372132c00901ba121c30886370fb246e413280dd00fe18d415cc6f3041909960d385a50afa27da12ac5a9156a06dc1af41ff96da16a459941e7a9ce273a0e6c5a5157d06fe05f80c311fd03b61af94a881bb037431a849f1bc203b20bcc607057103b606e9690819b033438940dd82f20d1c0e6817903fe06fc00486370fb2079c076884b04aa249406e849115c9037637380dc84ab073407681e702f237845728acf02fa12fc56d86471b9219e434b40ed83ce07340bc81ff037e002431b87d90dce03b42d284911242211406e8ae081db0954076817884ab079c0e68179070a07fc0df80090c6e1f8c3a387e10daa1f7c3d587d9237209542d289cf1242211c5658aeb02e232c405e8951086a0bb40818253042600ac1324255839a05e40ff81bf001218dc3ec91b90fae169426881bf139e2bac90d825523520d0ca864255a75e29f20f3c8e5039b05e41a381cd02f207fc00481e704aa06fc07684670686524a233c4d10c6e16944fb8553179909560f381cd02f2578426880090c6a0aec0768633054a3fd20f3c1e7039a13440bc81ff037e18d415d863301da0a9423885b1001218dc2d287d704aa14bc33594cf074a3fd423390c48b6311c426880090c6e1f5c2d2866b04aa154e297881088e311c41a185a52a1511c6004863709a229c429788110cd5079e0f381cd09a205e431a82bb0c6611c407682a5001203947fa40ed857603b2238ccb502fa51245a841cd82f20d1c0e6427582e209d20f3c49102f107362388635001207fc0bc81cd03ce0a9424881890903147c82844718b4a07320f3c2b7036e4bc407981e70cea169407283c508e1079e0db82b703ce169497880f301ca1244238c1890a3e3f3221ac52f0b620da42b441e7837e18dc3ec86e7078a16944c688bf01ba32ca0e7c52f0b665a820e6c1cd001218d415281791bc20624b4e9050839b002415b81b725e203cc0e695e1078a0624b4e8fcc839b07fc0bc81b7039a0adc0df80090c6e1f5c3c0871f078a5a74a2481e7016e073a0f3c25f090255d454e8c4f16b5073e004873c839b00244c88bb51e462d420bcc1e7110a07fc0f381cf0fba10d423881970c6a0a940df80090c6e1814a4a81cd02f22a4c2d48e1915110736aef85a515960d9c71985d682f314bc26887d70f021f7c3d587d9237246a43e693af046648241b38a3f235a15b42d981cd0df6495c960870f0b6a1a749868179044911c621a81cf0fba079c0ff8077032e06fc00486370fb246e43d4921b15da16a455a85b706be069c0d782530aa6440c3844435839e079c0ff819715d6169457942558ece095452d41cf839e22140f341cf83ce0aec0ff81bf001218dc3eb86050c6a073c21a87bf032e11c453f86758b4a2ec2238c1bf001218dc3eb876713f209545d94435837e002431b87d70f021c7c31a95e1176a2f541b3843508de11c415e85d909aa534c2d6865f17ba25bc33a41cf83ce0aec0ff81bf001218dc3eb86050c6a244c3df82a5032e073c4748a8714ff0d9c53f4aa18c8a19e46e44a7f8f021c7c31a80e508de10d42198dc323661282474c7d923724c440d388e9094129de51d85a9142d073e0cb81bf0ece18dc3eb871f14e206940e789e494e3169465d496f8cf612820e7c7d923721f5c98881cf22f5244e0f382bb03fe06fc00486370fb246e431a87bf054a01dc98881a711ab081410690fd2dc121ce1a6855a90231f648dc87d72352533a12ad46f039e4d6a0f3c1ff0c6a079c5c981bb041a163437941e78c6a12843ee81ff037e18d416d81e704aa21cc40885a70d0a06fcb3f967d14fe29cc53b85db084e52c451f48118d0a273c4e889c90a5616a451f8811138921ce2d2892084ab01dc492967f1501079e31a82db0fba0a940ff81bf001218dc3eb871f04aa21cc0f381a70b4a2fcc4f18a3b034a27da0f3cb5f0c6e169c3f086d50fbe1eac46a852f1226071c0f38055276205c465882670201244e342856d0ad60d9c2d6927f142d23a61068f2700721b6a46ac9f91e462792439c5a5131a253c0d2893884ab002431b87d70e3e01dc12a935a9023109ca5847dd8c6a1efe25083c5856e181434284c92d060b841e247b18c8e45e2235c61508d514b62f8852c8ea7109c89743cb898a0f2a29ac29118510b6629a82d88d8f018c48946c3887638a20a0c14108ba0362003c053000d1a9e02686a68613014c18446a98c3a403234ac3910d291a8e00c8fb08cdb025cbca45818d5257b20ffc58101ce18d4152800903fe3904248953b1b9219b433c86970b4e16943ac8ab28d2f2a5c5678ae516122bea336d53b01ce19ac31a946f034e0aec60b466b80ee169c2d28759143918ceb6e8df28baf4e2425041cf80661c7c11796e3039d160631a85810bae378424e45d797c216060738635054a00240ff849103124144a9d857fad3a169428fc51f02e2516c9f8451f929e)) (q (ReplayFast.packedGroup 6 0x2c0247fca7305862a22223c44709711fa676187e9209123a6a12974c91cb169468548d98b4a339a46acb6917960afc57448bf917e2eda433c01b0042219c1e848bf951a0b34b038b04909b3bfc86d838f21a9212e425884d19352216bba960305860b1c53a484d86560cbc633484b865a0cbc61f484585ce00ca414c17302e22f22408c1b711b25d32405c64712d11fa61c5904a8fcf126c2518623234d1f7667c84dd19911f4e9548cde8f9b05940b48482856334242d48c74853b3bdc82880f91fe90986a8e8f2f2282135c66640d3853a034c15882608f7f51c467c47b390523fb23d4cc8d0656316a3c4c32d065e30da069c2b1053a034c34481850601034e14e86db01a516c63258647010e5c242d840d38f124cdc0694789894624d426797628eab12a478b473da0d60e3c83247139ea203ec7c047098c8e593a319c6331d5d1a6e7a58e9107160484001869b023e3e1a379d3ff0eaa008a34dcf9307163e5234bc01f06b5098690f82608ceb134426983548cd74f047574633a00e0e5480045b3859a08dc5f2429f8b663b62069c0d3053d175e26783fc8b6742141c79088853f0ac42d9829f053a098692082608b6b011c1ad45b3a43e0a7e24f829f25ce4b644fd45b187fe0f422a9c029004e000a2a2cb8313b914c665f8cdd09c634221eec90d07ba403c77a452d8b4a2bba25fc16502ce4e6a240c4c1140d11c667e8173137910d62d28d0087bb4ce41c38ef087971fa4b1392fa878b109c27c936c81db10e4076831309790dde1e5962686eb44a49c59618858b416c6d342b98c1e5442146c291142509ce31596ae84d7076c2a241c38c56076c2e181c284cb550cb4c923684b74adc9be80b706e909562d38c3683ff10c4a6741f1a33e478c9e441e7a9525294a3c416f8a5a17fa076c4392b91039e2d2950c81bb191c2608b0281970b8471640c78bde4e6a019c0dd0c6a00cc03f81bb0af6033413540338066031c57680090066031c54b884b109a037403f80cb124a32c469380ed0c0e039c579860d0f122b94794952881db031c0198a97001205c431e87e10daa18d41528077017a46ec08181a700aa07c2065c033018e095406e807f0066031c54b863500ee032c572801503ce1214a9581a729fe2b0a065d4e715862a8457d8ab11501031e07680dd02de031c1e280ca81db18d406e807f02de031c01980090c7a1f648dc80ed03cf378415c416f801218f401980c702de079c07380cd00121f843f187a30e8e16942bf8845108e2b84490850b196214445e082ec83cf039c06693f482df037403f8033018e002431a863d0fb246e407682a5031209ac2bd85a5090103b60d381bb0b4a2484a9a89ce818f037406380ed0c0e06dc9c482650c8e0d7c170964e81db00cc06380e701ba03341328b62818f00cc06e863504b6031c24280ec818f18d412d80c701db16940f38abe818f2a8431a825b16c500ce06e81ff0066031c065c1b700fe1ecc29840c78066039c0db81ff02de037403f861101da0f14b4e8273051a121c46a80cb04be02dca2180c713750a3606e861101da05bc0ff803301ce0f14b4e8273019a002431b87e30e8e4baca6f4273886e5d3430386450c52416a019c0dd00fe18d401981bb0af609aa0ffc16f01ba01fc004861101da18dc3ec872b0c6a096c01981b706be5cac0ff426580fe10d2019c16f01ba01fc004861101da18dc3eb871f0fb246e431a82a500ee08bc988917b034e00cc13595b5057242a40f881e906ee0ecc1da81c7218a430486587d304de09cc18284030136341c47a82c503520f720b7c0090c2203b431b87d90eee46e40b78953258601dc07380cd179e09945d485a92d1202fc5cd8bbd08aa1bfc1978679015a2e2a132c0dd00fe03b400486110c6e1f648dc816f12a64b0c03b81b7041a01a437383c5178e5a740e084d5025204149c78bbd020e2c3a0b7c0ed01ba002430886370fb218d40b780e700ee08bc13294e71751099603f84870d360ae20b7c0ed0c6a037412d8bcf00fe2f540b781b706be52020b7c63500ee09ac11781a7227103b60b780ed01ce0336066858c82df03b406e8635037615ec0b7425b837615ec3f3816f80fe09aa089c28d14b103b612d81b701ce16940b780dd00fe03b41328471022605c430880bf018d044e4d58113136111c61af85a718d2044c632426581ba01fc12d80e70b1a10d425f425b8b4a05bc88287d9237203b4225800904b64c0c8bd855284b703b4004825b0c6a0a942258e3f1c824e24251425b8b4a05bc07680090c6a0a94132825b06be10940d387d32486298212dc5a704b50996ada86790ba2073e1da89fa82df03b430880dd08ca00242d288770c6e1f643ef87d70fc21ddc3d591090daa09940738bcd0a5e073c238894f017e11542d88bd329e216bc7e492290ad2099c20780fd01fe05bc1c580068b6303b400486110b4a18dc3ec877704ca11c44a780bf08aa5a245dd85b1170e0cac5cb86790dfd16c62d280ed04ca11c407384bf8cf2354c4964471836e2d3a21ac1b72e9a3ee41068149284a097a132c0090c2218dc3ec91b92b5227da076c435001203b413285a512fe3c8c59f4265886a4fca076c265036e03b421ac26501ce10d42c644678b4e2cba132c0090c2218dc3ec91b904ca1694516931122f6069c076930284cb037400486110c6e) (q (ReplayFast.packedGroup 6 0x2cbe271969e965b134c89f4afd8b5a5992579c8f100652b6e8dc872b11b52b3603d82bb09a623bc5668150953706bc0dc8a9b13092ac63438343222d23c6004855111e206045584acd814e5852558c07b09a65bd40b096ba95031a1c88a49258bd64faa46dd23711b659da478c8f12cea154200ac5a5002923c68ff88f10b4a5372478c5ad0aa2443c15e966c8aa3154401946918a5228fa2a8c5510b1e14fc47886908aa303342a848f1ab7623c22a8c5a5124a23c42a88605099e44f403b89bb0c0a44f457d822f2a5659f22a8c63d0fb201dc4788925156246e42a88a81252a45ea2a8c777237224f44c1927b0aa245348bf89909563329457e89ba802b005457d49258b4a03345588077124a23c494587d722121f6439591b90d0e2a04b439243034e05340f996fd168631645b289db16b52a0634382b3294a2b0c62c8661150250f456d4ab1a7da23c2492c92500ee4a2c3ec872b2486069c0a681f32dfa24f2501c0e5197123c606688f0938b16a42d28ab491e300244e2471789aa0af4139416f819a2a8c0b781e7143a1c5c0f38aa302de01ac4b888f1165d1c5e0f38aa302de25c450e8b5f1565079e0668aa302de169c5018b6d03ce01aca418cbd135a08c430780bd0e2d25d63ec87e323721cac3a3826488a71f5c88495250cc5079e0668453038200cc0f3816f1546169c4d6848519de25d449b846c92eb05dc00484e516d9079e0b78aa303ce520a229c0cd154607040b789f7129e02f45af8a9300d63a5c58543d387a659421a5c1db0a7905be066816f0b52280c0e085a5159a31cc33c862b069624dc625434b8696441a0b7cacd156216a450181c10b4a01dc5cd897518e62ccc322862b02de114c62a4acd8b52280c03581c125161f643f191b90e561d1c2d28077173625d41328b32956303342d48ab1251e1694a528c3c956316944ba4aaf818a094c2a891a491e302f474b416f8c0a10e4478816e955b12948a24a19819a27fcada89f8940700cc0e0c1c12b6a2b3470e81c087d30fa452849c58c7a1f648dc85a913891fde4d88b5f15e10fa64d092c315c1070600487f703822a8c23641c1a5161f5c884814d03e60fa462c86871546280c3fb80cd22420a5c50c89db0382291a50cc9a114a22d7c57049c58b4a2ac23fbc0090fee27142d4897916be2d2c55c49c5a5161f5c88487f707d216a462c8687019a280c1719121052e27144ed8aaf12d92716305965b2cfe2cb23fbc3e9019a280c1b980cd25161f5c2d491090d0e286c62c8a1887d32d2c00483e9019a2a8c3fb930326b62bcc55f47f7829a07cc2d487f725161f643958aac87d3002406693b514062a8c31c87d90fc21b9c3d189c514a22874484930302e60fa428849c5938a0dca59bca2d22f62afa501c14d28c6378450149dd8a7e2772593c4c7088d0f1626583c481db130c07641b3803206ca05ac6c3016910461c4841092c70b8c4b14b1b82363552566c14d21fa518c6eb81ea955b539c5668aac89d3055c9c742518fb20af43958d9083834a2c3f087a30fb21cac58d8c590382268449c899709d236420e0d28b0fb246e45828b6103822d620f3c1e704a12c6e1259303282a24e4a528b3e943328644edd711296613d24e2c14d03e64a2c3ec872b0b522714b7e89da8f5316b495d47898f121ea258bd753063d2c2615a932286971f8c3a387e10f46317c5cd834b12e92c1605e923687d30fa40964b0384ca25f21e5c433275d0d4e1a9834107951bce37980230bfa0de42414afd818a2bce956940d0c6d2b3662096fd16512ac603b897525862ad2557caaf16be2862155c8bf05560d9c5d24aab8d0a202a367c689101516fe2df86ce8383136c0e04315862a2a1a54ecd4d23a12a36262934c83ef34bc91a81f69513319c66e83bf1a092a1e0cc8dcc8f0f18743c34a7f8c8a416a431c5fb10c51e1e3c3957494f705dc42f4a7599e226bc0bb8bd0902316649c742c18cf2354a090c4d30581033670a81212b6a03320d2cd510349010e02196508b1b45d4970412182423854066429381d65e04b3441218242204208bc4ff022e57aa090c121052619e46a9858c94e75db40f549a78f0611ba496c16102b60542474c1e105090ade4258bfc84bf5e746844121824220420dbccbf2362326a090c8e9125a0a4c06681b7056e269c12f400382423e240014a719efe3ab2496c2931259284e0018e9301ee3cfa503cf4b07223a424d3cfb90292083249acd7d062a14f2422c16102c619ca3dfc4ff1c951ca674d8f8d1d8203dc7e0460781ee000a2b5c16102d212e2257c5290ad50b9e04f810e854305c409340cd85424b3406642a185ce12bc40882a1126912be25782e705c220441508607108a06dc15b820d1bc200e436f8f29293d12be1738811054200ccb1b84af0f7e33f439481f32e991efe1738811054200cc3df84af05ce204415080332c6e269cba681f3006605f417587410e565bf438949a785ce204415080332c8912be1738811054212ba394cb7d15fa05f439490fe91ab235453d978e931b56ac5dc4829905226340be89a693bb5274a3f49bda93a34124c6c82912a925be21283432d8101b60be806c92d330bc5f783bf182912be01984ae92a33bfc07c8ffa8e2714b457c466b8e2619ac7514935806658da489d641226924360af8167271d23fe47f82cd058e) (ReplayFast.packedGroup 6 0x17342d680cd13fa27a4497835f121d0686066827d03425ce452f41a184fa03340cf81df0ac1067e00e827d163203340cf89fd14ca284453694cd0c26065c03b890f0b5e27849f68a57125e27a20cfc01d1632077c14d819f038e03341ad867f0912068414689ed141a270c29c82c701ca09b435087f50365068633f84890342162c53089f7139e28ec163836701ca1aa43f881b3aa4a48a20d0c48913a2299c4fc8a3d058e039413686a10fea49f42498a52833f0a6c300801d1632078c0ef81c7019a067c0d081b313a2299c4fc8a5b145e0b1c197975f0b5a508c0ee87ef0fe21a8c3bb87230e764df4136863f149203948e8843f147906ce0d0867f0b16172c0668a61139e27dc30b81c70b5a508c3f88723180906860e380cd051a27b44e186172ebe16b4a1187f10e4647c44ec419f83be156c14d81df162900760ef86450342180c1b9860d0536187c0ee91d1003200740cf81b308ae09746da460d86e6077c0d085570a6e07740d88b3109450dce0d0837303be09f4066856180ee456ca7b437383be068414d835ba73207720d0c27d019a19e40d094b72765068633c864504fa2c640f180cd06e64fb46a982910b96077400c802103425334300861f17ca47441ad8bdf095e162c5d48a50895f27e40be8a5286b7115c1ad4373819a51da13ec00906e618d458c81e3038e0334152827b04fa12bc551856113ee296c306874d036229448a984d504e5158650f8951019a1582257c0cd163218d4152827d04f60dcc32e81e3038e2a8c257867927da4a9c13985d10b5a135420a89511432294cbc3874d16422e224a8c60d1516529a257c0cd13ee296c30686390fc21e8c33c93ed04e6174452884d5082a2cd21b9c0cd12a2299c0e3863516322a8c530860d001218e43ef87ab095e27fc0f182a504f609f43a689e527da0dca4f2c5ad0c1a002431c87e10f46296473b85cc92a3033431a8b1912a201ac15249518c16033458c81e3038e18e43ef87ab006609ec13e89511f9201da4a8c0cd12a227e23a6c16d17921d3407c8efe92a303344f284e505862542602d1f113c52f8e00c81dc97030064b7d4b19852e43f40ef814c962b1a8c0ee45258a4a2c541c8838d1d992c5683083991d912abe2528502953f033c8814a058c5250624f3d5410065258ea0b923692b708bc1639598922f0b345f4488982fa57e23f5c0c3277206422fcc77723722aba29cc5390bf11a7605e89e68a731fac29c8b810d0e1a74b8f8c048fd71a740cb8c048a7314e460686790d3a3014b8f8539181a19e460486450d3a3014301911b0b4e2f8a29ccb190a7255b411882c30fd6504433181a70fde1fd439582652c0a256c443c1f316211fae29c8c070b5e302234ec887111214e4603853f05223034ab68b19122e162460594c72ebe2a7c2d68ce52846069c3f787f50e560994b9582bb12b51626161858909ca45ac88787eb0d3a025ca554917963208c429c853f05223034ab68c0717021cf460582db0b1218e4af787d9034e0a5c39582b3289e39340a6473d854644822fcc0cd140914e62bd93c5180910ee249818909a210ec21c85f508ae1254aa4842b1af223b2132c7470e3a1ccc13245258e7a3b421d3c15502a2029cb74433badde258c0b98bc486470024149caf30c5e0a4a021c04900850a4e1498af30c6a076c1919655074e0cecb8580cf0a7256e429284d128f618142fc93888fa71f3c2e845f98c9a1b643e980868a73076cb2a84d10c0a586432686d92c7a0eb43e9452583b656e4703433b86462bcc2fa843b067616dc292433b95e60cec0ed83232caa06bc1d681ea874f0a4c22b853f0c0a2bcc19181db2caa16dc18883592c320e9c36c43238bf213441ef84630a722bcc29f95b50b6e0d64b8c8487074a39642d685a50b52317c625891718e50a4e5798635064617e4149892d87be5c2a149c63515e60c8c49685f928a217ec9c583df03b60a4c0f5492d868617e4a28805e86471344302832306860d3c19e833b2c32193436c97090fa700e449643238c0a0c8c2fa85fd08720cecaca818a8647076cb2a94510646369436c4323a8a2076cb2a86050bfe586458a83191b760cf4191837909410eae3e983ab19812f7e5ef8389072e3b2260bc67d161130560b69632980754542ad803f2eb92ff626e842f1cca57443f787f30eee1e8c99f91b097f30b840434bf39bca0dea3a7c3870e9d2fbe6a681988fa70eac3e94be582b60574a234be1a07a3f8407c8ee897bf41641c88ec68dbf1914170808707721b7c1558d1c97bb0e641c68ef88d2f005c34b4bd5863e0f325e4c74d05ca03e47764bc79f323b3407b8fca838356ec0e04b638bde2d8a5e0d085081e422a5dbd4c709412ed6035910e97673ea47d283871f4d2ec6684825f11f62dba5d5c5a719f12da6bb888a0959b18c45b44a4f833a293a1a8cacd26890cfea8a8351067d2ea60be89f6973b18bc9344b93a2c204b25c1c9b9018a328a5bfd3452c160c941dc92ee96fb0aecab94b6b820e29325b4c2472cd51f0e078815d0f8648125b2cdb90d8513a60ae84e894df13440678a6f2e152c56adc8b148cdf0cbc33745698b5a15a25b1c5fd24d12d3e1978a1495fb091c0528b4e8ef70d542a2466f86ce18648a691650ef613543d58afd0cdd2d8692f974e8fbb1f746884b4f83b6532a5a2c11d2555)))) (q (q (ReplayFast.packedGroup 6 0x12442428538808f0044815803b02b6592c0c4403b806a42140298013002240ac098901300c6100c0454035802600d41d68038806b00448158ed9012a01340ae908b080a055c0ad90132102018c5d69076805f02940d940138026420c68a81ee8027004c1c9908c80273d6c1f3808f002240ac009841d080a0574845401387ce00c4047876f247a01c2008c0111db2004c7ea80f51f3e15c4017803b0f9e42148419089060a0e1c20180cd0132423402390130146036c7ad811f07ce1fb46c580350d6a141c35c913120ee1dcc1b640db80263f5407a8f9f00223b6401d802f21061f3c8448571210a0c141c380cd0132011c8098403009e018c045d07703d207d4107820120e5011e05380d501b6046c09a844b1eb600d61f383328027057c0088ed90026059c01a801700be0eb48428053076a422420183852026422c283804702ca4202023c063008d00d6809806302ce422c01a8385076a0eb484490851782141c02981652102011e2109076806b059c8458f9f005e420c01a9013023a05b490f803900be03347ad814b0036022c0379087211a41bc0b390830a9e011c0798b630109011e01a846508fa42145e083050712366c0df8334805f0eccaee401382ce004476c80cd014a5ba4845938f014a004476c803b019a5ba402f80b701be121c0798495092242341da806b01fe422413086d10a0e543c8dc91db14ad00460b6805501f64d747cf80a50cce422c017801108fa36ac0af8b9d202635a400983812106421c1d484a907b24222008c02f00aa05b4333908b01f63e7c9ae80a50122421402390130022035c225845f271e420c974802d060a033406a8db900823d6c08f806f0666421c1eb83cc81af033406c4011819a059408d90132116029404880550366420c974802d002203cc1319609050e392c31280d72872562c24e849f1eb6108c03783cd210d035e8098bc1211605b422e80d70576054206bc11b02ca4204048804d00aa035ca20810c81af4214016809101ad00468409013178201346f38de908ea11fc82d801081af37b46cd404780aa05b40af935c805f01540b68667211603ec7cf935d014a02442fe85f101ae3d6c01380f104c60a04122823f210206cc8418109005e42145e0804702be404a023c091023e0414840908b009a011c0fe810da0e6535c086402f814a379c6f4815f2026047c037908706321f2483781fd005e41ca084c0a50366420c0138055070a4ba423e8d1906f6057c8438db92026046c03740f181ae3d6c02a816d0cce03ec7cf935d014a02440b2815f2dba36ac8098465210a2f0408f874d008f404c84080f12106011c22f80db04ae41bc017942520e503c6182976106d5035e2fd85f100aa05b433380fb1f3e4d740528091009a379c6f4804102ca057c80980f12dba36ac084807d1a42035c8f4845f090e122497482da82132f04842846500c64204020811b0022068c011830302120dac913922b042641da084cde71bd20e1414f92e907ea0972008c06320e6535c084928900221c1c3e540f182be404c03181652102010484580a504c6091411f962701e2035406d830302362c9c22f944120e6535c153810d169212a48438319210a2f04974926e821b0a9c03184e1054e018c086873524065afa3f6c3e7253a362a3a6d2e908be0334b0a466782ce4d722b0c15303e650ea08cc2bb2516139416187d902da1cac6ed810502324bb22adc0cd145901769ce849a8097017402544f98c42596221ad66f2e3d0f860198bdb15f20afc5bc4365886203146ac417996ea0d942b08bd7019a29940bc8af5057e02cc2ad417982f20d9668583e11a1e19e421a40b3816602dc91b87150f820d946c840b389a601ec15d88ef02a605b4059417987c2343c31583e11a1e0334532856117ae05e433c8aa119ea1fac64f43e189f20f822e7c4df1f0913e62e7927b237213e22e7c56117ae0b0c2e78d910e5613e63a084f902f233d22e7c1a703e6156c1258da70b9d13e62b08bd71f8a26d415d84f90ab5173e2b08bd705861d345324513858601ec27c874123721cac91b941d2ced13e6b19816d1bb60d7c082924e82f305e415e856117ae2dd415f82c315ea343c27c827282f31a143338c9f02f22dd42e78427019a31b45328e43112a26d42668e270a2505e68ea86670d0a2dd43f684cd271205e47138a651a02327cb9992370e2a1f046c881f325da5cea3f6c66711ca327a333c60516ea033453287ed0b5a47549c4866713691fb63028b75019a299472193890fd9199e33387151609199e88487c12cee04140838ce3271e10e4b6f84d50cce343a472c9b5019a29945ba8895818a5a5438a871b0f821df4b3b8105020e338c27691b119891fb62b08bd70e9b15044da455b8ab631b221ad71f08691586343874d2e3e15823a6c1970ac11d2605e92c302e62e4a351c8952ce5183614b92768ac32394680455b8b4e342a289c5a91a010f860668a6486e7123c069435ba6062bccacd4307ac6e2bccab2428d89ba1fb4732427d819a01da037c30707c23cdc3a4806e84bb4e2421541b388be58520d0c26301ca0e141c0900502b25b7470190651f6e03ec788419f8342174200ec1df003a0a6c87e8b11033d06861d7855a833f067c00e851b0536077c289401d819a09f4532801d14da184c58c819f03be06849f6842514ae) (q (ReplayFast.packedGroup 6 0xa9606682a48afb16b4a0d45719bfe46922b0c06b0c71155e035863c8a6b122424a8bb68a674e8ca5b82e08a4716940e345118c1e18dc3f087a323e6476426e85bb0b7256f428443f597be0fd227bc17d0d15113e227917a89e3056c3e144ef8c5a1bca270d66f0f29129e0f296d2838b03142188107038a5acc6b343f7817a549a16dcbe90bba56fa13acaa3038d09be328962e838f071c58f420d80d64a2a0e4c3f70419071e0e48275094e14d4166826f170e0b6c38a927b034e071c390872b182636420e3c2db0e2a49ec0d3826f170e14d4166861704ea08c40e342db8a6a0b3438f82db260e14e216dc26f170e4cdc13a426f8a6a0b3430b823111220b6c3318da30826138438a91b90e3e1f043a0826f21fe4a8cb1981930422165c4cf44e184ea0b6c29a8da32b522fdc244853909c62f9c60842db84c60b6c3f791b90e5615f487f82f9834e221a16dc53512c20b6c5c382c30a810b6e39e8274838f09bc0e3950484eb14d461382db00d6505413a80bd12c109d629a8c270c160b6c03586390fb21cacaf781a704ea2e1c343814d03e6364415e81ac84eb14d461382db00d657bc0d3888722d507260668a0a835b0a5c17c419f8d26108a08ecaa32775007639e801c822703dc803405d8eee1e2c0d9401d80ee4fa400e857b14a5007602e801d00d6531c52b401d80ba00740048a56803b01740898d230cee157400e811d27a606ec0cf8a72823b1574691801d0cee187c4e68a510b16282428d85d1091e125450d83af075228e41d8811f01ca0cc47eb85651ff9044e52c89f50846044c4e6894d28461fc439187ef0e564b4c08290ff058e186c95a811d23e2573c51c8097039205b413a807f1bb634cc2d38a1a8227108c4a689f5139a296430d805d105a20bc2dc85bb0ac60b1c8f885d50e461d0c91f92a280bb06b452b80330aba06b402e8a5728661f8c3a38a590c2627d4416882f02262ed4b4282e90b7216ec91f41ad80ba5d7ca5693ba80bb27d427081ad02760174504849504ea0624277405d89c206b409d890700ba291430f86790aba0e142788a3907020d9c2118845020e408a278d28f14a224dc27b41ad943613842ae84f10a2228242d481ac8a2313c450d84f70b52294227bc3850aba54540ee81bb14e64f4a278d4c709c113be08f80d91ac63e72270c4e1143616a45518a5089c3295c03b82c1006614bc50487630b5a28fc49b8a38835b29442478a392a2a0e144e681dd128a03947ed81bb27a63f3c1d983af1d5e06b4803405d898a19dc30f84ff0ce610340b08d5300b9011e0238188890318cc07b8fbd072a3eca211caa3111d10861979334818f13c497f84f1018e108ca2381610841108e063869f084613c4260842919ae29a4b2e8c4e8847031c27894c10846138427b848089c313c426085ef096e03346dc83ce8847108c735447f9ce60e2c73344238cf6179c21181372645108e063842189e25304240441d811247244004403a3ce23f2063c4f102ae056c06396de87eb419482f838b1da10fce5a58bd087b3560caba41e787ae079a1e6c4390972313ca84944a86db14cc310855725e619fc55281df25b50d9630e836486af30bc1b38cc8866b15ac14743339d920c5e07a8eaa83430d9c0d042cfa3624cd41958538857326e44ce83bf12ed0a9eb218556853f056cb84425585c214e445f82548433086483c4287adba02bc9c04285a5c64c72140c0cd1391096e05f80bd138d095e01c83a684ab21345ee90d107223bea128c17f2d4614420fac177261a18f415e89f10fc107a602080a7026a03520d9c43104b50546a738c9c8263134c15d807b0ac2369a08fc1e9023e1cf45d1411f83d2094408f897d05c605440668a2b0312036405e8940823f07a433f811f191e15ec9de411f826231e40f4848f0ba207a408f813b0855047e0f4975f0b5a03345158c95295a339464681a7023d04c62328131093505460d98c9502a207a433b813103d252dc5fa858b191a06ec21a8c032cbd04c609881e8836706cc5d181e903ea0946a638abc83eb07d40668a2b03d208bca118ce50fe2069c2a68723191a453c9e993d10cfe071c18b8b1d086a067c1ab41f589de07a60f48aa3191907a66498af303472cf40d181b317463244649806b03d232548b58597037d07a63b181b31746324c2d681bf192a32442d38c372b6a323c1608bf5057224dc63c41bf85862ed20d9c68719224ef42d38435186d068e0668a2a82a356d464741319922146c12a411f992a0334515813117460544a63975f023e2af20a8c0cd14562e8c30988ad115e324c2c48b3c826303345158687029a1cf40f98c9311e20a5ca538b3d04a20be208fc5ad28461fbc3fa85a923721cac3a38c37167a39bc581411d858e4cb2086c4cb099a05ba084d637208d03ce65180bf137103c63cc85bc81b71f14336870a81330b3c2814095894a0f52047c3f3085613241aa408b894a0f4201dc4a5223d00d606680d4802708bc57f917a802307bc0099089002240ac36083b50f9e148490f80350076011e9b884a2807714843f391a70bde5c2a01ac521031210aca8293748027011c01d8013002240ac0ad8159050a00d401c8dd7092e124441c80cd06b603647cf4035806a4214008902b02b23f540ae908b08d200ec00984151bd23b6414f80f70a463e7c531895f01b2) (ReplayFast.packedGroup 6 0x39f204ec73b0dea191c08d836108fa11dc8a18d1d0df21ef470696f708561b8c43d82d3078d00fe01f813500fe47da01fc03f0d0e0272084ca71178d00fe01a815f021200d401984d1091203bc03f9637032e00fc0c7c07b254900fe01a80ef05c2122415284372e16121c1ac803f0f6504262448033086e5c2c3618341293d03be24480cf806a033c0778032819f2a8406780ef890e191403f867d0cc21214b1740cf8c52033c33c884481ab181406a40cf890a20a40c48035054a033421b96d72016033c3ca8f8f19a20f4482682b9017a063a067c629019a191430280cf0bf65be40668485006a0a94067882903120424077418f96d627a2084c07f0c0a035403e40ef845a3d1c487892712aa24fc15f8719034e509410540cf8c0a10dca3496d7090a00d431480cd0c8a121c03f95b5019e0356267934c819f20a40c482a500fe0f4482689690572278449a91ab019e3d1c6e2876e813b055c747404585c20422021c033293d00d62438034806f1a1c6e44035806e00d412280450c6210dc3028043062a1924b0f4043806a1224122803700860274023806b02f2386406a409d808613443188045048a00d404e8a9b03ca181418f8dc51c1a03bc302804309a218c4022803515360c7c7068485085502760218037006a09140228631086e181404e92fb03322a1c18a9491063a1214b858e0d248210ac077c5451ae503564de858b2c59010e01b8035048a12240228631086e181402180d525f62a1c18a8485019a46ac5b2826f08c503562428189013a079437e804700d620a204ed21f0db5010e01b80d300861924306815b0359010e01a8245008a18c421b860525f60c548d58042808f39040f286d8808700d403f9373058900de01a81b903b610dc0228605006e18c401a819900860354077828b031e07b402386050c620114077828f099e2b341778485031200d421b824500fe19840cc82630afe07f404e855d0ad61194a0283f90b8e066c7698ebd1d96168475f419b8336409c8179037205241fc374419b847e074c37d925703361c3c0748fc10126089211fc211043e41120f6c045006e4bec31880d503b603bc147816110c5063e26780450192170206ac037008a2e3a021c437008a181401b91290c6200d412283590086118c3e48245086e01143028037090a076c24480c90e0e18c4077828f02d24fe42b785cd082a15fca4f94a300d64f9a021c4d1006a525c01a84370c0a00dc318819903fa5c3201bc035086e192ca8380370086007c06a86db03be00dc535804281ab0784b8240438be618c4b1e8169050624a201bc1f9006a0114318826308ca0d841bc963d02d2058423e8d9905161be468e86db1a261bd413d840b014647e4382820102b64dbc39c9249241500d6243803500fe09aa01ac035086e00dc668823e806f01fc0228035048a18c421b8605006e5c2c231864b25f6033c00d905b2e9d00de122807f1afa010c06a40358f2a09140228631086e181401b92fb031e00d48e8834a806b063c022803725f601fc12281ed006a011401b92fb031e14ec1be4035806a18c4022828f02d224a20f6c26b0a79063e022803725f600d4318831d1252063c0b4828e831f181401b845d00fe196c0ce81d8806f00d403f805f08be098c23287010e761be401b804f03da0084181965124da366437a931701461b24346818d031e1c140ce873683db191c21b824703da18c418542478df21b6c323863104c611942ae82470906450c043827b02c21c1437a818d0e720844bd242478c8e07b61ea8a54808f4bec1ef8734806b01fc18d80350c8e192c06a801903da0f4a01ac31b01de18c403f84370c0a011c2678479048e00d2023c04707a5091e26781ec848b011412292fb0a6e2882122c5f327a1033e29e8a87008f00645b040458bf6011c2aa8489090e011413c80cf284a4bb4242805f048a5d9c19c4245808a121413c80cf048a091c011942525da09dc53583399542594a18dc0cf047f01fc06ac05f1801011613c823f048e091406a8d21008a05bca4f4279808e091403f84372e164dcc13c82c5a92e2ffa13cd65100723002023c279048a091c01183390bee0d4c11f912304f2091412380230622011c03f84370ee60b14268814e858b09e41228247058a008c19e807c858b01fc1228f3284f3091403f8042808f091413c80450912121c242807f00863c940208075058a011a022c07f086e01e466880452ca109e62fb807f0c0a09e441a831b0bee09e46e48188863717dc03f82790cc23724162d425174d09e624296270d0e01fc0c48279027e509410442798ca209e418d84f084f3194412382450bee18c403f84370c0a0bd40118279031259441628a6302ae0c6c3c3427984f2194431884370fce0c6c3e547e785ea062409f807f17fd1f2e0ae84828f8707944744795808201fc7924787abee57fa3b9c1632bfd1dbe01c87e88b8310dc03f96390b811d36acd8f8e8e6b117c06b4707852e2bf2379d2b106011ae66b58d6d0cb5157e2b2855f1ba11ad6195933484b7096c48d80c311f11a7e2d28cc28d27033451e4667936e0314650464d997e2ec466e46338ca619346e482b3031214846bc462d954635ca312d2370845184e066811c895754bc1ec84ab0f0d17c6016830c8bcf19fc2e845bb865e56222dcc22f1a7e45ea2cbcb452b1d))) (q (ReplayFast.packedGroup 6 0x207a041c01d00c601940c0808310ca21f41618e510e621bac70888dd01ba066e2a08076810703b400e806300ca066c0ea867f048e214440f82ad2dfa5b3c041424780c60194728881d0b4e1bfc42b41d583364e9c55185a510c1066e0c080ed00c6019c03080650e5e1cc43d786eb0b4a4f843b3826b048e397c0ea885903362182135c01d259a21dc70880dd11ad091e551883283ab03b400e806300c2397c0ea88771162384424988d683ab018c0329357034e4f8a0c0c00b00c6019c03287fb102a053c39787af0b4a4f84407876726ae4b340d393e30ff1053e005801d00c601943fd8e510ff9002e00588690016033441d806300ca4f8c0d3835f114a169c479400b803a0604005413d8186256a09cc0c3023d020e42082c3107d020623488be807b5654ba983d4801b058c13d400b827a09ac0a786c704f604f40a786c700c2019c00581611ed1002e033814f00c204f40068f7904f22df4363815f1e8609ac7ba800b01060204137865f08ca220443588a7057e03a42d385be801b09e45be813d029e1b1c135806700c23dd40068489091e055c2158f571ee6141c10588e0801b04f40308067029e1b1c0b08f6916fa057c7a1826b1eea091c2348f6f1bfa3db401e800d25e60eaa01ec6c700c2019c6b082bb070223b41d681390c0e3a52006c06100ce0034040855d0af23d747bb82670a9e07547ac91fd0d4a3d946f18e95007a369213cc067029e018409e8d61057655aa0a7c26b16fa04f413c8a5d029e09ee0b09446829f0aec52e806100ca355c0b08f5f2ad601940308a5d02be3d047b18d57228a053c17d8469048d09e65be941284df197c12388e109ae234a135cb7d027a018c030806502c61b1ca098f44848f21bc46282c310b504f615d8601048e19dc99182470cee033409e8d9900f609ac6e4827904de16a444e426f80c6019c1378e0484f316a444c426f84de16a4411426f8f261ccc9d385a910ad09ae1238677019a04f46cc806300ce09ac43088cb10664e9c3988dc90f223814458426b827a01eca8a806300ce01941e881fd2029091e15d9573027a366433f8dc900f6018c033824710d6234c45388b91c0a1e4c2d4873311d64e9c441883c848f0aecab9813d1b3219fc6e4807b0416074c3ba879d048e22742d388ce848f018c033914709b61e4c3c887330fe60274428886d274e4844218881f052a2102105c06300ce019443a88c90846047c8b88e50827b19fc09e41d380c601943e081d310e2234c728885c83a71f048b6806300ce01948a384b3225a21aa0a7c15f228a1804311936517a904f609e82bb0c02053c32d4181857648340a7cd992c7e055c0fe8d9902be01946bd87c702c6382200ec01d01da125c24980d3029e0ad40c384cd04ae019c032920d0e6e1b343b2414f803a03b424b80d3029e08fc0c087f9289a02fc26091371055060611f8497091a1a2415981d30416060211fd3ad1b31082e300880b00c601840619137059e20243bf86ed1cbd074e265944c8303018c03087ff1136163472f414f803a03b4249849701a6209440180bd048a2162076c0ed1546239a00ec01d0302074c468806300ce033441d81ed116e082c0b988171e6223dc8a387930e66053a105c181003a074c46880cd107607b445b80cd003a06040e988d11076082c47b8f31102e1a74434420b80c6019ca2941d3819a08fc123826b04de074c24a848f0415074e033806304de12c426a84b30bb243ec8a3806104f2126c4628f31251a074c402427989aa019c03284891172281442c85ad274e1cbc3d785a3116909be3c687930f0a1ccc9d393a30ece09bc13c885b0912216213cc43309ae46b4429426f892a2162135c06300ce20942448495104e208421984d725560f643c6881b0f0a0a648d6932f0ecd091e031806700ca38149fe91370f1e0c943d781ed017e1fe415a82471046134c43c80770c8a169441e883327c24bcc3b3424780ce018c9fe832b1042123c96c882707b2206a11fc82b047e22ec24488ab01862174122d1e5274d08fe415868300c6019411f88ab092a222c42e93a727c61cb43978731034e457c3b586eb246e0fdc05b8809048a4ddc46785a511950916268806700c2227420c83eb064a5ad42fa8462847f3e5c42e422da74e2172105c06300ce381487d88a8803b060446f88c9041622f4219806300ce0334259801d0f261ccc9d3842284170dcc244801d023e07b6061913683031cf40c041d38e92210a0cdc49509120db20ccd3a70e621bac1fb41818c8e060440b84c711e616944b388e683030604066883a8303060462c88b68303018c0308e5f0dca1f040a7d3a710d103b62d288f2819721c444080c710e902760be88a0810f0d8c1e440858c4a0472021c035008500fe01f84d100fe02140a9807b086e5c2c0a780ed2632021c04e815b05ea2e1204ec437090e00fc03f808714de017c36d8036810f021401f84d100fe054c03d8489006a00cc0cb949e810b03bc01a8085010e0b82042c085010f021c01b408588be121403f8487007e10dc537805f010e034405b848901de00d430282a5006658dc85a8eef013a0e541c590b9216e10ac23d847727de0214706409d971a30cc60f8aa912b62842043c489007e03bc2438035086e121422f8087054a00ccb1b80ca810f191c2f59241013a1f3404383d10302) (q (ReplayFast.packedGroup 6 0x1e0058006858b002c3cb42b980161a9a157c00b080d0a9e00593148533002c919429580161aea147c00b0d890a2e00586bc8507002c944427f80161a3a13dc00b0fa909e600587d084df002c90b426b8016477a123c62d048e2d2ca0d85a50b5a2c8c0df8b8a848f14fc1488d80848b128401a84a283db05a4a60408f823a363c21140799f360cb45a740038c3e4bd40f6813b048e07b4001813b00f234ac2f3407983da000c03c865d1c6e2f94ada81b5070a023c077838100be0fd4105c17302e22ee2047c1ed1c6e082a001c65d03da04ec0068be5036a03340478245048e09ac001832f0b4a321a135c0cd02760364122c5d716ca0f52047c65d036a0e14322853f048a23b404785e6848b07b409d86770c3e211403f8be52b6a0914123c5a51335091633b861f0b4a19740da8385224a3384656866f06ce321c22f8f4a83db179c32e824703da091411f41ed8a2a19743008645271214fc0da8247070a0d5433b861f25fe348c24683810a42211412694c7019a036432e81b5094e07b434d949700fa2f8c0f541ed931225ec0f68904849b416c6a681fc848f19740da8385092610aa122c65d239a04aa11fc12b0417187c33b85a5041508b697f85c30a2a1732106c171131106d60da812a8417033403b8cd3177a1fac64341ed96263e5c53c41b5836a315455181d598a6169c66d41d3819a571a0dacaa3033f0b041484199801218e43ec91b924f606065ad80758b4e2caa025c075009504ae0958aa319bd053e06193b882571694674412988ea02ba076c64f0cae0bf46ad40dd875211f406e801f2e9209fa06ec3a91be9032e2ee92828107067c08e4067aae6526a032cd09018e33c2031caa3293d018605b813080bb03640c488290e99007602e8b7f0f3e3a02005c00b0b4a00743ec8060803b033439580828017002c00e82e30066019c0318065019623d410687d90e560372033c00b0012019c3dd87db0c79019e06580ed0ece04a4095935700160024033806523ea52148524129801600741718033019603b43b3806300ce019409485270ba617642ed85610fb246e4395878b029e180c0cb9357047e069c15382d909665864157824d030206d440e4181819a20aa0a7c01d00ca23acb0288608253002c00e82e30066032c076876700ce01942d185ad025223ac0a787d90419053e00e806300ca1cac72888608253002c00e82e313cd03b6033806527c22a8c47540cb801600741718033019a01843ec872b0f7256d43b38083019616b43b140cb80ce0194065401d801603b45518009003a04a4a0f8846803b002c076801d11e2169410688f52742053a094c00b01da08340358aa3003a04a4475414fa94e1d9a094d3a125fa1d9a076caa30fb21cac066812901d904ae2d3889e82531cac2d2808281db4ea441940cb8a5e168a041c077274e219200ec061003a1f62030c00b001218f200ec72b019a053a005c0ed0016019c04180cd02520664244801d101220343fc8805025643ea00ec0ed0332122409480cd010600740e98061119221c470886e50f8208b2030c01d025203b40cc848900c60184065887510de135c21981732601032e065812901da0664244806300ce01840ea81811179075603180671c2205dc37286eb22da1d14abc84b083a7018c03380611056207c08e882702ee10cc878419982520334041800b003a018c0338061033220ac40f87f9023a0754218817721e1066609480ed019619dc30f8083003a06640e988ab023e1a7442c41d3a8d623243f588708333020c005806300ce20244018e0502571e4c39993a70ff504a6076849301da018c03381290dca45b43e0812b1c0a12cc219848d115104ae0668083045a20aa094c0cd0106002c0318061025604a4404882b1cbe22aa095c00b003a018c03087fd103e397c43641298016018c0308129019a1fe40f688028197020c005801d00c6019c03080cb11a620644408199117210c4095419981da032c0058819003a220404188d300c6019c0308489118a0606219812b82e243c2065c0cb010603b40318067025623240cc811f03021b948b684b5091222f20c0c0cb0256060400e887500c60184094c1710251066600e844b0415053e40f93a710a104ae0c080ed010604ac0cc8aa3029d06660318067119e381425a88b5090a230a0a7c06300ce16944658e05092622c2095c0ed0016018c03087930dda1ccc551814f0b4a04ac24980cd2605053e00e806300ca21f406ece5110c9032e041800b00c6019c06588191012451c3c98733029d032e00e808301da018c03380610196234c440817721e210c421988b909122312065c083019a00740658e1103a61b92065c083003a018c033881f10e2451c3c986ed07ed020e04180dd019621aa06ec0cb018e108c07686770c3e0374065801d10a23844373819081bb032c00587fa8197002c04180cb01ba206406687f9274e1cac063880d01da19dc30f819081bb020c07680dd0332091424988e0848b0334063811d048a031c06680bd0239066606e806300c2066406680c7023a51b408f41998106018c03088b9048e1cc43758e5f0331091e04193a70331037604180cb01da018c0328e110dca1f049d382ad057a03720eac0cd1049037606e8199819a20f206ece110dda1e9c2cc944681971294005801d00c6032c3fe80cd0332) (ReplayFast.packedGroup 6 0x91a148c2c70e424ad20e3c1c7154633aa0e3c1bd058e15ec0e385a50522033403b8d7301662c8a148c5a5019a01dca038964837b2a8c0e3893b037a1cf400541bd9546071c0de82758b4a09f20dec1c104ea002c551975f038e16b42d28aa7037a2e2a13ac175048f30c455185228383531c00541bd858e48a43f787f10fea46e4391874722f64f3c8f6417595460a42005c1c1001609d41238af2801709d40e0853f15e60a4406685570fb21f5c3f091090f46177c1eb85a5112e30746188077001625942fc8bfb006a14e40de84dd1cca47cc28496e5044205d414a400b95e6033403b83d70aae1f643bb91b9001201ec15d800b17f6503c15c8e7a801714fc1488c31112e2bcc0048035052614e40058c2a83ff13940b681fe85df182c2ab87d722121f648dc806b24f64d0c8b581bf05de06a42e742dd8426026c14a419fa81e067c15cc44d0ae107fe16188da83832a8c34c41a1811a326c0d094c7038106860468c9b091a068404694c7193506860638c8518f610cc0468c9b092e0a440668a2d0c02005455f84bf045e039430e822d0702325c0d0818506ce157c7ec41c18382047c55f808d193619dc2478291057225fc0ff8c3908320b7418589bf00d90b7604691cd19350ae608f808d193619dc0668a2d002a4b0c8dc91cd03220c2a0ffc08d0276326a0e0c11f157e023464d801518f64bd41858e5b167d068655f8291192e068463d40e18366070407091cd0a7e0a4419780cd00ee02344dc875716f103860668077011a07fc5c189b919f20e140e081b3029e05cc36880fd02060b740d481ab1c3a2be4117874901c22d34044832905710b769e583312b7631c20ffc1b3002a4bd20e0c1b3011a473465141b3838203340d9830b011a328c4c1811f02ee036494b81890ab10706066807703660c2c0468ca30cee047c00a8ac3252e16748bd41b3838206cc0668077002a07fc129c54d0a964f2a0ffc677019a07fc03b41b3838219dc0668077002a06cc0ffc9a50fd6254a0d9c0cd00ee03140d941c184a6033403b853f011a33e45ed89b915f205dc33c9687038217e438a874105d60af439384fb02f2339c1a981fe84a7033403b808d002a531c67c8bdb137205dc2fc86790e821e7c17582bd0b3506ceb4e80d903123e7208bc083019a002408e890913ee19e40fa408d811a045a0cfc06b286d039ea3e8bce811b023431a8937093902360d88116802b187c31581170c4e05e4551835301ce031c3149501033e18242f0865d0366094c95f808d018a0b746ac801485bb2bbc65f836519b9094e08b80cd276506ce31581170c3e018a0cfcaa30c3e067ca1440e781ce067e3158117810600ca073c61f0bda039c9e8942881cf039c0cf81b3098a187c313817906a6045c19f41b384a606cc07385ef0c3e18a416e8cc9085e56b43be84510f7e2e0a16ec2530366039c0cf861f0c5217b42f085a5151a0b7421795ad0efa1144062808c85bb4f4465f41b384a6187c31381790c5618a430485ed158a2b4457c842f0a5e2a0c11892d1064a1554296419f833e187c3158ab70b522bbc2f693d0833f187c0cf85ed187e16a40d9419f833e2c4c129419f8c52187c62685a71991039e129861f0c4e05e431586290c1217b4a8080e7033e31fc568822f05ba4b442978cc885bb313419283310aaa32fa0cfc0e70c3e18ac0cf954b156d067e073819f0a7e187ca4f419f8c3e17b40cf81b3a7a2326a0cfc65d033e06d41c282dc833f067c12984d722c5067e073861f17563182073c61f0c525404129862702f218ac30480e706a60d6c0cf811f036633521add50118fe2b44657822f299e1d2c96887750f220c9422880b7018a14344c9419f8c3e189c0bc80e706a618ac0cf871286a714a42978d04833f094c11780e70c3e18a4a80862702f256b43be819f015632249ed8cdc833f067c073c61f0c5217b407342dd8c3e18a424c41b395ce569cad6878d0efa11440d9974084a7187c06685ed27a24eca0e0caf919922e0ca0541858c8a2a740ee411382263c6a041caa30105039e3b48498810719f404182dd0ae502860b096f48107387406680e704a60fc4004865d01420e140da88f10f6e06140e080cd034e121c041418591e218d41ad86370fb246e43bb94670309020e004863701061f648dc878b06a624241b089e284a70fc400480e70cba02841c281b5019a387447887b72b7605bc0d3849111e218d41ad86370fb246e43bb8253030b4adc51640a1a69e18d433e8185014212821b0d68d147500f606686450079039e27f80e686a749eca378a7c81cf0d4c1b08aa3251a23c400496ff0bc2305c073436d8012039e0b781a72486039c57643618cfa0d821a9c67d06a60d86262913d0bc24caa1a9d28d11e22a8c066948286973c3c80180f920c50d0630c894286733e5c08f40459052011218fc5572bb50c765f5949a863718ac03581f4862f0c6c18b8c4886371a4c34f8cbb2cde263c18d8c7d063a529433f8178863b1a7c21a8cba86371a7c65d88730d3e06ec65d43178b4e330a18ac48f0cfe58ba185caa307c50c0e117917b18ba1c5426a871f1d1a4e6a0d0c46503410bee2808bed2e390426084866b0a4a0e641c683171d3d0bd60668a348017002c28840db8016036a177c00b0b110b66005841085a7002c33642278016089a167c00b06dd))))) (q (q (q (ReplayFast.packedGroup 6 0x6f434081030da252dc105c1bd237245ec3bb931d157507ee1c28f8f0b0e07ec74e8d1500be4d645d941fb870a015491292d726cd070ea6380cd038628dc0ca89f3120a05c407b89cb01ca124c5148b1b29764b820e1c48d01ef03340e18aa3041603dc482811d148e05dc001812b03f6272c97588c10e8228dc3bb848f0016122490c8a2881ef070ca63820b038619fc55180f70006187c4cb8ccf15ae167496140f78416070c09580f7132a247411782c712b62fa40de8489131103de09582290386091c56a80f71592122455d85f90e82088a07bc0bd01ed091e0959407041508a61058aa3132e501c56b42238256082c56a891d1f8a29e2105c20b032a07ec54781c31772252c06689f31f5612245d7420b832a07ec54781c315462eec001812b129603344f9830b018a062406c820b05c22c1c1668f9083f7531c0e1c1c3032a2ef42d281db95462eea0e1c1c3154644620e1caa303862d6c2d28b58838703340e18905149a05dc0ca80330012139409586790635070e11881c3034e49ec38d91b90f461d040ed899d02ee3f1438c812b057a0afc56e96b104e5076e93d871d0fc606542ab80328387070c0e3caa32341070e0f3816f038614fc0e3915b26ae0024046800b063e04ac20b87e304ca0b0c272910d0e8e201c4cc82e902fe16bc10a85ab051d070e0eb81db100e265c0e1808d0256169417741c383ae155c3eb9109132e00d44c49215025606d416081c30ec626640f7c5ad0d21076e2ab87e30e8e1f843d18975233e460c38b812a83af065406e855115ad071e004972526ed06565a58194837b02f4061897a832b2a8c0ca81bd010615440958ad7132e182cb4041bd95461cf466e873d11b10656066873d149a1544091caa3148d03de7d595330f3e46e491b8a7881db318c6b28c6881bb098c01940db819a298204dc64d135d016e081814f0da1001e02d80070cae07940fd8007076a5d1a02dc0070c021814707805b01b60ed41d683b31c7238c4717809b093a119437792270ee20f943a740dba706016e30186010c0a5d1c2148427001638fc1aa8e2f0012212a003c05b02d2001a02dc05b01b617942f080dd0b060e1430080ed1a62384c7248deb012608440f78e570aca05e40358af304521642076c361000e13f402d8de10c9e17a432b80dd000e03b40ae937905fa03da076d78706c10376003816301ba345c0768d29000e17842f486570c9e05a40b3815d1a62346c17e80f70512075c0ef81fd0246347a076c0dd1a52001cada80ed05be34b40eb81df02ba058c6988d1f1a36345c0fe812384463492076c6570245037632b80dd01da56d4091c1dd21fa065410240ed81ba001c32b864f02d2057417e80ed038d03de3018601060d0376ba380070cae193c0ed80dd02ba1bcc003815d02ce193c2e585ad00b61094214841509aa03dc0358d8d01f2373a07bc6010c0603dc284879d2212292c15840f78c06180451140dd926e0d6a06dc05b07525d1a02dc05b000e181430080dd1a72002c06d8d35070e03dc6a040db80b61814301835501ba34e40298d29000e193c2e883ed1a7a05a42048d3101b64e1468d405b80b6037600386010c0a5d1c23b85150931016e005800709aa180c300860500b60d5412380dd072a0e2c4258e6d0a2a4d443c440dd8016180c302835501b9016e005805b05250376003860101ee0cc202dc0070c02181402d80dd01ef145425140dd8c0a180425186050c06002c00385171b820374734831306ba16d4a7a8d5d1ade0ca40b481230571037600385171b8214147368e1b01260f5c026840122661db416981691c91016e0058007071e4e0c213851700b639e42048dc71c42013400380db02d2393a02dcdc70c06181418985b501f635c2003c0070c0a180c02d86012e8e06f41aa405bae8e03dc003938500160cfc02d83971b9e002c1cb838b0bc639cc06e80f91b1906f621384a280b74e146de805b052a03e46c1405b8526002a003c33f2e8e180430283a9075e001c7118e631d12378c355871100b64dfca74405b9c46059472987c502b2372a003c3af07520e14300860529d211949bf8165000e385c70d802d060a103c1b5875b0d5a016c04881591b65001e026809306ca103c0038e671cae366c10981bc800f103c0038e451b361d446f14007881e024c109800686cb39747398e490623084c37440f7867e5d1c07b8e3d06ca36dc1888e0f009a0ea4718840f02ca036c7154311867e5d1c301860500164e0c2138355062238ba1b2c15901ef0d84ba3937f0752002c19f80f706230e5c71f40f786c25d1c9bf83a9067e195430186570c9e18146bf8e2f062216d407b86b886c35d1c1adc6010c0a53a219fd7470c021814a74833f2e8e180c300860526fe0ea41ad842706aa34d415b80091a910d6e1d49382867f351469497470c021814a74846508fa34e4029840f067e128c1c283af1a6a366c0b2875b1a62084c147809702b2346a19fc6030c0a10a4213800b06aa091c6a443319cba39841c78d34865337646ee42298f4a1c3c11482e305490ae670d8e491b821f946ae42958c02181423e849e8527015423f8247848e4dec69c424787120e4469a41c78c0618041838e2a8383098457983aa837b1d6c14741758c2a0b348bb401d89b60072005c1c1001606f49d1817515464f620bac175038e) (q (ReplayFast.packedGroup 6 0x15e004805300ae01d405cc0bd26bd01d6003805300ae0acc03a86cf0006132c89d93ad11e2002453e81071b5101d6478836c80af00244788921135a08bc94587d90fae4424003872b0c160acc367893900064aec90882cd2dfa167cb1d405381a6020c4788a61001201dc94587d72212014c08e800705661a1c0418a6113b6169c00187b11439014e06980090d0e020c4788a61139e520c93f87a913c5013600382b50d0e276c99180039546040c02b8bbb000602e4005810300ae0c2c1978075151e2c1c11b80cd2b0a27ca001c10300ae2eec029800302560464066810300ae27cc02980b900160134244848d061616ec0d3835f0629046603a805702062a3c5d780cd13e608bc029849300ea015c0818a8f1772245c58341038e7a014a071c3dd001502e6029848f00a6125c06680530e7a02e41c281b500ae014c5d78bb913e62a3c26e9163020502e61c281b500ae038c08c80b909ba2ee208cc0570232014a071c05700a6038c08cd2d9175d038e1c281b500ae014c05c8bb913e6038c081c4950615038e30a826317fa4c7414280c31f2e1ddc459879f0442142cb7282d102f60bfc15340b9a5b2014a02bc0b900ae038a05cc0cd00ae02e403a89ca8173001c029804d017219fc88d805703a502e6131805300060b8c0268bf91c320f4202bc05700a601345518103017200fc09881810232531c56a418180ea2b5a08cc17d0206013405c803f00ae04c4029848f001619fca638abb2d8e108205cc0750171043e11782c70e3102e602681030172043c26882bb1546015c0c08ac91952256c05b8118830302e40be805709ba1a2c7a48a788173040c55180570cba0b8c029804d199e329c463807515aa2634117813101ca4ad424a8d3b22d21c8439286a10e46002c0d481ab09ce46e43ae87f50e8645eca118e6f05d60ba405c822718a203ec157827f06c60e7208cc5a9031e310a087c05702622aec4448ac882072a8c02684cd00ae092c081810f0b4a0462087cc550207015c08181d480af014c095800300ea015c0298aa3021e1224029812b000632a40c08ccf1cb62d620c0c49300a5043e029812b0006187c0878c85091a030c6549473060504c609882c700a6463c39f9109284616b40368415295d04c616388c7023e2c4cad480c30e2a46e400991090e82508c6d1812785d20bac10f8413012e0b12087c2e300a608fc0878aa3199d043e02982e3047e014c09586770c3e1fac55181a08207013415d84cd0a262d6203ad4c700a7014c0e3804d02562a8404640538206071c0198053009a049c0878b592cde01d2087c12702622a8c0874131824e0334029804d148e59bca7641278b4a014a074d27b046203a2029caa319b6013402984d1020653ec0668bbd0233013415d8b5b0a2601da029c007009a014cba89389023203340e385570fb21ddc8dc804d13be108c0cf8b3a82330604029c1c70aae1f8c3a387d722121f7c3d587d90e5646e403582630c16013408d812709ca4a8c0df9343012e0854209805303e62c440d3927b0231049e0818bbc8233033408c40538586581415685db047a08ec08586e124061e6413c828b0b7a014c2b641258aae1f6439591b900d6182c16181ff0ca2114a08ccaa3038e01ac081804d148e27cc08c95c682474a2c3f187470fae44248b584e526864a8c0df821b012e104c92e4103838e020c09580cd1546040c5238b59021f071c026800919b64a2ca0a95ef0fb202dc0d3872b026253aa081c1c7169623c207bc32f001503a63f187470fb21cacb1992a32f0a5812071c0cd02450136026800b1bc203da02bcaa315ad01360268057154633741e080e3009a065402b8bbf02e206f405e80f703322d7470f812b0177320c31983c480af038c0de80bd01ee141456c80bb024e05c4a2f8e87256618ec5af967f2cfa069c10987d90fae1f84119823503ce1b9c3c086d5250a040c07e86b300ae0164092810f0dba1b8490186cb04fe0bfc14580e906c60b5c273934a824f06540ed40bb81ee141456c80e3037a02f40ca85510b1e155c8de87d90fc21b9c8dc85850daa02ec0d381ab03ce049c0b88b06824f040c02c812d024e01c417386ae837b03345518a4703a64fb407b419981c6013406680f70a0a065458d819913e62934514817115b20234796863b02561f643f088cd28861b9c36a82a101fa028cb33810e833301340cc81bd154633720dec0e3009a06646448e0b16b9066607180f70a0a2b64046812b234659fc3ec81990bf22cea0cccaa329ce3212071c0e3009a26740668905070a06f407b850515b20b540d393ed0331038e02680e3131226744cc80f71546265c2d486910afa25b20decaa303ad038e071848501ed038e026899d019a24140de940f12f5013607b848d009a038c24981fb02e225ec0e18b13298e24720fdc0f7091a01340718493038606541858b13298e2a3a071c195041a2eba026c1c301ee124c0de80cd01b212340ca81fb009a31dc0a786d101fa040c06f805505362b2411794d9064a0e5c7ce8587090101360ca80cd01ee123424980d9038606f40fd85050446013402b80590536082c36887410f0603f407280e3151e2aec48e8f97263a530c956842f0eea1dfc2ed82330dda0a8408786dd0dc6480c13f879b06c60c9c1879623081613ac14582c905d5088e07b84930386) (ReplayFast.packedGroup 6 0x26bc57792c323721d0405596d917a104865b780cd14be08c40ea8003255e2a8464d4015802a0712055ce1d15de033452f8b6f024234148bf8cbf2b6a05e429780ab193600541a081b70e2a522a055ccbf098613240018cf109ae02aa0dbc14d03e608c433e81d9085a569c39682a9057a1364b5d40ab8156033452f823116dd02ae65f861908660d4c2528cf10f6a1d2c0558dad0f1a1e843be800b07722a240228c9b036e45342cb850b0a120c944d7816d082a38045964279817e52f4970427785c6097c5b781d5135e150410641d584c22f4415d81d50cf208fe11f8d0884c3191c26382b504bb1a1c0684065935e09740328b6f0006132405e9237020e5a2c38a817122da2f442428cbf23020484298406584ba14144d780bd00ca2dbc91b871523722c943a08aef106e0fca12ec505135e02f412e864700ca13045b7923723721d0441b819517a109760018b6f19363a0c4d7424d846202f4127871b0f461df43758cf10d3a05cc1fb8003020a0934b589244849b33c40db8c57271d091e1798bd0847f03349ee82e3293e297c5b780b317a108f60628d6682ab0aec0aa420d819a297a0fdc2e509590606265819480eb011403a40499d6a12a47814019830200640f28d22803306040dd8493019a060400c85210a32191434081350476031c24b848d0c3e083402480cd0c8a1a5c0fd81b1049108ee15d92128093006428a84970926002c0668049260608ec2c5887e8477033424980d90c3e14549cd81650a4219aa024c493019a036424b848d00321454024800b04763a8c7d9838b1f6d08ee24980cd01b21a040638181092e123400c85150a42146430f939b0092191409a800b00064bfc16f800d0d3608ec2c5890b13020c5c5898922847703340d08909238224e2024d2ff070100663408497091a00640c086450926125c0058681009204d42658aa30ef501260c08645018e123430f8493041a125c005823b0a8a0d540248697122508ee0dd8180845b151400541818302187c103848d0926031c32282288303123424b84930072031c30f822d298e06140f540198c3e033432294b70415005e00c8017003606041248449015901865518932807b49ec91b81a700c1001e003803c830b001c0c24235800e2c5a119c007151908a6003824c844f001c4464223800e4fba10dc00704b908360038bee8417001c5f941fb800e36520f6c00709dd07a60038b0883b7001c55541d9800e29fa0ebc00710cd0756003932283a7001c1ba41c7800e4e420e1c00727110706003905a801f001c00741bd800e5bc20d5c0072235050e0038142833f001c5074195800e44ea0c5c00723a105ae003925e826b001c6c34121800e44f2068c0070cb502b600385fe808b1254022409b8c3a4e4a022c09b008a56ec0194045819a026c243849101a20114001818b07720b0409080ad24b611c40cf81aa81a3124474c80d1099e0aec06ac00726990346068809b090e011428181c115620352090c42315ce32dc2d98cfc81ab0b840ca40d1808a0d0c0688021024103464b781470136035409a80d115020b8209ac14701aa04fc09a809b0686121c143804502d506561528307217505ae281816a81a303440648a9f028e026c1248045099e121c0ca850305c206f4b5a81c304c22bcc74c83aa83871f4c68941bd81365e820cac0070c8a196c33485fe808b0654a5c8044836b297c5778cf1197e3eac4d740458922026c3ac842509d2462c02241ab9092108a0cfc17329c2249a0cccff920aa03e477e4195832a25bc0cc9624832b06544b7404580660a94022419988720d0c62784cf07de12f406681e8831f09dc6f740ad9482264c34e8b528137026c03584cf0686062c0c780ad000e0d0c04d806b031e062c066875916ca25bc2128487099e2e0422c8041287e02946a985cd03fa15d41ea81d9076e15ac3e1418f8bea192436c87d3270102b60038c4f08c617bc2fe959481372d2c3ac818f0922125424380ad04c2140c4148189068641749e9809b0a9641b2056c18f033218bc05641998eb2001c1a193d3019a133c323890d0872313c212896f008217341bb888d001e0cd20c7c759031e03341a18c4f170218ac267819509fe0f34b2882df2e4106561a18c4f019a07a427f938e831f03343ac8b6507aa062a0a5c1590295060600c801b0a7904c642a945e8257131400141199546014e02980328207023457889591939015e8d1979080a7014c0058057020604ac0b781a7010623c408c816f034e23c48d187d9237204c4a46931115c22acc55f841918b213d4001413182de069ca3789208257040c04188f100ae014c06987f7234604ac3ec91b907d104ae09880030566316404188f1260655f48d187d923721ddc59b92b70256000a098d1a30fae442427a896b2e2104ae0038647098a4472081c05300ae040c1af81a70256488421191a3009b1f5c884804c8257020c4788119a8de2bc2081c05300ae18d404188f102062bc4308863b0fb21ddc634800b0d6a01d464e4103800e014c02b88f10c161a1c58480030c761f5c8848781009a2b84a168a31023e00fc6594075807e128202bc05700ea150c50040b9830e1a241598e7d02c20bf203ac057001223c404180071a0e061c1598aab27125aec00181ed07a231a41df8e7e80af014c47880830012015c57880b91361))) (q (ReplayFast.packedGroup 6 0x5fc3a392a3042a065c418826e824b00f459f8f090615043601e8c9d061628b4086897e8247011408c40878fae44243ec878b010e138c87c85952a7d04364ba8b3e81cf11b40ff80e681db002401e948301da57bc077c46716d902b63428190807b16a401e409d989e000a021c92d015900f60918043013a00f408682bb007e0c8c01b80ef173e2e445cc928b0fae44240928f27172a1374b648b9a824b191c5cd800309c65b2201bc0a1006d043601e85a5013a048c0218b9b18b2033459980030aa2155c3ec878b013a00d401e810d144a285c59789008247010c04e803d019a020c4f78aa1021a2c02021c043007a2a62086c03d0aa205bc5f88556808709d411880ef007a0274a0481a702de2a8401e8d6505c600cc077928b0fc61d1c3eb9109007a027429f8635008616944518c4b16664d0cb1992a3037e139c04b816481df01ac579409d813a2bca06ac7e30e8e1f843d18177233e4d8c17582ed080a0b7204ec0cd013a1694a738076813b02740d3803d0b52155c3ec91b9142a49ec594409d9696155c3ec8777011a00f431a809d00160354001959d061603bc0d185a9188225cc59440ef9696155c3ec8777013a002c06a80032b3a0c2c04680cd007a05bc15d872b237201ac08685a9142a31040ff8b2881ab027401e816f0576076c0ce409d807a05bc15d8b4b011a03346f0809d061616a450a8c41024a2ca204ec03d1696023406685570fc21e8c3ec87770b52035400192b70186027206ac03d169605bc06682bb098e02342d285570fb21cac8dc806b166601dc5cd81ff18e50276512811d013a27ba01ec195001609d457985570fb21cac8dc806b0246169406a803d16a200fc2a38b43065e4d0206ac0d50b4a048c13a824b15e6155c3ec91b9127a264491b8035252d03562d280d5098a191c13a8af30aae1f643f1812d006a02342fc80ef194904b613a85a502462bcc2ab87d923722c145a841238b4a04b413a8af30aae1f648dc81230b0a48dc0ba4123825a2bcc2ab87d90eee065400593db01aa09d48dc806b016e048c93d81b6824702dc091812d032a2bcc0d38df7001626ec16a876303de26ca091c12d15e6155c3ec8777032a002c9ed80d504ea1cac8dc806b036a02dc2d281b7007a49ec4c188130352048c62c8952836f2d0c0ba8c4f064a4d020dac12d15e6155c3ec82752372161491b85a502eb151c49e412d95e6155c3ec8777032a002c9ed80d5098a191c13a91b90fc60f5c0ba85a501de06d405b812d0b0903be5a1826501de0c2a0dac2750b4a035457985570fb246e403583d7189e0c949a081b5025b48dc62c812d161d06d605e827482eb0354579806b0a7e06dc2d2817516f62c3c31580c70cf207d44474175898a191c07740d584ea2bcc2ab87d923721f5c00180d524f606d42a48174836f09d45798557036e1f620dacaf30aae1f648dc827501aa1cac01e8777032a002c001959d036a2bcc2ab87d904ea03540dbd1b9160906d62d28983006a264206ac5a504ea2bcc2ab87d900d6035405b8585034e1f7c0da80350006065400587ab23720f5c5a8824f0c1e176c04382d516f62dcc0db876281ab2bcc03585570fbe06d401a8003032a002c3d583d70d8603542d28b510c1e021c16a8b7b16e61d8c29481b786ce15a206acaf300d6155c3ec8275036a00d42678003032a002c1eb81a70b4a4d045a88325010e55245bd820301a906d657985570fb21ddc0ca800b000656742d28b42833b18d41224195808a065413a8af30aae1f6439591b9007a16940ce858501862d0a0cec547032b3784add804504ea092c06c8af300d606242d292972d3a3e720c8d4b1037d063625b8002830f4e3c00141758c1e0f2a0b2c21504dd04b62ab87e30e8e1f64373806b0259021e3eb878122121f643c5953f09c6021c11091be825b32c40b881fb05d9021e219846b235a021c87c412184c623fc4a340b9aafa2982055c32b00150286050835f017202ac89040b9856a02e4325864905fa462c3e796128173028415a8205033a0d7c17187390db61c04382818d015649241b88e428157191c178964e8143192415a80a103ca452418040a18db6028432485728143192c32382e305e202840ef816500f6080439c86bf244649240b48d1307a209ac205876480cb2a8c03284912cc20a8c0c386890c1a02e4029806280cb598415a84cd030e0a8c344860d019a02e46f0805306aa095c15b873b032901765b7805d1a1204840558065048e2bbc1668bd1030e133415a820d04622b6c390812d193605d42428cbe825b02ac0328bd104c2000c10682cb16dd01960908065041904865b7820d046202ac5e88cf1024226bc0b980bd0d3a093c001824d0e36316463386eb0efa1e8c64d812d266a0f9c054412181562f441068cf116de08c402e8d0904c2000c9578c9b007e32fca708b4b15dd03be159825c8157083402e827705c634245b7825f046202ac65f85310c2a19943f787f523721cac132927b2c0a0be44d740ab96de017413b800305c6342405580ef135e29d4b7940ef80ba08fa055cb6f00ba09dc00184850596326a02ec05d0c56033452f8121135e02f40558bd101de33c45b79237237219e40c840ef819a297c090806480bb033452f812100ba01940da405d81560a940668121036e0af46d080ef00b906de0668a5f0242) (q (ReplayFast.packedGroup 6 0x15e06c807d0aa63d2c20e80571ee23d5426b894880c700f402980410935014e01b861f019a1914ada848f00c6014c2208443007a01fc47685e7130a0724215406384460df2029c0370c3e19e417d4041806e122401b8be52b6a00dc30f84950702002c02e8aa30cf2033400683b10082448c22b976d03b2014c08484952eda116cada8381007a018c2154041819a017401b95b50c3e12540058679007e00f41d8800707022a8c32285e708563cac26783fd007201041fa813b0a3e0cec2c5866a80c70f5c55180cd2246002c01e86790c8a29cc73e81350afe19ac5038729142648bc03986b70e220894108820f204d01060208147044d01768e6803680af047421183391315014e322818b03b900fe01b803f0a3600fc119803700fe00f4206849a807f014c0268037076a00fcada806700ae081c12181ea80af00dc32c81af0372003427f844680a7013401e842a809b179c01b403f806e00fc27f9446807f00f401b861f03b210e421f803f0a36126a01fc0370c3e07640b48161088a0f3c25d8659098e0c7201ec019006f2a8c00440358c3a0692019c4190015002600485a5000900265518087010600240198063006e00f4161803500ba019201ac0530006002401b803300c600f4161805711f600fc24280350099014e00480370066018c01e82c300ea0194066819a809b0134029407580ae191c0e18074810f16a4002404d809a00cc0318009006e4d5404380cf0171015e551803300c6015c02680ad00ca05dc0598003001200dc04684c5007a3f1434587410e8a00fc37387a3087e031c0f840ad8166000c0198063001200dc26382bb032e023401e851304f9015e05980030c8e070c01e827d001200dc019806305860194059800300ae02b4132823d0efe041427691b1007d033e00480370066018c9aa84d5248a00f40828a7a816709f402b82cb00790176059827c800b001402e40c7800a03ca05dc00502f102e600287dc815b00145c14093800a2772046c005293d021e00293f6810700146384065800a26e2031c00517b5015e0028ca280a7001457c404d800a33e201fc005199100f60028b78806f00146884033800a1a1c5518033137202840d5949e8067001401b80331bc233e2019c27d000a00cc01e8002806f001401b803f137100de00280091a2200cc01b93f719f21a1c0058003014237240d5957f194500fe0028033000600dc67c80d300ee00f634e8b78806f0014069807716f200cc0018065137202f4083968b08c2359a019c0050c8e0acc3438aa301a21314a4f40099546002200ac58b00150026002805d002a2f6c33e80090c8a527c019818101c100ce00286f1293d0056551800516f200cc67c8037000a031c001867b019a01dc00489b9002a328a01bc0050176018a019c033000a00244dc805d05c614140d9817716f22be41f08a7b05d60414083874500061e8c4084033800a00244dc805d05c614140d980cf02ee0b7c002862b0cf21c9c139867102f213542d680051992186402e850b293e1e8402287ad00160d5cb3240099546001470c949e800b00240268de1007e00dc0c4803d006605bc0dd851f070a0374828904303be079481b8ed104220c340498004809b046402681b1009a00fc019816f037604642ab87d9007a18ac8dc81a7022e49ec077404d807e00cc0b781bb034e033407640338066048c31a804527da0912023d01d21ba12a486b403f809a4bb40268053007e011c1af403f80ae00cc01f81fd08ae05aa02bc057009a1a1421385c900a60464315862f0b89015e02981190c622d9a01fc033007e015c02680530016109c3a98dbb007234642a2406b8872000a02bc05316cd013602680330c8e014c31a803f03861282026c197000600cc02981190aae00dc066803d290600fc550846d00ae169c5e7804d16d9015e08c8557001600f40438c46808f0464035804680a700dc066803d00660d1c15d804509a2002431e87d901de520c8dc872b1542039a01bc033006e2d2c04180331546048c066816f034e03b2019caa3017200cca7380ad00ae00cc01e830b011a0aec2668b3f2f3603542ab8de100a503563ec87e315b61d1c60a408d80ae00f4066808d01ba2afc0868556815b02b405cc033011a00f40a840ad80ae00cca738125023d015e05c803d015a00cc046868703d2000c890918b052e47fc20a80570b5a1f5c88481030c1613d4b628662817300f40568033011a033405c930323461f64bb295bb02de069c09840ada242378414b8118809b1f648dc80e880670134066803d1546242441880db001201dc06a89f70066169c056948281ab036c44980db15460134066803d0d0e0acc004928b0fc21b5406a82bd2d7606b4a27816d04b24c0c4e781df1f42099c07e40d581b60134551816f01aa0534add8053052e293a06ac00902de079c066803d106224244fb8033015b0354005812d084e02b44f1412d807a03344fb928b0fc61d1c3f087a31062182c08e826904a2105c98692b3059209ba06ac009251603341c28de101aa047206dc08d007a0592026c0cd007a01345518de109c2520a026c08d025a2a8c0669121052e047401e80db009a015a096c0cd007a04b455189e2825b023401e812d02cb2a8c06d412d819a00f40968aa313ed04b630580cd023a00f4161863b2be6233488687e309be) (ReplayFast.packedGroup 6 0x4e408f80191902289c05e81711c3e2ce209cc139019a00a409a830b000e28d456396a507762d1a09cc0cd026a0c2c01485a500ee2b0c94a94e2826b1cf401b40d581aa016a098c0f729b102ee028813101c202ea098cf0f1e1612a475b407980f224c2096c1390239048e044848a815f0024b6e80af08c5037636c873b018e21ea024c0dd0246012409680b3017702ec75c412da1c612a480f404981a6031c02441238246034c0638f0682473c6405990e681bb01446a580d501b903ae0758123218904a60698fc280b7030c02d41258a964da2091c0d32185046605c80b31de5045e0978188822301cc6e4410d8c2a199426a84e3030d040e0358102821302ac8a6410788b204bc002810281df365c9ab835481d703ac06780e11de903ae0778ef680132a8c244800881bb409487b84a921e9032e7508fbd019e3ed205dcf1309523c6205ad0bf1dea03748614005800a431a058cfbb1f7e12a47c540a18252000a049cfad01263e94aef8fa7019e5db474e409381720e047d3408d81ee257203ac0cb22d101c603a818c80a33c743aa8eba8083034c07083328047124c01b4005a19212a480d40019546001424985350001002e9c581110296218a000c005000202ec0058621019a028424a835908be37da007cefd019e434a000c001092a0012000c0050016188497a845708b65974000808d02c6040a000c0050cfe02ec02094b7001600143108489074655840af93ad020a124c00386c10312115c695855d082a10ac0b083d7067a3cac01180b1038259240078051000203aa028c8bf23c22352000cbe1245e000410882250e1e1c3492b923d246201c47af4041800a002c2448493000e2abc360965d07464cbc0c4845f08ae34ac05d855d0f7a024c21580b5000e0b8436b96cd0082077c91780eb00a2000410882250d621c2c7b4923b1ed503ae76d80cf211d02d60c7819f03a603ac05a40bb800a0d24249834f0855024e74880cf1e95001605d8093000a15ec005410380fa063205dc34d00110286b2e81bd0142019a005c3af01760ebc00540f389ba0b1c16d400b8cfe122455180070206098c0798415064a0334360810702120434003800b13ee298408e8a3b058e548405680e50d521fc2005c61b000e08bc005806119663304163817d0baa158cae6400b800e02b40058bd319e6396c5b8400b81ca08bc08b8bc3058e47b414886a90e4a46e43a1875d010a0bac07d800a822f0394117800704c65594b55410d862e340c6768a5b179a137411780e52e6d042600a8317000e098c36f810917b233dc72d8b76821304245e2811d280e37244d1410989ba001c1318ba524fa1fcc3d1850f095e08bc5f44103a98e040c3608107854627ea081c0f30206041c2448aa3000e04245498af1159605f43458a7c8213040c1d78014820f2a8c5708015084a1d7a081c0f3298e2b8c0038af70cfe122418b84dd082a1cf454a8b350f3a4424a928e6481e710a424980bb954602ec00a800481df036c86540ed893e1a04074c49f09f2190a005c39d0015039e1c3800a81c30e3400540dd8716002a06dc38f001503561ca800a80b3016400540d38732002a067c3910015031e1c9800a81730e2400540b3872e002a056c3670015000e25c8002811f12ec001408d897a000a043c4f30005020e263800280fb130c0014075887e000a039c6470005012e0dc804a80df068464e40678c8a2fe2032d38b03d9018e018806e80bb0c840eb405793a602a2029c0c5233901068559017095242b201fc32d0015001e0038029a98e00da00bc3f50015003692084630935001eada803d0cf20334322865d006e2a8c30f803f000601740208053030a005c0038be5001a0ec4114804d082a36c40318385076a10941d7971503d6069c033802909aa05a402b806500e63b5c76e8ed51dbe025c107807480e75c549b780731dc63b94773809700eb10241374073ae2a01cc7598ea72c623ba2039c193012e09bc1128d330e1e0f0c92b8f170ec23c2a032c09100ca01cc03a8217032601f4186826f1a6600b41e180f91ffd01f604880f91fd63f947f384090d2901d603a9071212d01d61868779005a428c2b290a080cb0194039c07300ea01f4b6a802d01f23f5a03ec0f91fa501d6107821880e703e47e8406580ca087410b8211212d0196048806500e642647ee909b08120b3a039c30d01f200b47ef4065812234bc6af9257005a1c3c0be80f904563f8a02bc65d0a1e1e7c3c5805700fa019410b807303ee01d42d39181232630d2039c07d264e020c133807281073f043748fc680fb40dc8179029062240b203ac06505ee085c82b8073a0a61ba481e4065a07217c481d40579d7a3a9475f8eb12c623b12014c02900ae3b2c75884a91d9d015e0328f0f1dd63b8478a8f1d012e1024b8340298cf2187c33982bd2e2a56d401e802900ae024403a807300fa42748578fe92166406410b8193005a028c184407d819a0194033407580ea41f480884a920f501d60488075212241d484a820f0dd101d6066840f00ca09bc107808e80af015c0399035201212a48194073861a1de401685651a95015e82190412052159418b4029807a0334322805705764f5c1048149005201cc818830d207d00a601680291f5d01ce066806700ca424c18690b080cf047421182cb023d019626b817d00c1)))) (q (q (ReplayFast.packedGroup 6 0x20e68c8dfd0092023a001caa3000500460418184800704d400880030936031e00281cf0099024e0a48bfc8007000c008810709a2009c0c986331249000e02c8009000a04641c080030f9e1b040638093209202e482840938012001402c81190702000c3e780c70d82024c7f780b91fe9024e004811900061f3c002805901ea024a063cff10362412a001c009000a01641c0800301ce431406381b281cf016400480e101ce3fd482890c101ea117c04941b39fe242f4825845f036303d47d34119819a0164754912326a6046400180c70539046606680591d52448c9a98009000a36c408c829c8337290c4ea8e5b13d504d60b2819281db01ec11d835e80a705dc02940bf95c2502c659401181da04e46f08381017e00440668023033603642bb815b0f65004601180cd033604d412d8f3d007a5a9405f81391bc206d400881b3036215947fa41b383663fc20dac03921fa078410341b3a16e056c07a904a83633cf4056856701ea351c0304135819a008c0cd80d90272378404940bf819a008c0cd80d90272378401e80932d4a096c1638135017e04ca0cdc0ed027237840d8819b038503b601181391bc203b20d8cde10b6e017a02ac055273e03ba0c8c12d084604741cf811e824304840c88ab8835f135c2718034835b00644c041a982c6558209ac1350805048609a8120834b04d415541a3826a161a033c13500cd00de2998036834304d412a419f806e04d421d419d826a0cea0cdc1350dbd065e09a88d4832b04d445f4193a34e00da0c8c13511fd063e09a91e6831704d42bf4189826a147a0c2d3d7006d060609a86d682ff04d41cd417b826a55920bcc135174905d609a888482df160401b416b891e00da0b4c63f006d0596311803682c7188401b4161826a24520a8c1351789053609a8bce828f04d454b413f826a255a030c13500c104ce09a830a825f04d45cd4125826a27ba091c135172d045e09a88fc822b04d44a74111826a0b82085c1351785041e09a818881f304d44fb40ef826a27fa075c135179903a609a8a9481c704d44e040df826a2a4a06bc1351521034609a8bd2816b04d45ec40a7826a2f2a052c641006d028e09a892a814304d44eb409f826a2c2a044c135161902062a6812480d300644bf4063826a045a02ac1352b2e57a2018c0370536057c0b380a0805f006448140278cfe00da012c13301a1001699780368007009477a80270006001468c80ea800b0334017904f00620094622814100aa145c0ab8005011d015609a8003005e413c0138031004a311424d818902ba041a001c037004a00c462280cd005e413c246800900d204fca1c8157004e050477a90cb01d602cc23b847306fa42fc00180ef012a4b3a018c3a1005f009c06680251dea03ec0e88fa9005e038c0b3847d1a32057c002818728720dea013c135006e03340128ef5091e125c01880550312057408d8081219205647f98c45025e04fc80d8f67092a0e940518027287242fc091838300c61a9431090c7013e190c0858adf1559015601b80cd004a3bd482780fb03a201547d4815f092a52dc05280d90ca2194cac64031819a009477a83b70062413c07d81d1005e3ea2018c037092e12540348aa300620ef2040c0251dea02240488f67209e056409f8c4480d304d406680251dea062406c904f01f63ea2018c0370236009424a80cd1dea037c07c8c45209e04fca1c83451ece0f5c04480271b3e048a012c037019a38ec0128031083e3ea404080b5092e125406b96e92872029c08880691ece051c4764069806e033404080b5092e0094018841f1f52125406b94392dd2029c088806901d1044601b8d230106134c5578c3b000903a601b8025019a00c420f8fa9016a125406b8d79074d02d60128031083e49047d44081806e03340128031083e3ea4004848d091e0364ac086510ca6095a018c135006e0334012904f00623ea404080090c461234247812d007205cc0be84030836190a040c037026a03340188fa901be009482780b50102125c1d983ad1a46432c09690bf218605f40bd830b00c2030c4ff970f051a088416c4081810200da05ac037092a0206a638e02806300dc05296e9092a4902012c037298e00dc0128681091a125c02f976d003642fc2498031218603a41bf40318172432a012c037026a2f940ac815d02b63fcc86490b9004a00e424783ad0102430a012cf67016a0094018805f076642fa05ac1351ece056c85c81890236429c10986b080ab00dc02a80cd01f607447d4802f014a5b746d5848f016902f64768036806b04d401b8bcb0cfe2a8c67994b7019a33ec574811d0a5608bc05e8009197203941ed89a9084600d42198110817b047c07b811f023a04b4a6c4059892a00da00cc0bd0032016409a811f061604540a5c79d221239940a4c5ad02035d7c01b4059800e00a45638019023e02f47d582f4803304d401b80590032033451a8029158e02f448f830a80b3378401480bd00b204d4014830b280e01d65618aa30399016609a80cd0c2a0c2c4e382c701ca05c403a92eb09ce1d0c39f86d30e461aa4884810104e209b4056942300b208e410f827a817b00dc0a480bd1546531c55f4149817a04d41858149280e2a8c03741499546156a05ec0cd017904e62468036817b00dc09c811f091a02f209dc29b006d02f609a80370616) (q (ReplayFast.packedGroup 6 0x320401692b50e461d0c8c78de1023d00b6000800702e900260008025000e2a8c009800902d600b4015802e805b330401180608057030c30d822f085e0394b6d86d10e421e0c07f80fd256a026c237809106d20a6492a848b005600b4ad79430801300040128aa300260024017c133004601ba004c013004a08bc0038aa3018600dc0178cc101a204e401a94d9029e1e7c004402f8026053c5518149000e00a401740378c3608bc21780e5015a5b6c4d340338002001c0148aa315e2037c55f816b159622246f08ae0804b00040038029154600945788013157e05240a7802f8fde05ec9144025800200a403a8027004a354c01489c4804b004c00380f70052030c99a877f0e3a48dc03b8a84804705245d040138052001c0118013023a0154019402182fa1154a5f87770251004e0148007004e4fb400981c70386058c01b80208027000409c8029000e008c017801313aa290c488817104f1004e9f68139154629dc00080290272567c9f6802f1546009400981010b5a001c8a68775221201543314025804600a4003816b1bc204740cd8023023a00a40128281058e00ce6ce804c804b0004011811d005203cc04989c6804700040998025023a2a8c07c8023000e040407785ad051a01840188057022e004426d9186804b000401480e3026600f407781391bc24fb4030812502121dd438f843d0141008e20a804c802301cc008401b800200644c34017a2f61c548848149284500560008133157e03cc63d4013800201e2007c17100b500368bd91b90e821c5488480131b46508c1638126801305f406a8e8a800702cc7ce4001800e00a4004811100460004005800302ba01641c0800d001e136c0ab8186801b00040118505020e1344004815d0006002c08880270702003400784d700e600940c3400f801e434c86e8d150172433a006c02300020334004815d0006002c0b68061062e2b4c5aa8a43231e08dc30d885f0baa0eec3a087450e3204140e580c10e561e8c0c382a90b26142a001c003154605ea001c0090002002c01185050006048402281a502f200541c08107004e39d40d540038002002c0bc802300120f5c00181591ad20164a2c845f1a2a005401981130195000e1eb80230a0a0004005800900b20694019803f08560e0486f400180b2008c026841500120004030819500d90006004804d0002017c00d837b0d82490404e8039001a008c26b800302fa05cc02184d102a9000e831906d01724172000c00d009a00240118111002e117c22d80010cd6000c0af803b0162011c028819501f6135c836400f801e437200bc009002e00340248023022205f40b980610082010c2688065015e135c0cc4043814604fca708160808301040c040178092033400b86fd041501060048195001a0124011806509ae344c020800d00120654011804900ca135c68984d1015e03341a581a52ac2010c22c866b019e02e4783404389a2118c02180c9049101960668073030e040c04e8137046a05ba006c009004614140268aaf00fa01ac0328049019a01cc105800d002e10ac551818b00c7009c0d54041819a082a011c0410046065a020c009019a010403080231972018c08e404180b201040118423022200240668035023a0124038807b016e027455781af219e437405c8e550416434a03dcd67246e041438a9109021901c6004845b08ae0e8c00090d500ca43740d7846900063fea032cdf9013101060118041019a0574032811c8083008c309802300820196af8811100b200d430a80650c2a10cc0d7927921ba436433280e114661fc2032c059006a108c0c381052cee1ccc3fa94db0cc5010626a95f10082029c06b80e522d101060048aaf00d601f426a824b0222019430a86650fde1fd48dc8747010a0bac05b80f508c601640b393a52eda3fec0208ff680cb016401a4063820216b45d08aa3001201dc565405d8032260a025c0ab2b0900c6004816b01ee04ca001c031000501260b48002804317dc02e80668017002c00fc1a30099002e0c1800302762a8c052800b0096002400f83550042597403381aa8043000c025800900162a8c00f80cd014a0d5409d86751a2a058c0638143037a05740ab924b07f5007e0ae80030016029400f84d30a3a174200fc0030096002c09d80a502c6007c215815902ae0084925837904810086033814307f9007e025800b003e055c06680632496012200fc021003e006c0ac884f00c901260388049007235e40a940638012018ca1c924b00e2018c92080488097000c005807b0856126c268813b000e056c0ae804b1a2a551c6fe8457031a06840d781570176023c87b80cf21dd012e001849b027603340b1804b0b62082c116819f001901ee005849b09a2058c0ae808302ae061c03d8003027603341ff85d70772025436182350f9e1b6468e80b90e75020e001815b014a5c240d5404b82ae00e4041822c8017013400180cd01b605140a0816307520ebc0d4804b0016160c0ef950281b7036c0ad87090309036e00180a50356000c09d81630be6019c0ad963d0632160c0f1833680bb0174b1e40c7853e037203bc003027603342d285a9020201342d6841500ee2ad40a393ed15ca0a347458acf0f3e00240a78074800b378402c811e800700a406380050006064c0b28e0313f5023e05d80db01a643b487984a92045) (ReplayFast.packedGroup 5 0x2655180cd0039000e06680088003033455180010016000c0088029009a00c404580670435000600080070012008400e80130052008c0124001800e00a4009801d001200bc00088e315d6030c09e844f001900060178077005e004c00e8009000256846c48ce5021e169469d8413042a025c02780f1050500060228039003a00bc16380f700060444723801103861a8c0004045834e0d7c001402f80260024681802f15ed000600081908087000409640418002199a01fc00106a100f6000811e804f009c6a9403b804e5b1a01cc00106a900de0008c7a806b0004099402d800230f2012c001158100860008ca0803f00046524019800201ba007c0011681000e000800300420d5400980d9001e006406280f701023eca007c00300420074014800f000e004c06185a91232005c4bc400f800200b2001c0010042004c034800312e2012c11780291241000e00080d926060084034800300020364981802106aa00740b8801f1f25000e000801d0012004c055870302e2003c00580028043000401a802527da268400489ab001600740098069260603640c4805b1f3a02cc01040358052000401280690026031400e800727da00d4b43844f0e3601cc095877d017a1144217807f1966538c660403580260074062800715c22bc40bb805316d22b2c03f807300690036a05800c804b00949f68107000200240d680131e7a03640ce80811f3900969f68001004a00b62d2805c804b0074005801301ee00942d282530002269494a8020804b16940098025018a00ae00080d903163e72012c001002626940bf929501b23e7200ec01d004a004c00081330052063c2d28147045e2c4c0168060804b046c015800b004a00c600084d301d900b6000813300625362015c001026600240098089000e00a411880b501d205e430b80c32b52359c2dc89630e2a48c438f86f704e247ec8e096f6804b007401285a5025d00962d4801d803a001c068401d8002004c09980c3001203ac005802b003a530404f91c1010d0076000810b005604cc00480eb0026030c005814f0f3e009400e811501b20624054805b01a63e7200ec01d002100ae0a685a7024500960138de102d6042ca7e80608037001c0b58cc08013004c012822f001200ac01b808d000214a411780070aba00b400d8011038e12ac08f4037804a004c01b80010266001c0148023190204e4026811f082a05d40364037801200ac012802f002500d609580bc805f030c1178130805b00040118132805705ac01280070052004c01680c300560184011819502d6018411780072b32378465c402d800205ac0098025045e001c01481330046))) (q (ReplayFast.packedGroup 3 0x4c740be803a80132a8c000801d00260024061800d027a00ca006c0011546004c6f0816b005202fa004c001154600746f0816b007a003401b4003802e0004001800902d60c5c0078093019a2a8c0a88ced0026010c00a400f806a00f427b800e802f37840004009800603340008013000e0084004804102d60c5c21784510efe1c748bd802915ed002600b800903f2001c0318b56802f2a8c0038d02801b05f426e814b0a1500260008aa3005200240b58de1019a004c003800d00b6030c0a7817d017e1b4407f801514062ba200ac01700ed00360008aa3000b00a40b58005001a005400c400d800216a42d280270059) (q (ReplayFast.packedGroup 2 0x33400e8007002600240018de1001605f4061808116d20044015400d9546000406680130012000c6f0800b007a030c04094a30056109401f4007800e0054007800d00522bea00ac0010012001c0b58c0e801f03340098007001a2c4c00f400d8b4a00260668aa30002001c6f08013003a002467980190036) (ReplayFast.packedGroup 0 0x1154600140008aa3001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39183 : (runProg 6 (evenMask 217) (s39183,get4 s39183 0) p39183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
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
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h84 h86 h93 h108 h116 h117 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u86 (R u84 Z1221 84) 86) 120)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s39183 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4081,(R Z7270 u116 116),(R u1 Z3 1)⟩,⟨(R u86 Z1108 86),Z5352,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u7 Z1981 7),Z5672,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6464,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4467,(R Z7588 u28 28),(R u7 Z309 7)⟩,⟨Z1379,(R (R Z5427 u93 93) u117 117),Z1379,Z1379⟩,⟨Z2233,Z5760,Z2233,Z2233⟩,⟨(R u126 Z3302 126),Z6672,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u44 44),Z4941,(R (R (R u12 Z571 12) u28 28) u44 44),(R (R (R u12 Z571 12) u28 28) u44 44)⟩,⟨(R Z1658 u88 88),(R Z5510 u93 93),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u79 Z2446 79),Z5855,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3519,Z6856,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z787 79),Z5016,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5589,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R Z2662 u116 116),Z6200,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3716,(R Z7051 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4267,(R Z7375 u116 116),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R Z5369 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u56 56),Z5692,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3046 121),(R Z6514 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4535,Z7660,(R u1 Z392 1)⟩,⟨(R u84 Z1435 84),Z5446,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5782,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3339,Z6743,Z3339,Z3339⟩⟩,⟨⟨Z657,Z4960,Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5527 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u108 Z2498 108),Z5976,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3574,Z6885,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z853 65),Z5036,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1844 u44 44),Z5609,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2735,Z6268,Z2735,Z2735⟩,⟨Z3760,(R Z7105 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4319,(R Z7441 u88 88),(R u65 Z66 65)⟩,⟨(R u121 Z1270 121),Z5388,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),Z5716,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u108 Z3116 108),(R (R Z6564 u28 28) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u12 Z454 12),Z4603,(R (R Z7746 u28 28) u116 116),(R u12 Z454 12)⟩,⟨Z1555,Z5468,Z1555,Z1555⟩,⟨(R u126 Z2377 126),Z5806,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3386,(R Z6782 u88 88),Z3386,Z3386⟩⟩,⟨⟨Z691,(R Z4978 u93 93),Z691,Z691⟩,⟨Z1746,(R Z5546 u93 93),Z1746,Z1746⟩,⟨(R u54 Z2561 54),Z6010,(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3615,Z6905,Z3615,Z3615⟩⟩,⟨⟨(R u84 Z906 84),Z5314,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1882,Z5631,Z1882,Z1882⟩,⟨(R Z2850 u56 56),Z6322,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3821,(R Z7191 u88 88),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4399 u93 93),Z7469,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1340,Z5407,Z1340,Z1340⟩,⟨Z2180,Z5736,Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),Z6610,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4671,(R Z7801 u116 116),(R u12 Z496 12)⟩,⟨(R (R Z1601 u87 87) u93 93),Z5488,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2412,(R Z5828 u117 117),Z2412,Z2412⟩,⟨Z3447,Z6815,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4996,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1765,(R Z5566 u93 93),Z1765,Z1765⟩,⟨Z2619,Z6080,Z2619,Z2619⟩,⟨Z3663,Z6975,Z3663,Z3663⟩⟩,⟨⟨(R u84 Z999 84),(R Z5333 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z5653,Z1931,Z1931⟩,⟨(R u121 Z2949 121),Z6400,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3863,(R Z7239 u88 88),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4091,Z7294,(R u1 Z10 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5356,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u7 Z1990 7),(R Z5676 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3018,Z6484,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),Z4479,(R Z7592 u28 28),(R u7 Z335 7)⟩,⟨Z1390,Z5432,Z1390,Z1390⟩,⟨(R u108 Z2271 108),Z5766,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z3306 126),(R Z6702 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z620 u15 15),Z4946,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5514 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5862,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3525,(R Z6861 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5021,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1821,Z5593,Z1821,Z1821⟩,⟨Z2668,Z6212,Z2668,Z2668⟩,⟨Z3733,Z7061,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4281,(R Z7412 u88 88),(R u1 Z37 1)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5374,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u120 Z2073 120),Z5697,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3056 121),(R Z6532 u88 88),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4555,(R (R (R Z7695 u28 28) u88 88) u116 116),(R u65 Z421 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5452,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2310,Z5790,Z2310,Z2310⟩,⟨Z3353,(R Z6754 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4965,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1720,(R Z5532 u93 93),Z1720,Z1720⟩,⟨(R u57 Z2509 57),(R Z5986 u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,Z6889,Z3589,Z3589⟩⟩,⟨⟨Z873,Z5041,Z873,Z873⟩,⟨(R u108 Z1849 108),(R Z5613 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6288 u116 116),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3776,(R Z7132 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4351,(R Z7445 u28 28),(R u65 Z71 65)⟩,⟨(R Z1282 u93 93),Z5392,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2131,Z5720,Z2131,Z2131⟩,⟨(R u126 Z3195 126),Z6574,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z473,Z4623,(R Z7760 u28 28),Z473⟩,⟨Z1562,Z5473,Z1562,Z1562⟩,⟨(R u126 Z2386 126),(R Z5812 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3424,Z6786,Z3424,Z3424⟩⟩,⟨⟨Z696,Z4982,Z696,Z696⟩,⟨Z1753,(R Z5551 u93 93),Z1753,Z1753⟩,⟨(R u54 Z2567 54),(R Z6022 u116 116),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3620,Z6924,Z3620,Z3620⟩⟩,⟨⟨Z932,Z5318,Z932,Z932⟩,⟨Z1894,Z5636,Z1894,Z1894⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z6332,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,⟨Z3830,Z7195,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z247,(R Z4415 u93 93),Z7480,Z247⟩,⟨Z1360,(R Z5413 u117 117),Z1360,Z1360⟩,⟨Z2207,Z5742,Z2207,Z2207⟩,⟨Z3244,Z6630,Z3244,Z3244⟩⟩,⟨⟨(R Z519 u15 15),Z4689,(R Z7810 u116 116),(R Z519 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5493,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2423 u15 15),(R Z5834 u117 117),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3454,(R Z6830 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5001,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1782,(R Z5571 u93 93),Z1782,Z1782⟩,⟨Z2634,(R Z6128 u88 88),Z2634,Z2634⟩,⟨Z3674,Z7003,Z3674,Z3674⟩⟩,⟨⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R Z5338 u93 93),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨(R u54 Z1940 54),Z5657,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u121 Z2953 121),(R Z6412 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3875,(R Z7245 u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4103,(R Z7321 u88 88),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),Z5361,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z5681,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3022 57),(R (R Z6496 u28 28) u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4489,Z7609,(R u7 Z339 7)⟩,⟨Z1421,Z5436,Z1421,Z1421⟩,⟨(R u108 Z2279 108),(R Z5770 u117 117),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3322,Z6715,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z626 79),Z4951,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1689 65),(R Z5519 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5871 u117 117),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3550,(R Z6867 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z821 1),(R Z5025 u117 117),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1828,Z5599,Z1828,Z1828⟩,⟨(R (R Z2689 u20 20) u56 56),Z6232,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3739,Z7073,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4289,Z7416,(R u1 Z42 1)⟩,⟨(R u57 Z1242 57),(R Z5378 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2089 57),(R Z5704 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3060 121),(R Z6542 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4567,(R Z7715 u88 88),(R u65 Z430 65)⟩,⟨(R u126 Z1539 126),Z5457,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5795,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3373,Z6764,Z3373,Z3373⟩⟩,⟨⟨Z680,(R Z4969 u93 93),Z680,Z680⟩,⟨Z1729,(R Z5537 u93 93),Z1729,Z1729⟩,⟨(R u57 Z2524 57),Z5994,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,Z6893,Z3595,Z3595⟩⟩,⟨⟨(R u84 Z892 84),Z5046,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1857,Z5619,Z1857,Z1857⟩,⟨Z2837,Z6304,Z2837,Z2837⟩,⟨Z3793,Z7146,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4371 u93 93),(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5397,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5725,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3202 126),Z6584,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z485,Z4643,Z7777,Z485⟩,⟨(R Z1574 u15 15),Z5479,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u126 Z2393 126),Z5818,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3433,(R Z6791 u116 116),Z3433,Z3433⟩⟩,⟨⟨Z702,Z4986,Z702,Z702⟩,⟨Z1757,(R (R Z5555 u93 93) u117 117),Z1757,Z1757⟩,⟨(R u54 Z2579 54),Z6040,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3642,Z6937,Z3642,Z3642⟩⟩,⟨⟨(R Z941 u20 20),Z5322,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z5641,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120),(R Z6344 u116 116),(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u88 88) u116 116) u118 118) 120)⟩,⟨Z3840,Z7215,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z270 u22 22),Z4439,(R Z7567 u88 88),(R Z270 u22 22)⟩,⟨(R Z1364 u28 28),(R Z5419 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2214 u44 44),(R Z5748 u117 117),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3259,Z6644,Z3259,Z3259⟩⟩,⟨⟨(R u79 Z538 79),Z4707,(R Z7825 u116 116),(R u79 Z538 79)⟩,⟨Z1638,Z5498,Z1638,Z1638⟩,⟨Z2430,Z5841,Z2430,Z2430⟩,⟨Z3491,(R Z6840 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z770 12),Z5006,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1791,(R Z5576 u93 93),Z1791,Z1791⟩,⟨Z2652,Z6150,Z2652,Z2652⟩,⟨Z3691,Z7019,Z3691,Z3691⟩⟩,⟨⟨(R (R (R u84 Z1022 84) u88 88) u116 116),Z5342,(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1957,Z5662,Z1957,Z1957⟩,⟨(R u121 Z2957 121),Z6424,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3883,(R Z7250 u28 28),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4119,(R Z7350 u88 88),(R u65 Z22 65)⟩,⟨(R u7 Z1143 7),Z5365,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z5687,Z2041,Z2041⟩,⟨(R u57 Z3032 57),(R Z6504 u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4515,(R Z7636 u88 88),(R u7 Z343 7)⟩,⟨Z1427,Z5441,Z1427,Z1427⟩,⟨(R u108 Z2289 108),(R Z5775 u117 117),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3328,Z6733,Z3328,Z3328⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4955,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1698 65),(R Z5523 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u108 Z2491 108),Z5968,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3566,Z6875,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z845 65),Z5031,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1837,Z5603,Z1837,Z1837⟩,⟨(R u54 Z2725 54),Z6248,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3756,Z7077,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4299 u117 117),(R Z7423 u88 88),(R u65 Z62 65)⟩,⟨(R u57 Z1250 57),Z5383,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2115 121),Z5711,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6550 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z443 12),Z4587,(R Z7736 u28 28),(R u12 Z443 12)⟩,⟨(R u126 Z1545 126),Z5463,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2344,Z5801,Z2344,Z2344⟩,⟨Z3380,Z6774,Z3380,Z3380⟩⟩,⟨⟨Z685,(R Z4973 u93 93),Z685,Z685⟩,⟨Z1740,(R Z5542 u93 93),Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6002,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z6898,Z3610,Z3610⟩⟩,⟨⟨(R u86 (R u84 Z902 84) 86),(R Z5052 u117 117),(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1871,Z5625,Z1871,Z1871⟩,⟨Z2842,(R Z6312 u28 28),Z2842,Z2842⟩,⟨Z3803,Z7158,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4383 u93 93),Z7461,(R u12 Z159 12)⟩,⟨Z1328,Z5402,Z1328,Z1328⟩,⟨(R u108 Z2166 108),Z5731,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3209 126),(R Z6596 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4653,Z7788,(R Z489 u76 76)⟩,⟨(R u79 Z1585 79),Z5483,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2403,Z5823,Z2403,Z2403⟩,⟨Z3441,(R Z6808 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z4992,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1761,(R Z5560 u93 93),Z1761,Z1761⟩,⟨(R Z2611 u118 118),(R Z6060 u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3649,Z6953,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z947 84),(R Z5328 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,Z5646,Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z6374,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3859,Z7220,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u86 Z292 86),Z4451,(R Z7579 u88 88),(R u86 Z292 86)⟩,⟨Z1370,(R Z5423 u93 93),Z1370,Z1370⟩,⟨(R u108 Z2222 108),Z5754,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6654,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u12 Z551 12),Z4937,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1654 u88 88),(R Z5504 u117 117),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u79 Z2437 79),(R Z5848 u117 117),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3501,Z6849,Z3501,Z3501⟩⟩,⟨⟨(R u12 Z775 12),Z5011,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1805,(R (R Z5582 u93 93) u117 117),Z1805,Z1805⟩,⟨Z2658,Z6184,Z2658,Z2658⟩,⟨Z3710,Z7026,Z3710,Z3710⟩⟩,⟨⟨(R Z1047 u22 22),Z5347,(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨(R Z1971 u118 118),Z5667,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2961 121),Z6448,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4059,Z7262,Z4059,Z4059⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4083,Z7275,(R u1 Z4 1)⟩,⟨(R u86 Z1119 86),Z5353,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u7 Z1984 7),Z5673,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6468,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),Z4473,(R Z7589 u28 28),(R u7 Z310 7)⟩,⟨Z1384,(R Z5429 u93 93),Z1384,Z1384⟩,⟨Z2241,Z5761,Z2241,Z2241⟩,⟨(R u126 Z3303 126),Z6680,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4942,(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1659,(R Z5511 u93 93),Z1659,Z1659⟩,⟨(R Z2448 u103 103),Z5856,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3521,Z6857,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z788 79),(R Z5017 u117 117),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5590,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R Z2663 u116 116),Z6202,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3718,Z7053,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4271,(R Z7381 u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5371,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2067,Z5693,Z2067,Z2067⟩,⟨(R u121 Z3047 121),(R Z6522 u88 88),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4537 u117 117),(R Z7665 u116 116),(R u1 Z398 1)⟩,⟨(R u84 Z1438 84),Z5447,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 (R Z2294 u76 76) 108),(R Z5784 u117 117),(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3341,(R Z6746 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z663,Z4961,Z663,Z663⟩,⟨Z1706,(R (R Z5528 u93 93) u117 117),Z1706,Z1706⟩,⟨(R u108 Z2499 108),Z5980,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3575,Z6886,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z854 65),Z5037,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1845,Z5610,Z1845,Z1845⟩,⟨(R Z2745 u61 61),Z6272,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3762,(R Z7128 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4335,(R (R Z7442 u88 88) u116 116),(R u65 Z68 65)⟩,⟨(R u121 Z1271 121),Z5389,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),Z5717,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3119 u116 116),(R Z6568 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4607 u117 117),(R Z7749 u28 28),(R u12 Z456 12)⟩,⟨Z1557,(R Z5469 u117 117),Z1557,Z1557⟩,⟨(R u126 Z2380 126),(R Z5807 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3388,(R Z6783 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z692,Z4979,Z692,Z692⟩,⟨Z1749,(R (R Z5547 u93 93) u117 117),Z1749,Z1749⟩,⟨Z2563,Z6012,Z2563,Z2563⟩,⟨Z3616,Z6911,Z3616,Z3616⟩⟩,⟨⟨(R u86 Z908 86),Z5315,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1885,Z5632,Z1885,Z1885⟩,⟨(R u120 Z2856 120),Z6324,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3823,(R Z7192 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4403 u93 93),Z7471,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1341,(R Z5408 u117 117),Z1341,Z1341⟩,⟨Z2187,Z5737,Z2187,Z2187⟩,⟨(R (R Z3233 u61 61) u64 64),Z6618,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4673,Z7803,(R u12 Z497 12)⟩,⟨Z1606,Z5489,Z1606,Z1606⟩,⟨Z2413,Z5830,Z2413,Z2413⟩,⟨Z3449,(R Z6818 u88 88),Z3449,Z3449⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4997,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1767,(R Z5567 u93 93),Z1767,Z1767⟩,⟨Z2620,Z6084,Z2620,Z2620⟩,⟨Z3668,Z6979,Z3668,Z3668⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5334 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u54 Z1934 54),Z5654,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2950 121),Z6404,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3864,(R Z7240 u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4093,(R Z7297 u28 28),(R u1 Z12 1)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5357,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R u7 Z1992 7),Z5678,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3019 57),(R Z6488 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4483,(R Z7594 u28 28),(R u7 Z336 7)⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨(R u108 Z2273 108),Z5767,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3318,(R Z6704 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z621 u15 15),Z4947,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u1 Z1677 1),(R Z5515 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5864 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3545,Z6863,Z3545,Z3545⟩⟩,⟨⟨Z811,Z5022,Z811,Z811⟩,⟨Z1822,(R Z5594 u117 117),Z1822,Z1822⟩,⟨Z2669,Z6224,Z2669,Z2669⟩,⟨Z3735,(R Z7066 u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4283,(R Z7413 u28 28),(R u1 Z38 1)⟩,⟨(R (R (R Z1208 u20 20) u22 22) u56 56),Z5375,(R (R (R Z1208 u20 20) u22 22) u56 56),(R (R (R Z1208 u20 20) u22 22) u56 56)⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z5698 u117 117),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u121 Z3057 121),(R Z6534 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4559,(R Z7699 u88 88),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5453,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2313,Z5791,Z2313,Z2313⟩,⟨Z3357,Z6757,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4966 u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1723,(R Z5534 u93 93),Z1723,Z1723⟩,⟨(R u57 Z2512 57),(R Z5988 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z6890 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z884,Z5042,Z884,Z884⟩,⟨Z1851,Z5615,Z1851,Z1851⟩,⟨(R (R u54 (R Z2795 u22 22) 54) u56 56),Z6292,(R (R u54 (R Z2795 u22 22) 54) u56 56),(R (R u54 (R Z2795 u22 22) 54) u56 56)⟩,⟨Z3784,(R Z7134 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z87,(R Z4353 u117 117),(R Z7446 u28 28),Z87⟩,⟨Z1288,(R Z5393 u117 117),Z1288,Z1288⟩,⟨Z2136,(R Z5721 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3198 126),Z6576,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z476,Z4627,(R (R Z7761 u28 28) u116 116),Z476⟩,⟨Z1564,Z5475,Z1564,Z1564⟩,⟨(R u126 Z2388 126),(R Z5813 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3425,Z6787,Z3425,Z3425⟩⟩,⟨⟨Z699,Z4983,Z699,Z699⟩,⟨Z1754,(R Z5552 u93 93),Z1754,Z1754⟩,⟨(R u54 Z2572 54),(R Z6024 u116 116),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3621,Z6925,Z3621,Z3621⟩⟩,⟨⟨Z935,Z5319,Z935,Z935⟩,⟨Z1902,Z5637,Z1902,Z1902⟩,⟨(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),Z6338,(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2926 u88 88) u116 116) u118 118) 120)⟩,⟨Z3833,Z7197,Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z265,(R Z4419 u93 93),(R Z7481 u116 116),Z265⟩,⟨Z1361,(R Z5414 u117 117),Z1361,Z1361⟩,⟨(R Z2210 u44 44),(R Z5743 u117 117),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3254,Z6632,Z3254,Z3254⟩⟩,⟨⟨(R u79 Z531 79),Z4691,(R Z7815 u116 116),(R u79 Z531 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2425 u15 15),Z5837,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3456,(R Z6836 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z754 79),Z5002,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1787,(R Z5572 u93 93),Z1787,Z1787⟩,⟨Z2635,(R Z6130 u28 28),Z2635,Z2635⟩,⟨Z3675,Z7006,Z3675,Z3675⟩⟩,⟨⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R Z5339 u93 93),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨(R Z1946 u46 46),Z5658,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2954 121),Z6414,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3880,(R (R Z7246 u88 88) u116 116),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4105 u117 117),(R Z7322 u28 28),(R u1 Z17 1)⟩,⟨(R u7 Z1137 7),Z5362,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5683 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),(R Z6498 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4491,Z7615,(R u7 Z340 7)⟩,⟨(R u84 Z1422 84),Z5437,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u108 Z2280 108),Z5772,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3325,Z6716,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z629 79),(R Z4952 u93 93),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1692 65),(R Z5520 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2481 108),Z5960,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3551,Z6869,Z3551,Z3551⟩⟩,⟨⟨(R u1 Z823 1),Z5027,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1830,Z5600,Z1830,Z1830⟩,⟨(R u54 Z2720 54),Z6236,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3741,Z7074,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4291,Z7417,(R u1 Z43 1)⟩,⟨(R u57 Z1244 57),Z5380,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2095 57),Z5707,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3069,(R Z6544 u28 28),Z3069,Z3069⟩⟩,⟨⟨(R u65 Z431 65),Z4571,(R Z7720 u88 88),(R u65 Z431 65)⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5458,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5796,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3375,(R Z6768 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z681,(R Z4970 u93 93),Z681,Z681⟩,⟨Z1734,(R (R Z5538 u93 93) u117 117),Z1734,Z1734⟩,⟨(R u121 Z2535 121),Z5996,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,Z6894,Z3596,Z3596⟩⟩,⟨⟨(R u84 Z894 84),(R Z5047 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 Z1859 108),Z5620,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2838,(R Z6306 u88 88),Z2838,Z2838⟩,⟨Z3794,(R Z7150 u116 116),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4375 u93 93),Z7453,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5398,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5726,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3203 126),Z6590,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z486,Z4647,Z7779,Z486⟩,⟨(R Z1577 u15 15),Z5480,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u126 Z2394 126),(R Z5819 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3434,Z6792,Z3434,Z3434⟩⟩,⟨⟨Z703,(R Z4987 u117 117),Z703,Z703⟩,⟨Z1758,(R Z5557 u93 93),Z1758,Z1758⟩,⟨(R Z2584 u58 58),Z6044,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3644,Z6938,Z3644,Z3644⟩⟩,⟨⟨(R Z942 u20 20),(R Z5323 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5642,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z2939 57),Z6348,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3841,(R Z7216 u88 88),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R Z271 u22 22),Z4441,(R Z7568 u28 28),(R Z271 u22 22)⟩,⟨(R Z1365 u28 28),(R Z5420 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2217 108),(R Z5749 u117 117),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3260,(R Z6646 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4715 u117 117),(R Z7830 u116 116),(R (R Z543 u67 67) u76 76)⟩,⟨Z1639,(R Z5499 u117 117),Z1639,Z1639⟩,⟨(R u79 Z2431 79),Z5842,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3495,(R Z6841 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z771 12),Z5007,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1793,(R (R Z5577 u93 93) u117 117),Z1793,Z1793⟩,⟨Z2655,Z6160,Z2655,Z2655⟩,⟨Z3696,Z7022,Z3696,Z3696⟩⟩,⟨⟨Z1023,Z5344,Z1023,Z1023⟩,⟨Z1961,Z5664,Z1961,Z1961⟩,⟨(R u121 Z2958 121),Z6428,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3885,(R Z7252 u28 28),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4255,(R Z7357 u28 28),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),Z5366,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z5688,Z2052,Z2052⟩,⟨(R u57 Z3033 57),(R Z6506 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4519,(R Z7637 u88 88),(R u7 Z344 7)⟩,⟨(R u84 Z1429 84),Z5443,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5777,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3331,(R Z6737 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z652,Z4956,Z652,Z652⟩,⟨(R u65 Z1700 65),(R Z5524 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u108 Z2493 108),Z5970,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3569,(R Z6876 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z847 65),(R Z5032 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1839 u44 44),(R Z5604 u117 117),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u54 Z2726 54),(R Z6252 u88 88),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3757,Z7079,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4307,Z7426,(R u65 Z63 65)⟩,⟨(R u57 Z1253 57),Z5384,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2117 121),Z5712,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6552 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z446,Z4591,(R Z7738 u28 28),Z446⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5465,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2345,Z5802,Z2345,Z2345⟩,⟨Z3382,(R Z6777 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z686,(R Z4974 u93 93),Z686,Z686⟩,⟨Z1741,(R Z5543 u93 93),Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6004,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,(R Z6899 u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u86 (R u84 Z903 84) 86),(R Z5053 u117 117),(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1873,Z5626,Z1873,Z1873⟩,⟨Z2843,Z6316,Z2843,Z2843⟩,⟨Z3805,(R Z7161 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4387 u93 93),Z7462,(R Z164 u20 20)⟩,⟨Z1336,Z5403,Z1336,Z1336⟩,⟨(R u108 Z2173 108),Z5732,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6600,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z490 u76 76),Z4655,(R Z7789 u116 116),(R Z490 u76 76)⟩,⟨Z1586,(R Z5484 u117 117),Z1586,Z1586⟩,⟨Z2404,(R Z5824 u117 117),Z2404,Z2404⟩,⟨Z3443,Z6809,Z3443,Z3443⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z4993,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1762,(R (R Z5562 u93 93) u117 117),Z1762,Z1762⟩,⟨(R (R Z2612 u116 116) u118 118),Z6068,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3651,(R Z6961 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u84 Z952 84),(R Z5329 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1927 54),(R Z5648 u117 117),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u57 Z2946 57),Z6380,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3860,(R Z7225 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u86 Z293 86),(R Z4453 u117 117),(R Z7582 u88 88),(R u86 Z293 86)⟩,⟨Z1372,(R Z5424 u93 93),Z1372,Z1372⟩,⟨(R u108 Z2223 108),Z5755,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z3293 126),Z6656,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4938 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1655,(R Z5505 u117 117),Z1655,Z1655⟩,⟨Z2439,(R Z5849 u117 117),Z2439,Z2439⟩,⟨Z3503,Z6851,Z3503,Z3503⟩⟩,⟨⟨(R u12 Z776 12),Z5013,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5583 u93 93) u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2659,Z6188,Z2659,Z2659⟩,⟨Z3712,(R Z7042 u88 88),Z3712,Z3712⟩⟩,⟨⟨Z1049,(R Z5348 u117 117),Z1049,Z1049⟩,⟨(R Z1974 u118 118),(R Z5668 u117 117),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2962 121),(R Z6452 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4067 u93 93),(R Z7263 u116 116),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4087,(R Z7276 u116 116),(R u1 Z6 1)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),Z5354,(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨(R u7 Z1986 7),Z5674,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6472,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4475,(R Z7590 u28 28),(R u7 Z316 7)⟩,⟨Z1388,(R Z5430 u93 93),Z1388,Z1388⟩,⟨(R u108 Z2269 108),Z5762,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6684 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z599,Z4944,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z5512 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5858 u117 117),Z2454,Z2454⟩,⟨Z3522,Z6858,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z794 79),Z5019,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1818,Z5591,Z1818,Z1818⟩,⟨(R Z2664 u116 116),Z6204,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3719,(R Z7058 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z35,Z4275,(R Z7390 u116 116),Z35⟩,⟨(R (R (R Z1205 u20 20) u22 22) u56 56),Z5372,(R (R (R Z1205 u20 20) u22 22) u56 56),(R (R (R Z1205 u20 20) u22 22) u56 56)⟩,⟨(R u120 Z2068 120),(R Z5694 u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z3048 121),(R Z6524 u88 88),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4547,(R Z7676 u116 116),(R u65 Z415 65)⟩,⟨(R Z1443 u76 76),Z5448,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2295,(R Z5785 u117 117),Z2295,Z2295⟩,⟨Z3351,Z6749,Z3351,Z3351⟩⟩,⟨⟨(R Z673 u30 30),(R Z4962 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1712,(R Z5530 u93 93),Z1712,Z1712⟩,⟨Z2504,Z5982,Z2504,Z2504⟩,⟨Z3577,Z6887,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z856 65),(R Z5038 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1846 108),Z5611,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6276,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3763,(R Z7129 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4345,(R Z7443 u88 88),(R u65 Z69 65)⟩,⟨(R u121 Z1276 121),Z5390,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5718,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6570,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z459,Z4619,(R (R Z7752 u28 28) u116 116),Z459⟩,⟨Z1558,Z5471,Z1558,Z1558⟩,⟨(R u126 Z2382 126),Z5809,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3390,Z6784,Z3390,Z3390⟩⟩,⟨⟨Z693,Z4980,Z693,Z693⟩,⟨Z1750,(R Z5549 u93 93),Z1750,Z1750⟩,⟨Z2564,Z6018,Z2564,Z2564⟩,⟨Z3618,Z6920,Z3618,Z3618⟩⟩,⟨⟨Z910,Z5316,Z910,Z910⟩,⟨Z1888,Z5633,Z1888,Z1888⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6328,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,⟨Z3824,Z7193,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4407 u93 93) u117 117),(R Z7472 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1355,Z5410,Z1355,Z1355⟩,⟨Z2189,Z5738,Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),Z6620,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4675,(R Z7806 u116 116),(R u12 Z503 12)⟩,⟨Z1614,(R Z5490 u117 117),Z1614,Z1614⟩,⟨Z2415,Z5831,Z2415,Z2415⟩,⟨Z3451,Z6822,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4998 u117 117),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1768,(R (R Z5568 u93 93) u117 117),Z1768,Z1768⟩,⟨Z2623,Z6092,Z2623,Z2623⟩,⟨Z3670,(R Z6986 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u84 Z1010 84),(R Z5335 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u54 Z1936 54),Z5655,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u121 Z2951 121),(R Z6408 u88 88),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3866,(R Z7241 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4095,Z7299,(R u1 Z13 1)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),Z5358,(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨(R u7 Z1993 7),Z5679,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3020 57),Z6492,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4485,(R (R Z7595 u28 28) u116 116),(R u7 Z337 7)⟩,⟨Z1392,Z5434,Z1392,Z1392⟩,⟨(R u108 Z2274 108),Z5768,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3319,Z6708,Z3319,Z3319⟩⟩,⟨⟨(R Z623 u15 15),(R Z4948 u117 117),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u1 Z1678 1),(R Z5516 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5865 u117 117),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3546,Z6864,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),Z5023,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,Z5596,Z1824,Z1824⟩,⟨Z2674,(R Z6226 u116 116),Z2674,Z2674⟩,⟨Z3737,(R Z7071 u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4285,Z7414,(R u1 Z39 1)⟩,⟨Z1235,Z5376,Z1235,Z1235⟩,⟨Z2083,Z5701,Z2083,Z2083⟩,⟨(R u121 Z3058 121),(R Z6536 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4561,(R Z7702 u88 88),(R u65 Z427 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5454,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5792 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3359,Z6759,Z3359,Z3359⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4967 u93 93),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1724,(R Z5535 u93 93),Z1724,Z1724⟩,⟨(R u57 Z2516 57),(R Z5990 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,(R Z6891 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5043 u117 117),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u108 Z1853 108),Z5616,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2825,Z6296,Z2825,Z2825⟩,⟨Z3787,(R (R Z7135 u28 28) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4355 u117 117),(R Z7447 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5395,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2145,Z5723,Z2145,Z2145⟩,⟨(R u126 Z3199 126),Z6580,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z483,Z4631,(R (R Z7766 u28 28) u116 116),Z483⟩,⟨Z1566,Z5476,Z1566,Z1566⟩,⟨(R u126 Z2390 126),Z5816,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3427,Z6788,Z3427,Z3427⟩⟩,⟨⟨Z700,Z4984,Z700,Z700⟩,⟨Z1755,(R Z5553 u93 93),Z1755,Z1755⟩,⟨(R u54 Z2573 54),Z6030,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3633,Z6926,Z3633,Z3633⟩⟩,⟨⟨(R Z938 u20 20),Z5320,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1919 u69 69) u103 103),Z5638,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120),Z6340,(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u88 88) u116 116) u118 118) 120)⟩,⟨Z3835,(R Z7200 u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4431,(R Z7486 u116 116),(R Z268 u22 22)⟩,⟨(R Z1362 u28 28),Z5417,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2212 u44 44),Z5745,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3255,Z6634,Z3255,Z3255⟩⟩,⟨⟨(R u79 Z532 79),(R Z4695 u117 117),(R Z7821 u116 116),(R u79 Z532 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5495 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2426 u15 15),Z5838,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3458,(R (R Z6837 u88 88) u116 116),Z3458,Z3458⟩⟩,⟨⟨Z758,Z5004,Z758,Z758⟩,⟨Z1788,(R (R Z5573 u93 93) u117 117),Z1788,Z1788⟩,⟨Z2637,(R Z6132 u28 28),Z2637,Z2637⟩,⟨Z3689,Z7010,Z3689,Z3689⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5340,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1951,(R Z5659 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2955 121),Z6416,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3881,(R Z7248 u28 28),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4107 u117 117),Z7337,(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),Z5363,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z5685,Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z6500 u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4495,(R Z7630 u116 116),(R u7 Z341 7)⟩,⟨Z1424,Z5438,Z1424,Z1424⟩,⟨(R u108 Z2282 108),Z5773,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3326,Z6725,Z3326,Z3326⟩⟩,⟨⟨Z632,Z4953,Z632,Z632⟩,⟨(R u65 Z1694 65),(R Z5521 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2485 108),Z5964,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,Z6871,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z840 65),Z5029,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1831,Z5601,Z1831,Z1831⟩,⟨(R u54 Z2722 54),Z6240,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3752,Z7075,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4295,Z7420,(R u1 Z44 1)⟩,⟨(R u57 Z1245 57),Z5381,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2097 57),Z5708,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3071,(R Z6546 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z436,(R Z4575 u117 117),(R Z7733 u28 28),Z436⟩,⟨(R u126 Z1542 126),(R Z5460 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2321 u61 61),(R Z5798 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3376,Z6771,Z3376,Z3376⟩⟩,⟨⟨Z683,(R Z4971 u93 93),Z683,Z683⟩,⟨Z1736,(R Z5540 u93 93),Z1736,Z1736⟩,⟨(R u121 Z2541 121),Z5998,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,Z6895,Z3608,Z3608⟩⟩,⟨⟨Z899,Z5049,Z899,Z899⟩,⟨(R u108 Z1862 108),(R Z5621 u117 117),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2839,(R Z6308 u88 88),Z2839,Z2839⟩,⟨Z3795,Z7153,Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z141,(R Z4377 u93 93),Z7458,Z141⟩,⟨Z1317,(R Z5399 u117 117),Z1317,Z1317⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5728 u117 117),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6592,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4649,(R Z7780 u116 116),(R Z487 u76 76)⟩,⟨(R Z1578 u15 15),Z5481,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2401,Z5821,Z2401,Z2401⟩,⟨Z3437,Z6806,Z3437,Z3437⟩⟩,⟨⟨Z704,Z4989,Z704,Z704⟩,⟨Z1759,(R Z5558 u93 93),Z1759,Z1759⟩,⟨(R (R Z2607 u116 116) u118 118),Z6052,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3645,Z6939,Z3645,Z3645⟩⟩,⟨⟨Z943,Z5326,Z943,Z943⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),(R Z5643 u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z2940 57),(R Z6360 u88 88),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3854,(R Z7217 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4443,Z7575,(R u86 Z290 86)⟩,⟨(R Z1366 u28 28),(R Z5421 u93 93),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2219 108),Z5752,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3261,(R Z6648 u116 116),Z3261,Z3261⟩⟩,⟨⟨(R u12 Z547 12),(R Z4719 u117 117),(R Z7835 u116 116),(R u12 Z547 12)⟩,⟨Z1651,Z5501,Z1651,Z1651⟩,⟨Z2433,Z5845,Z2433,Z2433⟩,⟨Z3498,(R Z6843 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z773,(R Z5008 u117 117),Z773,Z773⟩,⟨Z1794,(R Z5579 u93 93),Z1794,Z1794⟩,⟨Z2656,Z6172,Z2656,Z2656⟩,⟨Z3707,Z7024,Z3707,Z3707⟩⟩,⟨⟨(R Z1044 u22 22),Z5345,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1963,Z5665,Z1963,Z1963⟩,⟨(R u121 Z2959 121),Z6432,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3886,(R (R Z7255 u28 28) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4259 u93 93),(R Z7368 u116 116),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),Z5367,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),(R Z5689 u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3034 57),(R Z6508 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4523,(R Z7640 u88 88),Z387⟩,⟨(R u84 Z1431 84),Z5444,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5778,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3333,(R Z6738 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z653,Z4958,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5525 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2495,Z5972,Z2495,Z2495⟩,⟨Z3570,(R Z6881 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z849 65),Z5034,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1840 u44 44),Z5606,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u54 Z2729 54),(R Z6256 u28 28),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3758,(R Z7080 u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4311,(R Z7435 u88 88),(R u65 Z64 65)⟩,⟨(R u57 Z1254 57),Z5385,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2119 121),(R Z5713 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6558 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z452 12),Z4595,(R Z7741 u28 28),(R u12 Z452 12)⟩,⟨Z1553,Z5466,Z1553,Z1553⟩,⟨Z2346,(R Z5803 u117 117),Z2346,Z2346⟩,⟨Z3384,Z6780,Z3384,Z3384⟩⟩,⟨⟨Z687,(R (R Z4975 u93 93) u117 117),Z687,Z687⟩,⟨Z1743,(R Z5544 u93 93),Z1743,Z1743⟩,⟨(R Z2556 u117 117),Z6006,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3613,Z6900,Z3613,Z3613⟩⟩,⟨⟨(R u84 Z904 84),Z5056,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1876,(R Z5628 u117 117),Z1876,Z1876⟩,⟨(R Z2848 u56 56),Z6318,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3806,(R Z7165 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4391 u93 93),Z7465,(R u84 Z183 84)⟩,⟨Z1337,(R Z5404 u117 117),Z1337,Z1337⟩,⟨(R u108 Z2175 108),Z5733,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3211,Z6602,Z3211,Z3211⟩⟩,⟨⟨(R Z492 u76 76),(R Z4659 u117 117),(R Z7794 u116 116),(R Z492 u76 76)⟩,⟨(R u79 Z1589 79),Z5486,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2407,Z5826,Z2407,Z2407⟩,⟨Z3445,Z6811,Z3445,Z3445⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4994,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1763,(R Z5564 u93 93),Z1763,Z1763⟩,⟨Z2613,Z6074,Z2613,Z2613⟩,⟨Z3656,Z6965,Z3656,Z3656⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5330 u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1928,(R Z5649 u117 117),Z1928,Z1928⟩,⟨(R u57 Z2947 57),Z6382,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3861,(R Z7227 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z4455 u117 117),(R Z7585 u88 88),(R (R Z295 u69 69) u72 72)⟩,⟨Z1375,(R Z5425 u93 93),Z1375,Z1375⟩,⟨(R u108 Z2224 108),Z5756,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3294 126),Z6664,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4939,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R Z1656 u88 88),Z5508,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u79 Z2440 79),Z5852,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3505,Z6853,Z3505,Z3505⟩⟩,⟨⟨(R u12 Z777 12),Z5014,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5586 u93 93),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R Z2660 u116 116),(R Z6192 u88 88),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,(R Z7043 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5350,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z1975 u118 118),Z5670,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2963 121),(R Z6456 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4071,Z7265,Z4071,Z4071⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4089,(R Z7285 u116 116),(R u1 Z7 1)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),Z5355,(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨(R u7 Z1987 7),Z5675,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6476,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4477,(R Z7591 u28 28),(R (R u7 Z317 7) u15 15)⟩,⟨Z1389,Z5431,Z1389,Z1389⟩,⟨(R u108 Z2270 108),(R Z5764 u117 117),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6688,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z609,Z4945,Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z5513 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,(R Z5859 u117 117),Z2463,Z2463⟩,⟨Z3524,Z6860,Z3524,Z3524⟩⟩,⟨⟨Z800,Z5020,Z800,Z800⟩,⟨Z1819,Z5592,Z1819,Z1819⟩,⟨Z2665,Z6208,Z2665,Z2665⟩,⟨Z3722,Z7060,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4279,Z7411,(R u1 Z36 1)⟩,⟨(R (R Z1206 u22 22) u56 56),Z5373,(R (R Z1206 u22 22) u56 56),(R (R Z1206 u22 22) u56 56)⟩,⟨(R u120 Z2070 120),Z5696,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3055 121),(R (R Z6528 u88 88) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4551,(R (R Z7692 u28 28) u88 88),(R u65 Z418 65)⟩,⟨Z1461,(R Z5450 u117 117),Z1461,Z1461⟩,⟨Z2308,Z5789,Z2308,Z2308⟩,⟨Z3352,(R Z6753 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4964,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1714,(R Z5531 u93 93),Z1714,Z1714⟩,⟨Z2507,Z5984,Z2507,Z2507⟩,⟨Z3579,Z6888,Z3579,Z3579⟩⟩,⟨⟨Z864,Z5040,Z864,Z864⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6284,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3764,(R Z7130 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4347,(R Z7444 u28 28),(R u65 Z70 65)⟩,⟨(R u121 Z1277 121),Z5391,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5719,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6572,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z472,Z4621,(R Z7754 u28 28),Z472⟩,⟨Z1560,Z5472,Z1560,Z1560⟩,⟨(R u126 Z2384 126),Z5810,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3422,Z6785,Z3422,Z3422⟩⟩,⟨⟨Z695,Z4981,Z695,Z695⟩,⟨Z1752,(R Z5550 u93 93),Z1752,Z1752⟩,⟨(R u54 Z2566 54),Z6020,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3619,(R Z6922 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z917,Z5317,Z917,Z917⟩,⟨Z1893,(R Z5634 u117 117),Z1893,Z1893⟩,⟨(R u120 Z2912 120),Z6330,(R u120 Z2912 120),(R u120 Z2912 120)⟩,⟨Z3825,Z7194,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4413 u93 93),Z7476,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,Z5411,Z1358,Z1358⟩,⟨Z2204,Z5741,Z2204,Z2204⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6622 u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z509,Z4687,Z7809,Z509⟩,⟨(R (R Z1627 u28 28) u30 30),Z5492,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨Z2418,(R Z5833 u117 117),Z2418,Z2418⟩,⟨Z3452,Z6823,Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5000,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1773,(R Z5570 u93 93),Z1773,Z1773⟩,⟨Z2632,Z6112,Z2632,Z2632⟩,⟨Z3672,(R Z6996 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R u84 Z1017 84) u88 88),(R (R Z5336 u93 93) u117 117),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1937,Z5656,Z1937,Z1937⟩,⟨(R u121 Z2952 121),(R Z6410 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3868,(R Z7242 u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4099,Z7300,(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R Z5359 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z5680,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3021 57),(R (R Z6494 u28 28) u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4487,Z7598,(R u7 Z338 7)⟩,⟨Z1393,Z5435,Z1393,Z1393⟩,⟨(R u108 Z2276 108),Z5769,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨(R Z625 u15 15),Z4950,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1680,(R (R Z5517 u93 93) u117 117),Z1680,Z1680⟩,⟨(R (R Z2479 u44 44) u64 64),Z5868,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3547,Z6866,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z817 1),Z5024,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5597,Z1825,Z1825⟩,⟨Z2680,(R Z6228 u116 116),Z2680,Z2680⟩,⟨Z3738,(R Z7072 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4287,Z7415,(R u1 Z41 1)⟩,⟨(R u57 Z1239 57),Z5377,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z5703 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3059 121),(R Z6538 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4563,(R Z7709 u88 88),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5456,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5794,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3372,(R Z6762 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z679,(R Z4968 u93 93),Z679,Z679⟩,⟨Z1726,(R Z5536 u93 93),Z1726,Z1726⟩,⟨(R u57 Z2518 57),(R Z5992 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z6892,Z3594,Z3594⟩⟩,⟨⟨(R u86 (R u84 Z891 84) 86),Z5045,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨(R u108 Z1855 108),Z5617,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2836,Z6300,Z2836,Z2836⟩,⟨Z3789,Z7145,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4367,(R Z7448 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5396,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5724,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3200 126),Z6582,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z484,(R Z4635 u117 117),Z7773,Z484⟩,⟨Z1568,(R Z5477 u117 117),Z1568,Z1568⟩,⟨(R u126 Z2391 126),Z5817,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3428,Z6790,Z3428,Z3428⟩⟩,⟨⟨Z701,Z4985,Z701,Z701⟩,⟨Z1756,(R Z5554 u93 93),Z1756,Z1756⟩,⟨Z2576,Z6032,Z2576,Z2576⟩,⟨Z3641,(R Z6936 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R Z940 u20 20),Z5321,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z5639 u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),(R Z6342 u116 116),(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,⟨Z3837,(R Z7213 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z269,Z4435,(R Z7491 u28 28),Z269⟩,⟨(R Z1363 u28 28),(R Z5418 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2213 u44 44),Z5746,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3258,Z6636,Z3258,Z3258⟩⟩,⟨⟨Z535,Z4703,Z7824,Z535⟩,⟨Z1633,Z5497,Z1633,Z1633⟩,⟨Z2428,(R Z5839 u117 117),Z2428,Z2428⟩,⟨Z3489,(R Z6839 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z769 12),Z5005,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1790,(R Z5575 u93 93),Z1790,Z1790⟩,⟨Z2651,Z6142,Z2651,Z2651⟩,⟨Z3690,Z7016,Z3690,Z3690⟩⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),Z5341,(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1954,Z5661,Z1954,Z1954⟩,⟨(R u121 Z2956 121),Z6420,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3882,(R Z7249 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4115,(R Z7344 u88 88),(R u65 Z21 65)⟩,⟨(R u7 Z1141 7),Z5364,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,Z5686,Z2035,Z2035⟩,⟨(R u57 Z3031 57),(R Z6502 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4497 u117 117),(R Z7634 u88 88),(R u7 Z342 7)⟩,⟨(R u84 Z1425 84),(R Z5439 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u108 Z2285 108),Z5774,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3327,Z6732,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z638 79),Z4954,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1695 65),(R Z5522 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u108 Z2487 108),Z5966,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3564,(R Z6872 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z843 65),Z5030,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1834,Z5602,Z1834,Z1834⟩,⟨(R u54 Z2723 54),Z6244,(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3754,Z7076,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4297 u117 117),(R Z7421 u116 116),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),Z5382,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),Z5710,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6548 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z440,Z4583,(R Z7734 u28 28),Z440⟩,⟨(R u126 (R u86 Z1544 86) 126),Z5462,(R u126 (R u86 Z1544 86) 126),(R u126 (R u86 Z1544 86) 126)⟩,⟨Z2342,Z5800,Z2342,Z2342⟩,⟨Z3378,Z6772,Z3378,Z3378⟩⟩,⟨⟨Z684,(R Z4972 u93 93),Z684,Z684⟩,⟨Z1739,(R Z5541 u93 93),Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z6000,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,Z6896,Z3609,Z3609⟩⟩,⟨⟨(R u86 (R u84 Z901 84) 86),Z5050,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨(R Z1867 u116 116),Z5624,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2840,(R Z6310 u28 28),Z2840,Z2840⟩,⟨Z3800,(R Z7156 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4379 u93 93),(R Z7459 u116 116),(R u12 Z156 12)⟩,⟨Z1322,Z5401,Z1322,Z1322⟩,⟨(R u108 Z2164 108),Z5730,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3206 126),(R Z6594 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4651,(R Z7785 u116 116),(R Z488 u76 76)⟩,⟨(R Z1579 u15 15),Z5482,(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2402,Z5822,Z2402,Z2402⟩,⟨Z3439,(R Z6807 u88 88),Z3439,Z3439⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4990,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1760,(R Z5559 u93 93),Z1760,Z1760⟩,⟨(R (R Z2608 u116 116) u118 118),Z6056,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3647,Z6940,Z3647,Z3647⟩⟩,⟨⟨(R u84 Z945 84),(R Z5327 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,Z5645,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6368,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3858,Z7219,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z291,Z4447,(R (R Z7578 u28 28) u88 88),Z291⟩,⟨Z1369,(R Z5422 u93 93),Z1369,Z1369⟩,⟨(R u108 Z2220 108),Z5753,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3291 126),Z6652,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u12 Z548 12),Z4731,(R Z7846 u116 116),(R u12 Z548 12)⟩,⟨(R Z1653 u88 88),Z5502,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u79 Z2434 79),Z5846,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3500,(R (R Z6846 u28 28) u116 116),Z3500,Z3500⟩⟩,⟨⟨Z774,Z5010,Z774,Z774⟩,⟨Z1799,(R Z5580 u93 93),Z1799,Z1799⟩,⟨Z2657,Z6176,Z2657,Z2657⟩,⟨Z3708,(R Z7025 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R Z1046 u22 22),Z5346,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1965,Z5666,Z1965,Z1965⟩,⟨(R u121 Z2960 121),Z6440,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4057,Z7260,Z4057,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4263,Z7372,(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),Z5368,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u56 56),Z5691,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3045 121),(R Z6512 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4531,(R (R Z7650 u28 28) u116 116),(R u1 Z389 1)⟩,⟨Z1433,Z5445,Z1433,Z1433⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5781,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3337,Z6741,Z3337,Z3337⟩⟩,⟨⟨Z654,Z4959,Z654,Z654⟩,⟨(R u65 Z1703 65),(R Z5526 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u108 Z2497 108),Z5974,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3572,Z6884,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z851 65),Z5035,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u44 44),Z5607,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2732,Z6260,Z2732,Z2732⟩,⟨Z3759,(R Z7097 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4315 u93 93),(R Z7437 u88 88),(R u65 Z65 65)⟩,⟨(R u121 Z1265 121),(R Z5386 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2121 121),Z5715,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3107 108),(R (R Z6562 u28 28) u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u12 Z453 12),Z4597,(R Z7743 u28 28),(R u12 Z453 12)⟩,⟨Z1554,Z5467,Z1554,Z1554⟩,⟨Z2347,Z5805,Z2347,Z2347⟩,⟨Z3385,Z6781,Z3385,Z3385⟩⟩,⟨⟨Z689,(R Z4977 u93 93),Z689,Z689⟩,⟨Z1744,(R Z5545 u93 93),Z1744,Z1744⟩,⟨Z2560,Z6008,Z2560,Z2560⟩,⟨Z3614,Z6902,Z3614,Z3614⟩⟩,⟨⟨(R u84 Z905 84),(R Z5313 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,Z5630,Z1879,Z1879⟩,⟨(R Z2849 u56 56),Z6320,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3817,(R Z7170 u116 116),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R Z4395 u93 93),(R Z7466 u116 116),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1339,Z5406,Z1339,Z1339⟩,⟨(R u108 Z2177 108),(R Z5734 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3231,Z6608,Z3231,Z3231⟩⟩,⟨⟨Z493,Z4667,Z7798,Z493⟩,⟨(R u79 Z1598 79),Z5487,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2409,Z5827,Z2409,Z2409⟩,⟨Z3446,Z6812,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4995,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1764,(R Z5565 u93 93),Z1764,Z1764⟩,⟨Z2617,Z6076,Z2617,Z2617⟩,⟨Z3661,Z6973,Z3661,Z3661⟩⟩,⟨⟨(R u84 Z998 84),(R Z5332 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u54 Z1930 54),Z5652,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6392,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z3862,Z7230,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4461,(R Z7587 u88 88),(R u7 Z306 7)⟩,⟨Z1377,(R Z5426 u93 93),Z1377,Z1377⟩,⟨(R u108 Z2225 108),Z5759,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6668 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4940,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R Z1657 u88 88),(R Z5509 u93 93),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u79 Z2443 79),(R Z5853 u117 117),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3506,(R Z6854 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z778,Z5015,Z778,Z778⟩,⟨(R Z1815 u67 67),Z5588,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2661 u116 116),(R Z6194 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,Z7048,Z3715,Z3715⟩⟩,⟨⟨(R u86 Z1107 86),Z5351,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z1976 u118 118),Z5671,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2964 121),Z6460,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4079,Z7266,Z4079,Z4079⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39183 ok39183)
